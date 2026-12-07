(* Jikimi: taint that flows into a function or method defined in another file.
 *
 * The taint engine looks at one file at a time. When a call in the file under
 * analysis surely names a function of another file of the same program, and
 * an argument of that function reaches a sink of the rule inside it (directly,
 * through other functions of that file, or through one more such call into a
 * third file), the argument at the call site is added as a sink of the rule.
 * A finding is then reported at the call site, in the file being analysed,
 * when tainted data is passed there. The sink part of its dataflow trace
 * points at the real sink in the other file.
 *
 * The summary of the other file is computed with the engine's own signature
 * extraction (Taint_signature_extractor), on that file's own sink and
 * sanitizer matches for the same rule. Only arguments that reach a sink as a
 * whole value (no field offset), with no guard and no label precondition
 * other than the sink's own `requires`, make a summary.
 *
 * Only calls that resolve with certainty are used (false positives first):
 * - Rust: `crate::a::b::f(..)`, `m::f(..)` and `f(..)` where `m` or `f` was
 *   brought in by a top-level `use crate::...` of the caller, resolving to the
 *   file `<crate root>/a/b.rs` (or `a/b/mod.rs`) whose top level defines
 *   exactly one `fn f`. The crate root is the nearest directory above the
 *   caller that holds lib.rs or main.rs, and that file must declare `mod a;`.
 * - Java: `recv.m(..)` where `recv` is a variable, parameter or field (also
 *   `this.field`) whose declared type is a class `T`, or `T.m(..)` on the type
 *   itself. `T` is an explicitly imported class or a class of the caller's
 *   package; its file is `<source root>/<package path>/T.java`, the source
 *   root being the caller's directory minus its package (for a Maven/Gradle
 *   `src/main/java` root, also the one sibling module that has the file).
 *   That file's top-level class `T` must be a class (not an interface) with
 *   exactly one method `m` of that number of parameters, with a body. When
 *   `T` is an interface, the call is followed to the one class of the
 *   project that implements it (text index of the source roots, confirmed
 *   on the parsed file); none or several, and it is not followed. Calls on
 *   `var`, generics, inherited or overloaded-by-arity methods are not
 *   followed. A parameter declared with a number, boolean or date type
 *   makes no summary.
 *
 * Off unless the environment variable JIKIMI_INTERFILE names the language
 * (`JIKIMI_INTERFILE=rust,java`, or `on` for every supported language). When
 * off, [extra_sinks] returns None and [relevant_by_callees] returns false
 * without looking at anything, so the results are those of 1.30.2-jikimi.4.
 * JIKIMI_INTERFILE_LOG=1 prints one line per added call-site sink on stderr.
 * A rule stays out when its CWE is one of [state_cwes] or its metadata says
 * `jikimi: { interfile: false }`.
 *)

module G = AST_generic
module R = Rule
module RM = Range_with_metavars
module MTS = Match_taint_spec
module Effect = Shape_and_sig.Effect
module Effects = Shape_and_sig.Effects
module Log = Log_tainting.Log

(*****************************************************************************)
(* Switch *)
(*****************************************************************************)

let supported = [ Lang.Rust; Lang.Java ]

(* Read once at program start, before any domain is spawned. *)
let enabled_langs : Lang.t list =
  match Sys.getenv_opt "JIKIMI_INTERFILE" with
  | None -> []
  | Some s ->
      String.split_on_char ',' (String.lowercase_ascii s)
      |> List.concat_map (fun x ->
             match String.trim x with
             | "on"
             | "all" ->
                 supported
             | "rust" -> [ Lang.Rust ]
             | "java" -> [ Lang.Java ]
             | _ -> [])

let enabled lang = List.mem lang enabled_langs

(* Java: follow a call through an interface to its one implementing class.
 * JIKIMI_INTERFILE_IFACE=off keeps to calls on concrete classes. *)
let interfaces_enabled : bool =
  match Sys.getenv_opt "JIKIMI_INTERFILE_IFACE" with
  | Some ("0" | "off") -> false
  | _ -> true

let log_enabled : bool =
  match Sys.getenv_opt "JIKIMI_INTERFILE_LOG" with
  | Some ("1" | "on") -> true
  | _ -> false

(* How many file boundaries one flow may cross: caller -> callee -> callee of
 * the callee. *)
let max_hops = 2

(*****************************************************************************)
(* Per-domain caches *)
(*****************************************************************************)

type call_site = {
  callee_file : Fpath.t;
  (* the class that holds the method; None for a top-level function *)
  callee_class : string option;
  callee_name : string;
  (* the whole call expression *)
  call : G.expr;
  args : G.argument list;
}

(* A parameter of a function that reaches a sink of the rule. [sink_toks] are
 * the tokens of the real sink, in the file where it is. *)
type summary_item = {
  index : int;
  sink : R.taint_sink;
  sink_toks : Tok.t list Lazy.t;
}

type summary = summary_item list

(* What the text of a Java file declares, read without parsing. *)
type java_outline = {
  jpackage : string list;
  (* single-type imports *)
  jimports : string list list;
  (* every identifier of the text; emptied in the cached copy *)
  jwords : (string, unit) Hashtbl.t;
  (* `class`/`interface` headers: (is an interface, name, names after
     `implements`) *)
  jtypes : (bool * string * string list) list;
}

type cache = {
  (* the target whose call sites were computed last *)
  mutable last_target : (string * call_site list) option;
  (* parsed files of other modules; None if they did not parse *)
  parsed : (string, (G.program * Xtarget.t) option) Hashtbl.t;
  (* call sites of the parsed files *)
  sites : (string, call_site list) Hashtbl.t;
  (* rule id, callee file, hops left -> function key -> summary *)
  summaries : (string * string * int, (string, summary) Hashtbl.t) Hashtbl.t;
  (* text of files read as text (crate roots, prefilter) *)
  texts : (string, string option) Hashtbl.t;
  (* source root + qualified class name -> its file *)
  java_files : (string, Fpath.t option) Hashtbl.t;
  (* file -> the files its calls may resolve to (a superset, from the text
     alone where the language allows) *)
  callee_files : (string, Fpath.t list) Hashtbl.t;
  (* directory -> names of the classes that have a file in it *)
  java_dirs : (string, (string, unit) Hashtbl.t) Hashtbl.t;
  (* file -> what its text declares (see [java_outline]) *)
  java_outlines : (string, java_outline) Hashtbl.t;
  (* source root -> interface name -> (file, class) of the classes whose
     header names it after `implements` *)
  java_impls : (string, (string, (Fpath.t * string) list) Hashtbl.t) Hashtbl.t;
  (* source root + qualified interface name -> its one implementing class *)
  java_unique_impls : (string, (Fpath.t * string) option) Hashtbl.t;
  (* rule id -> the rule takes part (see [rule_allowed]) *)
  allowed : (string, bool) Hashtbl.t;
  (* rule id -> text prefilters of its sources and of its sinks *)
  prefilters : (string, (string -> bool) * (string -> bool)) Hashtbl.t;
  (* rule id, file, hops left -> its text, or that of a file it calls into,
     may hold a sink of the rule *)
  reach : (string * string * int, bool) Hashtbl.t;
}

let max_parsed = 64

let cache_key : cache Domain.DLS.key =
  Domain.DLS.new_key (fun () ->
      {
        last_target = None;
        parsed = Hashtbl.create 16;
        sites = Hashtbl.create 16;
        summaries = Hashtbl.create 64;
        texts = Hashtbl.create 8;
        java_files = Hashtbl.create 64;
        callee_files = Hashtbl.create 64;
        java_dirs = Hashtbl.create 16;
        java_outlines = Hashtbl.create 64;
        java_impls = Hashtbl.create 4;
        java_unique_impls = Hashtbl.create 16;
        allowed = Hashtbl.create 64;
        prefilters = Hashtbl.create 64;
        reach = Hashtbl.create 256;
      })

(* Never swallow an interrupt (rule timeout, memory limit) or a fatal error:
 * the work of this module runs inside the caller's limits. *)
let reraise_if_fatal = function
  | (Time_limit.Timeout _ | Out_of_memory | Stack_overflow) as e -> raise e
  | e when Memprof_limits.is_interrupted () -> raise e
  | _ -> ()

(* Weaknesses where a request value that sets a privileged state is the
 * finding (authorisation, privilege, mass assignment). Passing such a value
 * from a controller to a service that stores it is how an administration
 * screen is written: followed across files, these rules report the design,
 * not a weakness (19 of 20 judged false, see JIKIMI.md). *)
let state_cwes = [ 266; 269; 284; 285; 639; 732; 862; 863; 915 ]

let cwe_numbers (s : string) : int list =
  (* every "CWE-<digits>" of the string *)
  let n = String.length s in
  let rec go i acc =
    if i + 4 > n then acc
    else if String.sub s i 4 = "CWE-" then (
      let j = ref (i + 4) in
      while !j < n && s.[!j] >= '0' && s.[!j] <= '9' do
        incr j
      done;
      match int_of_string_opt (String.sub s (i + 4) (!j - i - 4)) with
      | Some k -> go !j (k :: acc)
      | None -> go (i + 4) acc)
    else go (i + 1) acc
  in
  go 0 []

(* Does the rule take part? `metadata.jikimi.interfile: true|false` in the
 * rule decides when present; otherwise every taint rule does, except those
 * of [state_cwes]. *)
let rule_allowed (c : cache) (rule : R.taint_rule) : bool =
  let id = Rule_ID.to_string (fst rule.id) in
  match Hashtbl.find_opt c.allowed id with
  | Some b -> b
  | None ->
      let member k (j : JSON.t) =
        match j with
        | JSON.Object kvs -> List.assoc_opt k kvs
        | _ -> None
      in
      let b =
        match rule.metadata with
        | None -> true
        | Some meta -> (
            match Option.bind (member "jikimi" meta) (member "interfile") with
            | Some (JSON.Bool b) -> b
            | _ ->
                let cwes =
                  match member "cwe" meta with
                  | Some (JSON.String s) -> cwe_numbers s
                  | Some (JSON.Array xs) ->
                      xs
                      |> List.concat_map (function
                           | JSON.String s -> cwe_numbers s
                           | _ -> [])
                  | _ -> []
                in
                not (List.exists (fun n -> List.mem n state_cwes) cwes))
      in
      Hashtbl.replace c.allowed id b;
      b

let fn_key (cls : string option) (name : string) (arity : int) : string =
  Printf.sprintf "%s#%s#%d" (Option.value ~default:"" cls) name arity

(*****************************************************************************)
(* Files *)
(*****************************************************************************)

let absolute (p : Fpath.t) : Fpath.t =
  (if Fpath.is_abs p then p else Fpath.(v (Sys.getcwd ()) // p))
  |> Fpath.normalize

(* [callee], an absolute path, written the way the path of [caller] is:
 * relative to the working directory when [caller] is. Findings name files
 * the way the scan was given them. *)
let like_caller (caller : Fpath.t) (callee : Fpath.t) : Fpath.t =
  if Fpath.is_abs caller then callee
  else
    match Fpath.relativize ~root:(Fpath.v (Sys.getcwd ()) |> Fpath.to_dir_path) callee with
    | Some rel when not (Fpath.is_abs rel) -> (
        match Fpath.segs rel with
        | ".." :: _ -> callee
        | _ -> rel)
    | _ -> callee

let file_exists (p : Fpath.t) =
  let s = Fpath.to_string p in
  Sys.file_exists s && not (Sys.is_directory s)

let read_text (c : cache) (p : Fpath.t) : string option =
  let k = Fpath.to_string p in
  match Hashtbl.find_opt c.texts k with
  | Some t -> t
  | None ->
      let t =
        try Some (UFile.read_file p) with
        | e ->
            reraise_if_fatal e;
            None
      in
      Hashtbl.replace c.texts k t;
      t

let read_file_text (c : cache) (p : Fpath.t) : string =
  if Hashtbl.length c.texts >= 4 * max_parsed then Hashtbl.reset c.texts;
  Option.value ~default:"" (read_text c p)

let text_has (text : string) (s : string) : bool =
  let n = String.length text and m = String.length s in
  let rec at i j = j = m || (text.[i + j] = s.[j] && at i (j + 1)) in
  let rec go i =
    match String.index_from_opt text i s.[0] with
    | Some j when j + m <= n -> at j 0 || go (j + 1)
    | _ -> false
  in
  n > 0 && m > 0 && go 0

let text_has_implements (text : string) : bool = text_has text "implements"

let is_ident_char ch =
  match ch with
  | 'a' .. 'z'
  | 'A' .. 'Z'
  | '0' .. '9'
  | '_' ->
      true
  | _ -> false

(* Does [text] hold `mod <name>;` (a module declared by a file of its own)? *)
let declares_mod_file (text : string) (name : string) : bool =
  let n = String.length text and k = String.length name in
  let rec skip_ws i =
    if i < n && (text.[i] = ' ' || text.[i] = '\t' || text.[i] = '\n' || text.[i] = '\r')
    then skip_ws (i + 1)
    else i
  in
  let rec from i =
    if i + 3 > n then false
    else
      match String.index_from_opt text i 'm' with
      | None -> false
      | Some j ->
          let ok =
            j + 3 <= n
            && String.sub text j 3 = "mod"
            && (j = 0 || not (is_ident_char text.[j - 1]))
            &&
            let a = skip_ws (j + 3) in
            a > j + 3
            && a + k <= n
            && String.sub text a k = name
            && (a + k = n || not (is_ident_char text.[a + k]))
            &&
            let b = skip_ws (a + k) in
            b < n && text.[b] = ';'
          in
          ok || from (j + 1)
  in
  k > 0 && from 0

(* A file of another module, parsed. The cache is small: the files a target
 * calls into are asked for again and again while that target is analysed. *)
let parse_other (c : cache) (lang : Lang.t) (file : Fpath.t) :
    (G.program * Xtarget.t) option =
  let k = Fpath.to_string file in
  match Hashtbl.find_opt c.parsed k with
  | Some x -> x
  | None ->
      let x =
        try
          let target =
            Target.mk_regular (Xlang.of_lang lang) [ `SAST ] (Origin.File file)
          in
          let xtarget =
            Xtarget.resolve
              (fun lang f ->
                let { Parsing_result2.ast; skipped_tokens; _ } =
                  Parse_target.parse_and_resolve_name lang f
                in
                (ast, skipped_tokens))
              target
          in
          let ast, _ = Lazy.force xtarget.lazy_ast_and_errors in
          Some (ast, xtarget)
        with
        | e ->
            reraise_if_fatal e;
            Log.debug (fun m ->
                m "JIKIMI_INTERFILE: cannot parse %s" (Fpath.to_string file));
            None
      in
      if Hashtbl.length c.parsed >= max_parsed then (
        Hashtbl.reset c.parsed;
        Hashtbl.reset c.sites);
      Hashtbl.replace c.parsed k x;
      x

(*****************************************************************************)
(* Rust: resolving a call to a function of another file *)
(*****************************************************************************)

(* The crate root: nearest directory above [file] holding lib.rs or main.rs,
 * never above a directory holding Cargo.toml. *)
let rust_crate_root (file : Fpath.t) : (Fpath.t * Fpath.t) option =
  let rec up dir n =
    if n = 0 then None
    else
      let lib = Fpath.(dir / "lib.rs") and main = Fpath.(dir / "main.rs") in
      if file_exists lib then Some (dir, lib)
      else if file_exists main then Some (dir, main)
      else if file_exists Fpath.(dir / "Cargo.toml") then None
      else
        let parent = Fpath.parent dir |> Fpath.normalize in
        if Fpath.equal parent dir then None else up parent (n - 1)
  in
  up (Fpath.parent file |> Fpath.normalize) 12

(* The file of module `crate::m1::...::mk`. *)
let rust_module_file (c : cache) (caller : Fpath.t) (path : string list) :
    Fpath.t option =
  match path with
  | [] -> None
  | m1 :: _ -> (
      match rust_crate_root caller with
      | None -> None
      | Some (root, root_file) -> (
          match read_text c root_file with
          | Some text when declares_mod_file text m1 -> (
              let dir =
                List.fold_left (fun d s -> Fpath.add_seg d s) root
                  (List.rev (List.tl (List.rev path)))
              in
              let last = List.nth path (List.length path - 1) in
              let a = Fpath.add_seg dir (last ^ ".rs")
              and b = Fpath.add_seg (Fpath.add_seg dir last) "mod.rs" in
              match (file_exists a, file_exists b) with
              | true, false -> Some a
              | false, true -> Some b
              | _ -> None)
          | _ -> None))

let ident_str ((s, _) : G.ident) = s

(* Top-level `use crate::...` of the caller: local name -> path after `crate`. *)
let rust_imports (ast : G.program) : (string, string list) Hashtbl.t =
  let tbl = Hashtbl.create 8 and bad = Hashtbl.create 2 in
  let add name path =
    if Hashtbl.mem tbl name then Hashtbl.replace bad name ()
    else Hashtbl.replace tbl name path
  in
  ast
  |> List.iter (fun (st : G.stmt) ->
         match st.s with
         | G.DirectiveStmt { d; _ } -> (
             match d with
             | G.ImportFrom (_, G.DottedName (("crate", _) :: rest), items) ->
                 let rest = List.map ident_str rest in
                 items
                 |> List.iter (fun ((orig, _), alias) ->
                        let local =
                          match alias with
                          | Some ((a, _), _) -> a
                          | None -> orig
                        in
                        if orig <> "self" && orig <> "*" then
                          add local (rest @ [ orig ]))
             | G.ImportAs (_, G.DottedName (("crate", _) :: (_ :: _ as rest)), alias)
               ->
                 let rest = List.map ident_str rest in
                 let local =
                   match alias with
                   | Some ((a, _), _) -> a
                   | None -> List.nth rest (List.length rest - 1)
                 in
                 add local rest
             | _ -> ())
         | _ -> ());
  Hashtbl.iter (fun k () -> Hashtbl.remove tbl k) bad;
  tbl

let top_level_fn_names (ast : G.program) : (string, int) Hashtbl.t =
  let tbl = Hashtbl.create 16 in
  ast
  |> List.iter (fun (st : G.stmt) ->
         match st.s with
         | G.DefStmt ({ name = G.EN (G.Id ((n, _), _)); _ }, G.FuncDef _) ->
             Hashtbl.replace tbl n
               (1 + Option.value ~default:0 (Hashtbl.find_opt tbl n))
         | _ -> ());
  tbl

(* (module path after `crate`, function name) of a call's callee. *)
let rust_callee_path imports local_fns (callee : G.expr) :
    (string list * string) option =
  match callee.e with
  | G.N (G.Id ((f, _), _)) -> (
      if Hashtbl.mem local_fns f then None
      else
        match Hashtbl.find_opt imports f with
        | Some full when List.length full >= 2 ->
            let rev = List.rev full in
            Some (List.rev (List.tl rev), List.hd rev)
        | _ -> None)
  | G.N
      (G.IdQualified
         {
           name_last = (f, None);
           name_middle = Some (G.QDots segs);
           name_top = None;
           _;
         }) -> (
      if List.exists (fun (_, targs) -> targs <> None) segs then None
      else
        match List.map (fun (id, _) -> ident_str id) segs with
        | "crate" :: (_ :: _ as path) -> Some (path, ident_str f)
        | m :: rest when m <> "self" && m <> "super" && m <> "Self" -> (
            match Hashtbl.find_opt imports m with
            | Some full -> Some (full @ rest, ident_str f)
            | None -> None)
        | _ -> None)
  | _ -> None

class ['self] call_visitor =
  object (_self : 'self)
    inherit [_] G.iter_no_id_info as super

    method! visit_expr f e =
      (match e.G.e with
      | G.Call (callee, (_, args, _)) -> f e callee args
      | _ -> ());
      super#visit_expr f e
  end

let rust_call_sites (c : cache) (file : Fpath.t) (ast : G.program) :
    call_site list =
  let imports = rust_imports ast in
  let local_fns = top_level_fn_names ast in
  let me = absolute file in
  let acc = ref [] in
  let resolved = Hashtbl.create 8 in
  let v = new call_visitor in
  v#visit_program
    (fun call callee args ->
      match rust_callee_path imports local_fns callee with
      | None -> ()
      | Some (path, name) -> (
          let target =
            match Hashtbl.find_opt resolved path with
            | Some t -> t
            | None ->
                let t = rust_module_file c me path in
                Hashtbl.replace resolved path t;
                t
          in
          match target with
          | Some callee_file when not (Fpath.equal callee_file me) ->
              let callee_file = like_caller file callee_file in
              acc :=
                {
                  callee_file;
                  callee_class = None;
                  callee_name = name;
                  call;
                  args;
                }
                :: !acc
          | _ -> ()))
    ast;
  List.rev !acc

(*****************************************************************************)
(* Java: resolving a method call to a class of another file *)
(*****************************************************************************)

let java_package (ast : G.program) : string list =
  ast
  |> List.find_map (fun (st : G.stmt) ->
         match st.s with
         | G.DirectiveStmt { d = G.Package (_, dotted); _ } ->
             Some (List.map ident_str dotted)
         | _ -> None)
  |> Option.value ~default:[]

class ['self] class_name_visitor =
  object (_self : 'self)
    inherit [_] G.iter_no_id_info as super

    method! visit_definition f ((ent, def) as x) =
      (match (ent.G.name, def) with
      | G.EN (G.Id ((n, _), _)), G.ClassDef _ -> f n
      | _ -> ());
      super#visit_definition f x
  end

(* Names of the classes declared anywhere in the file. *)
let java_declared_classes (ast : G.program) : (string, unit) Hashtbl.t =
  let tbl = Hashtbl.create 4 in
  (new class_name_visitor)#visit_program (fun n -> Hashtbl.replace tbl n ()) ast;
  tbl

let up (p : Fpath.t) : Fpath.t = Fpath.parent p |> Fpath.rem_empty_seg

(* The directory the package path of [file] starts from. *)
let java_source_root (file : Fpath.t) (pkg : string list) : Fpath.t option =
  let rec strip dir = function
    | [] -> Some dir
    | seg :: rest ->
        if String.equal (Fpath.basename dir) seg then strip (up dir) rest
        else None
  in
  strip (up file) (List.rev pkg)

let add_segs (dir : Fpath.t) (segs : string list) : Fpath.t option =
  try Some (List.fold_left Fpath.add_seg dir segs) with
  | Invalid_argument _ -> None

(* The file of class [fqn]: under the caller's own source root, or, for a
 * `<project>/<module>/src/main/java` root, under that of the one sibling
 * module that has it. *)
let java_class_file (c : cache) (root : Fpath.t) (fqn : string list) :
    Fpath.t option =
  let key = Fpath.to_string root ^ "\000" ^ String.concat "." fqn in
  match Hashtbl.find_opt c.java_files key with
  | Some x -> x
  | None ->
      let rel =
        match List.rev fqn with
        | [] -> None
        | cls :: pkg_rev -> Some (List.rev pkg_rev @ [ cls ^ ".java" ])
      in
      let under dir =
        match Option.bind rel (add_segs dir) with
        | Some p when file_exists p -> Some p
        | _ -> None
      in
      let x =
        match under root with
        | Some p -> Some p
        | None -> (
            match List.rev (Fpath.segs root) with
            | "java" :: "main" :: "src" :: _module :: _ -> (
                let project = up (up (up (up root))) in
                let modules =
                  try Array.to_list (Sys.readdir (Fpath.to_string project)) with
                  | Sys_error _ -> []
                in
                let found =
                  modules
                  |> List.filter_map (fun m ->
                         Option.bind
                           (add_segs project [ m; "src"; "main"; "java" ])
                           under)
                in
                match found with
                | [ p ] -> Some p
                | _ -> None)
            | _ -> None)
      in
      Hashtbl.replace c.java_files key x;
      x

let is_capitalized (s : string) : bool =
  String.length s > 0
  &&
  match s.[0] with
  | 'A' .. 'Z' -> true
  | _ -> false

(* The class a method is called on: (its qualified name when the caller
 * imports it by name, its simple name). *)
let java_receiver_class (recv : G.expr) : (string list option * string) option
    =
  let of_type (t : G.type_ option) =
    match t with
    | Some { G.t = G.TyN (G.Id ((tname, _), tinfo)); _ } -> (
        match !(tinfo.G.id_resolved) with
        | Some (G.ImportedEntity fqn, _) -> Some (Some fqn, tname)
        | None -> Some (None, tname)
        | Some _ -> None)
    | _ -> None
  in
  match recv.G.e with
  | G.N (G.Id ((n, _), info)) -> (
      match (!(info.G.id_type), !(info.G.id_resolved)) with
      (* a variable, parameter or field with a declared type *)
      | (Some _ as t), _ -> of_type t
      (* a static method of an imported class, or of a class of the package *)
      | None, Some (G.ImportedEntity fqn, _) -> Some (Some fqn, n)
      | None, None when is_capitalized n -> Some (None, n)
      | _ -> None)
  | G.DotAccess
      ({ e = G.IdSpecial (G.This, _); _ }, _, G.FN (G.Id (_, info))) ->
      of_type !(info.G.id_type)
  | _ -> None

type jtok =
  | W of string
  | P of char

(* Identifiers and punctuation of a Java text. Comments and strings are not
 * told apart: what is read from the tokens is checked on the parsed file
 * wherever it decides something. *)
let java_tokens (text : string) : jtok array =
  let n = String.length text in
  let acc = ref [] in
  let i = ref 0 in
  while !i < n do
    let ch = text.[!i] in
    (match ch with
    | 'a' .. 'z'
    | 'A' .. 'Z'
    | '_' ->
        let j = ref !i in
        while !j < n && is_ident_char text.[!j] do
          incr j
        done;
        acc := W (String.sub text !i (!j - !i)) :: !acc;
        i := !j - 1
    | '0' .. '9'
    | ' '
    | '\t'
    | '\n'
    | '\r' ->
        ()
    | _ -> acc := P ch :: !acc);
    incr i
  done;
  Array.of_list (List.rev !acc)

let java_outline_of_text (text : string) : java_outline =
  let toks = java_tokens text in
  let n = Array.length toks in
  let words = Hashtbl.create 64 in
  let pkg = ref [] and imports = ref [] and types = ref [] in
  (* a dotted name ending in `;` from position i *)
  let dotted i =
    let rec go i acc =
      if i + 1 < n then
        match (toks.(i), toks.(i + 1)) with
        | W w, P '.' -> go (i + 2) (w :: acc)
        | W w, P ';' -> Some (List.rev (w :: acc))
        | _ -> None
      else None
    in
    go i []
  in
  for i = 0 to n - 1 do
    match toks.(i) with
    | W "package" when !pkg = [] -> (
        match dotted (i + 1) with
        | Some p -> pkg := p
        | None -> ())
    | W "import" -> (
        match dotted (i + 1) with
        | Some (_ :: _ :: _ as p) -> imports := p :: !imports
        | _ -> ())
    | W (("class" | "interface") as kw)
      when i + 1 < n && (i = 0 || toks.(i - 1) <> P '.') -> (
        match toks.(i + 1) with
        | W name ->
            let impls = ref [] and after = ref false and j = ref (i + 2) in
            while !j < n && toks.(!j) <> P '{' && toks.(!j) <> P ';' do
              (match toks.(!j) with
              | W "implements" -> after := true
              | W w when !after -> impls := w :: !impls
              | _ -> ());
              incr j
            done;
            types := (kw = "interface", name, !impls) :: !types
        | _ -> ())
    | W w -> Hashtbl.replace words w ()
    | P _ -> ()
  done;
  { jpackage = !pkg; jimports = !imports; jwords = words; jtypes = !types }

let java_outline (c : cache) (file : Fpath.t) : java_outline =
  let k = Fpath.to_string file in
  match Hashtbl.find_opt c.java_outlines k with
  | Some o -> o
  | None ->
      let o = java_outline_of_text (read_file_text c file) in
      Hashtbl.replace c.java_outlines k { o with jwords = Hashtbl.create 1 };
      o

let max_java_files = 30_000

(* The source roots of the project of [root]: itself and, for a
 * `<project>/<module>/src/main/java` root, those of the sibling modules. *)
let java_roots (root : Fpath.t) : Fpath.t list =
  match List.rev (Fpath.segs root) with
  | "java" :: "main" :: "src" :: _module :: _ ->
      let project = up (up (up (up root))) in
      let modules =
        try Array.to_list (Sys.readdir (Fpath.to_string project)) with
        | Sys_error _ -> []
      in
      modules |> List.sort String.compare
      |> List.filter_map (fun m ->
             match add_segs project [ m; "src"; "main"; "java" ] with
             | Some r when Sys.file_exists (Fpath.to_string r) -> Some r
             | _ -> None)
  | _ -> [ root ]

(* interface name -> classes of the source root whose header implements it *)
let java_impls_of_root (c : cache) (root : Fpath.t) :
    (string, (Fpath.t * string) list) Hashtbl.t =
  let k = Fpath.to_string root in
  match Hashtbl.find_opt c.java_impls k with
  | Some t -> t
  | None ->
      let t = Hashtbl.create 64 in
      let count = ref 0 in
      let rec walk dir =
        if !count <= max_java_files then
          let entries =
            try Sys.readdir dir with
            | Sys_error _ -> [||]
          in
          Array.sort String.compare entries;
          entries
          |> Array.iter (fun name ->
                 let path = Filename.concat dir name in
                 if String.length name > 0 && name.[0] <> '.' then
                   if Filename.check_suffix name ".java" then (
                     incr count;
                     if !count <= max_java_files then
                       let text =
                         try UFile.read_file (Fpath.v path) with
                         | e ->
                             reraise_if_fatal e;
                             ""
                       in
                       if text_has_implements text then
                         (java_outline_of_text text).jtypes
                         |> List.iter (fun (is_iface, cls, impls) ->
                                if not is_iface then
                                  impls
                                  |> List.iter (fun i ->
                                         Hashtbl.replace t i
                                           ((Fpath.v path, cls)
                                           :: Option.value ~default:[]
                                                (Hashtbl.find_opt t i)))))
                   else if
                     try Sys.is_directory path with
                     | Sys_error _ -> false
                   then walk path)
      in
      walk k;
      (* too large a tree: no interface is resolved *)
      if !count > max_java_files then Hashtbl.reset t;
      Hashtbl.replace c.java_impls k t;
      t

(* The classes that may implement interface [iface], by the text of the
 * project's files. *)
let java_impl_candidates (c : cache) (root : Fpath.t) (iface : string) :
    (Fpath.t * string) list =
  java_roots root
  |> List.concat_map (fun r ->
         Option.value ~default:[]
           (Hashtbl.find_opt (java_impls_of_root c r) iface))

(* Does the text of [file] declare [name] as an interface? *)
let java_is_interface (c : cache) (file : Fpath.t) (name : string) : bool =
  (java_outline c file).jtypes
  |> List.exists (fun (is_iface, n, _) -> is_iface && n = name)

class ['self] class_def_visitor =
  object (_self : 'self)
    inherit [_] G.iter_no_id_info as super

    method! visit_definition f ((ent, def) as x) =
      (match (ent.G.name, def) with
      | G.EN (G.Id ((n, _), _)), G.ClassDef cdef -> f n cdef
      | _ -> ());
      super#visit_definition f x
  end

(* Does class [cls] of the parsed file implement the interface [fqn]? *)
let java_implements (ast : G.program) (cls : string) (fqn : string list) : bool
    =
  let iface = List.nth fqn (List.length fqn - 1) in
  let iface_pkg = List.filteri (fun i _ -> i < List.length fqn - 1) fqn in
  let pkg = java_package ast in
  let rec names (t : G.type_) =
    match t.G.t with
    | G.TyN (G.Id ((n, _), info)) -> (
        match !(info.G.id_resolved) with
        | Some (G.ImportedEntity f, _) -> f = fqn
        | None -> n = iface && pkg = iface_pkg
        | Some _ -> false)
    | G.TyApply (t, _) -> names t
    | _ -> false
  in
  let found = ref false in
  (new class_def_visitor)#visit_program
    (fun n (cdef : G.class_definition) ->
      if n = cls && fst cdef.ckind = G.Class
         && List.exists names cdef.cimplements
      then found := true)
    ast;
  !found

(* The one class of the project that implements interface [fqn], when the
 * text of the project names exactly one and its parsed file confirms it. A
 * candidate that cannot be parsed, or two classes, give None: the call is
 * then not followed. *)
let java_unique_impl (c : cache) (root : Fpath.t) (fqn : string list) :
    (Fpath.t * string) option =
  let key = Fpath.to_string root ^ "\000" ^ String.concat "." fqn in
  match Hashtbl.find_opt c.java_unique_impls key with
  | Some x -> x
  | None ->
      let iface = List.nth fqn (List.length fqn - 1) in
      let candidates =
        java_impl_candidates c root iface
        |> List.sort_uniq (fun (f1, c1) (f2, c2) ->
               compare (Fpath.to_string f1, c1) (Fpath.to_string f2, c2))
      in
      let x =
        (* a common name gathers many candidates: not worth parsing them *)
        if List.length candidates > 8 then None
        else
          let checked =
            candidates
            |> List.map (fun (f, cls) ->
                   match parse_other c Lang.Java f with
                   | None -> `Unknown
                   | Some (ast, _) ->
                       if java_implements ast cls fqn then `Yes (f, cls)
                       else `No)
          in
          if List.mem `Unknown checked then None
          else
            match
              List.filter_map
                (function
                  | `Yes x -> Some x
                  | _ -> None)
                checked
            with
            | [ x ] -> Some x
            | _ -> None
      in
      Hashtbl.replace c.java_unique_impls key x;
      x

let java_call_sites (c : cache) (file : Fpath.t) (ast : G.program) :
    call_site list =
  let me = absolute file in
  let pkg = java_package ast in
  match java_source_root me pkg with
  | None -> []
  | Some root ->
      let declared = java_declared_classes ast in
      let acc = ref [] in
      let v = new call_visitor in
      v#visit_program
        (fun call callee args ->
          match callee.G.e with
          | G.DotAccess (recv, _, G.FN (G.Id ((m, _), _))) -> (
              match java_receiver_class recv with
              | Some (fqn_opt, tname) when not (Hashtbl.mem declared tname) -> (
                  let fqn =
                    match fqn_opt with
                    | Some f -> f
                    | None -> pkg @ [ tname ]
                  in
                  let target =
                    match java_class_file c root fqn with
                    | Some f when interfaces_enabled && java_is_interface c f tname
                      ->
                        java_unique_impl c root fqn
                    | Some f -> Some (f, tname)
                    | None -> None
                  in
                  match target with
                  | Some (f, tname) when not (Fpath.equal f me) ->
                      acc :=
                        {
                          callee_file = like_caller file f;
                          callee_class = Some tname;
                          callee_name = m;
                          call;
                          args;
                        }
                        :: !acc
                  | _ -> ())
              | _ -> ())
          | _ -> ())
        ast;
      List.rev !acc

(* The classes of other files that the text of a Java file may refer to: its
 * single-type imports and the classes of its own package whose name occurs
 * in it, and, where one of them is an interface, the classes that may
 * implement it. A superset of the files [java_call_sites] resolves calls to,
 * found without parsing. *)
let java_possible_callees (c : cache) (file : Fpath.t) : Fpath.t list =
  (* read afresh: the cached outline has no words *)
  let o = java_outline_of_text (read_file_text c file) in
  let me = absolute file in
  match java_source_root me o.jpackage with
  | None -> []
  | Some root ->
      let dir = up me in
      let dir_key = Fpath.to_string dir in
      let siblings =
        match Hashtbl.find_opt c.java_dirs dir_key with
        | Some t -> t
        | None ->
            let t = Hashtbl.create 16 in
            (try
               Sys.readdir dir_key
               |> Array.iter (fun f ->
                      if Filename.check_suffix f ".java" then
                        Hashtbl.replace t (Filename.chop_suffix f ".java") ())
             with
            | Sys_error _ -> ());
            Hashtbl.replace c.java_dirs dir_key t;
            t
      in
      let own = Fpath.basename (Fpath.rem_ext me) in
      let same_package =
        Hashtbl.fold
          (fun cls () acc ->
            if cls <> own && Hashtbl.mem o.jwords cls then
              (o.jpackage @ [ cls ]) :: acc
            else acc)
          siblings []
      in
      List.rev_append o.jimports same_package
      |> List.concat_map (fun fqn ->
             match java_class_file c root fqn with
             | None -> []
             | Some f ->
                 let name = List.nth fqn (List.length fqn - 1) in
                 if interfaces_enabled && java_is_interface c f name then
                   f :: List.map fst (java_impl_candidates c root name)
                 else [ f ])
      |> List.filter (fun f -> not (Fpath.equal f me))
      |> List.sort_uniq Fpath.compare
      |> List.map (like_caller file)

(*****************************************************************************)
(* The functions of a file that a call from another file may name *)
(*****************************************************************************)

let plain_arity (fdef : G.function_definition) : int option =
  let params = Tok.unbracket fdef.G.fparams in
  if
    List.for_all
      (function
        | G.Param _ -> true
        | _ -> false)
      params
  then Some (List.length params)
  else None

(* Declared types whose values cannot carry an injection payload: a tainted
 * argument for such a parameter is not followed into the function. *)
let value_types =
  [
    "int"; "long"; "short"; "byte"; "double"; "float"; "boolean"; "char";
    "Integer"; "Long"; "Short"; "Byte"; "Double"; "Float"; "Boolean";
    "Character"; "BigDecimal"; "BigInteger"; "Number"; "UUID"; "LocalDate";
    "LocalDateTime"; "LocalTime"; "OffsetDateTime"; "ZonedDateTime"; "Instant";
    "Date"; "Timestamp"; "Duration";
  ]
[@@ocamlformat "disable"]

(* Indexes of the parameters of [fdef] that are declared with a value type. *)
let value_typed_params (lang : Lang.t) (fdef : G.function_definition) : int list
    =
  match lang with
  | Lang.Java ->
      Tok.unbracket fdef.G.fparams
      |> List.mapi (fun i (param : G.parameter) ->
             match param with
             | G.Param { ptype = Some { t = G.TyN (G.Id ((n, _), _)); _ }; _ }
               when List.mem n value_types ->
                 Some i
             | _ -> None)
      |> List.filter_map Fun.id
  | _ -> []

(* (key, definition) of the functions a summary is kept for; a key that two
 * definitions share is dropped. *)
let exported_functions (lang : Lang.t) (ast : G.program) :
    (string * G.function_definition) list =
  let all =
    match lang with
    | Lang.Rust ->
        ast
        |> List.filter_map (fun (st : G.stmt) ->
               match st.s with
               | G.DefStmt ({ name = G.EN (G.Id ((n, _), _)); _ }, G.FuncDef fdef)
                 ->
                   (* Rust has no overloading: one key per name, whatever the
                      number of parameters. *)
                   Some (fn_key None n (-1), fdef)
               | _ -> None)
    | Lang.Java ->
        ast
        |> List.concat_map (fun (st : G.stmt) ->
               match st.s with
               | G.DefStmt
                   ( { name = G.EN (G.Id ((cls, _), _)); _ },
                     G.ClassDef { ckind = G.Class, _; cbody = _, fields, _; _ }
                   ) ->
                   fields
                   |> List.filter_map (fun (G.F (m : G.stmt)) ->
                          match m.s with
                          | G.DefStmt
                              ( { name = G.EN (G.Id ((n, _), _)); _ },
                                G.FuncDef
                                  ({ fbody = G.FBStmt _; _ } as fdef) ) ->
                              plain_arity fdef
                              |> Option.map (fun arity ->
                                     (fn_key (Some cls) n arity, fdef))
                          | _ -> None)
               | _ -> [])
    | _ -> []
  in
  let count = Hashtbl.create 16 in
  all
  |> List.iter (fun (k, _) ->
         Hashtbl.replace count k
           (1 + Option.value ~default:0 (Hashtbl.find_opt count k)));
  all |> List.filter (fun (k, _) -> Hashtbl.find_opt count k = Some 1)

let site_key (lang : Lang.t) (site : call_site) : string =
  match lang with
  | Lang.Rust -> fn_key None site.callee_name (-1)
  | _ -> fn_key site.callee_class site.callee_name (List.length site.args)

(*****************************************************************************)
(* Call sites of a file *)
(*****************************************************************************)

let call_sites_of_ast (c : cache) (lang : Lang.t) (file : Fpath.t)
    (ast : G.program) : call_site list =
  try
    match lang with
    | Lang.Rust -> rust_call_sites c file ast
    | Lang.Java -> java_call_sites c file ast
    | _ -> []
  with
  | e ->
      reraise_if_fatal e;
      []

(* Call sites of the file under analysis. *)
let target_sites (c : cache) (lang : Lang.t) (xtarget : Xtarget.t) :
    call_site list =
  let file = xtarget.path.internal_path_to_content in
  let k = Fpath.to_string file in
  match c.last_target with
  | Some (k', s) when k' = k -> s
  | _ ->
      let s =
        try
          let worth_parsing =
            match lang with
            (* cheap test on the text before parsing *)
            | Lang.Rust -> text_has (Lazy.force xtarget.lazy_content) "crate::"
            | _ -> true
          in
          if worth_parsing then
            let ast, _ = Lazy.force xtarget.lazy_ast_and_errors in
            call_sites_of_ast c lang file ast
          else []
        with
        | e ->
            reraise_if_fatal e;
            []
      in
      c.last_target <- Some (k, s);
      s

(*****************************************************************************)
(* Summaries of the functions of another file *)
(*****************************************************************************)

(* Call sites of a parsed file of another module. *)
let other_sites (c : cache) (lang : Lang.t) (file : Fpath.t) (ast : G.program)
    : call_site list =
  let k = Fpath.to_string file in
  match Hashtbl.find_opt c.sites k with
  | Some s -> s
  | None ->
      let s = call_sites_of_ast c lang file ast in
      Hashtbl.replace c.sites k s;
      s

(* The arguments of a function signature that reach a sink as a whole. *)
let summary_of_signature (sig_ : Shape_and_sig.Signature.t) : summary =
  Effects.elements sig_.effects
  |> List.concat_map (fun (eff : Effect.t) ->
         match eff with
         | Effect.ToSink
             { taints_with_precondition = items, _; sink; guards; _ }
           when Effect_guard.is_top guards && not sink.rule_sink.sink_at_exit ->
             items
             |> List.filter_map (fun (i : Effect.taint_to_sink_item) ->
                    match i.taint.orig with
                    | Taint.Var { base = Taint.BArg { index; _ }; offset = [] }
                      when Effect_guard.is_top i.guard ->
                        Some
                          {
                            index;
                            sink = sink.rule_sink;
                            sink_toks = sink.pm.tokens;
                          }
                    | _ -> None)
         | _ -> [])
  (* one sink per parameter, the same one on every run *)
  |> List.sort (fun a b ->
         compare
           (a.index, a.sink.R.sink_id, Lazy.force a.sink_toks |> List.length)
           (b.index, b.sink.R.sink_id, Lazy.force b.sink_toks |> List.length))
  |> List.fold_left
       (fun acc x ->
         match acc with
         | y :: _ when y.index = x.index -> acc
         | _ -> x :: acc)
       []
  |> List.rev

(* A match of [rule] in [xtarget] on [range_loc], made here rather than by a
 * pattern. *)
let mk_pm (rule : R.taint_rule) (xtarget : Xtarget.t) range_loc
    (tokens : Tok.t list Lazy.t) : Core_match.t =
  {
    Core_match.rule_id =
      {
        Core_match.id = fst rule.id;
        message = rule.message;
        metadata = rule.metadata;
        fix = rule.fix;
        fix_regexp = rule.fix_regexp;
        langs = Xlang.to_langs rule.target_analyzer;
        pattern_string = "<jikimi-interfile>";
        options = Core_match.rule_id_options_of_rule_options_opt rule.options;
      };
    engine_of_match = `OSS;
    env = [];
    path = xtarget.path;
    range_loc;
    enclosure = None;
    ast_node = None;
    tokens;
    taint_trace = None;
    sca_match = None;
    validation_state = `No_validator;
    severity_override = None;
    metadata_override = None;
    fix_text = None;
    facts = [];
  }

(* A sink match on an argument expression of a call site. The match that is
 * reported covers the whole call, so that two tainted arguments of one call
 * make one finding. Its tokens are those of the real sink, so that the trace
 * of a finding ends there. *)
let rwm_of_arg (rule : R.taint_rule) (xtarget : Xtarget.t) (call : G.expr)
    (e : G.expr) (item : summary_item) : RM.t option =
  match
    ( AST_generic_helpers.range_of_any_opt (G.E e),
      AST_generic_helpers.range_of_any_opt (G.E call) )
  with
  | Some (l1, l2), Some call_loc ->
      Some
        {
          RM.r = Range.range_of_token_locations l1 l2;
          mvars = [];
          kind = RM.Plain;
          origin = mk_pm rule xtarget call_loc item.sink_toks;
        }
  | _ -> None

let log_sink (rule : R.taint_rule) (xtarget : Xtarget.t) (site : call_site)
    (rwm : RM.t) (item : summary_item) : unit =
  if log_enabled then
    let sink_at =
      match Lazy.force item.sink_toks |> List.filter Tok.is_origintok with
      | t :: _ -> Tok.stringpos_of_tok t
      | [] -> "?"
    in
    let l1, _ = rwm.RM.origin.Core_match.range_loc in
    UCommon.pr2
      (Printf.sprintf
         "JIKIMI_INTERFILE sink rule=%s at=%s:%d callee=%s#%s#%s arg=%d sink=%s"
         (Rule_ID.to_string (fst rule.id))
         (Fpath.to_string xtarget.path.internal_path_to_content)
         l1.Tok.pos.line
         (Fpath.to_string site.callee_file)
         (Option.value ~default:"" site.callee_class)
         site.callee_name item.index sink_at)

(*****************************************************************************)
(* Cheap tests on the text, before anything is parsed or matched *)
(*****************************************************************************)

(* The rule's prefilter, split: one for a file that has to hold a source, one
 * for a file that has to hold a sink. The engine's own prefilter asks for
 * both in one file. *)
let prefilters_of (c : cache) (rule : R.taint_rule) :
    (string -> bool) * (string -> bool) =
  let id = Rule_ID.to_string (fst rule.id) in
  match Hashtbl.find_opt c.prefilters id with
  | Some x -> x
  | None ->
      let (`Taint spec) = rule.mode in
      let tok = snd rule.id in
      let mk (formulas : R.formula list) : string -> bool =
        match formulas with
        | [] -> fun _ -> true
        | _ -> (
            try
              match
                Analyze_rule.regexp_prefilter_of_formula
                  ~xlang:rule.target_analyzer
                  (R.f (R.Or (tok, formulas)))
              with
              | Some (_, f) -> f
              | None -> fun _ -> true
            with
            | Stack_overflow -> fun _ -> true
            | e ->
                reraise_if_fatal e;
                fun _ -> true)
      in
      let x =
        ( mk
            (spec.sources |> snd
            |> List.map (fun (x : R.taint_source) -> x.source_formula)),
          mk
            (spec.sinks |> snd
            |> List.map (fun (x : R.taint_sink) -> x.sink_formula)) )
      in
      Hashtbl.replace c.prefilters id x;
      x

let files_of_sites (sites : call_site list) : Fpath.t list =
  let seen = Hashtbl.create 8 in
  sites
  |> List.filter_map (fun site ->
         let k = Fpath.to_string site.callee_file in
         if Hashtbl.mem seen k then None
         else (
           Hashtbl.replace seen k ();
           Some site.callee_file))

(* The files that the calls of a file may resolve to. Kept for the whole run.
 * Java: from the text. Rust: from the parsed file. *)
let possible_callee_files (c : cache) (lang : Lang.t) (file : Fpath.t) :
    Fpath.t list =
  let k = Fpath.to_string file in
  match Hashtbl.find_opt c.callee_files k with
  | Some l -> l
  | None ->
      let l =
        try
          match lang with
          | Lang.Java -> java_possible_callees c file
          | _ -> (
              match parse_other c lang file with
              | None -> []
              | Some (ast, _) -> files_of_sites (other_sites c lang file ast))
        with
        | e ->
            reraise_if_fatal e;
            []
      in
      Hashtbl.replace c.callee_files k l;
      l

(* May the text of [file], or of a file reached from it in [hops] more calls,
 * hold a sink of the rule? *)
let rec may_reach_sink (c : cache) (rule : R.taint_rule) (lang : Lang.t)
    ~(hops : int) (file : Fpath.t) : bool =
  let key = (Rule_ID.to_string (fst rule.id), Fpath.to_string file, hops) in
  match Hashtbl.find_opt c.reach key with
  | Some b -> b
  | None ->
      Hashtbl.replace c.reach key false;
      let _, sink_pre = prefilters_of c rule in
      let b =
        sink_pre (read_file_text c file)
        || hops > 0
           && List.exists
                (may_reach_sink c rule lang ~hops:(hops - 1))
                (possible_callee_files c lang file)
      in
      Hashtbl.replace c.reach key b;
      b

(* [hops]: how many more file boundaries a flow may cross from [file]. *)
let rec summaries_of_file xconf (c : cache) (rule : R.taint_rule)
    (lang : Lang.t) ~(hops : int) (file : Fpath.t) : (string, summary) Hashtbl.t
    =
  let key = (Rule_ID.to_string (fst rule.id), Fpath.to_string file, hops) in
  match Hashtbl.find_opt c.summaries key with
  | Some t -> t
  | None ->
      (* registered first: a file reached again while it is being summarised
         contributes nothing *)
      Hashtbl.replace c.summaries key (Hashtbl.create 1);
      let t =
        match
          if may_reach_sink c rule lang ~hops file then parse_other c lang file
          else None
        with
        | None -> Hashtbl.create 1
        | Some (ast, xtarget) -> (
            try compute_summaries xconf c rule lang ~hops file ast xtarget with
            | e ->
                reraise_if_fatal e;
                Log.debug (fun m ->
                    m "JIKIMI_INTERFILE: no summary for %s: %s"
                      (Fpath.to_string file) (Printexc.to_string e));
                Hashtbl.create 1)
      in
      Hashtbl.replace c.summaries key t;
      t

(* The sinks that the functions called at [sites] add to [xtarget]. *)
and sinks_at_call_sites xconf (c : cache) (rule : R.taint_rule) (lang : Lang.t)
    ~(hops : int) (xtarget : Xtarget.t) (sites : call_site list) :
    (RM.t * R.taint_sink) list =
  sites
  |> List.concat_map (fun site ->
         let positional =
           List.for_all
             (function
               | G.Arg _ -> true
               | _ -> false)
             site.args
         in
         if not positional then []
         else
           let tbl = summaries_of_file xconf c rule lang ~hops site.callee_file in
           Option.value ~default:[] (Hashtbl.find_opt tbl (site_key lang site))
           |> List.filter_map (fun (item : summary_item) ->
                  match List.nth_opt site.args item.index with
                  | Some (G.Arg e) ->
                      rwm_of_arg rule xtarget site.call e item
                      |> Option.map (fun rwm ->
                             log_sink rule xtarget site rwm item;
                             (rwm, item.sink))
                  | _ -> None))

and compute_summaries xconf (c : cache) (rule : R.taint_rule) (lang : Lang.t)
    ~(hops : int) (file : Fpath.t) (ast : G.program) (xtarget : Xtarget.t) :
    (string, summary) Hashtbl.t =
  let out = Hashtbl.create 8 in
  let exported = exported_functions lang ast in
  if exported = [] then out
  else
    let formula_cache = Formula_cache.mk_specialized_formula_cache [ rule ] in
    let more =
      if hops > 0 then
        sinks_at_call_sites xconf c rule lang ~hops:(hops - 1) xtarget
          (other_sites c lang file ast)
      else []
    in
    let sm, _ =
      MTS.spec_matches_of_taint_rule ~per_file_formula_cache:formula_cache
        ~sinks_or:(fun _ -> more <> [])
        xconf xtarget rule
    in
    let sm = { sm with MTS.sinks = sm.MTS.sinks @ more } in
    if sm.sinks = [] then out
    else
      let xconf' = Match_env.adjust_xconfig_with_rule_options xconf rule.options in
      let options = { xconf'.config with taint_intrafile = true } in
      let (`Taint spec) = rule.mode in
      let taint_inst : Taint_rule_inst.t =
        {
          lang;
          file = xtarget.path.internal_path_to_content;
          rule_id = fst rule.id;
          options;
          track_control =
            spec.sources |> snd
            |> List.exists (fun (src : R.taint_source) -> src.source_control);
          preds = MTS.mk_taint_spec_match_preds (rule :> R.rule) sm;
          handle_effects = (fun _ effects -> effects);
          java_props_cache = Hashtbl.create 1;
        }
      in
      (* The functions that may reach a sink, analysed callees first. *)
      let infos =
        Visit_function_defs.fold_with_parent_path ~lang
          (fun acc opt_ent _parent_path fdef ->
            match fst fdef.G.fkind with
            | G.Function
            | G.Method -> (
                match Option.bind opt_ent AST_to_IL.name_of_entity with
                | None -> acc
                | Some name ->
                    let id = Function_id.of_il_name name in
                    if Shape_and_sig.FunctionMap.mem id acc then acc
                    else Shape_and_sig.FunctionMap.add id (name, fdef) acc)
            | _ -> acc)
          Shape_and_sig.FunctionMap.empty ast
      in
      let mappings =
        Taint_signature_extractor.detect_object_initialization ast lang
      in
      let graph =
        Graph_from_AST.build_call_graph ~lang ~object_mappings:mappings ast
      in
      let sink_fns =
        Graph_from_AST.find_functions_containing_ranges ~lang ast
          (List.map (fun (rwm, _) -> rwm.RM.r) sm.sinks)
      in
      let all_fns =
        Shape_and_sig.FunctionMap.fold (fun id _ acc -> id :: acc) infos []
      in
      let relevant =
        Graph_reachability.compute_relevant_subgraph graph ~sources:all_fns
          ~sinks:sink_fns
      in
      let order =
        Call_graph.Topo.fold (fun fn acc -> fn :: acc) relevant [] |> List.rev
      in
      let builtin_signature_db = Builtin_models.create_all_builtin_models lang in
      let _db =
        List.fold_left
          (fun db node ->
            match Shape_and_sig.FunctionMap.find_opt node infos with
            | None -> db
            | Some (name, fdef) ->
                let fdef_il = AST_to_IL.function_definition lang fdef in
                let cfg = CFG_build.cfg_of_fdef fdef_il in
                let arity = List.length (Tok.unbracket fdef.G.fparams) in
                let method_properties =
                  match fst fdef.G.fkind with
                  | G.Method ->
                      Taint_signature_extractor.extract_method_properties fdef
                  | _ -> []
                in
                let db, sig_ =
                  Taint_signature_extractor.extract_signature_with_file_context
                    ~arity:(Shape_and_sig.Arity_exact arity) ~db
                    ~builtin_signature_db ~name ~method_properties
                    ~call_graph:(Some relevant) taint_inst cfg ast
                in
                (match List.find_opt (fun (_, f) -> f == fdef) exported with
                | Some (key, _) -> (
                    let safe = value_typed_params lang fdef in
                    match
                      summary_of_signature sig_
                      |> List.filter (fun (item : summary_item) ->
                             not (List.mem item.index safe))
                    with
                    | [] -> ()
                    | s -> Hashtbl.replace out key s)
                | None -> ());
                db)
          (Builtin_models.init_signature_database None)
          order
      in
      out

(*****************************************************************************)
(* Entry points *)
(*****************************************************************************)

(* A taint rule that the text prefilter would skip for this target still has
 * to run when the target may hold a source and a file its calls lead to may
 * hold a sink: the sink is not in this file's text. *)
let relevant_by_callees (xtarget : Xtarget.t) (rule : R.taint_rule) : bool =
  match xtarget.xlang with
  | Xlang.L (lang, _) when enabled lang -> (
      let c = Domain.DLS.get cache_key in
      try
        let src_pre, _ = prefilters_of c rule in
        rule_allowed c rule
        && src_pre (Lazy.force xtarget.lazy_content)
        && List.exists
             (may_reach_sink c rule lang ~hops:(max_hops - 1))
             (match lang with
             | Lang.Java ->
                 possible_callee_files c lang
                   xtarget.path.internal_path_to_content
             | _ -> files_of_sites (target_sites c lang xtarget))
      with
      | e ->
          reraise_if_fatal e;
          false)
  | _ -> false

(* None when the option is off for the language of the target: the engine
 * then takes the path of 1.30.2-jikimi.4. *)
let extra_sinks xconf (xtarget : Xtarget.t) (rule : R.taint_rule) :
    (MTS.spec_matches -> (RM.t * R.taint_sink) list) option =
  match xtarget.xlang with
  | Xlang.L (lang, _)
    when enabled lang && rule_allowed (Domain.DLS.get cache_key) rule ->
      Some
        (fun (sm : MTS.spec_matches) ->
          match sm.sources with
          | [] -> []
          | _ :: _ ->
              let c = Domain.DLS.get cache_key in
              sinks_at_call_sites xconf c rule lang ~hops:(max_hops - 1) xtarget
                (target_sites c lang xtarget))
  | _ -> None
