(* Jikimi: taint that flows into a function defined in another file.
 *
 * The taint engine looks at one file at a time. When a call in the file under
 * analysis surely names a function of another file of the same program, and
 * an argument of that function reaches a sink of the rule inside it (directly
 * or through other functions of that file), the argument at the call site is
 * added as a sink of the rule. A finding is then reported at the call site,
 * in the file being analysed, when tainted data is passed there.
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
 *
 * Off unless the environment variable JIKIMI_INTERFILE names the language
 * (`JIKIMI_INTERFILE=rust`, or `on` for every supported language). When off,
 * [extra_sinks] returns [] without looking at anything, so the results are
 * those of 1.30.2-jikimi.4.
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

let supported = [ Lang.Rust ]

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
             | _ -> [])

let enabled lang = List.mem lang enabled_langs

(*****************************************************************************)
(* Per-domain caches *)
(*****************************************************************************)

type call_site = {
  callee_file : Fpath.t;
  callee_name : string;
  args : G.argument list;
}

type summary = (int * R.taint_sink) list
(* argument index, sink of the rule it reaches *)

type cache = {
  (* the target whose call sites were computed last *)
  mutable last_target : (string * call_site list) option;
  (* parsed files of other modules; None if they did not parse *)
  parsed : (string, (G.program * Xtarget.t) option) Hashtbl.t;
  (* rule id, callee file -> function name -> summary *)
  summaries : (string * string, (string, summary) Hashtbl.t) Hashtbl.t;
  (* text of crate root files *)
  texts : (string, string option) Hashtbl.t;
}

let max_parsed = 64

let cache_key : cache Domain.DLS.key =
  Domain.DLS.new_key (fun () ->
      {
        last_target = None;
        parsed = Hashtbl.create 16;
        summaries = Hashtbl.create 64;
        texts = Hashtbl.create 8;
      })

(* Never swallow an interrupt (rule timeout, memory limit) or a fatal error:
 * the work of this module runs inside the caller's limits. *)
let reraise_if_fatal = function
  | (Time_limit.Timeout _ | Out_of_memory | Stack_overflow) as e -> raise e
  | e when Memprof_limits.is_interrupted () -> raise e
  | _ -> ()

(*****************************************************************************)
(* Files *)
(*****************************************************************************)

let absolute (p : Fpath.t) : Fpath.t =
  (if Fpath.is_abs p then p else Fpath.(v (Sys.getcwd ()) // p))
  |> Fpath.normalize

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
      | G.Call (callee, (_, args, _)) -> f callee args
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
    (fun callee args ->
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
              acc := { callee_file; callee_name = name; args } :: !acc
          | _ -> ()))
    ast;
  List.rev !acc

(*****************************************************************************)
(* Summaries of the functions of another file *)
(*****************************************************************************)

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
      if Hashtbl.length c.parsed >= max_parsed then Hashtbl.reset c.parsed;
      Hashtbl.replace c.parsed k x;
      x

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
                        Some (index, sink.rule_sink)
                    | _ -> None)
         | _ -> [])
  |> List.sort_uniq (fun (i, (s1 : R.taint_sink)) (j, (s2 : R.taint_sink)) ->
         compare (i, s1.sink_id) (j, s2.sink_id))

let compute_summaries xconf (rule : R.taint_rule) (lang : Lang.t)
    (ast : G.program) (xtarget : Xtarget.t) : (string, summary) Hashtbl.t =
  let out = Hashtbl.create 8 in
  let formula_cache = Formula_cache.mk_specialized_formula_cache [ rule ] in
  let sm, _ =
    MTS.spec_matches_of_taint_rule ~per_file_formula_cache:formula_cache xconf
      xtarget rule
  in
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
        (fun acc opt_ent parent_path fdef ->
          match fst fdef.G.fkind with
          | G.Function
          | G.Method ->
              (match Option.bind opt_ent AST_to_IL.name_of_entity with
              | None -> acc
              | Some name ->
                  let top =
                    match parent_path with
                    | []
                    | [ None ] ->
                        true
                    | _ -> false
                  in
                  let id = Function_id.of_il_name name in
                  if Shape_and_sig.FunctionMap.mem id acc then acc
                  else Shape_and_sig.FunctionMap.add id (name, top, fdef) acc)
          | _ -> acc)
        Shape_and_sig.FunctionMap.empty ast
    in
    let mappings = Taint_signature_extractor.detect_object_initialization ast lang in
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
    let top_names = top_level_fn_names ast in
    let _db =
      List.fold_left
        (fun db node ->
          match Shape_and_sig.FunctionMap.find_opt node infos with
          | None -> db
          | Some (name, top, fdef) ->
              let fdef_il = AST_to_IL.function_definition lang fdef in
              let cfg = CFG_build.cfg_of_fdef fdef_il in
              let arity =
                List.length (Tok.unbracket fdef.G.fparams)
              in
              let db, sig_ =
                Taint_signature_extractor.extract_signature_with_file_context
                  ~arity:(Shape_and_sig.Arity_exact arity) ~db
                  ~builtin_signature_db ~name
                  ~call_graph:(Some relevant) taint_inst cfg ast
              in
              let fname = fst name.IL.ident in
              (if top && Hashtbl.find_opt top_names fname = Some 1 then
                 match summary_of_signature sig_ with
                 | [] -> ()
                 | s -> Hashtbl.replace out fname s);
              db)
        (Builtin_models.init_signature_database None)
        order
    in
    out

let summary_of xconf (c : cache) (rule : R.taint_rule) (lang : Lang.t)
    (site : call_site) : summary =
  let key = (Rule_ID.to_string (fst rule.id), Fpath.to_string site.callee_file) in
  let tbl =
    match Hashtbl.find_opt c.summaries key with
    | Some t -> t
    | None ->
        let t =
          match parse_other c lang site.callee_file with
          | None -> Hashtbl.create 1
          | Some (ast, xtarget) -> (
              try compute_summaries xconf rule lang ast xtarget with
              | e ->
                  reraise_if_fatal e;
                  Log.debug (fun m ->
                      m "JIKIMI_INTERFILE: no summary for %s: %s"
                        (Fpath.to_string site.callee_file)
                        (Printexc.to_string e));
                  Hashtbl.create 1)
        in
        Hashtbl.replace c.summaries key t;
        t
  in
  Option.value ~default:[] (Hashtbl.find_opt tbl site.callee_name)

(*****************************************************************************)
(* Entry point *)
(*****************************************************************************)

(* A sink match on an argument expression of the call site, shaped after a
 * match of the same rule in the same file. *)
let rwm_of_arg (template : Core_match.t) (e : G.expr) : RM.t option =
  match AST_generic_helpers.range_of_any_opt (G.E e) with
  | None -> None
  | Some (l1, l2) ->
      let toks =
        AST_generic_helpers.ii_of_any (G.E e) |> List.filter Tok.is_origintok
      in
      let pm =
        {
          template with
          Core_match.env = [];
          range_loc = (l1, l2);
          tokens = lazy toks;
          taint_trace = None;
          ast_node = None;
          enclosure = None;
        }
      in
      Some { RM.r = Range.range_of_token_locations l1 l2; mvars = []; kind = RM.Plain; origin = pm }

let call_sites (c : cache) (lang : Lang.t) (xtarget : Xtarget.t) :
    call_site list =
  let file = xtarget.path.internal_path_to_content in
  let k = Fpath.to_string file in
  match c.last_target with
  | Some (k', s) when k' = k -> s
  | _ ->
      let s =
        try
          match lang with
          | Lang.Rust ->
              (* cheap test on the text before parsing *)
              let text = Lazy.force xtarget.lazy_content in
              let has s =
                let n = String.length text and m = String.length s in
                let rec at i j = j = m || (text.[i + j] = s.[j] && at i (j + 1)) in
                let rec go i =
                  match String.index_from_opt text i s.[0] with
                  | Some j when j + m <= n -> at j 0 || go (j + 1)
                  | _ -> false
                in
                n > 0 && go 0
              in
              if has "crate::" then
                let ast, _ = Lazy.force xtarget.lazy_ast_and_errors in
                rust_call_sites c file ast
              else []
          | _ -> []
        with
        | e ->
            reraise_if_fatal e;
            []
      in
      c.last_target <- Some (k, s);
      s

(* A taint rule that the text prefilter would skip for this target still has
 * to run when a function of another file called here reaches one of its
 * sinks: the sink is not in this file's text. *)
let relevant_by_callees xconf (xtarget : Xtarget.t) (rule : R.taint_rule) :
    bool =
  match xtarget.xlang with
  | Xlang.L (lang, _) when enabled lang ->
      let c = Domain.DLS.get cache_key in
      call_sites c lang xtarget
      |> List.exists (fun site -> summary_of xconf c rule lang site <> [])
  | _ -> false

let extra_sinks xconf (xtarget : Xtarget.t) (rule : R.taint_rule)
    (sm : MTS.spec_matches) : (RM.t * R.taint_sink) list =
  match xtarget.xlang with
  | Xlang.L (lang, _) when enabled lang -> (
      match sm.sources with
      | [] -> []
      | (src, _) :: _ ->
          let c = Domain.DLS.get cache_key in
          let sites = call_sites c lang xtarget in
          sites
          |> List.concat_map (fun site ->
                 summary_of xconf c rule lang site
                 |> List.filter_map (fun (i, (sink : R.taint_sink)) ->
                        match List.nth_opt site.args i with
                        | Some (G.Arg e) when
                            List.for_all
                              (function
                                | G.Arg _ -> true
                                | _ -> false)
                              site.args ->
                            rwm_of_arg src.RM.origin e
                            |> Option.map (fun rwm -> (rwm, sink))
                        | _ -> None)))
  | _ -> []
