(* Jikimi: engine-wide taint sanitizers (see JIKIMI.md).
 *
 * Most false alarms of taint rules on safe code come from mitigations the
 * rules do not know (strict allow-list checks, numeric conversions, ...).
 * The rule files cannot be edited, so when a taint rule is loaded we append
 * to its sanitizers the entries that the Jikimi data lists for the rule's
 * language(s): "all" always, "cwe"/N when the rule's metadata names CWE-N
 * (none when it names a weakness of the value itself, see numeric_cwes).
 * The rule's own sanitizers stay first and nothing else in the rule changes.
 *
 * The data is one JSON document:
 *
 *   {"<language>": {"all": [entry, ...], "cwe": {"<number>": [entry, ...]}}, ...}
 *
 * An entry is one item of a `pattern-sanitizers` list in the ordinary (old)
 * rule syntax. It is parsed by Parse_rule's own sanitizer parser in the
 * context of the rule that receives it (same languages, same options), so it
 * means exactly what it would mean if it were written in that rule. Rules in
 * the new `taint:` syntax get the same parsed sanitizers.
 *
 * The default document is embedded at build time from
 * jikimi_builtin_sanitizers.json (see the dune file). The environment
 * variable JIKIMI_BUILTIN_SANITIZERS=<path to a JSON file> replaces it and
 * JIKIMI_BUILTIN_SANITIZERS=off disables the feature.
 *)
open Common
module G = AST_generic
module H = Parse_rule_helpers
module J = JSON
module R = Rule
module Log = Log_parsing.Log

let env_var = "JIKIMI_BUILTIN_SANITIZERS"

(* The ids of a rule's taint specs must be distinct within the rule (see
 * Taint_spec_match.Best_matches). Parse_rule names a rule's own specs
 * "source:...", "sanitizer:...", "sink:...", so this prefix cannot collide. *)
let id_prefix = "jikimi-builtin:"

(*****************************************************************************)
(* Types *)
(*****************************************************************************)

type entry = {
  (* jikimi-builtin:<language key>:<all|cwe-N>:<index> *)
  id : string;
  (* to keep one copy of an entry that several languages of a rule list *)
  json : J.t;
  (* the same entry is often listed under several CWE numbers: it is parsed
   * once per rule context, whatever the list it comes from *)
  digest : string;
  (* the entry as the YAML reader would hand it to Parse_rule *)
  expr : G.expr;
}

type lang_entries = { all : entry list; cwe : (int * entry list) list }

(* What is parsed for a rule depends on its languages (the first one parses
 * the patterns), on its options (they can change how a pattern is parsed) and
 * on its CWE numbers. *)
type cache_key = Xlang.t * Rule_options_t.t option * int list

type state = {
  data : (Lang.t * lang_entries) list;
  cache : (cache_key, R.taint_sanitizer list) Hashtbl.t;
  (* (languages, options, entry digest) -> the parsed entry *)
  entry_cache :
    ( Xlang.t * Rule_options_t.t option * string,
      R.taint_sanitizer option )
    Hashtbl.t;
}

(*****************************************************************************)
(* Logging *)
(*****************************************************************************)

(* A problem with the data source itself (unreadable file, wrong shape) must
 * not go unnoticed, and the logs of this library are hidden by default (see
 * Logs_.setup), hence the application log. Entries that are skipped for a
 * language are only reported at debug level in the library log; to see them:
 * OPENGREP_LOG_SRCS=semgrep.parsing <engine> scan --debug ... *)
let warn (msg : string) : unit =
  (* nosemgrep: no-logs-in-library *)
  Logs.warn (fun m -> m "%s" msg)

(*****************************************************************************)
(* JSON entry -> rule AST *)
(*****************************************************************************)

(* The shapes Yaml_to_generic builds for a rule file (numbers are always
 * Float there). The tokens are real ones, all at the start of [file], because
 * some consumers need a location (e.g., matching explanations). *)
let rec generic_of_json (file : Fpath.t) (json : J.t) : G.expr =
  let tok str = Tok.tok_of_loc { Tok.str; pos = Pos.first_pos_of_file file } in
  let bracket xs = (tok "(", xs, tok ")") in
  let string s = G.L (G.String (Tok.unsafe_fake_bracket (s, tok s))) |> G.e in
  match json with
  | J.Null -> G.L (G.Null (tok "null")) |> G.e
  | J.Bool b -> G.L (G.Bool (b, tok (string_of_bool b))) |> G.e
  | J.Int i ->
      G.L (G.Float (Some (float_of_int i), tok (string_of_int i))) |> G.e
  | J.Float f -> G.L (G.Float (Some f, tok (string_of_float f))) |> G.e
  | J.String s -> string s
  | J.Array xs ->
      G.Container (G.Array, bracket (List_.map (generic_of_json file) xs))
      |> G.e
  | J.Object fields ->
      let field (key, value) =
        G.Container (G.Tuple, bracket [ string key; generic_of_json file value ])
        |> G.e
      in
      G.Container (G.Dict, bracket (List_.map field fields)) |> G.e

(*****************************************************************************)
(* Data *)
(*****************************************************************************)

(* Rules call Python `python`, `python2` or `python3`; the data has one key. *)
let family (lang : Lang.t) : Lang.t =
  match lang with
  | Python2
  | Python3 ->
      Python
  | lang -> lang

let is_digit (c : char) : bool = c >= '0' && c <= '9'

(* A "check" entry cleans a variable by side-effect where it occurs inside
 * one check expression (`$X.matches($RE)`, `in_array($X, [...], true)`), as
 * opposed to anywhere in a region of statements. The taint engine puts the
 * taint back on the path where such a check failed (see
 * Dataflow_tainting.Check_log), which it cannot do for region entries: there
 * the variable is also cleaned inside calls that are not the check.
 *
 * check = by-side-effect, and the cleaned metavariable (the `pattern: $X`
 * items of the top-level `patterns`) occurs in a one-line `pattern-inside`
 * and in no multi-line one. *)
let check_id_prefix = "jikimi-builtin:check:"

let is_check_entry (json : J.t) : bool =
  let is_mvar s =
    String.length s > 1
    && Char.equal s.[0] '$'
    && String.for_all
         (fun c -> (c >= 'A' && c <= 'Z') || is_digit c || Char.equal c '_')
         (String.sub s 1 (String.length s - 1))
  in
  let mentions (s : string) (v : string) : bool =
    let n = String.length s and m = String.length v in
    let rec at i =
      if i + m > n then false
      else if
        String.equal (String.sub s i m) v
        && (i + m =|= n
           ||
           let c = s.[i + m] in
           not ((c >= 'A' && c <= 'Z') || is_digit c || Char.equal c '_'))
      then true
      else at (i + 1)
    in
    at 0
  in
  let by_side_effect =
    match J.member "by-side-effect" json with
    | Some (J.Bool true) -> true
    | _ -> false
  in
  let cleaned =
    match J.member "patterns" json with
    | Some (J.Array items) ->
        items
        |> List_.filter_map (function
             | J.Object [ ("pattern", J.String s) ] when is_mvar (String.trim s)
               ->
                 Some (String.trim s)
             | _ -> None)
    | _ -> []
  in
  (* the positive `pattern-inside` contexts; a formula counts as multi-line *)
  let rec insides (json : J.t) : string list =
    match json with
    | J.Object fields ->
        fields
        |> List.concat_map (fun (key, value) ->
               match (key, value) with
               | ("pattern-not-inside" | "pattern-not" | "metavariable-pattern"), _
                 ->
                   []
               | "pattern-inside", J.String s -> [ String.trim s ]
               | "pattern-inside", _ -> [ String.concat " " cleaned ^ "\n" ]
               | _, value -> insides value)
    | J.Array xs -> List.concat_map insides xs
    | _ -> []
  in
  let xs = insides json in
  let multi s = String.contains s '\n' in
  let about s = List.exists (mentions s) cleaned in
  (* `$X = File.realpath(...)` followed by `...`: says how the variable was
   * made, the check is still the one-line context *)
  let definition s =
    match String.split_on_char '\n' s with
    | [ _; rest ] -> String.equal (String.trim rest) "..."
    | _ -> false
  in
  by_side_effect
  && (not (List_.null cleaned))
  && List.exists (fun s -> (not (multi s)) && about s) xs
  && not (List.exists (fun s -> multi s && about s && not (definition s)) xs)

let number_of_digits (s : string) : int option =
  if String.length s > 0 && String.for_all is_digit s then int_of_string_opt s
  else None

(* Several keys can name one language (e.g., `js` and `javascript`). *)
let add_lang_entries data (lang : Lang.t) (x : lang_entries) =
  match List.partition (fun (lang', _) -> Lang.equal lang lang') data with
  | [ (_, y) ], others ->
      others @ [ (lang, { all = y.all @ x.all; cwe = y.cwe @ x.cwe }) ]
  | _ -> data @ [ (lang, x) ]

let data_of_json ~(source : string) (file : Fpath.t) (json : J.t) :
    (Lang.t * lang_entries) list =
  let ignored what = warn (spf "%s (%s): %s, ignored" env_var source what) in
  let entries key section = function
    | J.Array xs ->
        xs
        |> List_.mapi (fun i json ->
               {
                 id =
                   spf "%s%s:%s:%d"
                     (if is_check_entry json then check_id_prefix else id_prefix)
                     key section i;
                 json;
                 digest = Digest.string (J.string_of_json json);
                 expr = generic_of_json file json;
               })
    | _ ->
        ignored (spf "\"%s\"/\"%s\" is not a list" key section);
        []
  in
  let lang_entries key value =
    let all =
      match J.member "all" value with
      | Some xs -> entries key "all" xs
      | None -> []
    in
    let cwe =
      match J.member "cwe" value with
      | Some (J.Object xs) ->
          xs
          |> List_.filter_map (fun (number, xs) ->
                 match number_of_digits number with
                 | Some n -> Some (n, entries key (spf "cwe-%d" n) xs)
                 | None ->
                     ignored
                       (spf "\"%s\"/\"cwe\"/\"%s\" is not a CWE number" key
                          number);
                     None)
      | Some _ ->
          ignored (spf "\"%s\"/\"cwe\" is not an object" key);
          []
      | None -> []
    in
    { all; cwe }
  in
  match json with
  | J.Object langs ->
      langs
      |> List.fold_left
           (fun data (key, value) ->
             match (Lang.of_string_opt key, value) with
             | Some lang, J.Object _ ->
                 add_lang_entries data (family lang) (lang_entries key value)
             | Some _, _ ->
                 ignored (spf "\"%s\" is not an object" key);
                 data
             | None, _ ->
                 ignored (spf "\"%s\" is not a language" key);
                 data)
           []
  | _ ->
      ignored "the document is not an object";
      []

(* Weaknesses where the value itself is the danger even when it is a number
 * or passed an allow-list check: division by zero, sizes and counts,
 * integer ranges, indexes, recursion and loop bounds. Numeric conversions and
 * pattern checks do not mitigate them, so their rules get no entries. *)
let numeric_cwes =
  [ 120; 125; 129; 131; 190; 191; 369; 400; 606; 674; 680; 770; 787; 789;
    834; 835; 1284 ]

(* The entries for a rule: for each of its languages `all`, then `cwe`/N in
 * ascending order of N; an entry that is listed again is not repeated. *)
let entries_for data (langs : Lang.t list) (cwes : int list) : entry list =
  if List.exists (fun n -> List.mem n numeric_cwes) cwes then []
  else
  langs |> List_.map family
  |> List_.uniq_by Lang.equal
  |> List.concat_map (fun lang ->
         data
         |> List.concat_map (fun (lang', { all; cwe }) ->
                if Lang.equal lang lang' then
                  all
                  @ (cwes
                    |> List.concat_map (fun n ->
                           cwe
                           |> List.concat_map (fun (n', xs) ->
                                  if n =|= n' then xs else [])))
                else []))
  |> List_.uniq_by (fun a b -> J.equal a.json b.json)

(* The N of every "CWE-N" in the rule's metadata `cwe` (a string or a list of
 * strings), sorted and without duplicates. *)
let cwes_of_metadata (metadata : J.t option) : int list =
  let numbers (s : string) : int list =
    let len = String.length s in
    let rec scan i acc =
      if i + 4 > len then acc
      else if
        s.[i] =$= 'C'
        && s.[i + 1] =$= 'W'
        && s.[i + 2] =$= 'E'
        && s.[i + 3] =$= '-'
      then (
        let j = ref (i + 4) in
        while !j < len && is_digit s.[!j] do
          incr j
        done;
        match number_of_digits (String.sub s (i + 4) (!j - i - 4)) with
        | Some n -> scan !j (n :: acc)
        | None -> scan !j acc)
      else scan (i + 1) acc
    in
    scan 0 []
  in
  let strings =
    match Option.bind metadata (J.member "cwe") with
    | Some (J.String s) -> [ s ]
    | Some (J.Array xs) ->
        xs
        |> List_.filter_map (function
             | J.String s -> Some s
             | _ -> None)
    | Some _
    | None ->
        []
  in
  strings |> List.concat_map numbers |> List.sort_uniq Int.compare

(*****************************************************************************)
(* Loading *)
(*****************************************************************************)

let state_of_text ~(source : string) (file : Fpath.t) (text : string) :
    state option =
  match J.json_of_string text with
  | json ->
      let data = data_of_json ~source file json in
      Log.debug (fun m ->
          m "Jikimi built-in sanitizers (%s): %s" source
            (data
            |> List_.map (fun (lang, { all; cwe }) ->
                   spf "%s all=%d cwe=%d" (Lang.to_string lang)
                     (List.length all)
                     (cwe
                     |> List_.map (fun (_, xs) -> List.length xs)
                     |> List.fold_left ( + ) 0))
            |> String.concat ", "));
      Some { data; cache = Hashtbl.create 16; entry_cache = Hashtbl.create 64 }
  | exception ((Time_limit.Timeout _ | UnixExit _) as exn) ->
      Exception.catch_and_reraise exn
  | exception exn ->
      warn
        (spf "%s (%s): not a JSON document (%s); no built-in sanitizers are used"
           env_var source (Common.exn_to_s exn));
      None

let load () : state option =
  match Opengrep_env.getenv_opt env_var with
  | None ->
      state_of_text ~source:"embedded"
        (Fpath.v "jikimi-builtin-sanitizers.json")
        Jikimi_builtin_sanitizers_data.json
  | Some value when String.equal (String.lowercase_ascii value) "off" ->
      Log.debug (fun m ->
          m "Jikimi built-in sanitizers: disabled by %s=off" env_var);
      None
  | Some path -> (
      match
        let file = Fpath.v path in
        (file, UFile.read_file file)
      with
      | file, text -> state_of_text ~source:path file text
      | exception ((Time_limit.Timeout _ | UnixExit _) as exn) ->
          Exception.catch_and_reraise exn
      | exception exn ->
          warn
            (spf "%s: cannot read %s (%s); no built-in sanitizers are used"
               env_var path (Common.exn_to_s exn));
          None)

(* Rule parsing is sequential today, but nothing forbids parsing rules from
 * several domains: the state is only touched while holding the mutex. *)
let mutex = Mutex.create ()
let state : state option Lazy.t = lazy (load ())

(*****************************************************************************)
(* Entry point *)
(*****************************************************************************)

(* An entry that the rule parser rejects in this context (e.g., a pattern that
 * is not valid in the first language of the rule) is skipped: built-in data
 * must never make a rule or a scan fail. *)
let parse_entry ~parse_sanitizer (env : H.env) (entry : entry) :
    R.taint_sanitizer option =
  let skipped why =
    Log.debug (fun m ->
        m "Jikimi built-in sanitizer %s skipped for %s (first seen in rule %s): %s"
          entry.id
          (Xlang.to_string env.target_analyzer)
          (Rule_ID.to_string env.id) why);
    None
  in
  let env = { env with path = [ entry.id ] } in
  let key =
    ("pattern-sanitizers list item", AST_generic_helpers.first_info_of_any (G.E entry.expr))
  in
  match
    let/ sanitizer = parse_sanitizer env key entry.expr in
    (* Parse_rule does this check on the formulas of the rule's own specs *)
    let/ () =
      Parse_rule_formula.check_no_negated_member env
        [ sanitizer.R.sanitizer_formula ]
    in
    Ok sanitizer
  with
  | Ok sanitizer -> Some { sanitizer with R.sanitizer_id = entry.id }
  | Error err -> skipped (Rule_error.string_of_error err)
  | exception ((Time_limit.Timeout _ | UnixExit _) as exn) ->
      Exception.catch_and_reraise exn
  | exception exn -> skipped (Common.exn_to_s exn)

let builtin_sanitizers ~parse_sanitizer (env : H.env) ~(metadata : J.t option) :
    R.taint_sanitizer list =
  match env.target_analyzer with
  | Xlang.LRegex
  | LSpacegrep
  | LAliengrep ->
      []
  | Xlang.L (lang, langs) ->
      Mutex.protect mutex (fun () ->
          match Lazy.force state with
          | None -> []
          | Some { data; cache; entry_cache } -> (
              let cwes = cwes_of_metadata metadata in
              let key = (env.target_analyzer, env.options, cwes) in
              match Hashtbl.find_opt cache key with
              | Some sanitizers -> sanitizers
              | None ->
                  let parse (entry : entry) =
                    let ekey =
                      (env.target_analyzer, env.options, entry.digest)
                    in
                    let parsed =
                      match Hashtbl.find_opt entry_cache ekey with
                      | Some parsed -> parsed
                      | None ->
                          let parsed = parse_entry ~parse_sanitizer env entry in
                          Hashtbl.add entry_cache ekey parsed;
                          parsed
                    in
                    (* ids stay distinct within a rule: entries_for keeps one
                     * copy of equal entries *)
                    parsed
                    |> Option.map (fun (s : R.taint_sanitizer) ->
                           { s with R.sanitizer_id = entry.id })
                  in
                  let sanitizers =
                    entries_for data (lang :: langs) cwes
                    |> List_.filter_map parse
                  in
                  Hashtbl.add cache key sanitizers;
                  sanitizers))

let extend ~parse_sanitizer (env : H.env) ~(metadata : J.t option)
    ~(rule_tok : R.tok) (spec : R.taint_spec) : R.taint_spec =
  match (builtin_sanitizers ~parse_sanitizer env ~metadata, spec.sanitizers) with
  | [], _ -> spec
  | builtins, None -> { spec with sanitizers = Some (rule_tok, builtins) }
  | builtins, Some (tok, own) ->
      { spec with sanitizers = Some (tok, own @ builtins) }
