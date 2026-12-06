(* Jikimi: engine-wide taint sanitizers. See the .ml and JIKIMI.md.

   The data comes from the JSON document embedded at build time
   (jikimi_builtin_sanitizers.json), or from the file named by the environment
   variable JIKIMI_BUILTIN_SANITIZERS; JIKIMI_BUILTIN_SANITIZERS=off disables
   the feature.
*)

(* [extend ~parse_sanitizer env ~metadata ~rule_tok spec] is [spec] with the
   built-in sanitizers appended after the rule's own: for each language of
   [env] the "all" entries, and the "cwe"/N entries for every CWE-N that the
   rule [metadata] names.

   [parse_sanitizer] is Parse_rule's parser for one item of an old-syntax
   `pattern-sanitizers` list; an entry it rejects in this [env] is skipped
   with a debug log. [rule_tok] locates the sanitizers of a rule that has
   none of its own.

   Returns [spec] itself when the feature is off or has nothing for the
   languages of the rule. Only meant to be called by Parse_rule.
*)
val extend :
  parse_sanitizer:
    (Parse_rule_helpers.env ->
    Parse_rule_helpers.key ->
    AST_generic.expr ->
    (Rule.taint_sanitizer, Rule_error.t) result) ->
  Parse_rule_helpers.env ->
  metadata:JSON.t option ->
  rule_tok:Rule.tok ->
  Rule.taint_spec ->
  Rule.taint_spec
