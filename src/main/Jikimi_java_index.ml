(* Each input line is one JSON-encoded UTF-8 compilation unit. Parsing the
   caller's in-memory snapshot avoids reopening project paths or following links. *)
module J = Ast_java

let qualified names = String.concat "." (List.map fst names)
let strings xs = `List (List.map (fun s -> `String s) xs)
let namespace source =
  let parsed = Parse_java_tree_sitter.parse_pattern source in
  match parsed.program, parsed.errors with
  | Some (J.AProgram statements), [] ->
      let package = ref "" and imports = ref [] and types = ref [] in
      let rec declaration outer decl =
        let add (name, _) children =
          let full = if String.equal outer "" then name else outer ^ "." ^ name in
          types := full :: !types;
          List.iter (declaration full) children
        in
        match decl with
        | J.Class c -> let _, body, _ = c.cl_body in add c.cl_name body
        | J.Enum e -> add e.en_name (snd e.en_body)
        | _ -> ()
      in
      List.iter (function
        | J.DirectiveStmt (J.Package (_, names, _)) -> package := qualified names
        | J.DirectiveStmt (J.Import (None, J.ImportFrom (_, names, id))) ->
            imports := qualified (names @ [id]) :: !imports
        | J.DirectiveStmt (J.Import (None, J.ImportAll (_, names, _))) ->
            imports := (qualified names ^ ".*") :: !imports
        | J.DeclStmt decl -> declaration "" decl
        | _ -> ()) statements;
      `Assoc ["package", `String !package; "imports", strings !imports; "types", strings !types]
  | _ -> `Null

let run () =
  try while true do
    let line = UStdlib.read_line () in
    let entry = match Yojson.Basic.from_string line with
      | `String source -> (try namespace source with Stack_overflow | Failure _ | Invalid_argument _ -> `Null)
      | _ -> `Null
    in
    UStdlib.print_endline (Yojson.Basic.to_string entry)
  done with End_of_file -> ()
