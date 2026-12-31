(* Programme principal *)

open Format
open Lexing
open Lexer

let usage = "usage: " ^ Sys.argv.(0) ^ " [options] file.lus main"
let parse_only = ref false
let type_only = ref false
let init_only = ref false
let exp_only = ref false
let clock_only = ref false
let norm_only = ref false
let sched_only = ref false
let simpl_only = ref false
let sched_fby_only = ref false
let objc_only = ref false
let print_type_info = ref false
let no_init = ref false
let verbose = ref false
let no_simpl = ref false
let dry_run = ref false
let c_folder = ref "."
let gen_c_main = ref false
let compare_hept = ref false
let n_steps = ref 10000
let float_tol = ref 1e-3
let compile = ref false
let all_nodes = ref false
let run_main = ref false

let spec =
  [
    ("-parse-only", Arg.Set parse_only, "  stops after parsing");
    ("-type-only", Arg.Set type_only, "  stops after typing");
    ("-init-only", Arg.Set init_only, "    stops after initialization analysis");
    ("-exp-only", Arg.Set exp_only, "  stops after expansion");
    ("-clock-only", Arg.Set clock_only, "  stops after clock inference");
    ("-norm-only", Arg.Set norm_only, "  stops after normalization");
    ("-sched-only", Arg.Set sched_only, "  stops after scheduling");
    ("-simpl-only", Arg.Set simpl_only, "  stops after simplifying dataflow");
    ("-sched-fby-only", Arg.Set sched_fby_only, "  stops after scheduling fbys");
    ("-objc-only", Arg.Set objc_only, "  stops after conversion to Obj-C");
    ("-no-init", Arg.Set no_init, "skip initialization analysis");
    ( "-print-type-information",
      Arg.Set print_type_info,
      "print type, init and clock information of functions" );
    ("-verbose", Arg.Set verbose, "print intermediate transformations");
    ("-v", Arg.Set verbose, "print intermediate transformations");
    ("-no-simpl", Arg.Set no_simpl, "skip the simplification step");
    ("-dry-run", Arg.Set dry_run, "output the C files on stdout and exit");
    ("-output-folder", Arg.Set_string c_folder, "folder where .c and .h files are written");
    ("-gen-main", Arg.Set gen_c_main, "generate a main.c file allowing simulation of the node");
    ( "-compare-hept",
      Arg.Set compare_hept,
      "generate a main.c file comparing output of this compiler and output of hept on random input"
    );
    ("-n-steps", Arg.Set_int n_steps, "number of steps for heptc comparison (default 10000)");
    ( "-float-tol",
      Arg.Set_float float_tol,
      "tolerance for float different during heptc comparison (default 1e-3)" );
    ("-compile", Arg.Set compile, "compile files with gcc");
    ("-all-nodes", Arg.Set all_nodes, "compare all nodes with hept (requires -compare-hept)");
    ("-run-main", Arg.Set run_main, "run the produced executable");
  ]

let file, main_node =
  let file = ref None in
  let main = ref None in
  let set_file s =
    if not (Filename.check_suffix s ".lus") then raise (Arg.Bad "no .lus extension");
    file := Some s
  in
  let set_main s = main := Some s in
  let cpt = ref 0 in
  let set s =
    incr cpt;
    match !cpt with 1 -> set_file s | 2 -> set_main s | _ -> raise (Arg.Bad "Too many arguments")
  in
  Arg.parse spec set usage;
  ( (match !file with
    | Some f -> f
    | None ->
        Arg.usage spec usage;
        exit 1),
    main )
(* match !main with
    | Some n -> n
    | None ->
        Arg.usage spec usage;
        exit 1 ) *)

let write_file path content =
  let oc = open_out path in
  Fun.protect ~finally:(fun () -> close_out oc) (fun () -> output_string oc content)

let write_outputs basename output_dir h_content c_content main_content =
  Hept_utils.run_command "mkdir" [ "-p"; output_dir ];

  let h_path = Filename.concat output_dir (basename ^ ".h") in
  let c_path = Filename.concat output_dir (basename ^ ".c") in

  write_file h_path h_content;
  write_file c_path c_content;

  if Option.is_some main_content then begin
    let name = if basename = "main" then "main_" else "main" in
    let main_path = Filename.concat output_dir (name ^ ".c") in
    write_file main_path (Option.get main_content)
  end

let () =
  Format.set_margin 100;
  Asttypes.set_file file;

  let c = open_in file in
  let lb = Lexing.from_channel c in
  try
    let f = Parser.file Lexer.token lb in
    close_in c;
    if !parse_only then exit 0;

    let ft = Typing.type_file f in
    if !verbose then begin
      Format.printf "/**************************************/@.";
      Format.printf "/* Typed ast                          */@.";
      Format.printf "/**************************************/@.";
      Typed_ast_printer.print_tnode_list ft
    end;
    if !type_only then exit 0;

    let it =
      if not !no_init then begin
        Init.main_node := !main_node;
        let it = Init.init_nodes ft in
        if !verbose then begin
          Format.printf "/**************************************/@.";
          Format.printf "/* Initialized ast                    */@.";
          Format.printf "/**************************************/@.";
          Init_ast_printer.print_inode_list_std it
        end;
        it
      end
      else []
    in
    if !init_only then exit 0;

    let et = Expansion.expand_nodes ft in
    if !verbose then begin
      Format.printf "/**************************************/@.";
      Format.printf "/* Expanded ast                       */@.";
      Format.printf "/**************************************/@.";
      Expanded_ast_printer.print_enode_list_std et
    end;
    if !exp_only then exit 0;

    let ct = Clocking.clock_nodes et in
    if !verbose then begin
      Format.printf "/**************************************/@.";
      Format.printf "/* Clocked ast                        */@.";
      Format.printf "/**************************************/@.";
      Clocked_ast_printer.print_cnode_list_std ct
    end;

    if !print_type_info then begin
      let print_info (Clocked_ast.Box_c_node cnode) =
        printf "@[<v>%a@;@]" (Clocked_ast_printer.print_cnode false) cnode;
        if not !no_init then
          match
            List.assoc_opt cnode.cn_name
              (List.map
                 (fun (Init_ast.Box_i_node inode) -> (inode.in_name, Init_ast.Box_i_node inode))
                 it)
          with
          | None ->
              failwith
                (asprintf
                   "internal error: node %a is present in the clocked nodes but absent of the init \
                    nodes"
                   Ident.print_full cnode.cn_name)
          | Some (Init_ast.Box_i_node inode) ->
              printf "@[<v>Initialization signature:@;%a@;@;@]"
                (Init_ast_printer.print_inode false)
                inode
        else printf "@[<v>@;@;@]"
      in
      List.iter print_info ct;
      printf "\n\n"
    end;

    if !clock_only then exit 0;

    let nt = Norm.norm_file ct in
    if !verbose then begin
      Format.printf "/**************************************/@.";
      Format.printf "/* Norm ast                           */@.";
      Format.printf "/**************************************/@.";
      Norm_ast_printer.print_nnode_list_std nt
    end;
    if !norm_only then exit 0;

    let sched_nt = Scheduling.schedule_file nt in
    if !verbose then begin
      Format.printf "/**************************************/@.";
      Format.printf "/* Scheduled norm ast                 */@.";
      Format.printf "/**************************************/@.";
      Norm_ast_printer.print_nnode_list_std sched_nt
    end;
    if !sched_only then exit 0;

    let simpl_nt = if !no_simpl then sched_nt else Simpl_dataflow.simpl_dataflows sched_nt in
    if !verbose && not !no_simpl then begin
      Format.printf "/**************************************/@.";
      Format.printf "/* Simplified norm ast                */@.";
      Format.printf "/**************************************/@.";
      Norm_ast_printer.print_nnode_list_std simpl_nt
    end;
    if !simpl_only then exit 0;

    let fby_sched_nt = List.map Schedule_fby.schedule_boxed simpl_nt in
    if !verbose then begin
      Format.printf "/**************************************/@.";
      Format.printf "/* FBY-Scheduled norm ast             */@.";
      Format.printf "/**************************************/@.";
      Norm_ast_printer.print_nnode_list_std fby_sched_nt
    end;
    if !sched_fby_only then exit 0;

    let objc_nt = List.map Objc.translate_boxed_node fby_sched_nt in
    if !verbose then begin
      Format.printf "/**************************************/@.";
      Format.printf "/* Obj-C                              */@.";
      Format.printf "/**************************************/@.";
      Objc_ast_printer.print_def_list_std objc_nt
    end;
    if !objc_only then exit 0;

    if Option.is_some !main_node && !all_nodes then begin
      eprintf "Cannot specify both a main node and -all-nodes\n";
      exit 1
    end;
    if Option.is_none !main_node && !gen_c_main && not !all_nodes then begin
      eprintf
        "Cannot generate a main.c file without a main node or -all-nodes (in case of hept-compare)\n";
      exit 1
    end;
    if Option.is_none !main_node && (not !compare_hept) && !gen_c_main then begin
      eprintf "Must specify a main node for simulation\n";
      exit 1
    end;

    let basename = Filename.remove_extension (Filename.basename file) in

    let h_file, c_file, main_file =
      C_printer.print_c_files objc_nt basename !gen_c_main !compare_hept !n_steps !float_tol
        !main_node
    in

    if !dry_run then begin
      printf
        "@[<v>******************** %s.h ********************@;\
         @;\
         %s@;\
         @;\
         ******************** %s.c ********************@;\
         @;\
         %s@;\
         @]"
        basename h_file basename c_file;
      if Option.is_some main_file then
        printf "@[<v>@;**********>********** main.c **********>**********@;@;%s@;@]"
          (Option.get main_file);
      exit 0
    end;

    write_outputs basename !c_folder h_file c_file main_file;

    if !compile && !compare_hept then begin
      Hept_utils.compile_hept file !c_folder;
      Hept_utils.compile_c basename !c_folder
    end
    else if !compile then Hept_utils.compile_c_no_hept basename !c_folder;

    if !run_main && not !compile then begin
      eprintf "Cannot specify -run-main without -compile\n";
      exit 1
    end;

    if !run_main then begin
      printf "\n%!";
      Hept_utils.run_command (Filename.concat !c_folder "main") [];
      printf "\nALL TESTS OK\n" (* if not, an exception is thrown *)
    end;

    exit 0
  with
  | Lexical_error s ->
      Asttypes.report_loc (lexeme_start_p lb, lexeme_end_p lb);
      eprintf "lexical error: %s\n@." s;
      exit 1
  | Parsing.Parse_error ->
      Asttypes.report_loc (lexeme_start_p lb, lexeme_end_p lb);
      eprintf "syntax error\n@.";
      exit 1
  | Typing.Error (l, e) ->
      Asttypes.report_loc l;
      eprintf "%a\n@." Typing.report e;
      exit 1
  | Init.Error (l, e) ->
      Asttypes.report_loc l;
      eprintf "%a\n@." Init.report e;
      exit 1
  | Expansion.Error (l, e) ->
      Asttypes.report_loc l;
      eprintf "%a\n@." Expansion.report e;
      exit 1
  | Clocking.Error (l, e) ->
      Asttypes.report_loc l;
      eprintf "%a\n@." Clocking.report e;
      exit 1
  | Norm.Error (l, e) ->
      Asttypes.report_loc l;
      eprintf "%a\n@." Norm.report e;
      exit 1
  | Scheduling.Error (l, e) ->
      Asttypes.report_loc l;
      eprintf "%a\n@." Scheduling.report e;
      exit 1
  | Simpl_dataflow.Error (l, e) ->
      Asttypes.report_loc l;
      eprintf "%a\n@." Simpl_dataflow.report e;
      exit 1
  | Schedule_fby.Error (l, e) ->
      Asttypes.report_loc l;
      eprintf "%a\n@." Schedule_fby.report e;
      exit 1
  | Objc.Error (l, e) ->
      Asttypes.report_loc l;
      eprintf "%a\n@." Objc.report e;
      exit 1
  | C_utils.Error (l, e) ->
      Asttypes.report_loc l;
      eprintf "%a\n@." C_utils.report e;
      exit 1
  | e ->
      eprintf "Anomaly: %s\n@." (Printexc.to_string e);
      exit 2
