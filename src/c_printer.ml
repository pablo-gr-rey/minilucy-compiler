open Asttypes
open Objc_ast
open Typed_ast_printer
open Typed_ast
open Norm
open Norm_ast
open Format
open C_utils
open Clocked_ast

let get_ctype : type a. a bty -> string = function
  | BTY_int -> "int"
  | BTY_bool -> "bool"
  | BTY_real -> "double"

(* we replace nil by an arbitrary value *)
(* initialization analysis (TODO) ensures that the value we choose does not affect the observable behavior of the program *)
let print_c_const : type a. formatter -> a const -> unit =
 fun fmt c ->
  match c with
  | TC_int i -> fprintf fmt "%d" i
  | TC_bool b -> fprintf fmt "%b" b
  | TC_real r -> fprintf fmt "%f" r
  | TC_nil_int -> fprintf fmt "0"
  | TC_nil_bool -> fprintf fmt "false"
  | TC_nil_real -> fprintf fmt "0.0"

let rec print_unop : type a b. _ -> node_info -> formatter -> (a, b) unop -> a oc_expr -> unit =
 fun ctx def fmt u oce ->
  let s =
    match u with
    | Unop_not -> "!"
    | Unop_neg | Unop_neg_f -> "-"
    | Unop_int_of_real -> "(int)"
    | Unop_real_of_int -> "(double)"
  in
  fprintf fmt "%s(@[%a@])" s (print_cexpr ctx def) oce

and print_binop : type a b c.
    _ -> node_info -> formatter -> (a, b, c) binop -> a oc_expr -> b oc_expr -> unit =
 fun ctx def fmt b oce1 oce2 ->
  match b with
  | Binop_impl ->
      fprintf fmt "@[!(@[%a@])@ ||@ @[%a@]@]" (print_cexpr ctx def) oce1 (print_cexpr ctx def) oce2
  | _ ->
      let s =
        match b with
        | Binop_eq -> "=="
        | Binop_neq -> "!="
        | Binop_lt | Binop_lt_f -> "<"
        | Binop_le | Binop_le_f -> "<="
        | Binop_gt | Binop_gt_f -> ">"
        | Binop_ge | Binop_ge_f -> ">="
        | Binop_add -> "+"
        | Binop_sub -> "-"
        | Binop_mul -> "*"
        | Binop_div -> "/"
        | Binop_mod -> "%"
        | Binop_add_f -> "+"
        | Binop_sub_f -> "-"
        | Binop_mul_f -> "*"
        | Binop_div_f -> "/"
        | Binop_and -> "&&"
        | Binop_or -> "||"
        | Binop_impl -> assert false
      in
      fprintf fmt "@[(@[%a@])@ %s@ (@[%a@])@]" (print_cexpr ctx def) oce1 s (print_cexpr ctx def)
        oce2

(* if var is an output, then print result.var, otherwise var *)
and print_var def fmt var =
  if not (VMap.mem var def.var_map) then
    error dummy_loc "unknown var %a (not in var_map)" Ident.print_full var;
  match VMap.find var def.var_map with
  | Vinput | Vlocal | Vclock -> fprintf fmt "%a" Ident.print_full var
  | Vstate -> fprintf fmt "self->%a" Ident.print_full var
  | Voutput -> fprintf fmt "%a.%a" Ident.print_full def.ret_name Ident.print_full var

and print_var_sign fmt (Box_typed_var (id, bty)) =
  fprintf fmt "%s %a" (get_ctype bty) Ident.print_full id

and print_cexpr : type a. _ -> node_info -> formatter -> a oc_expr -> unit =
 fun ctx def fmt oce ->
  match oce with
  | OCE_const c -> print_c_const fmt c
  | OCE_var (var, _) -> print_var def fmt var
  | OCE_unop (u, oce) -> (print_unop ctx def) fmt u oce
  | OCE_binop (b, oce1, oce2) -> (print_binop ctx def) fmt b oce1 oce2
  | OCE_if (cond, oce1, oce2) ->
      fprintf fmt "@[(@[%a@]) ? (@[%a@]) : (@[%a@])@]" (print_cexpr ctx def) cond
        (print_cexpr ctx def) oce1 (print_cexpr ctx def) oce2

and list_of_oc_ne_expr_patt : type a. a oc_ne_expr_patt -> boxed_oc_expr list = function
  | OCEXPNEP_exp e -> [ Box_oc_expr e ]
  | OCEXPNEP_patt (e, nep) -> Box_oc_expr e :: list_of_oc_ne_expr_patt nep

and list_of_oc_expr_patt : type a. a oc_expr_patt -> boxed_oc_expr list = function
  | OCEXPP_unit -> []
  | OCEXPP_patt nep -> list_of_oc_ne_expr_patt nep

(* ctx maps each instance used in the current node to a couple with the corresponding node_info and the name of the local variable used to store the result of the call *)
and print_cstmt ctx def fmt stmt =
  match stmt with
  | OCS_assign ((var, _), oce) ->
      fprintf fmt "@[%a = @[%a@];@]" (print_var def) var (print_cexpr ctx def) oce
  | OCS_reset (obj, _) ->
      let node = fst (VMap.find obj ctx) in
      (* if the instance is memoryless, it has no reset method, so we just drop the statement *)
      if Option.is_some node.node_reset then
        fprintf fmt "@[%a(&self->%a);@]" Ident.print_full (Option.get node.node_reset)
          Ident.print_full obj
  | OCS_step (vars, (inst, _), args, insts_cks) ->
      let called_node, ret_var = VMap.find inst ctx in
      let (Box_oc_definition node_origin) = def.node_origin in
      let rec print_clock : formatter -> Clocked_ast.clock -> unit =
       fun fmt -> function
         | CK_var a -> Ident.print_full fmt (fst node_origin.ocd_abs_clocks.(a))
         | CK_on (ck, b, (x, _)) ->
             fprintf fmt "%a && %s%a" print_clock ck (if b then "" else "!") Ident.print_full x
      in
      let print_mem fmt () = fprintf fmt "&self->%a" Ident.print_full inst in
      fprintf fmt "@[%a = %a(@[%a@]);@]" Ident.print_full ret_var Ident.print_full
        called_node.node_step
        (print_3_lists
           (fun fmt (Box_oc_expr e) -> print_cexpr ctx def fmt e)
           print_clock print_mem ", ")
        ( list_of_oc_expr_patt args,
          insts_cks,
          if Option.is_some called_node.node_mem then [ () ] else [] );
      let assign (Box_typed_var (x, bty1)) (Box_typed_var (field, bty2)) =
        begin match eq_bty bty1 bty2 with
        | None ->
            error dummy_loc "error in assign: mismatch between type %a of %a and type %a of %a"
              print_bty bty1 Ident.print_full x print_bty bty2 Ident.print_full field
        | Some Refl -> ()
        end;
        fprintf fmt "@[%a = %a.%a;@]" (print_var def) x Ident.print_full ret_var Ident.print_full
          field
      in
      let rec iter_assign vars fields =
        match (vars, fields) with
        | [], [] -> ()
        | [ v ], [ f ] -> assign v f
        | v :: vs, f :: fs ->
            assign v f;
            fprintf fmt "@;";
            iter_assign vs fs
        | _ -> error dummy_loc "invalid iter_assign call (different lengths)"
      in
      iter_assign (list_of_nepatt vars) called_node.node_ret.struct_fields
      (* return struct should have no instances, only fields *)
  | OCS_case ((x, _), ocsT, ocsF) ->
      let print_else fmt () =
        if ocsF <> [] then
          fprintf fmt "@;else {@;@[<v 4>    %a@]@;}" (print_cstmts ctx false def) ocsF
      in
      fprintf fmt "@[<v>if (%a) {@;@[<v 4>    %a@]@;}%a@]" (print_var def) x
        (print_cstmts ctx false def) ocsT print_else ()

and print_cstmts ctx indent def fmt cstmts =
  if indent then fprintf fmt "@[<v 4>    " else fprintf fmt "@[<v>";
  print_list_eol (print_cstmt ctx def) fmt cstmts;
  fprintf fmt "@]@;"

let print_struct fmt str =
  let handle_field (Box_typed_var (id, bty)) = (get_ctype bty, Ident.get_full id) in
  let handle_inst (id, str) = (Ident.get_full str.struct_name, Ident.get_full id) in
  let print_dbl_str fmt (s1, s2) = fprintf fmt "%s %s;" s1 s2 in
  let full_fields =
    List.map handle_field str.struct_fields @ List.map handle_inst str.struct_insts
  in
  fprintf fmt "typedef struct {@;@[<v 4>    %a@]} %a;@;" (print_list_eol print_dbl_str) full_fields
    Ident.print_full str.struct_name

let print_node_res_signature fmt def =
  fprintf fmt "void %a(%a* self)" Ident.print_full (Option.get def.node_reset) Ident.print_full
    (Option.get def.node_mem).struct_name

(* convention:
ret_name step(input1, ..., input_k, ck_1, ..., ck_l, mem* self)
*)
let print_node_step_signature fmt def =
  let (Box_oc_definition node_origin) = def.node_origin in

  let step_args = node_origin.ocd_input in
  let print_mem fmt () =
    fprintf fmt "%a* self" Ident.print_full (Option.get def.node_mem).struct_name
  in
  fprintf fmt "@[%a %a(@[%a@])@]" Ident.print_full def.node_ret.struct_name Ident.print_full
    def.node_step
    (print_3_lists
       (fun fmt (v, _) -> print_var_sign fmt v)
       (fun fmt v -> print_var_sign fmt (Box_typed_var v))
       print_mem ", ")
    ( list_of_ocpatt step_args,
      Array.to_list node_origin.ocd_abs_clocks,
      if Option.is_some def.node_mem then [ () ] else [] )
(* let print_arg fmt (x, ty) = Format.fprintf fmt "%s %a" (get_ctype ty) Ident.print_full x in
  let print_args fmt () =
    print_list print_arg ", " fmt step_args;
    if Option.is_some def.node_mem then
      let opt_comma = if step_args <> [] then ", " else "" in
      Format.fprintf fmt "%s%a* self" opt_comma Ident.print_full
        (Option.get def.node_mem).struct_name
  in
  Format.fprintf fmt "%a %a(%a)" Ident.print_full def.node_ret.struct_name Ident.print_full
    def.node_step print_args () *)

let print_node defs_map fmt def =
  let (Box_oc_definition node_origin) = def.node_origin in
  (* build context: we must map each instance (<=> each function call) to the couple of the corresponding node_info and the return variable *)
  let handle_inst (ctx, add_locals) (Box_oc_node_inst (obj, f)) =
    let ret_var = Ident.make (f.nn_name.name ^ "_result") Ident.Object in
    if not (VMap.mem f.nn_name defs_map) then
      error dummy_loc "unknown node %a for instance %a" Ident.print f.nn_name Ident.print obj;
    let n_def = VMap.find f.nn_name defs_map in
    (VMap.add obj (n_def, ret_var) ctx, (ret_var, n_def.node_ret) :: add_locals)
  in

  let ctx, add_locals = List.fold_left handle_inst (VMap.empty, []) node_origin.ocd_insts in
  (* we also need to add the result of the node to the new local variables *)
  let add_locals = (def.ret_name, def.node_ret) :: add_locals in

  let has_mem = Option.is_some def.node_reset in

  (* reset function: no argument, necessary only if node has memory *)
  if has_mem then
    Format.fprintf fmt "%a {@;%a}@;@;" print_node_res_signature def (print_cstmts ctx true def)
      node_origin.ocd_reset;

  (* step function: has arguments corresponding to the step function, plus a self parameter if the node has memory *)
  (* we add a new local variable corresponding to the return structure of the node, and return it at the end *)
  let step_loc = node_origin.ocd_vars in
  let step_stmts = node_origin.ocd_stmts in
  let print_arg fmt (Box_typed_var (x, bty)) =
    Format.fprintf fmt "%s %a;" (get_ctype bty) Ident.print_full x
  in
  let print_add_loc fmt (var, str) =
    Format.fprintf fmt "%a %a;" Ident.print_full str.struct_name Ident.print_full var
  in

  Format.fprintf fmt "%a {@;@[<v 4>    %a%a@;%a@;return %a;@]@;}@;@;" print_node_step_signature def
    (print_list_eol_last print_arg)
    (List.of_seq (TVSet.to_seq step_loc))
    (print_list_eol_last print_add_loc)
    add_locals (print_cstmts ctx false def) step_stmts Ident.print_full def.ret_name

let build_h_file basename defs_list =
  (* in the h file, we just print all structs *)
  let handle_node fmt node =
    let (Box_oc_definition node_origin) = node.node_origin in
    fprintf fmt "// ------------------ NODE %s ------------------@;@;" node_origin.ocd_name.name;
    if Option.is_some node.node_mem then
      fprintf fmt "%a@;%a;@;@;" print_struct (Option.get node.node_mem) print_node_res_signature
        node;
    fprintf fmt "%a@;%a;@;@;" print_struct node.node_ret print_node_step_signature node
  in
  Format.asprintf
    "@[<v>// file auto-generated from Lustre file %s.lus@;#include <stdbool.h>@;@;%a@]" basename
    (print_list handle_node "") defs_list

let build_c_file filename defs_list defs_map =
  Format.asprintf "@[<v>// file auto-generated from Lustre file %s.lus@;#include \"%s.h\"@;@;%a@;@]"
    filename filename
    (print_list (print_node defs_map) "")
    defs_list

let build_main_file basename defs_list main_node_opt cmp_hept =
  let n_steps = 10000 in
  (* TODO: hardcoded *)
  let nodes =
    match main_node_opt with
    | Some main_node ->
        begin match
          List.find_opt
            (fun { node_origin = Box_oc_definition node; _ } -> node.ocd_name.name = main_node)
            defs_list
        with
        | None -> error dummy_loc "No node named %s in the lus source" main_node
        | Some d -> [ d ]
        end
    | None -> defs_list
  in

  let print_includes fmt () =
    fprintf fmt "#include <stdio.h>@;";
    if cmp_hept then fprintf fmt "#include <stdlib.h>@;#include <math.h>@;";
    fprintf fmt "#include \"%s.h\"@;" basename;
    if cmp_hept then
      let (Box_oc_definition fst_node) = (List.hd nodes).node_origin in
      fprintf fmt "#include \"hept/%s\"@;"
        (Hept_utils.get_hept_node_info basename fst_node.ocd_name.name).header_name
  in

  let print_ctyfmt_in fmt (Box_typed_var (_, bty)) =
    fprintf fmt "%s" (match bty with BTY_bool -> "%c" | BTY_int -> "%d" | BTY_real -> "%lf")
  in
  let print_ctyfmts_in = print_list print_ctyfmt_in " " in
  let print_ctyfmt_out fmt (Box_typed_var (_, bty)) =
    fprintf fmt "%s" (match bty with BTY_bool | BTY_int -> "%d" | BTY_real -> "%lf")
  in
  let print_ctyfmts_out = print_list print_ctyfmt_out ", " in

  let print_node_test fmt node =
    let (Box_oc_definition node_origin) = node.node_origin in
    (* let input, ret, _, _ = node.node_origin.ocd_step in *)
    let input = list_of_ocpatt node_origin.ocd_input in
    let ret = list_of_ocnepatt node_origin.ocd_output in
    let hept_info = Hept_utils.get_hept_node_info basename node_origin.ocd_name.name in
    let has_mem = Option.is_some node.node_mem in
    let nn_name = node_origin.ocd_name in

    let print_node_mem fmt () =
      (* normally, hept has the same criteria as us to generate a memory struct *)
      match (node.node_mem, node.node_reset) with
      | Some str, Some reset_name ->
          fprintf fmt "%a mem_%a;@;%a(&mem_%a);@;" Ident.print_full str.struct_name Ident.print_full
            nn_name Ident.print_full reset_name Ident.print_full nn_name;
          if cmp_hept then
            fprintf fmt "%s hept_mem_%a;@;%s(&hept_mem_%a);@;" hept_info.mem_type Ident.print_full
              nn_name hept_info.reset_fun Ident.print_full nn_name
      | _ -> ()
    in

    let print_ret_input fmt () =
      let dec_input fmt (Box_typed_var (id, bty), _) =
        (* if we're using stdio, for bool, we need to be able to read 1/T/t or 0/F/f, so we need to read a temp char and then convert to bool *)
        match (bty, cmp_hept) with
        | BTY_bool, false ->
            fprintf fmt "%s input_%a_%a;@;char inputtmp_%a_%a;@;" (get_ctype bty) Ident.print_full
              nn_name Ident.print_full id Ident.print_full nn_name Ident.print_full id
        | _ ->
            fprintf fmt "%s input_%a_%a;@;" (get_ctype bty) Ident.print_full nn_name
              Ident.print_full id
      in
      let print_hept_ret fmt () =
        if cmp_hept then fprintf fmt "%s hept_ret_%a;@;" hept_info.out_type Ident.print_full nn_name
      in
      fprintf fmt "%a ret_%a;@;%a%a@;" Ident.print_full node.node_ret.struct_name Ident.print_full
        nn_name print_hept_ret () (print_list dec_input "") input
    in

    let print_node_info fmt () =
      let dec_var fmt (Box_typed_var (id, bty), _) =
        fprintf fmt "\\\"%s\\\":%s" id.name (get_ctype bty)
      in

      if cmp_hept then
        fprintf fmt "printf(\"\\ntesting node %a (file %s.lus) on %d steps...\\n\");@;"
          Ident.print_full node_origin.ocd_name basename n_steps
      else
        fprintf fmt "printf(\"#inputs %a\\n#outputs %a\\n\\n\");@;" (print_list dec_var ", ") input
          (print_list dec_var ", ") ret
    in

    let print_for_loop fmt () =
      let print_n_steps fmt () = if cmp_hept then fprintf fmt "step < %d" n_steps in
      fprintf fmt "for (int step = 0; %a; step++)" print_n_steps ()
    in

    let print_neg fmt b = if not b then fprintf fmt "!" in
    let rec print_clock fmt = function
      | CK_var _ -> () (* during simulation, all clock variables are set to true *)
      | CK_on (CK_var _, b, (id, _)) ->
          fprintf fmt "%ainput_%a_%a" print_neg b Ident.print_full nn_name Ident.print_full id
      | CK_on (ck, b, (id, _)) ->
          fprintf fmt "%a && %a%a" print_clock ck print_neg b Ident.print_full id
    in

    let print_io_step fmt () =
      let scan_input fmt () =
        let is_bool = function Box_typed_var (_, BTY_bool), _ -> true | _ -> false in
        let bool_inputs = List.filter is_bool input in
        let dec_input fmt ((Box_typed_var (id, _), _) as arg) =
          fprintf fmt "&input%s_%a_%a"
            (if is_bool arg then "tmp" else "")
            Ident.print_full nn_name Ident.print_full id
        in
        let print_fail fmt () =
          fprintf fmt "{@;@[<v 4>    printf(\"Failed to read input; exiting\\n\");@;return 1;@]@;}"
        in
        let handle_bool fmt (Box_typed_var (id, _), _) =
          let print_tmp fmt () =
            fprintf fmt "inputtmp_%a_%a" Ident.print_full nn_name Ident.print_full id
          in
          let print_res fmt () =
            fprintf fmt "input_%a_%a" Ident.print_full nn_name Ident.print_full id
          in
          fprintf fmt
            "if (%a == '1' || %a == 'T' || %a == 't')@;\
            \    %a = true;@;\
             else {@;\
             @[<v 4>    %a = false;@;\
             if (%a != '0' && %a != 'F' && %a != 'f')@;\
            \    bool_read_OK = false;@]@;\
             }@;\
             if (!bool_read_OK) %a@;"
            print_tmp () print_tmp () print_tmp () print_res () print_res () print_tmp () print_tmp
            () print_tmp () print_fail ()
        in
        let handle_bools fmt () =
          if bool_inputs <> [] then begin
            fprintf fmt "bool bool_read_OK = true;@;%a" (print_list handle_bool "") bool_inputs
          end
        in
        if input <> [] then
          fprintf fmt "if (scanf(\" %a\", %a) != %d) %a@;@;%a@;" print_ctyfmts_in
            (List.map fst input) (print_list dec_input ", ") input (List.length input) print_fail ()
            handle_bools ()
      in
      let apply_step fmt () =
        let dec_input fmt (Box_typed_var (id, _), _) =
          fprintf fmt "input_%a_%a" Ident.print_full nn_name Ident.print_full id
        in
        (* for now, when we simulate, all clocks are set to true *)
        let dec_clock fmt _ = fprintf fmt "true" in
        let dec_mem fmt () = fprintf fmt "&mem_%a" Ident.print_full nn_name in
        (* fprintf fmt "ret = %a(%a%s%s);@;@;" Ident.print_full node.node_step
        (print_list dec_input ", ") input
        (if has_mem && input <> [] then ", " else "")
        (if has_mem then "&mem" else "") *)
        fprintf fmt "ret_%a = %a(%a);@;@;" Ident.print_full nn_name Ident.print_full node.node_step
          (print_3_lists dec_input dec_clock dec_mem ", ")
          (input, Array.to_list node_origin.ocd_abs_clocks, if has_mem then [ () ] else [])
      in
      let print_output fmt () =
        let dec_input fmt (Box_typed_var (id, _), _) =
          fprintf fmt "input_%a_%a" Ident.print_full nn_name Ident.print_full id
        in
        let dec_output fmt ((Box_typed_var (id, _) as arg), ck) =
          match ck with
          | CK_var _ ->
              fprintf fmt "printf(\" %a\", ret_%a.%a);@;" print_ctyfmt_out arg Ident.print_full
                nn_name Ident.print_full id
          | _ ->
              fprintf fmt "printf(%a ? \" %a\" : \" {abs}\", ret_%a.%a);@;" print_clock ck
                print_ctyfmt_out arg Ident.print_full nn_name Ident.print_full id
        in
        fprintf fmt "printf(\"%a #outs\", %a);@;%aprintf(\"\\n\\n\");" print_ctyfmts_out
          (List.map fst input) (print_list dec_input ", ") input (print_list dec_output "") ret
      in
      fprintf fmt "printf(\"#step %%d\\n\", step);@;@;%a%a%a" scan_input () apply_step ()
        print_output ()
    in

    let print_hept_step fmt () =
      let write_input fmt (Box_typed_var (id, bty), _) =
        let print_rand fmt () =
          match bty with
          | BTY_bool -> fprintf fmt "(bool)(rand() & 1)"
          | BTY_int ->
              fprintf fmt "rand() %% 100 + 1"
              (* some nodes cannot handle inputs being 0 (ex. counter_modulo), of course this gives no guarantee but it seems to work well enough to test on most files *)
          | BTY_real -> fprintf fmt "(double)rand() / (double)RAND_MAX * 10.0"
        in
        fprintf fmt "input_%a_%a = %a;@;" Ident.print_full nn_name Ident.print_full id print_rand ()
      in
      let compute_res fmt () =
        let dec_input fmt (Box_typed_var (id, _), _) =
          fprintf fmt "input_%a_%a" Ident.print_full nn_name Ident.print_full id
        in
        (* for now, when we simulate, all clocks are set to true *)
        let dec_clock fmt _ = fprintf fmt "true" in
        let dec_mem fmt () = fprintf fmt "&mem_%a" Ident.print_full nn_name in
        let dec_hept_out fmt () = fprintf fmt "&hept_ret_%a" Ident.print_full nn_name in
        let dec_hept_mem fmt () = fprintf fmt "&hept_mem_%a" Ident.print_full nn_name in
        (* PABLI ICI *)
        fprintf fmt "ret_%a = %a(%a);@;%s(%a);@;" Ident.print_full nn_name Ident.print_full
          node.node_step
          (print_3_lists dec_input dec_clock dec_mem ", ")
          (input, Array.to_list node_origin.ocd_abs_clocks, if has_mem then [ () ] else [])
          hept_info.step_fun
          (print_3_lists dec_input dec_hept_out dec_hept_mem ", ")
          (input, [ () ], if has_mem then [ () ] else [])
      in
      let handle_output fmt () =
        let cmp_var_aux fmt (Box_typed_var (id, bty)) =
          match bty with
          | BTY_int | BTY_bool ->
              fprintf fmt "hept_ret_%a.%s != ret_%a.%a" Ident.print_full nn_name id.name
                Ident.print_full nn_name Ident.print_full id
          | BTY_real ->
              fprintf fmt "fabs(hept_ret_%a.%s - ret_%a.%a) > 1e-3" Ident.print_full nn_name id.name
                Ident.print_full nn_name Ident.print_full id (* TODO: hardcoded *)
        in
        let cmp_var fmt (var, ck) =
          match ck with
          | CK_var _ -> cmp_var_aux fmt var
          | _ -> fprintf fmt "%a && %a" print_clock ck cmp_var_aux var
        in
        let dec_output fmt ((Box_typed_var (id, _) as arg), ck) =
          fprintf fmt
            "if (%a) {@;\
             @[<v 4>    printf(\"ERROR at step %%d for node %a, field %a: got %a, expected \
             %a\\n\", step, ret_%a.%a, hept_ret_%a.%s);@;\
             return 1;@]@;\
             }@;"
            cmp_var (arg, ck) Ident.print_full node_origin.ocd_name Ident.print_full id
            print_ctyfmt_out arg print_ctyfmt_out arg Ident.print_full nn_name Ident.print_full id
            Ident.print_full nn_name id.name
        in
        fprintf fmt "%a" (print_list dec_output "") ret
      in
      fprintf fmt "%a%a%a" (print_list write_input "") input compute_res () handle_output ()
    in

    let print_step fmt () = if cmp_hept then print_hept_step fmt () else print_io_step fmt () in

    let print_conclusion fmt () =
      if cmp_hept then
        fprintf fmt "@;@;printf(\"Ran for %d steps, got the same output!\\n\");" n_steps
    in

    fprintf fmt
      "@[<v 4>    // --------------- %s NODE %a FROM FILE %s.lus ---------------@;\
       @;\
       %a%a%a@;\
       %a {@;\
       @[<v 4>    %a@]@;\
       }%a@]@;"
      (if cmp_hept then "TESTING" else "SIMULATING")
      Ident.print_full node_origin.ocd_name basename print_node_mem () print_ret_input ()
      print_node_info () print_for_loop () print_step () print_conclusion ()
  in

  Format.asprintf
    "@[<v>// file auto-generated from Lustre file %s.lus@;%a@;int main(void) {@;%a}@;@]" basename
    print_includes () (print_list_eol print_node_test) nodes

let print_c_files defs basename gen_main gen_hept node =
  (* build the node infos *)
  let defs_map, defs_list = List.fold_left build_def_info (VMap.empty, []) defs in
  let defs_list = List.rev defs_list in
  (* we want to print first the earliest nodes *)

  let h_file = build_h_file basename defs_list in
  let c_file = build_c_file basename defs_list defs_map in
  let main_file =
    match (gen_main, gen_hept) with
    | true, _ -> Some (build_main_file basename defs_list node gen_hept)
    | false, true -> error dummy_loc "Cannot specify -compare-hept without -gen-main"
    | false, false -> None
  in

  (h_file, c_file, main_file)
