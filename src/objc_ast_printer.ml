open Format
open Objc_ast
open Asttypes
open Typed_ast
open Objc
open Typed_ast_printer
open Norm_ast_printer

let print_var vars_type fmt (id, _) =
  match find_var dummy_loc vars_type id with
  | Vlocal | Vinput | Voutput | Vclock -> fprintf fmt "@[%a@]" Ident.print_full id
  | Vstate -> fprintf fmt "@[state(%a)@]" Ident.print_full id

let print_inst_item fmt (Box_oc_node_inst (id, node)) =
  fprintf fmt "@[<h>%a: %a@]" Ident.print_full id Ident.print_full node.nn_name

let rec print_ocexpr : type a. var_type VMap.t -> formatter -> a oc_expr -> unit =
 fun vars_type fmt oce ->
  match oce with
  | OCE_const c -> print_const fmt c
  | OCE_var var -> print_var vars_type fmt var
  | OCE_unop (u, oce) -> fprintf fmt "@[%a (@[%a@])@]" print_unop u (print_ocexpr vars_type) oce
  | OCE_binop (b, oce1, oce2) ->
      fprintf fmt "@[(@[%a@]) %a (@[%a@])@]" (print_ocexpr vars_type) oce1 print_binop b
        (print_ocexpr vars_type) oce2
  | OCE_if (cond, oce1, oce2) ->
      fprintf fmt "@[if (@[%a@]) then (@[%a@]) else (@[%a@])@]" (print_ocexpr vars_type) cond
        (print_ocexpr vars_type) oce1 (print_ocexpr vars_type) oce2

and print_ocneexpp : type a. var_type VMap.t -> formatter -> a oc_ne_expr_patt -> unit =
 fun vars_type fmt nep ->
  match nep with
  | OCEXPNEP_exp oce -> (print_ocexpr vars_type) fmt oce
  | OCEXPNEP_patt (oce, ocep) ->
      fprintf fmt "%a, %a" (print_ocexpr vars_type) oce (print_ocneexpp vars_type) ocep

and print_ocexpp : type a. var_type VMap.t -> formatter -> a oc_expr_patt -> unit =
 fun vars_type fmt nep ->
  match nep with OCEXPP_unit -> () | OCEXPP_patt nenep -> print_ocneexpp vars_type fmt nenep

and print_c_clock def fmt (ck : Clocked_ast.clock) =
  match ck with
  | CK_var abs ->
      if def.ocd_is_single_clock then fprintf fmt "base"
      else Ident.print_full fmt (fst def.ocd_abs_clocks.(abs))
  | CK_on (ck', b, (id, _)) ->
      fprintf fmt "%a on %s%a" (print_c_clock def) ck'
        (if b then "" else "not ")
        Ident.print_full id

and print_ocstmt vars_type abs_clocks fmt = function
  | OCS_assign (var, oce) ->
      fprintf fmt "@[@[%a@] = @[%a@]@];" (print_var vars_type) var (print_ocexpr vars_type) oce
  | OCS_reset (inst, _) -> fprintf fmt "@[@[%a@].reset()@];" Ident.print_full inst
  | OCS_step (v_patt, (inst, _), args, cks) ->
      fprintf fmt "@[(%a) = @[%a@].step(@[%a@] {abs_clocks = %a})@];" (print_ne_patt false) v_patt
        Ident.print_full inst (print_ocexpp vars_type) args
        (print_list (print_ocexpr vars_type) ", ")
        cks
  | OCS_case (expr, stmtT, stmtF) ->
      let print_else fmt () =
        if stmtF <> [] then
          fprintf fmt "@;else {@;@[<v 2>  %a@]@;}" (print_slist vars_type abs_clocks) stmtF
      in
      fprintf fmt "@[<v>if (%a) {@;@[<v 2>  %a@]@;}%a@]" (print_ocexpr vars_type) expr
        (print_slist vars_type abs_clocks)
        stmtT print_else ()

and print_slist vars_type abs_clocks fmt l =
  print_list_eol (print_ocstmt vars_type abs_clocks) fmt l

and print_v_sign vars_type fmt (Box_typed_var (id, bty)) =
  match find_var dummy_loc vars_type id with
  | Vinput | Voutput | Vlocal -> fprintf fmt "@[%a: %a@]" Ident.print_full id print_bty bty
  | Vclock -> fprintf fmt "@[clock %a@]" Ident.print_full id (* should not happen anyway *)
  | Vstate -> fprintf fmt "@[state(%a): %a@]" Ident.print_full id print_bty bty

and print_abs_clocks fmt arr =
  Array.iteri
    (fun ind (id, _) ->
      fprintf fmt "%a%s" Ident.print_full id (if ind < Array.length arr - 1 then ", " else ""))
    arr

and print_oc_ne_c_patt : type a. (_, _) oc_definition -> formatter -> a oc_ne_c_patt -> unit =
 fun def fmt -> function
  | OCCNEP_var ((id, bty), ck) ->
      fprintf fmt "%a %a {%a}" print_bty bty Ident.print_full id (print_c_clock def) ck
  | OCCNEP_cons ((id, bty), ck, nep) ->
      fprintf fmt "%a %a {%a}; %a" print_bty bty Ident.print_full id (print_c_clock def) ck
        (print_oc_ne_c_patt def) nep

and print_oc_c_patt : type a. (_, _) oc_definition -> formatter -> a oc_c_patt -> unit =
 fun def fmt -> function OCCP_unit -> () | OCCP_patt p -> print_oc_ne_c_patt def fmt p

let print_def fmt ocd =
  let vars_type = ocd.ocd_vars_type in
  fprintf fmt
    "@[<v 2>machine %a =@;\
     memory @[<h>(%a)@]@;\
     instances @[<h>(%a)@]@;\
     reset () = {@;\
     @[<v 2>  %a@]@;\
     }@;\
     step(@[<h>%a@]; {abs_clocks: @[%a@]}) returns (@[<h>%a@])@;\
     var (@[<h>%a@]) in {@;\
     @[<v 2>  %a@]@;\
     }@]"
    Ident.print_full ocd.ocd_name
    (print_list (print_v_sign vars_type) "; ")
    (List.of_seq (TVSet.to_seq ocd.ocd_mem))
    (print_list print_inst_item "; ") ocd.ocd_insts
    (print_slist vars_type ocd.ocd_abs_clocks)
    ocd.ocd_reset (print_oc_c_patt ocd) ocd.ocd_input print_abs_clocks ocd.ocd_abs_clocks
    (print_oc_ne_c_patt ocd) ocd.ocd_output
    (print_list (print_v_sign vars_type) "; ")
    (List.of_seq (TVSet.to_seq ocd.ocd_vars))
    (print_slist vars_type ocd.ocd_abs_clocks)
    ocd.ocd_stmts

let print_def_list_std defs =
  List.iter (fun (Box_oc_definition d) -> Format.printf "%a@\n@." print_def d) defs
