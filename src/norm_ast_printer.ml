open Format
open Norm_ast
open Typed_ast_printer
open Clocked_ast
open Clocked_ast_printer

let print_unop : type a b. formatter -> (a, b) unop -> unit =
 fun fmt u ->
  let s =
    match u with
    | Unop_not -> "not"
    | Unop_neg -> "-"
    | Unop_neg_f -> "-."
    | Unop_int_of_real -> "int_of_real"
    | Unop_real_of_int -> "real_of_int"
  in
  fprintf fmt "%s" s

let print_binop : type a b c. formatter -> (a, b, c) binop -> unit =
 fun fmt b ->
  let s =
    match b with
    | Binop_eq -> "="
    | Binop_neq -> "!="
    | Binop_lt -> "<"
    | Binop_le -> "<="
    | Binop_gt -> ">"
    | Binop_ge -> ">="
    | Binop_lt_f -> "<"
    | Binop_le_f -> "<="
    | Binop_gt_f -> ">"
    | Binop_ge_f -> ">="
    | Binop_add -> "+"
    | Binop_sub -> "-"
    | Binop_mul -> "*"
    | Binop_div -> "/"
    | Binop_mod -> "mod"
    | Binop_add_f -> "+."
    | Binop_sub_f -> "-."
    | Binop_mul_f -> "*."
    | Binop_div_f -> "/."
    | Binop_and -> "and"
    | Binop_or -> "or"
    | Binop_impl -> "=>"
  in
  fprintf fmt "%s" s

let print_when_bool fmt = function true -> fprintf fmt "when" | false -> fprintf fmt "when not"

let rec print_nexpr : type a. formatter -> a n_expr -> unit =
 fun fmt ne ->
  match ne.nexpr_desc with
  | NE_const c -> print_const fmt c
  | NE_ident (var, _) -> Ident.print_full fmt var
  | NE_unop (u, ne) -> fprintf fmt "@[%a (@[%a@])@]" print_unop u print_nexpr ne
  | NE_binop (b, ne1, ne2) ->
      fprintf fmt "@[(@[%a@]) %a (@[%a@])@]" print_nexpr ne1 print_binop b print_nexpr ne2
  | NE_if (cond, e1, e2) ->
      fprintf fmt "@[if (@[%a@]) then (@[%a@]) else (@[%a@])@]" print_nexpr cond print_nexpr e1
        print_nexpr e2
  | NE_when (ne, b, (var, _)) ->
      fprintf fmt "@[(@[%a@]) @[%a@] @[%a@]@]" print_nexpr ne print_when_bool b Ident.print_full var

let rec print_ncexpr : type a. formatter -> a n_cexpr -> unit =
 fun fmt nce ->
  match nce.ncexpr_desc with
  | NCE_expr ne -> print_nexpr fmt ne
  | NCE_merge ((var, _), nce1, nce2) ->
      fprintf fmt "@[merge %a (@[true -> @[%a@]@]) (@[false -> @[%a@]@]@])" Ident.print_full var
        print_ncexpr nce1 print_ncexpr nce2

(* is this even serious anymore *)
let rec print_nneexpp : type a. formatter -> a n_ne_expr_patt -> unit =
 fun fmt nep ->
  match nep with
  | NEXPNEP_exp ne -> print_nexpr fmt ne
  | NEXPNEP_patt (ne, nepp) -> fprintf fmt "%a, %a" print_nexpr ne print_nneexpp nepp

let print_nexpp : type a. formatter -> a n_expr_patt -> unit =
 fun fmt nep -> match nep with NEXPP_unit -> () | NEXPP_patt nenep -> print_nneexpp fmt nenep

let print_neq fmt = function
  | NEQ_ce ((var, _), nce, None) ->
      fprintf fmt "@[%a = @[%a@]@]" Ident.print_full var print_ncexpr nce
  | NEQ_ce ((var, _), nce, Some (resets, v)) ->
      fprintf fmt "@[%a = @[%a@]@]    reset every %a with %a" Ident.print_full var print_ncexpr nce
        (print_list print_nexpr ", ") resets print_const v
  | NEQ_fby ((var, _), cst, ne, resets) ->
      fprintf fmt "@[%a = @[%a@] fby @[%a@]@]" Ident.print_full var print_const cst print_nexpr ne;
      if resets <> [] then fprintf fmt "    reset every %a" (print_list print_nexpr ", ") resets
  | NEQ_app (patt, f, nep, cks, resets) ->
      fprintf fmt "@[(%a) = @[%a (@[%a@])@] {instancied with %a}@]" (print_ne_patt false) patt
        Ident.print_full f.nn_name print_nexpp nep print_insts (cks, 0);
      if resets <> [] then fprintf fmt "    reset every %a" (print_list print_nexpr ", ") resets

let print_nnode fmt node =
  let (CF_desc (input, output, vars, num_abs_var)) = node.nn_desc in

  let rec print_ne_signature : type a. formatter -> a c_ne_patt -> unit =
   fun fmt patt ->
    let loc = patt.cnepatt_loc in
    match patt.cnepatt_desc with
    | CPNE_var ((id, bty), ck) ->
        fprintf fmt "%a : %a :: %a" Ident.print_full id print_bty bty
          (print_clock_arg input output vars loc)
          ck
    | CPNE_cons ((id, bty), ck, nep) ->
        fprintf fmt "%a : %a :: %a; %a" Ident.print_full id print_bty bty
          (print_clock_arg input output vars loc)
          ck print_ne_signature nep
  in
  let print_signature : type a. bool -> formatter -> a c_patt -> unit =
   fun is_var fmt vars ->
    match vars.cpatt_desc with
    | CP_patt p -> fprintf fmt "%s%a@;" (if is_var then "vars " else "") print_ne_signature p
    | CP_unit -> ()
  in
  let print_ckvars fmt () =
    fprintf fmt "forall";
    for i = 0 to num_abs_var - 1 do
      fprintf fmt " %a" Clocking.print_clock_var i
    done
  in

  fprintf fmt "@[<v>node %a %a. (@[%a@])@;returns @[(%a)@]@;%alet@[<v 4>@;%a@]@;tel@]"
    Ident.print_full node.nn_name print_ckvars () (print_signature false) input print_ne_signature
    output (print_signature true) vars (print_list_eol print_neq) node.nn_equs

let print_nnode_list_std ndl =
  List.iter (fun (Box_n_node nd) -> Format.printf "%a@\n@." print_nnode nd) ndl
