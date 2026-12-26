open Format
open Expanded_ast
open Typed_ast
open Typed_ast_printer

let is_pair : type a. a e_expr_desc -> bool = function EE_pair _ -> true | _ -> false

let rec print_eexpr : type a. formatter -> a e_expr -> unit =
 fun fmt e ->
  let print_par fmt e =
    if is_pair e.eexpr_desc then fprintf fmt "(%a)" print_eexpr e else print_eexpr fmt e
  in
  match e.eexpr_desc with
  | EE_const c -> print_const fmt c
  | EE_ident (x, _) -> fprintf fmt "%a" Ident.print_full x
  | EE_pair (e1, e2) -> fprintf fmt "%a, %a" print_par e1 print_par e2
  | EE_app (ETYF_node n, patt) ->
      fprintf fmt "%a@[(%a)@]" Ident.print_full n.en_name (print_patt false false) patt
  | EE_app (ETYF_prim p, patt) ->
      fprintf fmt "%s@[(%a)@]" (prim_name p) (print_patt false false) patt

let print_eeq fmt (EQ_eq (patt, expr, resets)) =
  fprintf fmt "@[%a@] = @[%a@];" (print_ne_patt false) patt print_eexpr expr;
  if resets <> [] then
    fprintf fmt "    reset every %a"
      (print_list (fun fmt (id, _) -> fprintf fmt "%a" Ident.print_full id) ", ")
      resets

let print_enode : type a b. formatter -> (a, b) e_node -> unit =
 fun fmt nd ->
  let print_var : type a. formatter -> a t_patt -> unit =
   fun fmt vars ->
    match vars.tpatt_desc with
    | TP_patt p -> fprintf fmt "var %a@;" (print_ne_patt_desc true) p.tnepatt_desc
    | TP_unit -> ()
  in
  let (TN_desc (input, output, local)) = nd.en_desc in
  fprintf fmt "@[<v>node %a(@[%a@])@;returns @[(%a)@]@;%alet@[<v 4>@;%a@]@;tel@]" Ident.print_full
    nd.en_name (print_patt true false) input (print_ne_patt true) output print_var local
    (print_list_eol print_eeq) nd.en_equs

let print_enode_list_std ndl =
  List.iter (fun (Box_e_node nd) -> Format.printf "%a@\n@." print_enode nd) ndl
