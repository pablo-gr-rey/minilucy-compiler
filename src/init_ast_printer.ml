open Format
open Init_ast
open Typed_ast_printer
open Init

let is_pair : type a. a i_expr_desc -> bool = function IE_pair _ -> true | _ -> false

let rec print_neinits : type a. formatter -> a neinits -> unit =
 fun fmt nei ->
  match nei with
  | NEI_in init -> print_init fmt init
  | NEI_pair (init, ne') -> fprintf fmt "%a; %a" print_init init print_neinits ne'

let rec print_insts fmt = function
  | [], _ -> ()
  | [ init ], n -> fprintf fmt "%a' := %a" print_init_var n print_init init
  | init :: inits, n ->
      fprintf fmt "%a' := %a; %a" print_init_var n print_init init print_insts (inits, n + 1)

let rec print_iexpr : type a. formatter -> a i_expr -> unit =
 fun fmt e ->
  let print_par fmt e =
    if is_pair e.iexpr_desc then fprintf fmt "(%a)" print_iexpr e else print_iexpr fmt e
  in
  match e.iexpr_desc with
  | IE_const c -> print_const fmt c
  | IE_ident (x, _) -> fprintf fmt "%a" Ident.print_full x
  | IE_pair (e1, e2) -> fprintf fmt "%a, %a" print_par e1 print_par e2
  | IE_app (ITYF_node n, args, insts) ->
      fprintf fmt "%a@[(%a) {instancied with %a}@]" Ident.print_full n.in_name print_iexpr args
        print_insts (insts, 0)
  | IE_app (ITYF_prim p, args, insts) ->
      fprintf fmt "%s@[(%a) {instancied with %a}@]" (prim_name p.ip_prim) print_iexpr args
        print_insts (insts, 0)
  | IE_null_app (ITYF_node n, insts) ->
      fprintf fmt "%a@[() {instancied with %a}@]" Ident.print_full n.in_name print_insts (insts, 0)
  | IE_null_app (ITYF_prim p, insts) ->
      fprintf fmt "%s@[() {instancied with %a}@]" (prim_name p.ip_prim) print_insts (insts, 0)

let rec print_i_ne_patt : type a. formatter -> a i_ne_patt -> unit =
 fun fmt p ->
  match p.inepatt_desc with
  | IPNE_var ((var, _), _) -> fprintf fmt "%a" Ident.print_full var
  | IPNE_cons ((var, _), _, patt) -> fprintf fmt "%a, %a" Ident.print_full var print_i_ne_patt patt

let print_i_patt : type a. formatter -> a i_patt -> unit =
 fun fmt patt -> match patt.ipatt_desc with IP_patt p -> print_i_ne_patt fmt p | IP_unit -> ()

let rec print_ieq fmt = function
  | IQ_eq (patt, expr) -> fprintf fmt "@[%a@] = @[%a@];" (print_ne_patt false) patt print_iexpr expr
  | IQ_reset (ieq_list, cond) ->
      fprintf fmt "reset @[<v 4>@;%a@]@;every (%a)" (print_list_eol print_ieq) ieq_list print_iexpr
        cond

let print_inode full_node fmt node =
  let (IF_desc (input, output, vars, num_abs_var, constraints)) = node.in_desc in

  let rec print_ne_signature : type a. formatter -> a i_ne_patt -> unit =
   fun fmt patt ->
    match patt.inepatt_desc with
    | IPNE_var ((id, bty), init) ->
        fprintf fmt "%a : %a [init %a]" Ident.print_full id print_bty bty print_init init
    | IPNE_cons ((id, bty), init, nep) ->
        fprintf fmt "%a : %a [init %a]; %a" Ident.print_full id print_bty bty print_init init
          print_ne_signature nep
   (* there can be no length mismatch thanks to the GADT *)
  in
  let print_constraint fmt (i, j) =
    fprintf fmt "%a <= %a" print_init (IN_var i) print_init (IN_var j)
  in
  let print_constraints fmt = function
    | [] -> fprintf fmt "{empty}"
    | _ -> fprintf fmt "{%a}" (print_list print_constraint "; ") constraints
  in
  let print_signature : type a. bool -> formatter -> a i_patt -> unit =
   fun is_var fmt vars ->
    match vars.ipatt_desc with
    | IP_patt p -> fprintf fmt "%s%a@;" (if is_var then "vars " else "") print_ne_signature p
    | IP_unit -> ()
  in
  let print_invars fmt () =
    fprintf fmt "forall";
    if num_abs_var = 0 then fprintf fmt "{empty}"
    else
      for i = 0 to num_abs_var - 1 do
        fprintf fmt " %a" print_init_var i
      done;
    fprintf fmt " with constraints %a" print_constraints constraints
  in

  fprintf fmt "@[<v>node %a %a. (@[%a@])@;returns @[(%a)@]@;@]" Ident.print_full node.in_name
    print_invars () (print_signature false) input print_ne_signature output;
  if full_node then
    fprintf fmt "%alet@[<v 4>@;%a@]@;tel@]" (print_signature true) vars (print_list_eol print_ieq)
      node.in_equs

let print_inode_list_std ndl =
  List.iter (fun (Box_i_node nd) -> Format.printf "%a@\n@." (print_inode true) nd) ndl
