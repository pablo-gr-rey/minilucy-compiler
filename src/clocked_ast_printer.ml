open Format
open Asttypes
open Clocked_ast
open Typed_ast
open Typed_ast_printer
open Clocking

let is_pair : type a. a c_expr_desc -> bool = function CE_pair _ -> true | _ -> false

let rec nth_nepatt : type a. int -> a c_ne_patt -> location -> boxed_typed_var =
 fun n patt loc ->
  match (n, patt.cnepatt_desc) with
  | 0, CPNE_var (v, _) -> Box_typed_var v
  | 0, CPNE_cons (v, _, _) -> Box_typed_var v
  | m, CPNE_cons (_, _, npatt) -> nth_nepatt (m - 1) npatt loc
  | _ ->
      Clocking.error loc
        (Clocking.IncoherentSignature "internal error in printer: invalid argument index")

let nth_patt : type a. int -> a c_patt -> location -> boxed_typed_var =
 fun n patt loc ->
  match patt.cpatt_desc with
  | CP_unit ->
      Clocking.error loc
        (Clocking.IncoherentSignature "internal error in printer: nth_patt with unit pattern")
  | CP_patt nep -> nth_nepatt n nep loc

let rec print_clock_arg input output temp loc fmt = function
  | CKA_var abs -> print_clock_var fmt abs
  | CKA_on (ck, b, io, iarg) ->
      let (Box_typed_var (id, _)) =
        match io with
        | Vinput -> nth_patt iarg input loc
        | Voutput -> nth_nepatt iarg output loc
        | Vlocal -> nth_patt iarg temp loc
      in
      fprintf fmt "%a on %s%a"
        (print_clock_arg input output temp loc)
        ck
        (if b then "" else "not ")
        Ident.print_full id

let rec print_neclocks : type a. formatter -> a neclocks -> unit =
 fun fmt nec ->
  match nec with
  | NECK_ck ck -> print_clock fmt ck
  | NECK_pair (ck, ne') -> fprintf fmt "%a; %a" print_clock ck print_neclocks ne'

let rec print_cexpr : type a. formatter -> a c_expr -> unit =
 fun fmt e ->
  let print_par fmt e =
    if is_pair e.cexpr_desc then fprintf fmt "(%a)" print_cexpr e else print_cexpr fmt e
  in
  match e.cexpr_desc with
  | CE_const c -> print_const fmt c
  | CE_ident (x, _) -> fprintf fmt "%a" Ident.print_full x
  | CE_pair (e1, e2) -> fprintf fmt "%a, %a" print_par e1 print_par e2
  | CE_app (CTYF_node n, patt, _) ->
      fprintf fmt "%a@[(%a)@]" Ident.print_full n.cn_name (print_patt false false) patt
  | CE_app (CTYF_prim p, patt, _) ->
      fprintf fmt "%s@[(%a)@]" (prim_name p.cp_prim) (print_patt false false) patt

let print_ceq fmt (CQ_eq (patt, expr)) =
  fprintf fmt "@[%a@] = @[%a@];" (print_ne_patt false) patt print_cexpr expr;
  let (NEC_shape (nec, _)) = expr.cexpr_clock in
  fprintf fmt "\t[%a]" print_neclocks nec

let print_cnode : type a b. formatter -> (a, b) c_node -> unit =
 fun fmt node ->
  let (CF_desc (input, output, vars, num_abs_var)) = node.cn_desc in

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
   (* there can be no length mismatch thanks to the GADT *)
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
      fprintf fmt " %a" print_clock_var i
    done
  in

  fprintf fmt "@[<v>node %a %a. (@[%a@])@;returns @[(%a)@]@;%alet@[<v 4>@;%a@]@;tel@]"
    Ident.print_full node.cn_name print_ckvars () (print_signature false) input print_ne_signature
    output (print_signature true) vars (print_list_eol print_ceq) node.cn_equs

let print_cnode_list_std ndl =
  List.iter (fun (Box_c_node nd) -> Format.printf "%a@\n@." print_cnode nd) ndl
