open Asttypes
open Typed_ast

(* this is exactly the same as expanded AST, except expressions are clocked and functions contain their clock signature *)
(* I did not try to go fully with GADT: function calls are not verified structurally, i.e. it is possible to build incorrect calls, but otherwise it was frankly a mess *)

(* abstract clocks are represented by ints (assumed distinct) *)
type abs_clock = int

(* the GADT part is only to ensure coherence between the type length (an expression of type ty1 * ... * ty_k must have a clock tuple with k elements), the actual bty is ignored *)

type clock = CK_var : abs_clock -> clock | CK_on : clock * bool * bool typed_var -> clock

(* the type is solely to make sure that a clock list has the same shape as the associated type: a tuple of size 3 has a (unit * (unit * unit)) clock *)
and 'a neclocks =
  | NECK_ck : clock -> unit neclocks
  | NECK_pair : clock * 'a neclocks -> (unit * 'a) neclocks

(* type of a clock of the same shape as 'a *)
and 'a neclocks_shape = NEC_shape : 'b neclocks * ('a, 'b) same_shape -> 'a neclocks_shape

(* relation guaranteeing that a clock list and a nety/nepatt have the same shape *)
and (_, _) same_shape =
  | Shape_bty : 'a bty -> ('a, unit) same_shape
  | Shape_pair : 'a bty * ('b, 'c) same_shape -> ('a * 'b, unit * 'c) same_shape

type (_, _) clocked_func =
  | CTYF_node : ('a, 'b) c_node -> ('a, 'b) clocked_func
  | CTYF_prim : ('a, 'b) c_prim -> ('a, 'b) clocked_func

and _ c_expr_desc =
  | CE_const : 'a const -> 'a c_expr_desc
  | CE_ident : 'a typed_var -> 'a c_expr_desc
  | CE_pair : 'a c_expr * 'b c_expr -> ('a * 'b) c_expr_desc
  | CE_app : ('a, 'b) clocked_func * 'a t_patt * clock list -> 'b c_expr_desc
(* we have to include the actual clocks instantiated for verification; this should have the same length as the number of abstract clock variables of the function *)

and 'a c_expr = {
  cexpr_desc : 'a c_expr_desc;
  cexpr_ty : 'a nety;
  cexpr_clock : 'a neclocks_shape;
      (* this makes sure that we have exactly as many clocks as the type, so there is no mismatch in tuples *)
  cexpr_loc : location;
}

and boxed_c_expr = Box_c_expr : 'a c_expr -> boxed_c_expr
and c_equation = CQ_eq : 'a t_ne_patt * 'a c_expr * bool typed_var list -> c_equation

and (_, _) c_fun_desc =
  (* contains the type & clocks of the input, output and temp as well as the number of abstract clock variables (applicable for nodes and prims) *)
  | CF_desc : 'a c_patt * 'b c_ne_patt * 'c c_patt * int -> ('a, 'b) c_fun_desc

and ('a, 'b) c_node = {
  cn_name : Ident.t;
  cn_desc : ('a, 'b) c_fun_desc;
  cn_equs : c_equation list;
  cn_loc : location;
}

and boxed_c_node = Box_c_node : ('a, 'b) c_node -> boxed_c_node
and ('a, 'b) c_prim = { cp_prim : ('a, 'b) typed_prim; cp_desc : ('a, 'b) c_fun_desc }

(* abstract clock for an argument of a fonction *)
(* it can either be an abstract clock var (between 0 and the number of abs clock variables), or a on/on not referring to an argument of the function, here represented by its index in the argument list starting from 0 (it is not a de Bruijn representation! because here it is simpler as we do not allow partial applications, and moreover in Lustre we may refer to arguments appearing later in the list) *)
(* (we cannot ensure that it refers to a boolean argument, nor that indices are valid...) *)
and var_kind = Vinput | Voutput | Vlocal
and clock_arg = CKA_var of abs_clock | CKA_on of clock_arg * bool * var_kind * int

(* patterns are used to include the clock arguments in the function signature *)
and _ c_ne_patt_desc =
  | CPNE_var : 'a typed_var * clock_arg -> 'a c_ne_patt_desc
  | CPNE_cons : 'a typed_var * clock_arg * 'b c_ne_patt -> ('a * 'b) c_ne_patt_desc

and 'a c_ne_patt = {
  cnepatt_desc : 'a c_ne_patt_desc;
  cnepatt_type : 'a nety;
  cnepatt_loc : location;
}

and boxed_c_ne_patt = Box_c_ne_patt : 'a c_ne_patt -> boxed_c_ne_patt
and _ c_patt_desc = CP_patt : 'a c_ne_patt -> 'a c_patt_desc | CP_unit : unit c_patt_desc
and 'a c_patt = { cpatt_desc : 'a c_patt_desc; cpatt_type : 'a ty; cpatt_loc : location }
and boxed_c_patt = Box_c_patt : 'a c_patt -> boxed_c_patt

let rec list_of_cnepatt : type a. a c_ne_patt -> (boxed_typed_var * clock_arg) list =
 fun nep ->
  match nep.cnepatt_desc with
  | CPNE_var (x, ck) -> [ (Box_typed_var x, ck) ]
  | CPNE_cons (x, ck, nep') -> (Box_typed_var x, ck) :: list_of_cnepatt nep'

let list_of_cpatt : type a. a c_patt -> (boxed_typed_var * clock_arg) list =
 fun ne -> match ne.cpatt_desc with CP_unit -> [] | CP_patt nep -> list_of_cnepatt nep
