(* new file: describes normalized lustre AST *)
(* note that unlike clocking, we no longer require that arguments of primitives and functions are variables, just expressions (this allows simplifying much) *)

open Asttypes
open Typed_ast
open Clocked_ast

type (_, _) unop =
  | Unop_not : (bool, bool) unop
  | Unop_neg : (int, int) unop
  | Unop_neg_f : (float, float) unop
  | Unop_int_of_real : (float, int) unop
  | Unop_real_of_int : (int, float) unop

type (_, _, _) binop =
  | Binop_eq : ('a, 'a, bool) binop
  | Binop_neq : ('a, 'a, bool) binop
  | Binop_lt : (int, int, bool) binop
  | Binop_le : (int, int, bool) binop
  | Binop_gt : (int, int, bool) binop
  | Binop_ge : (int, int, bool) binop
  | Binop_lt_f : (float, float, bool) binop
  | Binop_le_f : (float, float, bool) binop
  | Binop_gt_f : (float, float, bool) binop
  | Binop_ge_f : (float, float, bool) binop
  | Binop_add : (int, int, int) binop
  | Binop_sub : (int, int, int) binop
  | Binop_mul : (int, int, int) binop
  | Binop_div : (int, int, int) binop
  | Binop_mod : (int, int, int) binop
  | Binop_add_f : (float, float, float) binop
  | Binop_sub_f : (float, float, float) binop
  | Binop_mul_f : (float, float, float) binop
  | Binop_div_f : (float, float, float) binop
  | Binop_and : (bool, bool, bool) binop
  | Binop_or : (bool, bool, bool) binop
  | Binop_impl : (bool, bool, bool) binop

(* n_expr are stateless expresssions! so for example we can safely compile an if into a ternary even if the C standard indicates that only one of the two terms will be evaluated, even if Lustre says that both operands must be evaluated, because if one of them is e.g. a stateful function call, it will be moved to a new variable *)

type _ n_expr_desc =
  | NE_const : 'a const -> 'a n_expr_desc
  | NE_ident : 'a typed_var -> 'a n_expr_desc
  | NE_unop : ('a, 'b) unop * 'a n_expr -> 'b n_expr_desc
  | NE_binop : ('a, 'b, 'c) binop * 'a n_expr * 'b n_expr -> 'c n_expr_desc
  | NE_if : bool n_expr * 'a n_expr * 'a n_expr -> 'a n_expr_desc
  | NE_when : 'a n_expr * bool * bool typed_var -> 'a n_expr_desc
(* true = when var; false = when not var*)

and 'a n_expr = {
  nexpr_desc : 'a n_expr_desc;
  nexpr_ty : 'a bty;
  nexpr_clock : 'a neclocks_shape;
  nexpr_loc : location;
}

and boxed_n_expr = Box_n_expr : 'a n_expr -> boxed_n_expr

and _ n_cexpr_desc =
  | NCE_expr : 'a n_expr -> 'a n_cexpr_desc
  | NCE_merge : bool typed_var * 'a n_cexpr * 'a n_cexpr -> 'a n_cexpr_desc
(* merge x (true -> ce1) (false -> ce2) *)

and 'a n_cexpr = {
  ncexpr_desc : 'a n_cexpr_desc;
  ncexpr_ty : 'a bty;
  ncexpr_clock : 'a neclocks_shape;
  ncexpr_loc : location;
}

and 'a n_ne_expr_patt =
  | NEXPNEP_exp :
      'a n_expr
      -> 'a n_ne_expr_patt (* naming new constructors gets hard after a while *)
  | NEXPNEP_patt : 'a n_expr * 'b n_ne_expr_patt -> ('a * 'b) n_ne_expr_patt

and 'a n_expr_patt =
  | NEXPP_unit : unit n_expr_patt
  | NEXPP_patt : 'a n_ne_expr_patt -> 'a n_expr_patt

type n_eq =
  | NEQ_ce :
      'a typed_var * 'a n_cexpr * (bool n_expr list * 'a const) Option.t
      -> n_eq (* x = ce, reset with v every ... (the reset is only used after fby scheduling) *)
  | NEQ_fby :
      'a typed_var * 'a const * 'a n_expr * bool n_expr list
      -> n_eq (* x = c fby e reset every ... (after fby scheduling, resets should be empty) *)
  | NEQ_app :
      'b t_ne_patt * ('a, 'b) n_node * 'a n_expr_patt * clock list * bool n_expr list
      -> n_eq
(* x+ = f(e+), along with the instantiated clocks corresponding to the function signature and the reset conditions *)

and ('a, 'b) n_node = {
  nn_name : Ident.t;
  nn_desc : ('a, 'b) c_fun_desc;
  nn_equs : n_eq list;
  nn_loc : location;
}

and boxed_n_node = Box_n_node : ('a, 'b) n_node -> boxed_n_node

type n_file = boxed_n_node list
