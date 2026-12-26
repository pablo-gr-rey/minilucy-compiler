(* expanded ast: before clock calculus, we have to expand function calls to make sure that each function is called only on variables *)
(* this is exactly the same as a typed ast, except for the function calls (but we have to re-define almost everything nonetheless...) *)

open Asttypes
open Typed_ast

type _ e_expr_desc =
  | EE_const : 'a const -> 'a e_expr_desc
  | EE_ident : 'a typed_var -> 'a e_expr_desc
  | EE_pair : 'a e_expr * 'b e_expr -> ('a * 'b) e_expr_desc
  | EE_app : ('a, 'b) e_typed_func * 'a t_patt -> 'b e_expr_desc
(* this last case is the only difference with typed AST: we need function calls to take patterns now *)

and (_, _) e_typed_func =
  | ETYF_node : ('a, 'b) e_node -> ('a, 'b) e_typed_func
  | ETYF_prim : ('a, 'b) typed_prim -> ('a, 'b) e_typed_func

and 'a e_expr = { eexpr_desc : 'a e_expr_desc; eexpr_ty : 'a nety; eexpr_loc : location }
and boxed_e_expr = Box_e_expr : 'a e_expr -> boxed_e_expr

and e_equation =
  | EQ_eq :
      'a t_ne_patt * 'a e_expr * bool typed_var list
      -> e_equation (* the nested reset conditions are moved to every equation *)

and ('a, 'b) e_node = {
  en_name : Ident.t;
  en_desc : ('a, 'b) t_node_desc;
  en_equs : e_equation list;
  en_loc : location;
}

and boxed_e_node = Box_e_node : ('a, 'b) e_node -> boxed_e_node
