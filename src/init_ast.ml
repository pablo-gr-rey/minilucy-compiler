open Asttypes
open Typed_ast

(* we follow the same approach as Colaço, Jean-Louis, and Marc Pouzet. "Type-based Initialization Analysis of a Synchronous Data-flow Language." Electronic Notes in Theoretical Computer Science 65.5 (2002): 65-78. *)
(* we consider initialization analysis as a type inference system, where the type of an expression is either defined at all instants (0) or defined at all instants except (possibly) the first (1) *)
(* then, we have subtyping : 0 <= 1, and the rules follow simply (i.e. + : ∀δ, δ * δ -> δ. in particular, thanks to subtyping, we have e.g. + : 0 * 0 -> 1 or 0 * 1 -> 1 but not 0 * 1 -> 0. the constraints only come from pre : 0 -> 1). *)
(* as explained in the article, this might reject some valid programs, but it seems to work well in practice *)
(* if there is a main node, we also check that all outputs are initialized *)

(* like clocking, I did not try to fully use GADT for this because constraints seem very complex (ensuring that a function call respect the constraints of an arbitrary signature is beyong my will to use GADT); I only make sure that an init type has the same length as the underlying type *)

type init = IN_init | IN_notinit | IN_var of int

(* the type is solely to make sure that a init list has the same shape as the associated type: a tuple of size 3 has a (unit * (unit * unit)) init *)
and 'a neinits =
  | NEI_in : init -> unit neinits
  | NEI_pair : init * 'a neinits -> (unit * 'a) neinits

(* type of an init of the same shape as 'a, i.e. it can relate int * (bool * bool) to unit * (unit * unit) *)
and 'a neinits_shape = NEI_shape : 'b neinits * ('a, 'b) same_shape -> 'a neinits_shape

(* relation guaranteeing that an init list and a nety/nepatt have the same shape *)
and (_, _) same_shape =
  | Shape_bty : 'a bty -> ('a, unit) same_shape
  | Shape_pair : 'a bty * ('b, 'c) same_shape -> ('a * 'b, unit * 'c) same_shape

type (_, _) init_func =
  | ITYF_node : ('a, 'b) i_node -> ('a, 'b) init_func
  | ITYF_prim : ('a, 'b) i_prim -> ('a, 'b) init_func

and _ i_expr_desc =
  | IE_const : 'a const -> 'a i_expr_desc
  | IE_ident : 'a typed_var -> 'a i_expr_desc
  | IE_pair : 'a i_expr * 'b i_expr -> ('a * 'b) i_expr_desc
  | IE_app : ('a, 'b) init_func * 'a i_expr * init list -> 'b i_expr_desc
  | IE_null_app : (unit, 'b) init_func * init list -> 'b i_expr_desc
(* we have to include the actual init instantiated for verification; this should have the same length as the number of abstract init variables of the function *)

and 'a i_expr = {
  iexpr_desc : 'a i_expr_desc;
  iexpr_ty : 'a nety;
  iexpr_init : 'a neinits_shape;
      (* this makes sure that we have exactly as many inits as the type, so there is no mismatch in tuples *)
  iexpr_loc : location;
}

and boxed_i_expr = Box_i_expr : 'a i_expr -> boxed_i_expr

and i_equation =
  | IQ_eq : 'a t_ne_patt * 'a i_expr -> i_equation
  | IQ_reset : i_equation list * bool i_expr -> i_equation

and (_, _) i_fun_desc =
  (* contains the type & init of the input, output and temp as well as the number of abstract init variables and the contrainsts list (applicable for nodes and prims) (a constraint is a pair (i, j) meaning that δ_i <= δ_j) *)
  | IF_desc : 'a i_patt * 'b i_ne_patt * 'c i_patt * int * (int * int) list -> ('a, 'b) i_fun_desc

and ('a, 'b) i_node = {
  in_name : Ident.t;
  in_desc : ('a, 'b) i_fun_desc;
  in_equs : i_equation list;
  in_loc : location;
}

and boxed_i_node = Box_i_node : ('a, 'b) i_node -> boxed_i_node
and ('a, 'b) i_prim = { ip_prim : ('a, 'b) typed_prim; ip_desc : ('a, 'b) i_fun_desc }

(* patterns are used to include the init arguments in the function signature *)
and _ i_ne_patt_desc =
  | IPNE_var : 'a typed_var * init -> 'a i_ne_patt_desc
  | IPNE_cons : 'a typed_var * init * 'b i_ne_patt -> ('a * 'b) i_ne_patt_desc

and 'a i_ne_patt = {
  inepatt_desc : 'a i_ne_patt_desc;
  inepatt_type : 'a nety;
  inepatt_loc : location;
}

and boxed_i_ne_patt = Box_i_ne_patt : 'a i_ne_patt -> boxed_i_ne_patt
and _ i_patt_desc = IP_patt : 'a i_ne_patt -> 'a i_patt_desc | IP_unit : unit i_patt_desc
and 'a i_patt = { ipatt_desc : 'a i_patt_desc; ipatt_type : 'a ty; ipatt_loc : location }
and boxed_i_patt = Box_i_patt : 'a i_patt -> boxed_i_patt
