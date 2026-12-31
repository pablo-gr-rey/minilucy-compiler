open Asttypes
open Typed_ast
open Norm_ast
open Clocked_ast

type var_type = Vinput | Voutput | Vlocal | Vstate | Vclock

module TVSet = Set.Make (struct
  type t = boxed_typed_var

  let compare (Box_typed_var (id1, _)) (Box_typed_var (id2, _)) = compare id1 id2
end)

(* here, variables can be either local or state *)

(* a node instance is defined by its name and its original node*)
type ('a, 'b) oc_node_inst = Ident.t * ('a, 'b) n_node
and boxed_oc_node_inst = Box_oc_node_inst : ('a, 'b) oc_node_inst -> boxed_oc_node_inst

type _ oc_expr =
  | OCE_const : 'a const -> 'a oc_expr
  | OCE_var : 'a typed_var -> 'a oc_expr (* local or state variable x *)
  | OCE_unop : ('a, 'b) unop * 'a oc_expr -> 'b oc_expr
  | OCE_binop : ('a, 'b, 'c) binop * 'a oc_expr * 'b oc_expr -> 'c oc_expr
  | OCE_if : bool oc_expr * 'a oc_expr * 'a oc_expr -> 'a oc_expr

and boxed_oc_expr = Box_oc_expr : 'a oc_expr -> boxed_oc_expr

and oc_stmt =
  | OCS_assign : 'a typed_var * 'a oc_expr -> oc_stmt (* assignment of a local or state variable *)
  | OCS_reset : ('a, 'b) oc_node_inst -> oc_stmt (* o.reset() *)
  | OCS_step :
      'b t_ne_patt * ('a, 'b) oc_node_inst * 'a oc_expr_patt * bool oc_expr list
      -> oc_stmt (* (x_1, ..., x_k) = o.step(e_1, ..., e_l, ck_1, ..., ck_m) *)
  | OCS_case of bool oc_expr * oc_stmt list * oc_stmt list (* if (x) {s_1} else {s_2} *)

and 'a oc_ne_expr_patt =
  | OCEXPNEP_exp : 'a oc_expr -> 'a oc_ne_expr_patt
  | OCEXPNEP_patt : 'a oc_expr * 'b oc_ne_expr_patt -> ('a * 'b) oc_ne_expr_patt

and 'a oc_expr_patt =
  | OCEXPP_unit : unit oc_expr_patt
  | OCEXPP_patt : 'a oc_ne_expr_patt -> 'a oc_expr_patt

(* similar to c_ne_patt and c_patt, but with clocks instead of clock arguments (which are easier to use) *)
and 'a oc_ne_c_patt =
  | OCCNEP_var : 'a typed_var * clock -> 'a oc_ne_c_patt
  | OCCNEP_cons : 'a typed_var * clock * 'b oc_ne_c_patt -> ('a * 'b) oc_ne_c_patt

and 'a oc_c_patt = OCCP_unit : unit oc_c_patt | OCCP_patt : 'a oc_ne_c_patt -> 'a oc_c_patt

and ('a, 'b) oc_definition = {
  ocd_name : Ident.t; (* f *)
  ocd_mem : TVSet.t; (* m *)
  ocd_insts : boxed_oc_node_inst list; (* j: list of (o: f) *)
  ocd_reset : oc_stmt list; (* reset() = S *)
  ocd_input : 'a oc_c_patt; (* input signature *)
  ocd_output : 'b oc_ne_c_patt; (* output signature *)
  ocd_vars : TVSet.t; (* local variables *)
  ocd_vars_type : var_type VMap.t;
      (* for each temp variable, whether it is an input, output, state or temp var (redundant but useful) *)
  ocd_is_single_clock : bool; (* whether the function has only one abstract clock variable *)
  ocd_abs_clocks : bool typed_var array; (* list of clock arguments *)
  ocd_stmts : oc_stmt list; (* step(input) returns (output) = var (vars) in S *)
}

and boxed_oc_definition = Box_oc_definition : ('a, 'b) oc_definition -> boxed_oc_definition

and oc_context = {
  occ_mem : TVSet.t;
  occ_init : oc_stmt list;
  occ_insts : boxed_oc_node_inst list;
  occ_vars : TVSet.t;
  occ_stmts : oc_stmt list;
  occ_vars_type : (var_type * clock) VMap.t;
  occ_is_single_clock : bool; (* whether the function has only one abstract clock variable *)
  occ_abs_clocks : bool typed_var array;
  occ_node_name : Ident.t;
}
