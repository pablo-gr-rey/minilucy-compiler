(* expanded ast: before clock calculus, we have to expand function calls to make sure that each function is called only on variables *)
(* thanks to our GADT, this step cannot fail by construction! otherwise, we would have to include (theorically unreachable) runtime fails, error types, etc *)

(* also thanks to GADT, we cannot write bad code... for example, I had not thought about the case of polymorphic functions, which makes this phase more difficult: since variables must only have base types and not tuples, we have to expand (a, b) = if c then (a1, b1) else (a2, b2) into a = if c then a1 else a2; b = if c then b1 else b2, and likewise for clock primitives *)
(* for equality, we have to expand (a1, b1) = (a2, b2) into a1 = a2 and b1 = b2, and likewise for neq! *)
(* the other option is to introduce tuples variable, but this looks like a big change since there are only a few polymorphic primitives *)

open Asttypes
open Typing
open Typed_ast
open Expanded_ast

(* the easiest way I've found is to first build from an expression an equivalent expression made of vars, with a possibly nested structure (unlike a patt) *)
(* then, this makes it simpler to handle nodes and prims *)
type _ gen_patt =
  | EP_pair : 'a gen_patt * 'b gen_patt -> ('a * 'b) gen_patt
  | EP_var : 'a typed_var -> 'a gen_patt
  | EP_unit : unit gen_patt

(* from a list of locals, list of equations, and expression, build an expression with the same type made only of idents, possibly adding new locals and equations *)
let rec convert_expr : type a.
    boxed_t_patt -> e_equation list -> a t_expr -> boxed_t_patt * e_equation list * a gen_patt =
 fun locs equs te ->
  let ty = te.texpr_ty in
  (* build a new var, assign it to the expression, and returns it *)
  let mk_with_var bty expr =
    let n_locs, n_equs, nee = expand_expr locs equs expr in
    let new_var = (Ident.make_temp Ident.Stream, bty) in
    let new_eq =
      EQ_eq
        ( {
            tnepatt_desc = TPNE_var new_var;
            tnepatt_type = NTY_bty bty;
            tnepatt_loc = expr.texpr_loc;
          },
          nee )
    in
    (cons_patt new_var n_locs, new_eq :: n_equs, new_var)
  in
  match te.texpr_desc with
  | TE_unit -> (locs, equs, EP_unit)
  | TE_const c ->
      let (TY_nty (NTY_bty bty)) = ty in  (* here, the type checker knows that ty must be a bty since it the type of TE_const c! *)
      let n_locs, n_equs, n_var = mk_with_var bty te in
      (n_locs, n_equs, EP_var n_var)
  | TE_ident var -> (locs, equs, EP_var var)  (* yay! *)
  | TE_pair (te1, te2) ->
      let n_locs, n_equs, p1 = convert_expr locs equs te1 in
      let n_locs, n_equs, p2 = convert_expr n_locs n_equs te2 in
      n_locs, n_equs, EP_pair (p1, p2)
  | TE_app (func, expr) ->
      (* we have to build variables corresponding to the return type of the function, add an equation tmp1, ..., tmpk = func(expr) and return the correct pattern *)
      let rec build_var : type a. a t_ne_patt

and expand_expr : type a.
    boxed_t_patt -> e_equation list -> a t_expr -> boxed_t_patt * e_equation list * a e_expr =
 fun locs equs te ->
  let ty = te.texpr_ty in
  let mk_expr eed = { eexpr_desc = eed; eexpr_ty = ty; eexpr_loc = te.texpr_loc } in
  let mk eed = (locs, equs, mk_expr eed) in
  match te.texpr_desc with
  | TE_unit -> mk EE_unit
  | TE_const c -> mk (EE_const c)
  | TE_ident id -> mk (EE_ident id)
  | TE_pair (te1, te2) ->
      let locs, equs, ee1 = expand_expr locs equs te1 in
      let locs, equs, ee2 = expand_expr locs equs te2 in
      (locs, equs, mk_expr (EE_pair (ee1, ee2)))
  | TE_app (func, args) ->
      (* this is the core (and the only non-trivial part of this function) *)
      (* for every argument which is not already a TE_ident, we create a new temporary variable, add an equation setting this variable to the argument and replace it in the list *)

      (* this takes a bty argument; if it is not an ident, then creates a new var, a new equation setting this temp var and returns the temp var *)
      let handle_bty_arg : type a.
          boxed_t_patt ->
          e_equation list ->
          a t_expr ->
          a bty ->
          boxed_t_patt * e_equation list * a typed_var =
       fun locs equs te bty ->
        let loc = te.texpr_loc in
        match te.texpr_desc with
        | TE_ident var -> (locs, equs, var)
        | _ ->
            let n_locs, n_equs, nee = expand_expr locs equs te in
            let new_var = (Ident.make_temp Ident.Stream, bty) in
            let new_eq =
              EQ_eq
                ( { tnepatt_desc = TPNE_var new_var; tnepatt_type = NTY_bty bty; tnepatt_loc = loc },
                  nee )
            in
            (cons_patt new_var n_locs, new_eq :: n_equs, new_var)
      in

      begin match func with
      | TYF_node e_node ->
          (* nodes are easy because their input is a pattern, so there is no complex expansion needed (all arguments have base types) *)

          (* from an expression which has a pattern type, return an equivalent expression as a pattern (transforming it into a list of equivalent variables) *)
          let rec handle_ne_patt : type a.
              boxed_t_patt ->
              e_equation list ->
              a t_expr ->
              a t_ne_patt ->
              boxed_t_patt * e_equation list * a t_ne_patt =
           fun locs equs te patt_ty ->
            match patt_ty.tnepatt_desc with
            | TPNE_var var ->
                (* if the pattern is a single bty, it means that we only have one argument, so we can use our aux function *)
                (* this does not mean that the argument te is a var, just that it has a base type *)
                let bty = snd var in
                let n_locs, n_equs, n_var = handle_bty_arg locs equs te bty in
                ( n_locs,
                  n_equs,
                  {
                    tnepatt_desc = TPNE_var n_var;
                    tnepatt_type = NTY_bty bty;
                    tnepatt_loc = te.texpr_loc;
                  } )
            | TPNE_cons (var, spatt) -> (
                (* otherwise, there are at least two arguments *)
                (* either te is a function call which returns a pair type, or a pair of two arguments *)
                let bty = snd var in
                match te.texpr_desc with
                | TE_pair (arg1, rest) ->
                    (* here, thanks to the GADT magic, we know that arg1 has type bty, and that rest has the same type as spatt! so we can type the first argument as before, and the rest by a recursive call. OCaml is very smart *)
                    let n_locs, n_equs, n_var = handle_bty_arg locs equs arg1 bty in
                    let n_locs, n_equs, n_patt = handle_ne_patt n_locs n_equs rest spatt in
                    ( n_locs,
                      n_equs,
                      {
                        tnepatt_desc = TPNE_cons (n_var, n_patt);
                        tnepatt_type = NTY_pair (NTY_bty bty, n_patt.tnepatt_type);
                        tnepatt_loc = te.texpr_loc;
                      } )
                | _ -> ())
          in
          ()
      | TYF_prim _ -> failwith "bruuh"
      end

let expand_eq locs equs (TQ_eq (patt, expr)) : boxed_t_patt * e_equation list =
  let nvars, ee = expand_expr locs expr in
  (nvars, EQ_eq (patt, ee))

let expand_node : type a b. (a, b) t_node -> (a, b) e_node =
 fun node ->
  let (TN_desc (input, local, locs)) = node.tn_desc in
  let new_equs, new_vars =
    List.fold_left
      (fun (equs, vs) eq ->
        let new_vars, neq = expand_eq vs eq in
        (neq :: equs, new_vars))
      ([], Box_t_patt locs) node.tn_equs
  in
  ()
