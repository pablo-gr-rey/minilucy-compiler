(* expanded ast: before clock calculus, we have to expand function calls to make sure that each function is called only on variables *)
(* thanks to our GADT, this step maintains typing, and cannot fail by construction! otherwise, we would have to include (theorically unreachable) runtime fails, error types, etc *)

(* also thanks to GADT, we cannot write bad code... for example, I had not thought about the case of polymorphic functions, which makes this phase more difficult: since variables must only have base types and not tuples, we have to expand (a, b) = if c then (a1, b1) else (a2, b2) into a = if c then a1 else a2; b = if c then b1 else b2, and likewise for clock primitives *)
(* at first, I started doing it here, and then changed my conventions, so now these steps are done in typing and expansion is very easy *)

open Asttypes
open Typed_ast
open Expanded_ast
open Format

type error =
  | UnexpectedENodeType : Ident.t -> error (* should not happen if the code is not bugged *)

exception Error of location * error

let report fmt = function
  | UnexpectedENodeType id ->
      fprintf fmt
        "internal error in expansion.ml: t_node -> e_node map has incoherent types for node %a"
        Ident.print_full id

let error loc e = raise (Error (loc, e))

let bty_of_const : type a. a const -> a bty = function
  | TC_int _ -> BTY_int
  | TC_bool _ -> BTY_bool
  | TC_real _ -> BTY_real
  | TC_nil_int -> BTY_int
  | TC_nil_bool -> BTY_bool
  | TC_nil_real -> BTY_real

(* when we build a function call, we have to get the e_node from the corresponding t_node *)
(* this map t_node.id -> e_node. the issue is that I do not see how to easily ensure that this map maintain type (e.g. that it maps a ('a, 'b) t_node to a ('a, 'b) e_node) *)
(* (the only way I see without re-implementing stdlib map is to maintain a list of boxed ('a, 'b) t_node * ('a, 'b) e_node) and search linearly for a map; there are some libraries e.g. gmap which provide this feature, but it is essentially maintaining the invariant and asserting false if it is broken, so this is the same as raising errors myself) *)
module IMap = Map.Make (Ident)

(* from a list of locals, list of equations, and expression, and the list of resets condition in the current expression, build an expression with the same type made only of idents, possibly adding new locals and equations *)
(* this preserves typing! *)
let rec convert_expr : type a.
    boxed_t_patt ->
    Ident.t ->
    e_equation list ->
    boxed_e_node IMap.t ->
    bool typed_var list ->
    a t_expr ->
    boxed_t_patt * e_equation list * boxed_e_node IMap.t * a t_ne_patt =
 fun n_locs node_name n_equs node_map resets te ->
  let ty = te.texpr_ty in
  (* build a new var, assign it to the expression, and returns it *)
  let mk_with_var bty expr =
    let n_locs, n_equs, node_map, nee = expand_expr n_locs node_name n_equs node_map resets expr in
    let new_var = (Ident.make_stream "tmp" node_name, bty) in
    let new_eq =
      EQ_eq
        ( {
            tnepatt_desc = TPNE_var new_var;
            tnepatt_type = NTY_bty bty;
            tnepatt_loc = expr.texpr_loc;
          },
          nee,
          resets )
    in
    (Typing.cons_patt new_var n_locs, new_eq :: n_equs, node_map, new_var)
  in
  let mk_nepatt desc = { tnepatt_desc = desc; tnepatt_type = ty; tnepatt_loc = te.texpr_loc } in
  let mk_nepatt_nty desc nty =
    { tnepatt_desc = desc; tnepatt_type = nty; tnepatt_loc = te.texpr_loc }
  in
  match te.texpr_desc with
  | TE_const c ->
      let bty = bty_of_const c in
      let n_locs, n_equs, node_map, n_var = mk_with_var bty te in
      (n_locs, n_equs, node_map, mk_nepatt (TPNE_var n_var))
  | TE_ident var -> (n_locs, n_equs, node_map, mk_nepatt (TPNE_var var)) (* easy! *)
  | TE_pair (te1, te2) ->
      let (NTY_pair (bty, _)) = te.texpr_ty in
      (* type checker knows that the type is necessarily of this form because it has a product type! this avoids useless runtime checks *)
      let n_locs, n_equs, node_map, p1 = convert_expr n_locs node_name n_equs node_map resets te1 in
      (* it is also useful because it means that p1 is necessarily a single var, since it has a bty type *)
      let n_locs, n_equs, node_map, p2 = convert_expr n_locs node_name n_equs node_map resets te2 in
      let var =
        match (p1.tnepatt_desc, p1.tnepatt_type, bty) with
        (* we include the type and bty to help ocaml refute the cases, otherwise it can't do it automatically *)
        | TPNE_var var, _, _ -> var
        | _ -> .
      in
      (n_locs, n_equs, node_map, mk_nepatt (TPNE_cons (var, p2)))
  | TE_app _ | TE_null_app _ ->
      (* we have to build variables corresponding to the return type of the function, add an equation tmp1, ..., tmpk = func(expr) and return the correct pattern *)
      let rec build_patt : type a. a nety -> boxed_t_patt -> a t_ne_patt * boxed_t_patt =
       fun nety n_locs ->
        match nety with
        | NTY_bty bty ->
            let new_var = (Ident.make_stream "tmp" node_name, bty) in
            (mk_nepatt_nty (TPNE_var new_var) (NTY_bty bty), Typing.cons_patt new_var n_locs)
        | NTY_pair (bty, nety) ->
            let new_var = (Ident.make_stream "tmp" node_name, bty) in
            let new_patt, n_locs = build_patt nety n_locs in
            ( mk_nepatt_nty (TPNE_cons (new_var, new_patt)) (NTY_pair (bty, nety)),
              Typing.cons_patt new_var n_locs )
      in
      let n_locs, n_equs, node_map, nee = expand_expr n_locs node_name n_equs node_map resets te in
      let patt, n_locs = build_patt te.texpr_ty n_locs in
      let new_eq = EQ_eq (patt, nee, resets) in
      (n_locs, new_eq :: n_equs, node_map, patt)

(* this preserves typing! *)
and expand_expr : type a.
    boxed_t_patt ->
    Ident.t ->
    e_equation list ->
    boxed_e_node IMap.t ->
    bool typed_var list ->
    a t_expr ->
    boxed_t_patt * e_equation list * boxed_e_node IMap.t * a e_expr =
 fun n_locs node_name n_equs node_map resets te ->
  let ty = te.texpr_ty in
  let mk_expr eed = { eexpr_desc = eed; eexpr_ty = ty; eexpr_loc = te.texpr_loc } in
  let mk eed = (n_locs, n_equs, node_map, mk_expr eed) in
  match te.texpr_desc with
  | TE_const c -> mk (EE_const c)
  | TE_ident id -> mk (EE_ident id)
  | TE_pair (te1, te2) ->
      let n_locs, n_equs, node_map, ee1 = expand_expr n_locs node_name n_equs node_map resets te1 in
      let n_locs, n_equs, node_map, ee2 = expand_expr n_locs node_name n_equs node_map resets te2 in
      (n_locs, n_equs, node_map, mk_expr (EE_pair (ee1, ee2)))
  | TE_app (func, args) ->
      (* this is the core, and the only non-trivial part, of this function) *)
      (* for every argument which is not already a TE_ident, we create a new temporary variable, add an equation setting this variable to the argument and replace it in the list *)
      let n_locs, n_equs, node_map, patt =
        convert_expr n_locs node_name n_equs node_map resets args
      in
      let tpatt =
        {
          tpatt_desc = TP_patt patt;
          tpatt_type = TY_nty patt.tnepatt_type;
          tpatt_loc = patt.tnepatt_loc;
        }
      in
      let node_map, n_func =
        match func with
        | TYF_prim prim -> (node_map, ETYF_prim prim)
        | TYF_node node ->
            let node_map, enode = get_enode node_map node in
            (node_map, ETYF_node enode)
      in
      (n_locs, n_equs, node_map, mk_expr (EE_app (n_func, tpatt)))
  | TE_null_app node ->
      let node_map, enode = get_enode node_map node in
      let tpatt = { tpatt_desc = TP_unit; tpatt_type = TY_unit; tpatt_loc = te.texpr_loc } in
      (n_locs, n_equs, node_map, mk_expr (EE_app (ETYF_node enode, tpatt)))

(* we are essentially memoizing the nodes we have already constructed. note that currently, at typing phase, all nodes must refer to previously typed node, so when we look up a node it should already exist. but in the future, it might be interesting to allow calls to nodes defined further down, as long as there is no cycle. *)
and get_enode : type a b.
    boxed_e_node IMap.t -> (a, b) t_node -> boxed_e_node IMap.t * (a, b) e_node =
 fun node_map node ->
  match IMap.find_opt node.tn_name node_map with
  | None ->
      let node_map, enode = expand_node node_map node in
      (IMap.add node.tn_name (Box_e_node enode) node_map, enode)
  | Some (Box_e_node enode) -> (
      (* by construction, these nodes have the same type, but I'm not sure how to maintain this invariant in node_map *)
      let (TN_desc (t_in, t_out, _)) = node.tn_desc in
      let (TN_desc (e_in, e_out, _)) = enode.en_desc in
      match
        (eq_ty t_in.tpatt_type e_in.tpatt_type, eq_nety t_out.tnepatt_type e_out.tnepatt_type)
      with
      | Some Refl, Some Refl -> (node_map, enode)
      | _ -> error dummy_loc (UnexpectedENodeType node.tn_name))
(* should not happen *)

and expand_eq n_locs node_name n_equs node_map resets = function
  | TQ_eq (patt, expr) ->
      let n_locs, n_equs, node_map, ee = expand_expr n_locs node_name n_equs node_map resets expr in
      (n_locs, EQ_eq (patt, ee, resets) :: n_equs, node_map)
  | TQ_reset (eq_list, cond) ->
      let n_locs, n_equs, node_map, nep =
        convert_expr n_locs node_name n_equs node_map resets cond
      in
      let n_var = match nep.tnepatt_desc with TPNE_var v -> v | _ -> . in
      List.fold_right
        (fun eq (n_locs, n_equs, node_map) ->
          expand_eq n_locs node_name n_equs node_map (n_var :: resets) eq)
        eq_list (n_locs, n_equs, node_map)

(* this preserves typing! *)
and expand_node : type a b.
    boxed_e_node IMap.t -> (a, b) t_node -> boxed_e_node IMap.t * (a, b) e_node =
 fun node_map node ->
  let (TN_desc (input, output, locs)) = node.tn_desc in
  let Box_t_patt n_locs, n_equs, node_map =
    List.fold_left
      (fun (n_locs, n_equs, node_map) eq -> expand_eq n_locs node.tn_name n_equs node_map [] eq)
      (Box_t_patt locs, [], node_map) node.tn_equs
  in
  ( node_map,
    {
      en_name = node.tn_name;
      en_desc = TN_desc (input, output, n_locs);
      en_equs = List.rev n_equs;
      en_loc = node.tn_loc;
    } )

let expand_nodes node_list =
  let _, node_list =
    List.fold_left
      (fun (node_map, node_list) (Box_t_node node) ->
        let node_map, enode = get_enode node_map node in
        (node_map, Box_e_node enode :: node_list))
      (IMap.empty, []) node_list
  in
  List.rev node_list
