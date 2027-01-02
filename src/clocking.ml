(* clock inference *)
(* we use Hindley-Milner's J algorithm, specialized to the clock variables (see below) *)

open Asttypes
open Typed_ast
open Expanded_ast
open Clocked_ast
open Typed_ast_printer
open Format

type error =
  | IncoherentSignature of string
  | ClockUnificationError of clock * clock
  | CyclicClock of abs_clock * clock
  | UnexpectedCNodeType of Ident.t
  | LocalVarEscape of Ident.t * Ident.t
  | OutputVarEscape of Ident.t * Ident.t
  | ArbitraryClock of Ident.t
  | TestFailure of Ident.t * string
  | Other of string

exception Error of location * error

let print_clock_var fmt var =
  let alphabet = "αβγδεζηθικλμνξοπρστυφχψω" in
  if var < 0 then eprintf "ERROR in printer: negative clock var!"
    (* we should not raise an error as this function is itself used to report errors *)
  else
    let print_num fmt () = if var >= 24 then fprintf fmt "%d" (var / 24) in
    (* greek letter take 2 bytes, so we have to take chunks of 2 consecutive chars *)
    fprintf fmt "%s%a" (String.sub alphabet (var mod 24 * 2) 2) print_num ()

let rec print_clock fmt = function
  | CK_var abs -> print_clock_var fmt abs
  | CK_on (ck', b, (id, _)) ->
      fprintf fmt "%a on %s%a" print_clock ck' (if b then "" else "not ") Ident.print_full id

let rec print_clock_arg fmt = function
  | CKA_var abs -> print_clock_var fmt abs
  | CKA_on (ck', b, _, id) ->
      fprintf fmt "%a on %s%d" print_clock_arg ck' (if b then "" else "not ") id

let report fmt = function
  | IncoherentSignature str ->
      fprintf fmt "internal error in clock inference: incoherent clock vs. type signature: %s" str
  | ClockUnificationError (ck1, ck2) ->
      fprintf fmt "clock inference error: cannot unify clocks %a with %a" print_clock ck1
        print_clock ck2
  | CyclicClock (abs, ck) ->
      fprintf fmt "clock inference error: cyclic clock detected: %a already appears in clock %a"
        print_clock_var abs print_clock ck
  | UnexpectedCNodeType id ->
      fprintf fmt
        "internal error in clock inference: e_node -> c_node map has incoherent types for node %a"
        Ident.print_full id
  | LocalVarEscape (vname, oname) ->
      fprintf fmt
        "return clock of variable %a depends on local variable %a (which would escape its scope)"
        Ident.print_full vname Ident.print_full oname
  | OutputVarEscape (vname, oname) ->
      fprintf fmt
        "return clock of variable %a depends on output variable %a (existential clocks are not yet \
         supported)"
        Ident.print_full vname Ident.print_full oname
  | ArbitraryClock id ->
      fprintf fmt
        "at least one clock in node %a is independent of the input & output variables, and could \
         be instantiated arbitrarily by any caller. this likely means that some temporary \
         variables do not interact with the input & output variables"
        Ident.print_full id
  | TestFailure (id, str) ->
      fprintf fmt "internal well-clockedness test failed for node %a: %s" Ident.print_full id str
  | Other s -> fprintf fmt "internal error in clock inference: %s" s

let error loc e = raise (Error (loc, e))

module IMap = Map.Make (Int)

(* environment for the clock variables *)
(* operations are in-place *)
module VarEnv = struct
  type t = clock option array ref * int ref
  (* array mapping abstract variables to their representative and the number of actual vars (the array might be bigger) *)
  (* we have to use ref because the size might grow *)

  let empty () : t = (ref (Array.make 16 None), ref 0)

  let new_var ((arr, n) : t) : abs_clock =
    if !n = Array.length !arr then
      arr := Array.init (2 * !n) (fun i -> if i < !n then !arr.(i) else None);
    incr n;
    !n - 1

  (* find the representative of a clock *)
  let rec find_repr ((arr, n) : t) = function
    | CK_var var as ck ->
        begin match !arr.(var) with
        | None -> ck
        | Some (CK_var v) ->
            let repr = find_repr (arr, n) (CK_var v) in
            !arr.(var) <- Some repr;
            repr
        | Some ck' -> ck'
        end
    | ck -> ck

  (* fully resolve a clock, using only entirely generalized clock variables *)
  let rec resolve ((arr, n) : t) = function
    | CK_var var as ck ->
        begin match !arr.(var) with
        | None -> ck
        | Some _ ->
            let repr = find_repr (arr, n) ck in
            resolve (arr, n) repr
        end
    | CK_on (ck', b, var) ->
        let res_ck' = resolve (arr, n) ck' in
        CK_on (res_ck', b, var)

  (* fully resolve a clock, and re-map the generalized clock variables *)
  let rec resolve_map ((arr, n) : t) gen_v_map loc = function
    | CK_var var as ck ->
        begin match !arr.(var) with
        | None ->
            begin match IMap.find_opt var gen_v_map with
            | None -> error loc (Other "cannot resolve_map: variable not present in gen_v_map")
            | Some true_var -> CK_var true_var
            end
        | Some _ ->
            let repr = find_repr (arr, n) ck in
            resolve_map (arr, n) gen_v_map loc repr
        end
    | CK_on (ck', b, var) ->
        let res_ck' = resolve_map (arr, n) gen_v_map loc ck' in
        CK_on (res_ck', b, var)

  (* raises an error if the variable is present in the clock *)
  (* otherwise, we might build cyclic clocks during unification *)
  (* assumes that var is generalized (ie. arr.(var) = None) *)
  let rec occurs_check env loc var ck =
    match find_repr env ck with
    | CK_var v -> if v = var then error loc (CyclicClock (var, ck))
    | CK_on (ck', _, _) -> occurs_check env loc var ck'

  (* unify two clocks *)
  let rec unify ((arr, n) : t) loc ck1 ck2 =
    let r1 = find_repr (arr, n) ck1 in
    let r2 = find_repr (arr, n) ck2 in
    match (r1, r2) with
    | CK_on (ck1', b1, v1), CK_on (ck2', b2, v2) when b1 = b2 && v1 = v2 ->
        (* both the kind (either on or on not) and the variables have to match exactly *)
        (* I don't try to do boolean equivalence beyond equality of the variables *)
        unify (arr, n) loc ck1' ck2'
    | CK_var v1, CK_var v2 when v1 = v2 -> () (* nothing to do here *)
    | CK_var var, ck ->
        occurs_check (arr, n) loc var ck;
        !arr.(var) <- Some ck
    | ck, CK_var var ->
        occurs_check (arr, n) loc var ck;
        !arr.(var) <- Some ck
        (* we can't match on both cases at the same time because they have different types, even if the code is the same *)
    | _ -> error loc (ClockUnificationError (resolve (arr, n) r1, resolve (arr, n) r2))

  (* compute all the generalized vars (e.g. those which are not unified with anyone); if there are k such variables α_0, ..., α_k, return a map mapping α_i to i and k *)
  let find_gen_vars ((arr, n) : t) =
    let rec add_var i map count =
      if i < !n then
        begin if !arr.(i) = None then add_var (i + 1) (IMap.add i count map) (count + 1)
        else add_var (i + 1) map count
        end
      else (map, count)
    in
    add_var 0 IMap.empty 0

  (* returns the final form (e.g. arg_clock) of a clock, given a map from gen. var to [0, n_gen_vars-1] and a map from Ident to argument index *)
  (* when we are building the signature of a node, we must not let local & output escapes *)
  let rec resolve_final ((arr, n) : t) gen_v_map arg_map v_name loc forbid_escape = function
    | CK_var var as ck ->
        begin match !arr.(var) with
        | None ->
            begin match IMap.find_opt var gen_v_map with
            | None ->
                error loc
                  (Other "cannot resolve clock into arg_clock: variable not present in gen_v_map")
            | Some true_var -> CKA_var true_var
            end
        | Some _ ->
            let repr = find_repr (arr, n) ck in
            resolve_final (arr, n) gen_v_map arg_map v_name loc forbid_escape repr
        end
    | CK_on (ck', b, (id, _)) ->
        let res_ck' = resolve_final (arr, n) gen_v_map arg_map v_name loc forbid_escape ck' in
        let iArg, io =
          match VMap.find_opt id arg_map with
          | Some v -> v
          | None ->
              error loc
                (Other
                   ("cannot resolve clock into arg_clock: ident not present in arg_map " ^ id.name))
        in
        (if forbid_escape then
           match io with
           | Vlocal -> error loc (LocalVarEscape (v_name, id))
           | Voutput -> error loc (OutputVarEscape (v_name, id))
           | _ -> ());
        CKA_on (res_ck', b, io, iArg)
end

let rec nth_cnepatt : type a. int -> a c_ne_patt -> location -> boxed_typed_var =
 fun n patt loc ->
  match (n, patt.cnepatt_desc) with
  | 0, CPNE_var (v, _) -> Box_typed_var v
  | 0, CPNE_cons (v, _, _) -> Box_typed_var v
  | m, CPNE_cons (_, _, npatt) -> nth_cnepatt (m - 1) npatt loc
  | _ -> error loc (IncoherentSignature "internal error in nth_cnepatt: invalid argument index")

let nth_cpatt : type a. int -> a c_patt -> location -> boxed_typed_var =
 fun n patt loc ->
  match patt.cpatt_desc with
  | CP_unit -> error loc (IncoherentSignature "internal error: nth_patt with unit pattern")
  | CP_patt nep -> nth_cnepatt n nep loc

let rec nth_tnepatt : type a. int -> a t_ne_patt -> location -> boxed_typed_var =
 fun n patt loc ->
  match (n, patt.tnepatt_desc) with
  | 0, TPNE_var v -> Box_typed_var v
  | 0, TPNE_cons (v, _) -> Box_typed_var v
  | m, TPNE_cons (_, npatt) -> nth_tnepatt (m - 1) npatt loc
  | _ -> error loc (IncoherentSignature "internal error in nth_tnepatt: invalid argument index")

let nth_tpatt : type a. int -> a t_patt -> location -> boxed_typed_var =
 fun n patt loc ->
  match patt.tpatt_desc with
  | TP_unit ->
      error loc (IncoherentSignature "internal error in nth_tpatt: nth_patt with unit pattern")
  | TP_patt nep -> nth_tnepatt n nep loc

let find_var id vars_ck loc =
  match VMap.find_opt id vars_ck with
  | None -> error loc (Other "cannot find var in vars_ck")
  | Some abs -> CK_var abs

let build_prim_desc : type a b. (a, b) typed_prim -> a nety -> b nety -> location -> (a, b) c_prim =
 fun prim nty_in nty_out loc ->
  (* aux function to build the return spec for clock primitives *)
  let mk input output =
    let input_patt =
      {
        cpatt_desc = CP_patt { cnepatt_desc = input; cnepatt_type = nty_in; cnepatt_loc = loc };
        cpatt_type = TY_nty nty_in;
        cpatt_loc = loc;
      }
    in
    let output_patt = { cnepatt_desc = output; cnepatt_type = nty_out; cnepatt_loc = loc } in
    let temp_patt = { cpatt_desc = CP_unit; cpatt_type = TY_unit; cpatt_loc = loc } in
    { cp_prim = prim; cp_desc = CF_desc (input_patt, output_patt, temp_patt, 1) }
  in

  (* we need to name the variables in the signature, since this is the same type as nodes *)
  let dummy_node = Ident.make_node ("__internal_dummy_node_" ^ Typed_ast_printer.prim_name prim) in
  let vbool = (Ident.make_stream "DUMMY_bool" dummy_node, BTY_bool) in
  let vint = (Ident.make_stream "DUMMY_int" dummy_node, BTY_int) in
  let vreal = (Ident.make_stream "DUMMY_real" dummy_node, BTY_real) in
  let getv : type a. a bty -> a typed_var = function
    | BTY_bool -> vbool
    | BTY_int -> vint
    | BTY_real -> vreal
  in

  (* for simple primitives (not clock-related), we can automatically build the annotation depending on the nety with all arguments / output on the same clock variable *)
  (* this can even handle polymorphic primitives such as eq :) *)
  (* e.g. for TYP_not, this builds mk (CPNE_var (vbool, CKA_var 0)) (CPNE_var (vbool, CKA_var 0)) 1 *)
  let build_op_annotation () =
    let rec build_cpatt : type a. a nety -> a c_ne_patt =
     fun nty ->
      let desc =
        match nty with
        | NTY_bty bty -> CPNE_var (getv bty, CKA_var 0)
        | NTY_pair (bty, nty') ->
            let rest = build_cpatt nty' in
            CPNE_cons (getv bty, CKA_var 0, rest)
      in
      { cnepatt_desc = desc; cnepatt_type = nty; cnepatt_loc = loc }
    in
    let input_patt =
      { cpatt_desc = CP_patt (build_cpatt nty_in); cpatt_type = TY_nty nty_in; cpatt_loc = loc }
    in
    let output_patt = build_cpatt nty_out in
    let temp_patt = { cpatt_desc = CP_unit; cpatt_type = TY_unit; cpatt_loc = loc } in
    { cp_prim = prim; cp_desc = CF_desc (input_patt, output_patt, temp_patt, 1) }
  in

  match prim with
  (* all of these have signature ∀α, α -> α or ∀α, α * α -> α or ∀α, α * α * α -> α *)
  (* so we can build it automatically *)
  | TYP_not | TYP_neg | TYP_neg_f | TYP_eq | TYP_neq | TYP_lt | TYP_le | TYP_gt | TYP_ge | TYP_lt_f
  | TYP_le_f | TYP_gt_f | TYP_ge_f | TYP_add | TYP_sub | TYP_mul | TYP_div | TYP_mod | TYP_add_f
  | TYP_sub_f | TYP_mul_f | TYP_div_f | TYP_and | TYP_or | TYP_impl | TYP_if | TYP_int_of_real
  | TYP_real_of_int | TYP_arrow | TYP_fby | TYP_pre _ ->
      build_op_annotation ()
  | TYP_when (b, bty) ->
      (* ∀α, α * α -> α on [not] 0*)
      let subpatt =
        {
          cnepatt_desc = CPNE_var (getv bty, CKA_var 0);
          cnepatt_type = NTY_bty bty;
          cnepatt_loc = loc;
        }
      in
      mk
        (CPNE_cons (getv BTY_bool, CKA_var 0, subpatt))
        (CPNE_var (getv bty, CKA_on (CKA_var 0, b, Vinput, 0)))
  | TYP_merge ->
      (* ∀α, α * α on 0 * α on not 0 -> α *)
      let (NTY_pair (_, NTY_pair (bty, _))) = nty_in in
      let subsubpatt =
        (* α on not 0 *)
        {
          cnepatt_desc = CPNE_var (getv bty, CKA_on (CKA_var 0, false, Vinput, 0));
          cnepatt_type = NTY_bty bty;
          cnepatt_loc = loc;
        }
      in
      let subpatt =
        (* α on 0 * α on not 0 *)
        {
          cnepatt_desc = CPNE_cons (getv bty, CKA_on (CKA_var 0, true, Vinput, 0), subsubpatt);
          cnepatt_type = NTY_pair (bty, NTY_bty bty);
          cnepatt_loc = loc;
        }
      in
      mk (CPNE_cons (getv BTY_bool, CKA_var 0, subpatt)) (CPNE_var (getv bty, CKA_var 0))

let rec clock_expr : type a.
    boxed_c_node VMap.t ->
    VarEnv.t ->
    abs_clock VMap.t ->
    a e_expr ->
    boxed_c_node VMap.t * a c_expr =
 fun node_map env vars_ck expr ->
  let mk desc ck proof =
    {
      cexpr_desc = desc;
      cexpr_ty = expr.eexpr_ty;
      cexpr_clock = NEC_shape (ck, proof);
      cexpr_loc = expr.eexpr_loc;
    }
  in
  let loc = expr.eexpr_loc in
  let error_ = error loc in

  (* for a function of signature ∀ α_1 ... α_k, cl_1 * ... * cl_n -> cl'_1 * ... * cl_m, called with the given patt (e.g. list of arguments since we deal with expanded expressions),
  where cl are clock_arg, introduce fresh variables corresponding to the α_i, instanciate the clocks with the real α_i and replacing the arguments with the actual arguments (using the fact that we only call functions on idents), and unify each argument's clock with the corresponding clock *)
  let handle_fun : type a b. (a, b) c_fun_desc -> a t_patt -> b neclocks_shape * clock list =
   fun (CF_desc (input, output, _, n_abs_var)) patt ->
    let fresh_cks = Array.init n_abs_var (fun _ -> VarEnv.new_var env) in

    let rec inst_clock = function
      | CKA_var abs ->
          if abs < 0 || abs >= n_abs_var then
            error_ (IncoherentSignature "abstract variable out of range in function signature");
          CK_var fresh_cks.(abs)
      | CKA_on (ack', b, io, iArg) -> (
          let (Box_typed_var var) =
            match io with
            | Vinput -> nth_tpatt iArg patt loc
            | _ -> error_ (IncoherentSignature "function signature refers to non-input variable")
          in
          (* it would be more efficient to convert patt to an array first, but oh well it's not like this is industrial grade anyway *)
          let ck = inst_clock ack' in
          match eq_bty (snd var) BTY_bool with
          | Some Refl -> CK_on (ck, b, var)
          | None ->
              error_
                (IncoherentSignature "signature clocks refers to non-bool input variable in `on`"))
    in

    (* unify each argument clock with the expected clock of the signature *)
    let unify_arg (id, _) c_arg loc =
      VarEnv.unify env loc (find_var id vars_ck loc) (inst_clock c_arg)
    in
    let rec unify_nepatt : type a. a t_ne_patt -> a c_ne_patt -> unit =
     fun tpatt cpatt ->
      match (tpatt.tnepatt_desc, cpatt.cnepatt_desc) with
      | TPNE_var var, CPNE_var (_, c_arg) -> unify_arg var c_arg tpatt.tnepatt_loc
      | TPNE_cons (var, tp), CPNE_cons (_, c_arg, cp) ->
          unify_arg var c_arg tpatt.tnepatt_loc;
          unify_nepatt tp cp
      (* I don't really understand why it's sometimes necessary to write down the refutation case and sometimes not *)
      | _ -> .
    in
    let () =
      match (patt.tpatt_desc, input.cpatt_desc) with
      | TP_patt tp, CP_patt cp -> unify_nepatt tp cp
      | TP_unit, CP_unit -> ()
      | TP_unit, CP_patt cp -> ( match cp.cnepatt_type with NTY_bty _ -> .)
      | TP_patt tp, CP_unit -> ( match tp.tnepatt_type with NTY_bty _ -> .)
      | _, _ -> . (* type checker can work in mysterious way *)
    in

    (* return the output clocks *)
    let rec build_out_clock : type a. a c_ne_patt -> a neclocks_shape =
     fun nep ->
      match nep.cnepatt_desc with
      | CPNE_var ((_, bty), c_arg) ->
          let ck = inst_clock c_arg in
          NEC_shape (NECK_ck ck, Shape_bty bty)
      | CPNE_cons ((_, bty), c_arg, patt) ->
          let ck = inst_clock c_arg in
          let (NEC_shape (ck2, shape2)) = build_out_clock patt in
          NEC_shape (NECK_pair (ck, ck2), Shape_pair (bty, shape2))
    in
    (* also return the list of instanciated clocks, for verification *)
    (* e.g. the clock of α_i for a function ∀α_1, ..., α_k, cl * ... * cl -> cl * ... * cl *)
    (build_out_clock output, List.map (fun abs -> CK_var abs) (Array.to_list fresh_cks))
  in

  match expr.eexpr_desc with
  | EE_const c ->
      (* const: ∀α, [α] *)
      let bty = bty_of_const c in
      let abs = VarEnv.new_var env in
      (node_map, mk (CE_const c) (NECK_ck (CK_var abs)) (Shape_bty bty))
  | EE_ident var ->
      (* var: return its associated clock variable *)
      let id, bty = var in
      let var_ck = find_var id vars_ck loc in
      (node_map, mk (CE_ident var) (NECK_ck var_ck) (Shape_bty bty))
  | EE_pair (e1, e2) ->
      let node_map, ce1 = clock_expr node_map env vars_ck e1 in
      let node_map, ce2 = clock_expr node_map env vars_ck e2 in
      (* since e1 is on the left side of a pair, it must have a base type, and thus a base clock *)
      (* we have to help a bit the type checker to understand that *)
      let ck, bty =
        match (ce1.cexpr_clock, expr.eexpr_ty) with
        | NEC_shape (NECK_ck ck, Shape_bty bty), _ -> (ck, bty)
        | _, NTY_bty _ ->
            .
            (* funnily enough, OCaml can refute this case on its own but complains if we don't include it *)
        | _ -> .
      in
      let (NEC_shape (ck2, proof2)) = ce2.cexpr_clock in
      (node_map, mk (CE_pair (ce1, ce2)) (NECK_pair (ck, ck2)) (Shape_pair (bty, proof2)))
  | EE_app (ETYF_node enode, arg_patt) ->
      let node_map, cnode = get_cnode node_map enode in
      let NEC_shape (ck, proof), insts = handle_fun cnode.cn_desc arg_patt in
      (node_map, mk (CE_app (CTYF_node cnode, arg_patt, insts)) ck proof)
  | EE_app (ETYF_prim prim, arg_patt) ->
      let nty_in =
        (* all primitives take >0 arguments, so input type is a nty *)
        match arg_patt.tpatt_type with
        | TY_nty nty -> nty
        | TY_unit -> ( match prim with TYP_pre _ -> . | _ -> .)
      in
      let prim_desc = build_prim_desc prim nty_in expr.eexpr_ty loc in
      let NEC_shape (ck, proof), insts = handle_fun prim_desc.cp_desc arg_patt in
      (node_map, mk (CE_app (CTYF_prim prim_desc, arg_patt, insts)) ck proof)

and clock_equation node_map env vars_ck (EQ_eq (patt, expr, resets)) =
  (* we must check that the resets are well-clocked, but there is no relation ship between the clock of a reset condition and the clock of the equation *)
  (* since here the resets are identifiers, they are well-clocked by definition *)
  let loc = patt.tnepatt_loc in
  let node_map, expr = clock_expr node_map env vars_ck expr in

  (* let unify_with_resets id =
    List.iter
      (fun (id_res, _) ->
        printf "unifying var %a with reset %a\n" Ident.print_full id Ident.print_full id_res;
        VarEnv.unify env loc (find_var id vars_ck loc) (find_var id_res vars_ck loc))
      resets
  in *)
  (* unify the left-hand and right-hand clocks *)
  let rec unify_nepatt : type a. a t_ne_patt -> a neclocks_shape -> unit =
   fun tpatt (NEC_shape (cks, proof)) ->
    match (tpatt.tnepatt_desc, cks, proof) with
    | TPNE_var (id, _), NECK_ck ck, _ -> VarEnv.unify env loc (find_var id vars_ck loc) ck
    (* unify_with_resets id *)
    | TPNE_cons ((id, _), tp), NECK_pair (ck, rest), Shape_pair (_, proof) ->
        VarEnv.unify env loc (find_var id vars_ck loc) ck;
        (* unify_with_resets id; *)
        unify_nepatt tp (NEC_shape (rest, proof))
    | TPNE_cons _, NECK_ck _, Shape_bty _ -> . (* ocaml didn't have fuel left to try this one?...*)
    | _ -> .
  in
  unify_nepatt patt expr.cexpr_clock;
  (node_map, CQ_eq (patt, expr, resets))

(* same remark as expansion: we are essentially memoizing the nodes we have already constructed. note that currently, at typing phase, all nodes must refer to previously typed node, so when we look up a node it should already exist. but in the future, it might be interesting to allow calls to nodes defined further down, as long as there is no cycle. *)
and get_cnode : type a b.
    boxed_c_node VMap.t -> (a, b) e_node -> boxed_c_node VMap.t * (a, b) c_node =
 fun node_map node ->
  match VMap.find_opt node.en_name node_map with
  | None ->
      let node_map, cnode = clock_node node_map node in
      (VMap.add node.en_name (Box_c_node cnode) node_map, cnode)
  | Some (Box_c_node cnode) -> (
      (* by construction, these nodes have the same type, but I'm not sure how to maintain this invariant in node_map *)
      let (TN_desc (e_in, e_out, _)) = node.en_desc in
      let (CF_desc (c_in, c_out, _, _)) = cnode.cn_desc in
      match
        (eq_ty e_in.tpatt_type c_in.cpatt_type, eq_nety e_out.tnepatt_type c_out.cnepatt_type)
      with
      | Some Refl, Some Refl -> (node_map, cnode)
      | _ -> error dummy_loc (UnexpectedCNodeType node.en_name))
(* should not happen *)

(* rebuild all clocks inside the expressions by remapping the abstract clock variables with the given map *)
(* (to rewrite the correct clocks after clocking a node) *)
and rebuild_clock_expr : type a. VarEnv.t -> abs_clock IMap.t -> a c_expr -> a c_expr =
 fun env gen_map ce ->
  let loc = ce.cexpr_loc in
  let mk desc =
    let rec repl_ck : type a. a neclocks -> a neclocks = function
      | NECK_ck ck -> NECK_ck (VarEnv.resolve_map env gen_map loc ck)
      | NECK_pair (ck, rest) -> NECK_pair (VarEnv.resolve_map env gen_map loc ck, repl_ck rest)
    in
    let (NEC_shape (cks, proof)) = ce.cexpr_clock in
    {
      cexpr_desc = desc;
      cexpr_ty = ce.cexpr_ty;
      cexpr_clock = NEC_shape (repl_ck cks, proof);
      cexpr_loc = loc;
    }
  in
  match ce.cexpr_desc with
  | CE_const _ | CE_ident _ -> mk ce.cexpr_desc
  | CE_pair (ce1, ce2) ->
      let nce1 = rebuild_clock_expr env gen_map ce1 in
      let nce2 = rebuild_clock_expr env gen_map ce2 in
      (* since our GADT structure is weak, we cannot prove that we are not introducing mismatches here... (otherwise, we would have to provide a proof that the resolved clock of the full pair is the same as the pair of the resolved clocks)*)
      mk (CE_pair (nce1, nce2))
  | CE_app (func, args, ck_list) ->
      mk (CE_app (func, args, List.map (VarEnv.resolve_map env gen_map loc) ck_list))
  | _ -> .

and rebuild_clock_eq env gen_map (CQ_eq (patt, expr, resets)) =
  CQ_eq (patt, rebuild_clock_expr env gen_map expr, resets)

and clock_node : type a b.
    boxed_c_node VMap.t -> (a, b) e_node -> boxed_c_node VMap.t * (a, b) c_node =
 fun node_map node ->
  (* we use the J algorithm, which can be easily adapted here *)
  (* in order to type a new node, we first introduce fresh unknown clock variables for all variables (input, output and local) *)
  (* to type a constant, we introduce a new fresh variable and return it (e.g. i : ∀ α, α) *)
  (* to type an ident, the result is its clock *)
  (* to type a function of signature ∀ α_1 ... α_k, cl_1 * ... * cl_n -> cl'_1 * ... * cl_m,
    where cl := α_i | cl on (not) arg_j, introduce fresh variables corresponding to the α_i, instanciate the clocks with the real α_i and replacing the arguments with the actual arguments (using the fact that we only call functions on idents), and unify each argument's clock with the corresponding clock *)
  (* when we are done, we have to generalize all unbound clock variables, make sure that we only refer to input (and not output or vars), and re-type every equation to associate each clock to its final value depending on the final clock variables *)

  (* the main idea is to keep a union-find structure to be able to unify nodes quickly, modeled as an array from abstract var to clock *)
  (* since our abstract clock vars are consecutive integers, we can use an array to store the parent in the tree structure (and copy it into an array twice as big when we run out of space), to make access constant-time *)

  (* maps clock variables to their representant *)
  let env = VarEnv.empty () in

  (* maps input, output & temp variables to their own fresh clock variable *)
  let (TN_desc (input, output, temp)) = node.en_desc in

  (* introduce fresh variables for the input, output and temp vars *)
  let rec add_var_nepatt : type a. abs_clock VMap.t -> a t_ne_patt -> abs_clock VMap.t =
   fun vars_ck patt ->
    match patt.tnepatt_desc with
    | TPNE_var (id, _) -> VMap.add id (VarEnv.new_var env) vars_ck
    | TPNE_cons ((id, _), nep) ->
        let vars_ck = VMap.add id (VarEnv.new_var env) vars_ck in
        add_var_nepatt vars_ck nep
  in
  let add_var_patt : type a. abs_clock VMap.t -> a t_patt -> abs_clock VMap.t =
   fun vars_ck patt ->
    match patt.tpatt_desc with TP_unit -> vars_ck | TP_patt nep -> add_var_nepatt vars_ck nep
  in

  let vars_ck = add_var_patt VMap.empty input in
  let vars_ck = add_var_nepatt vars_ck output in
  let vars_ck = add_var_patt vars_ck temp in

  (* clock all equations *)
  let node_map, clocked_eqs =
    List.fold_left
      (fun (node_map, eq_list) eq ->
        let node_map, c_eq = clock_equation node_map env vars_ck eq in
        (node_map, c_eq :: eq_list))
      (node_map, []) node.en_equs
  in

  (* build a map from stream variable to position in the input pattern (so that we can replace them to build the node signature) *)
  let rec add_var_nep : type a.
      var_kind -> (int * var_kind) VMap.t -> a t_ne_patt -> int -> (int * var_kind) VMap.t =
   fun io_tp arg_map nep iArg ->
    match nep.tnepatt_desc with
    | TPNE_var (id, _) -> VMap.add id (iArg, io_tp) arg_map
    | TPNE_cons ((id, _), patt) ->
        add_var_nep io_tp (VMap.add id (iArg, io_tp) arg_map) patt (iArg + 1)
  in
  let add_var : type a. var_kind -> (int * var_kind) VMap.t -> a t_patt -> (int * var_kind) VMap.t =
   fun io_tp arg_map patt ->
    match patt.tpatt_desc with TP_unit -> arg_map | TP_patt nep -> add_var_nep io_tp arg_map nep 0
  in

  let arg_map = add_var Vinput VMap.empty input in
  let arg_map = add_var Vlocal arg_map temp in
  let arg_map = add_var_nep Voutput arg_map output 0 in

  (* find out the k generalized clock variable and remap them to [0..k-1] *)
  let gen_map, num_gen_clocks = VarEnv.find_gen_vars env in

  (* re-build all expression clocks using only these clock variables *)
  let clocked_eqs = List.map (rebuild_clock_eq env gen_map) clocked_eqs in

  (* build the clock signature: for a input/output/variable a, we need to resolve the clock of its associated (initially) fresh clock variable, remapping the final generalized variables to [0..k-1] and replacing the identifiers in `on` constructs by the index of the corresponding argument *)
  (* we forbid clock escaping (i.e. clock referring to temp or output variable) in the input&output signature, but it is allowed in the temp signature *)

  (* we must also check that all the generalized vars appear in the input/output signature *)
  (* otherwise, we can give a meaning to a program, but it means that some clocks can be arbitrarily instancied *)
  (* e.g. we refuse node f() returns (a: int) var b: int tel a=1; b=2; tel; *)
  (* because b's clock is arbitrary, and the caller would have to make an arbitrary choice *)
  (* this should not happen in a real program, because it means that a local variable does not interact with anything *)
  (* we only write true in this array if the gen clock appears in an input or output variable signature *)
  let clock_appears = Array.make num_gen_clocks false in

  let rec handle_ck_appear = function
    | CKA_var v -> clock_appears.(v) <- true
    | CKA_on (ck, _, _, _) -> handle_ck_appear ck
  in

  let rec build_c_nep : type a. a t_ne_patt -> bool -> a c_ne_patt =
   fun nep forbid_escape ->
    let loc = nep.tnepatt_loc in
    let mk desc = { cnepatt_desc = desc; cnepatt_type = nep.tnepatt_type; cnepatt_loc = loc } in
    match nep.tnepatt_desc with
    | TPNE_var (id, bty) ->
        let ck =
          VarEnv.resolve_final env gen_map arg_map id loc forbid_escape (find_var id vars_ck loc)
        in
        if forbid_escape then handle_ck_appear ck;
        mk (CPNE_var ((id, bty), ck))
    | TPNE_cons ((id, bty), patt) ->
        let ck =
          VarEnv.resolve_final env gen_map arg_map id loc forbid_escape (find_var id vars_ck loc)
        in
        if forbid_escape then handle_ck_appear ck;
        let rest = build_c_nep patt forbid_escape in
        mk (CPNE_cons ((id, bty), ck, rest))
  in
  let build_c_patt : type a. a t_patt -> bool -> a c_patt =
   fun patt forbid_escape ->
    let mk desc = { cpatt_desc = desc; cpatt_type = patt.tpatt_type; cpatt_loc = patt.tpatt_loc } in
    match patt.tpatt_desc with
    | TP_unit -> mk CP_unit
    | TP_patt nep -> mk (CP_patt (build_c_nep nep forbid_escape))
  in

  let c_input = build_c_patt input true in
  let c_output = build_c_nep output true in
  let c_temp = build_c_patt temp false in

  if Array.exists not clock_appears then begin
    (* error node.en_loc (ArbitraryClock node.en_name); *)
    (* should be this an error?... heptc accepts it but it doesn't really make sense (it seems like a programming mistake) *)
    Format.eprintf
      "Warning: at least one clock in node %a is independent of the input & output variables, and \
       could be instantiated arbitrarily by the caller without affecting the behavior (and they \
       will spread to all caller nodes). This likely means that some local variables do not \
       interact with the input & output variables. Note that these variables (and the associated \
       clock variables) might be removed by the simplification step. The following clocks are \
       independent:"
      Ident.print_full node.en_name;
    for i = 0 to num_gen_clocks - 1 do
      if not clock_appears.(i) then Format.eprintf " %a" print_clock_var i
    done;
    Format.eprintf "\n\n"
  end;

  let c_node =
    {
      cn_name = node.en_name;
      cn_desc = CF_desc (c_input, c_output, c_temp, num_gen_clocks);
      cn_equs = List.rev clocked_eqs;
      cn_loc = node.en_loc;
    }
  in

  (node_map, c_node)

(* functions to check that expressions are well-clocked *)
let check_node_clock (Box_c_node cnode) =
  let (CF_desc (input, output, temp, n_gen_clock)) = cnode.cn_desc in
  let loc = cnode.cn_loc in
  let error loc fmt = Format.kasprintf (fun s -> error loc (TestFailure (cnode.cn_name, s))) fmt in

  (* convert arg_clock -> clock (instanciate with the fresh function's clocks) *)
  let unbox_bool : boxed_typed_var -> bool typed_var =
   fun (Box_typed_var (id, bty)) ->
    match eq_bty bty BTY_bool with
    | Some Refl -> (id, bty)
    | None ->
        error loc "clock signature refers to non-boolean argument %a (type %a) in `on` expression"
          Ident.print_full id print_bty bty
  in

  let rec convert_clock = function
    | CKA_var var ->
        if var >= 0 && var < n_gen_clock then CK_var var
        else
          error loc "clock signature refers to clock number %d outside of range [0, %d]" var
            (n_gen_clock - 1)
    | CKA_on (ck, b, Vinput, iArg) ->
        CK_on (convert_clock ck, b, unbox_bool (nth_cpatt iArg input loc))
    | CKA_on (ck, b, Voutput, iArg) ->
        CK_on (convert_clock ck, b, unbox_bool (nth_cnepatt iArg output loc))
    | CKA_on (ck, b, Vlocal, iArg) ->
        CK_on (convert_clock ck, b, unbox_bool (nth_cpatt iArg temp loc))
  in

  (* we keep an environment variables -> clock *)
  let rec add_cnepatt : type a. clock VMap.t -> a c_ne_patt -> clock VMap.t =
   fun vclocks patt ->
    match patt.cnepatt_desc with
    | CPNE_var ((id, _), ck) -> VMap.add id (convert_clock ck) vclocks
    | CPNE_cons ((id, _), ck, rest) -> add_cnepatt (VMap.add id (convert_clock ck) vclocks) rest
  in
  let add_cpatt : type a. clock VMap.t -> a c_patt -> clock VMap.t =
   fun vclocks patt ->
    match patt.cpatt_desc with CP_unit -> vclocks | CP_patt nep -> add_cnepatt vclocks nep
  in

  let var_cks = add_cpatt VMap.empty input in
  let var_cks = add_cnepatt var_cks output in
  let var_cks = add_cpatt var_cks temp in

  let find_clock id =
    match VMap.find_opt id var_cks with
    | None -> error loc "variable %a does not appear in function signature" Ident.print_full id
    | Some ck -> ck
  in

  (* check that two clocks are equal *)
  let assert_ck_eq c1 c2 loc =
    if c1 <> c2 then error loc "got clock %a, but expected %a" print_clock c1 print_clock c2
  in
  let rec assert_nec_eq : type a b. a neclocks -> b neclocks -> location -> unit =
   fun nec1 nec2 loc ->
    match (nec1, nec2) with
    | NECK_ck ck1, NECK_ck ck2 -> assert_ck_eq ck1 ck2 loc
    | NECK_pair (ck1, ne1), NECK_pair (ck2, ne2) ->
        assert_ck_eq ck1 ck2 loc;
        assert_nec_eq ne1 ne2 loc
    | _ -> error loc "mismatch between clock lengths"
  in

  (* check that an expression is well-clocked (i.e. that its cexpr_clock is coherent with its argument) *)
  let rec check_expr : type a. a c_expr -> unit =
   fun ce ->
    let loc = ce.cexpr_loc in
    match (ce.cexpr_desc, ce.cexpr_clock) with
    | CE_const _, _ -> ()
    | CE_ident (id, _), NEC_shape (NECK_ck ck, _) -> assert_ck_eq (find_clock id) ck loc
    | CE_pair (ce1, ce2), NEC_shape (NECK_pair (ck1, ck2), _) ->
        check_expr ce1;
        check_expr ce2;
        let ck1' =
          match (ce1.cexpr_clock, ce.cexpr_ty) with
          | NEC_shape (NECK_ck ck1', _), _ -> ck1'
          | NEC_shape (NECK_pair _, _), NTY_bty _ -> .
          | _ -> .
        in
        let (NEC_shape (ck2', _)) = ce2.cexpr_clock in
        assert_ck_eq ck1' ck1 loc;
        assert_nec_eq ck2' ck2 loc
    | CE_pair (_, _), NEC_shape (NECK_ck _, Shape_bty _) -> .
    | CE_app (func, args, insts), expr_cks ->
        (* this is the knot of the verification *)
        (* we have to check that the input arguments have the same clock as the function signature instancied with the given insts, and that the output instancied has the clock type of the expression *)
        let CF_desc (f_input, f_output, _, n_cks), func_name =
          match func with
          | CTYF_node node -> (node.cn_desc, "node " ^ node.cn_name.name)
          | CTYF_prim prim -> (prim.cp_desc, "prim " ^ Typed_ast_printer.prim_name prim.cp_prim)
        in
        let insts_arr = Array.of_list insts in
        if Array.length insts_arr <> n_cks then
          error loc "%s expects %d clock variables, but was instantiated with %d" func_name n_cks
            (Array.length insts_arr);

        let rec inst_clock = function
          | CKA_var n_inst ->
              if n_inst >= 0 && n_inst < n_cks then insts_arr.(n_inst)
              else
                error loc "signature of %s refers to clock number %d outside of range [0, %d]"
                  func_name n_inst (n_cks - 1)
          | CKA_on (ck, b, Vinput, iArg) ->
              CK_on (inst_clock ck, b, unbox_bool (nth_tpatt iArg args loc))
          | CKA_on (_, _, Voutput, _) ->
              error loc "signature of %s refers to output variable" func_name
          | CKA_on (_, _, Vlocal, _) ->
              error loc "signature of %s refers to local variable" func_name
        in

        let rec check_nepatt : type a. a t_ne_patt -> a c_ne_patt -> unit =
         fun tnp cnp ->
          match (tnp.tnepatt_desc, cnp.cnepatt_desc) with
          | TPNE_var (id, _), CPNE_var (_, cka) ->
              assert_ck_eq (inst_clock cka) (find_clock id) tnp.tnepatt_loc
          | TPNE_cons ((id, _), tnp'), CPNE_cons (_, cka, cnp') ->
              assert_ck_eq (inst_clock cka) (find_clock id) tnp.tnepatt_loc;
              check_nepatt tnp' cnp'
          | _ -> .
        in
        let check_patt : type a. a t_patt -> a c_patt -> unit =
         fun tp cp ->
          match (tp.tpatt_desc, cp.cpatt_desc) with
          | TP_unit, CP_unit -> ()
          | TP_patt tnp, CP_patt cnp -> check_nepatt tnp cnp
          | TP_unit, CP_patt { cnepatt_type = NTY_bty _; _ } -> .
          | TP_patt { tnepatt_type = NTY_bty _; _ }, CP_unit -> .
        in

        (* the clocks of the arguments must correspond to the clocks of the input signature instanciated with the given clocks *)
        check_patt args f_input;

        let rec check_nep_output : type a. a neclocks_shape -> a c_ne_patt -> unit =
         fun nec cne ->
          match (nec, cne.cnepatt_desc) with
          | NEC_shape (NECK_ck ck, _), CPNE_var (_, cka) ->
              assert_ck_eq (inst_clock cka) ck cne.cnepatt_loc
          | NEC_shape (NECK_pair (ck, nec'), Shape_pair (_, proof)), CPNE_cons (_, cka, cne') ->
              assert_ck_eq (inst_clock cka) ck cne.cnepatt_loc;
              check_nep_output (NEC_shape (nec', proof)) cne'
          | NEC_shape (_, Shape_bty _), _ -> .
          | _ -> .
        in

        (* the clock of the full func call expression correspond to the output signature instanciated with the given clocks *)
        check_nep_output expr_cks f_output
    | _ -> .
  in

  let check_eq (CQ_eq (patt, expr, _)) =
    (* check that the expression is well-clocked *)
    check_expr expr;

    (* check that the left-hand side and right-hand side have the same clocks (reset conditions have no relation to check) *)
    (* let check_reset id loc =
      List.iter (fun (id_res, _) -> assert_ck_eq (find_clock id) (find_clock id_res) loc) resets
    in *)
    let rec check_patt : type a. a t_ne_patt -> a neclocks_shape -> unit =
     fun tne nec ->
      match (tne.tnepatt_desc, nec) with
      | TPNE_var (id, _), NEC_shape (NECK_ck ck, _) ->
          assert_ck_eq ck (find_clock id) tne.tnepatt_loc
      (* check_reset id tne.tnepatt_loc *)
      | TPNE_cons ((id, _), tne'), NEC_shape (NECK_pair (ck, nec'), Shape_pair (_, proof)) ->
          assert_ck_eq ck (find_clock id) tne.tnepatt_loc;
          (* check_reset id tne.tnepatt_loc; *)
          check_patt tne' (NEC_shape (nec', proof))
      | _, NEC_shape (_, Shape_bty _) -> .
      | _ -> .
    in

    check_patt patt expr.cexpr_clock
  in

  List.iter check_eq cnode.cn_equs

let clock_nodes node_list =
  let _, node_list =
    List.fold_left
      (fun (node_map, node_list) (Box_e_node node) ->
        let node_map, c_node = get_cnode node_map node in
        (node_map, Box_c_node c_node :: node_list))
      (VMap.empty, []) node_list
  in
  let node_list = List.rev node_list in
  List.iter check_node_clock node_list;
  node_list
