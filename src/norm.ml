(* this modules normalizes the given nodes (essentially, converts a typed ast into a norm ast) *)

open Asttypes
open Typed_ast
open Clocked_ast
open Norm_ast
open Clocking
open Format

type error =
  | UnknownVar of Ident.t
  | UnexpectedNNodeType of Ident.t
  | InvalidClockArgType of Ident.t * Ident.t
  | InvalidClockArgIndex of int
  | Other of string

exception Error of location * error

let dummy_loc = (Lexing.dummy_pos, Lexing.dummy_pos)
let error loc err = raise (Error (loc, err))
let error_other loc fmt = Format.kasprintf (fun s -> raise (Error (loc, Other s))) fmt

let report fmt = function
  | UnknownVar id -> fprintf fmt "internal error in norm: unknown variable %a" Ident.print_full id
  | UnexpectedNNodeType id ->
      fprintf fmt "internal error in norm: c_node -> n_node map has incoherent types for node %a"
        Ident.print_full id
  | InvalidClockArgType (var, id) ->
      fprintf fmt
        "internal error in norm: clock signature of var %a refers to non-boolean variable %a"
        Ident.print_full var Ident.print_full id
  | InvalidClockArgIndex id ->
      fprintf fmt "internal error in norm: clock signature refers to index %d out of range" id
  | Other s -> fprintf fmt "%s" s

module CKMap = Map.Make (struct
  type t = clock * bool n_expr list

  (* compare x y returns 0 if x is equal to y, a negative integer if x is less than y, and a positive integer if x is greater than y *)
  (* this is lexicographical order (in reverse), with abstract clock variables lower than all variables, and false < true *)
  (* let rec compare (ck1 : clock) (ck2 : clock) =
    match (ck1, ck2) with
    | CK_var v1, CK_var v2 -> Stdlib.compare v1 v2
    | CK_var _, _ -> -1
    | _, CK_var _ -> 1
    | CK_on (_, false, _), CK_on (_, true, _) -> -1
    | CK_on (_, true, _), CK_on (_, false, _) -> -1
    | CK_on (ck1', _, (v1, _)), CK_on (ck2', _, (v2, _)) ->
        if v1 = v2 then compare ck1' ck2' else if v1.id < v2.id then -1 else 1 *)

  let compare e1 e2 = Stdlib.compare e1 e2
end)

(* why doesn't ocaml have these super useful functions in its stdlib?? *)
(* what do you mean, this isn't very idiomatic? *)
let rec map3 f l1 l2 l3 =
  match (l1, l2, l3) with
  | [], [], [] -> []
  | e1 :: l1', e2 :: l2', e3 :: l3' -> f e1 e2 e3 :: map3 f l1' l2' l3'
  | _ -> failwith "invalid map3 call: lists have different lengths"

let rec map4 f l1 l2 l3 l4 =
  match (l1, l2, l3, l4) with
  | [], [], [], [] -> []
  | e1 :: l1', e2 :: l2', e3 :: l3', e4 :: l4' -> f e1 e2 e3 e4 :: map4 f l1' l2' l3' l4'
  | _ -> failwith "invalid map4 call: lists have different lengths"

let rec iter3 f l1 l2 l3 =
  match (l1, l2, l3) with
  | [], [], [] -> ()
  | e1 :: l1', e2 :: l2', e3 :: l3' ->
      f e1 e2 e3;
      iter3 f l1' l2' l3'
  | _ -> failwith "invalid iter3 call: lists have different lengths"

let rec iter4 f l1 l2 l3 l4 =
  match (l1, l2, l3, l4) with
  | [], [], [], [] -> ()
  | e1 :: l1', e2 :: l2', e3 :: l3', e4 :: l4' ->
      f e1 e2 e3 e4;
      iter4 f l1' l2' l3' l4'
  | _ -> failwith "invalid iter4 call: lists have different lengths"

(* I gave up on GADTs here and boxed the results, but this is only to be used for local variables which are anyway existential *)
let rec concat_c_ne_patt : type a b. a c_ne_patt -> b c_ne_patt -> boxed_c_ne_patt =
 fun nep1 nep2 ->
  let mk desc ty =
    Box_c_ne_patt { cnepatt_desc = desc; cnepatt_type = ty; cnepatt_loc = nep1.cnepatt_loc }
  in
  match nep1.cnepatt_desc with
  | CPNE_var (x, ck) -> mk (CPNE_cons (x, ck, nep2)) (NTY_pair (snd x, nep2.cnepatt_type))
  | CPNE_cons (x, ck, rest) ->
      let (Box_c_ne_patt nep') = concat_c_ne_patt rest nep2 in
      mk (CPNE_cons (x, ck, nep')) (NTY_pair (snd x, nep'.cnepatt_type))

let concat_c_patt : type a b. a c_patt -> b c_patt -> boxed_c_patt =
 fun cp1 cp2 ->
  match (cp1.cpatt_desc, cp2.cpatt_desc) with
  | CP_unit, _ -> Box_c_patt cp2
  | _, CP_unit -> Box_c_patt cp1
  | CP_patt nep1, CP_patt nep2 ->
      let (Box_c_ne_patt nep) = concat_c_ne_patt nep1 nep2 in
      Box_c_patt
        {
          cpatt_desc = CP_patt nep;
          cpatt_type = TY_nty nep.cnepatt_type;
          cpatt_loc = cp1.cpatt_loc;
        }

let make_nil : type a. a bty -> a const = function
  | BTY_bool -> TC_nil_bool
  | BTY_int -> TC_nil_int
  | BTY_real -> TC_nil_real

let unpack = function
  | [ e ] -> e
  | l -> failwith (Printf.sprintf "invalid unpack: expected 1 element, got %d" (List.length l))

(* check that all elements of the list are equal; if so, return the common element; if not (or list Empty), None *)
let check_all_eq = function
  | [] -> None
  | x :: l -> if List.for_all (fun y -> x = y) l then Some x else None

(* normalization might introduce new temporary variables, so we need to keep:
  - a map from node name to n_node (for node calls)
  - a map from ident to the corresponding typed_var, clock, var_kind, and index in the corresponding input/output/var pattern (to be able to build the clocks of the new vars)
  - the list of the added temporary variables (along with their clocks)
  - a map from clock to truefbyfalse variables already added
  - the number of temporary variables
  - the current equation list
and return all of that in case it was modified *)

(* this preserves typing: a 'a c_expr is converted to a 'a n_expr *)
(* this only handles single expressions (i.e. of a primitive type) *)
let rec single_texpr_to_nexpr : type a.
    boxed_n_node VMap.t
    * (boxed_typed_var * clock * var_kind * int) VMap.t
    * (boxed_typed_var * clock) list
    * bool typed_var CKMap.t
    * int
    * n_eq list ->
    Ident.t ->
    a bty ->
    bool n_expr list ->
    a c_expr ->
    (boxed_n_node VMap.t
    * (boxed_typed_var * clock * var_kind * int) VMap.t
    * (boxed_typed_var * clock) list
    * bool typed_var CKMap.t
    * int
    * n_eq list)
    * a n_expr =
 fun env node_name bty resets expr ->
  let loc = expr.cexpr_loc in
  let find_var ?n_env id =
    (* if n_env = None then printf "find_var used with None\n" else printf "find_var used with env\n"; *)
    let _, vars_map, _, _, _, _ = Option.value n_env ~default:env in
    match VMap.find_opt id vars_map with Some s -> s | None -> error loc (UnknownVar id)
  in
  let mk ?n_env desc =
    let env = Option.value n_env ~default:env in
    ( env,
      {
        nexpr_desc = desc;
        nexpr_ty = bty;
        nexpr_clock = expr.cexpr_clock;
        nexpr_loc = expr.cexpr_loc;
      } )
  in
  (* build a shape from a single ck*)
  let mk_ck bty ck = NEC_shape (NECK_ck ck, Shape_bty bty) in
  (* build a NE_ident expression from a given identifier *)
  let mk_id_expr ?n_env (id, bty) =
    let _, ck, _, _ = find_var ?n_env id in
    { nexpr_desc = NE_ident (id, bty); nexpr_ty = bty; nexpr_clock = mk_ck bty ck; nexpr_loc = loc }
  in
  let mk_id_cexpr ?n_env (id, bty) =
    let _, ck, _, _ = find_var ?n_env id in
    let e =
      {
        nexpr_desc = NE_ident (id, bty);
        nexpr_ty = bty;
        nexpr_clock = mk_ck bty ck;
        nexpr_loc = loc;
      }
    in
    { ncexpr_desc = NCE_expr e; ncexpr_ty = bty; ncexpr_clock = mk_ck bty ck; ncexpr_loc = loc }
  in
  (* build a n_expr_patt from given identifiers (for function calls) *)
  let rec mk_ids_nexprnepatt : type a.
      ?n_env:
        boxed_n_node VMap.t
        * (boxed_typed_var * clock * var_kind * int) VMap.t
        * (boxed_typed_var * clock) list
        * bool typed_var CKMap.t
        * int
        * n_eq list ->
      a t_ne_patt ->
      a n_ne_expr_patt =
   fun ?n_env patt ->
    match patt.tnepatt_desc with
    | TPNE_var var -> NEXPNEP_exp (mk_id_expr ?n_env var)
    | TPNE_cons (var, nep) -> NEXPNEP_patt (mk_id_expr ?n_env var, mk_ids_nexprnepatt ?n_env nep)
  in
  let mk_ids_nexprpatt : type a.
      ?n_env:
        boxed_n_node VMap.t
        * (boxed_typed_var * clock * var_kind * int) VMap.t
        * (boxed_typed_var * clock) list
        * bool typed_var CKMap.t
        * int
        * n_eq list ->
      a t_patt ->
      a n_expr_patt =
   fun ?n_env patt ->
    match patt.tpatt_desc with
    | TP_unit -> NEXPP_unit
    | TP_patt nepatt -> NEXPP_patt (mk_ids_nexprnepatt ?n_env nepatt)
  in
  (* build unop / binop / if with idents as arguments *)
  let mk_unop ?n_env unop arg = mk ?n_env (NE_unop (unop, mk_id_expr ?n_env arg)) in
  let mk_binop ?n_env binop arg1 arg2 =
    mk ?n_env (NE_binop (binop, mk_id_expr ?n_env arg1, mk_id_expr ?n_env arg2))
  in
  let mk_if ?n_env cond arg1 arg2 =
    mk ?n_env (NE_if (mk_id_expr ?n_env cond, mk_id_expr ?n_env arg1, mk_id_expr ?n_env arg2))
  in
  (* create a new var and add it to the environment *)
  let add_var ?n_env bty ck =
    let n_id = Ident.make_stream "tmp" node_name in
    let ty_v = Box_typed_var (n_id, bty) in
    let node_map, vars_map, vars_list, tfbyf_map, nvars, eq_list =
      Option.value n_env ~default:env
    in
    ( ( node_map,
        VMap.add n_id (ty_v, ck, Vlocal, nvars) vars_map,
        (ty_v, ck) :: vars_list,
        tfbyf_map,
        nvars + 1,
        eq_list ),
      (n_id, bty) )
  in
  (* add an equation to the environment *)
  let add_eq eq (node_map, vars_map, vars_list, tfbyf_map, nvars, eq_list) =
    (node_map, vars_map, vars_list, tfbyf_map, nvars, eq :: eq_list)
  in
  (* create a new truefbyfalse variable, depending on the clocks & the resets *)
  let mk_truefbyfalse env ck =
    let _, _, _, tfbyf_map, _, _ = env in
    match CKMap.find_opt (ck, resets) tfbyf_map with
    | None ->
        let (node_map, vars_map, vars_list, tfbyf_map, nvars, eq_list), temp =
          add_var BTY_bool ck
        in
        let tfbyf_map = CKMap.add (ck, resets) temp tfbyf_map in
        let nexpr_false =
          {
            nexpr_desc = NE_const (TC_bool false);
            nexpr_ty = BTY_bool;
            nexpr_clock = NEC_shape (NECK_ck ck, Shape_bty BTY_bool);
            nexpr_loc = loc;
          }
        in
        let neq = NEQ_fby (temp, TC_bool true, nexpr_false, resets) in
        let env = add_eq neq (node_map, vars_map, vars_list, tfbyf_map, nvars, eq_list) in
        (env, temp)
    | Some temp -> (env, temp)
  in
  let ck = match (expr.cexpr_clock, bty) with NEC_shape (NECK_ck ck, _), _ -> ck | _ -> . in
  match expr.cexpr_desc with
  | CE_const c -> mk (NE_const c)
  | CE_ident v -> mk (NE_ident v)
  | CE_app (CTYF_prim cprim, args, _) ->
      begin match (cprim.cp_prim, args.tpatt_desc) with
      | TYP_not, TP_patt { tnepatt_desc = TPNE_var v; _ } -> mk_unop Unop_not v
      | TYP_neg, TP_patt { tnepatt_desc = TPNE_var v; _ } -> mk_unop Unop_neg v
      | TYP_neg_f, TP_patt { tnepatt_desc = TPNE_var v; _ } -> mk_unop Unop_neg_f v
      | TYP_int_of_real, TP_patt { tnepatt_desc = TPNE_var v; _ } -> mk_unop Unop_int_of_real v
      | TYP_real_of_int, TP_patt { tnepatt_desc = TPNE_var v; _ } -> mk_unop Unop_real_of_int v
      | TYP_eq, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_eq v1 v2
      | TYP_neq, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_neq v1 v2
      | TYP_lt, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_lt v1 v2
      | TYP_le, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_le v1 v2
      | TYP_gt, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_gt v1 v2
      | TYP_ge, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_ge v1 v2
      | TYP_lt_f, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_lt_f v1 v2
      | TYP_le_f, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_le_f v1 v2
      | TYP_gt_f, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_gt_f v1 v2
      | TYP_ge_f, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_ge_f v1 v2
      | TYP_add, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_add v1 v2
      | TYP_sub, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_sub v1 v2
      | TYP_mul, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_mul v1 v2
      | TYP_div, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_div v1 v2
      | TYP_mod, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_mod v1 v2
      | TYP_add_f, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ }
        ->
          mk_binop Binop_add_f v1 v2
      | TYP_sub_f, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ }
        ->
          mk_binop Binop_sub_f v1 v2
      | TYP_mul_f, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ }
        ->
          mk_binop Binop_mul_f v1 v2
      | TYP_div_f, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ }
        ->
          mk_binop Binop_div_f v1 v2
      | TYP_and, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_and v1 v2
      | TYP_or, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_or v1 v2
      | TYP_impl, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          mk_binop Binop_impl v1 v2
      | ( TYP_if,
          TP_patt
            {
              tnepatt_desc =
                TPNE_cons
                  (cond, { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ });
              _;
            } ) ->
          mk_if cond v1 v2
      | TYP_arrow, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ }
        ->
          (* a -> b is equivalent to var c = true fby false; if c then a else b *)
          let env, temp = mk_truefbyfalse env ck in
          mk_if ~n_env:env temp v1 v2
      | TYP_fby, TP_patt { tnepatt_desc = TPNE_cons (v1, { tnepatt_desc = TPNE_var v2; _ }); _ } ->
          (* v1 fby v2 is equivalent to if true fby false then v1 else nil fby v2 *)
          (* e.g. temp_cond = true fby false; temp_dum = nil fby v2; if temp_cond then v1 else temp_dum *)
          let env, temp_cond = mk_truefbyfalse env ck in
          let env, temp_dum = add_var ~n_env:env bty ck in
          let eq = NEQ_fby (temp_dum, make_nil bty, mk_id_expr ~n_env:env v2, resets) in
          let env = add_eq eq env in
          mk_if ~n_env:env temp_cond v1 temp_dum
      | TYP_pre _, TP_patt { tnepatt_desc = TPNE_var v; _ } ->
          (* pre v is equivalent to nil fby v *)
          let env, temp = add_var bty ck in
          let eq = NEQ_fby (temp, make_nil bty, mk_id_expr ~n_env:env v, resets) in
          let env = add_eq eq env in
          (env, mk_id_expr ~n_env:env temp)
      | ( TYP_when (b, _),
          TP_patt { tnepatt_desc = TPNE_cons (e, { tnepatt_desc = TPNE_var var; _ }); _ } ) ->
          mk (NE_when (mk_id_expr var, b, e))
      | ( TYP_merge,
          TP_patt
            {
              tnepatt_desc =
                TPNE_cons
                  ( v_cond,
                    { tnepatt_desc = TPNE_cons (v_true, { tnepatt_desc = TPNE_var v_false; _ }); _ }
                  );
              _;
            } ) ->
          (* since merge is an nce, we need to add a new var *)
          let env, temp = add_var bty ck in
          let merge_expr =
            {
              ncexpr_desc =
                NCE_merge (v_cond, mk_id_cexpr ~n_env:env v_true, mk_id_cexpr ~n_env:env v_false);
              ncexpr_ty = bty;
              ncexpr_clock = mk_ck bty ck;
              ncexpr_loc = loc;
            }
          in
          let neq = NEQ_ce (temp, merge_expr, None) in
          let env = add_eq neq env in
          (env, mk_id_expr ~n_env:env temp)
      | _ -> .
      end
  | CE_app (CTYF_node cnode, args, cks) ->
      (* since we know that the function returns a bty, we need one new temporary var, and to add a new equation temp = f(args); return temp *)
      let env, temp = add_var bty ck in
      let node_map, vars_map, vars_list, tfbyf_map, nvars, eq_list = env in
      let node_map, n_node = get_nnode node_map cnode in
      let nep = { tnepatt_desc = TPNE_var temp; tnepatt_type = NTY_bty bty; tnepatt_loc = loc } in
      let eq = NEQ_app (nep, n_node, mk_ids_nexprpatt args, cks, resets) in
      let env = add_eq eq (node_map, vars_map, vars_list, tfbyf_map, nvars, eq_list) in
      (env, mk_id_expr ~n_env:env temp)
  | CE_pair _ ->
      begin match bty with _ -> .
      end
  | _ -> .

and single_texpr_to_ncexpr : type a.
    boxed_n_node VMap.t
    * (boxed_typed_var * clock * var_kind * int) VMap.t
    * (boxed_typed_var * clock) list
    * bool typed_var CKMap.t
    * int
    * n_eq list ->
    Ident.t ->
    a bty ->
    bool n_expr list ->
    a c_expr ->
    (boxed_n_node VMap.t
    * (boxed_typed_var * clock * var_kind * int) VMap.t
    * (boxed_typed_var * clock) list
    * bool typed_var CKMap.t
    * int
    * n_eq list)
    * a n_cexpr =
 fun env node_name bty resets expr ->
  (* we catch here the case of the merge, because it creates a useless new equation if we just use single_texpr_to_nexpr *)
  (* for all other cases, we just return NCE_expr (single_texpr_to_nexpr) *)
  let loc = expr.cexpr_loc in
  let find_var ?n_env id =
    let _, vars_map, _, _, _, _ = Option.value n_env ~default:env in
    match VMap.find_opt id vars_map with Some s -> s | None -> error loc (UnknownVar id)
  in
  (* build a shape from a single ck*)
  let mk_ck bty ck = NEC_shape (NECK_ck ck, Shape_bty bty) in
  let mk_id_cexpr ?n_env (id, bty) =
    let _, ck, _, _ = find_var ?n_env id in
    let e =
      {
        nexpr_desc = NE_ident (id, bty);
        nexpr_ty = bty;
        nexpr_clock = mk_ck bty ck;
        nexpr_loc = loc;
      }
    in
    { ncexpr_desc = NCE_expr e; ncexpr_ty = bty; ncexpr_clock = mk_ck bty ck; ncexpr_loc = loc }
  in
  let ck = match (expr.cexpr_clock, bty) with NEC_shape (NECK_ck ck, _), _ -> ck | _ -> . in
  let full_ck = mk_ck bty ck in
  match expr.cexpr_desc with
  (*   | CE_app (CTYF_prim cprim, args, _) ->
    begin match (cprim.cp_prim, args.tpatt_desc) with *)
  | CE_app
      ( CTYF_prim { cp_prim = TYP_merge; _ },
        {
          tpatt_desc =
            TP_patt
              {
                tnepatt_desc =
                  TPNE_cons
                    ( v_cond,
                      {
                        tnepatt_desc = TPNE_cons (v_true, { tnepatt_desc = TPNE_var v_false; _ });
                        _;
                      } );
                _;
              };
          _;
        },
        _ ) ->
      ( env,
        {
          ncexpr_desc = NCE_merge (v_cond, mk_id_cexpr v_true, mk_id_cexpr v_false);
          ncexpr_ty = bty;
          ncexpr_clock = full_ck;
          ncexpr_loc = loc;
        } )
  | _ ->
      let env, nexpr = single_texpr_to_nexpr env node_name bty resets expr in
      ( env,
        { ncexpr_desc = NCE_expr nexpr; ncexpr_ty = bty; ncexpr_clock = full_ck; ncexpr_loc = loc }
      )

(* return the new env with the equation added *)
and ceq_to_neq env node_name (CQ_eq (vars, expr, resets_id)) =
  (* we know that pairs cannot appear anywhere in the tree, which would be very annoying *)
  (* in fact, an equation is either (x, y, ...) = pair(expr1, expr2), so we normalize x = expr1 and y, ... = expr2, ... ; patt = f(args), which we can normalize directly since the arguments are all identifiers; or x = expr which has a single type *)
  let _, vars_map, _, _, _, _ = env in
  let loc = expr.cexpr_loc in
  let find_var id =
    match VMap.find_opt id vars_map with
    | Some s -> s
    | None ->
        printf "ceq_to_neq\n";
        error loc (UnknownVar id)
  in
  (* build a shape from a single ck*)
  let mk_ck bty ck = NEC_shape (NECK_ck ck, Shape_bty bty) in
  (* build a NE_ident expression from a given identifier *)
  let mk_id_expr (id, bty) =
    let _, ck, _, _ = find_var id in
    { nexpr_desc = NE_ident (id, bty); nexpr_ty = bty; nexpr_clock = mk_ck bty ck; nexpr_loc = loc }
  in
  (* build a n_expr_patt from given identifiers (for function calls) *)
  let rec mk_ids_nexprnepatt : type a. a t_ne_patt -> a n_ne_expr_patt =
   fun patt ->
    match patt.tnepatt_desc with
    | TPNE_var var -> NEXPNEP_exp (mk_id_expr var)
    | TPNE_cons (var, nep) -> NEXPNEP_patt (mk_id_expr var, mk_ids_nexprnepatt nep)
  in
  let mk_ids_nexprpatt : type a. a t_patt -> a n_expr_patt =
   fun patt ->
    match patt.tpatt_desc with
    | TP_unit -> NEXPP_unit
    | TP_patt nepatt -> NEXPP_patt (mk_ids_nexprnepatt nepatt)
  in
  (* add an equation to the environment *)
  let add_eq eq (node_map, vars_map, vars_list, tfbyf_map, nvars, eq_list) =
    (node_map, vars_map, vars_list, tfbyf_map, nvars, eq :: eq_list)
  in
  let resets = List.map mk_id_expr resets_id in
  match (vars.tnepatt_desc, expr.cexpr_desc, expr.cexpr_ty) with
  | TPNE_cons (x, nep), CE_pair (expr1, rest), NTY_pair (bty, _) ->
      (* we add an equation x = expr1 and recursively normalize nep = rest *)
      let env, ncexpr1 = single_texpr_to_ncexpr env node_name bty resets expr1 in
      let env = add_eq (NEQ_ce (x, ncexpr1, None)) env in
      ceq_to_neq env node_name (CQ_eq (nep, rest, resets_id))
  | _, CE_app (CTYF_node cnode, args, cks), _ ->
      let node_map, vars_map, vars_list, tfbyf_map, nvars, eq_list = env in
      let node_map, nnode = get_nnode node_map cnode in
      let env = (node_map, vars_map, vars_list, tfbyf_map, nvars, eq_list) in
      add_eq (NEQ_app (vars, nnode, mk_ids_nexprpatt args, cks, resets)) env
  | TPNE_var x, _, NTY_bty bty ->
      let env, ncexpr = single_texpr_to_ncexpr env node_name bty resets expr in
      add_eq (NEQ_ce (x, ncexpr, None)) env (* no need to store the id here *)
  (* all other cases are impossible, but we need to help the type checker a bit *)
  (* e.g. we need to make it understand that primitives always return a single type *)
  (* the subtle art of minimizing the number of cases we need to check out! *)
  | _, CE_app (CTYF_prim prim, args, _), NTY_pair (_, nty) ->
      begin match (prim.cp_prim, args.tpatt_type, nty) with
      | TYP_if, TY_nty (NTY_pair (_, NTY_pair (_, _))), _ -> .
      | TYP_arrow, TY_nty (NTY_pair (_, _)), _ -> .
      | TYP_fby, TY_nty (NTY_pair (_, _)), _ -> .
      | TYP_merge, TY_nty (NTY_pair (_, NTY_pair (_, _))), _ -> .
      | _ -> .
      end
  | _ -> .

(* same remark as clocking: we are essentially memoizing the nodes we have already constructed. note that currently, at typing phase, all nodes must refer to previously typed node, so when we look up a node it should already exist. but in the future, it might be interesting to allow calls to nodes defined further down, as long as there is no cycle. *)
and get_nnode : type a b.
    boxed_n_node VMap.t -> (a, b) c_node -> boxed_n_node VMap.t * (a, b) n_node =
 fun node_map node ->
  match VMap.find_opt node.cn_name node_map with
  | None ->
      let node_map, n_node = norm_node node_map node in
      (VMap.add node.cn_name (Box_n_node n_node) node_map, n_node)
  | Some (Box_n_node n_node) -> (
      (* by construction, these nodes have the same type, but I'm not sure how to maintain this invariant in node_map *)
      let (CF_desc (n_in, n_out, _, _)) = n_node.nn_desc in
      let (CF_desc (c_in, c_out, _, _)) = node.cn_desc in
      match
        (eq_ty n_in.cpatt_type c_in.cpatt_type, eq_nety n_out.cnepatt_type c_out.cnepatt_type)
      with
      | Some Refl, Some Refl -> (node_map, n_node)
      | _ -> error dummy_loc (UnexpectedNNodeType node.cn_name))
(* should not happen *)

and norm_node : type a b.
    boxed_n_node VMap.t -> (a, b) c_node -> boxed_n_node VMap.t * (a, b) n_node =
 fun node_map cnode ->
  (* we will need to reconstruct the node signature, which implies to add clock information for all the added local vars *)
  let (CF_desc (input, output, temp, n_abs_clocks)) = cnode.cn_desc in
  let loc = cnode.cn_loc in

  (* we will need to go back and forth from clock argument (i.e. referring to variables by their index) and actual clocks (referring to actual variables) *)
  let rec clock_arg_to_clock id = function
    | CKA_var ckv -> CK_var ckv
    | CKA_on (ack, b, io, ind) ->
        let ck = clock_arg_to_clock id ack in
        let (Box_typed_var var) =
          match io with
          | Vinput -> nth_cpatt ind input loc
          | Voutput -> nth_cnepatt ind output loc
          | Vlocal -> nth_cpatt ind temp loc
        in
        begin match eq_bty (snd var) BTY_bool with
        | Some Refl -> CK_on (ck, b, var)
        | None -> error loc (InvalidClockArgType (id, fst var))
        end
  in

  (* first, we build the map from ident to typed_var/clock/var_kind/index (and return the length of the patt)*)
  let rec add_var_nepatt : type a.
      (boxed_typed_var * clock * var_kind * int) VMap.t ->
      a c_ne_patt ->
      var_kind ->
      int ->
      (boxed_typed_var * clock * var_kind * int) VMap.t * int =
   fun vars_map patt kind index ->
    match patt.cnepatt_desc with
    | CPNE_var ((id, bty), ck_a) ->
        ( VMap.add id (Box_typed_var (id, bty), clock_arg_to_clock id ck_a, kind, index) vars_map,
          index + 1 )
    | CPNE_cons ((id, bty), ck_a, nep) ->
        let vars_map =
          VMap.add id (Box_typed_var (id, bty), clock_arg_to_clock id ck_a, kind, index) vars_map
        in
        add_var_nepatt vars_map nep kind (index + 1)
  in
  let add_var_patt : type a.
      (boxed_typed_var * clock * var_kind * int) VMap.t ->
      a c_patt ->
      var_kind ->
      (boxed_typed_var * clock * var_kind * int) VMap.t * int =
   fun vars_map patt kind ->
    match patt.cpatt_desc with
    | CP_unit -> (vars_map, 0)
    | CP_patt nep -> add_var_nepatt vars_map nep kind 0
  in

  let vars_map, _ = add_var_patt VMap.empty input Vinput in
  let vars_map, _ = add_var_nepatt vars_map output Voutput 0 in
  let vars_map, nvars = add_var_patt vars_map temp Vlocal in

  (* then, we type all equations *)
  let node_map, vars_map, vars_list, _, _, eq_list =
    List.fold_left
      (fun env eq -> ceq_to_neq env cnode.cn_name eq)
      (node_map, vars_map, [], CKMap.empty, nvars, [])
      cnode.cn_equs
  in

  (* we reconstruct the new local signature *)
  let rec clock_to_clock_arg = function
    | CK_var ck_var -> CKA_var ck_var
    | CK_on (ck, b, (id, _)) ->
        let _, _, kind, index =
          match VMap.find_opt id vars_map with Some s -> s | None -> error loc (UnknownVar id)
        in
        let ck_a = clock_to_clock_arg ck in
        CKA_on (ck_a, b, kind, index)
  in

  let add_var (Box_c_patt patt) (Box_typed_var ((_, bty) as var), ck) =
    let ck_a = clock_to_clock_arg ck in
    let loc = patt.cpatt_loc in
    let mk desc nty =
      let nep = { cnepatt_desc = desc; cnepatt_type = nty; cnepatt_loc = loc } in
      Box_c_patt { cpatt_desc = CP_patt nep; cpatt_type = TY_nty nty; cpatt_loc = loc }
    in
    match patt.cpatt_desc with
    | CP_unit -> mk (CPNE_var (var, ck_a)) (NTY_bty bty)
    | CP_patt nep -> mk (CPNE_cons (var, ck_a, nep)) (NTY_pair (bty, nep.cnepatt_type))
  in

  (* and we re-construct the signature with the new local variables, converting their clocks along the way *)
  (* we have to add the new variables at the end, otherwise they get shifted and the indices in the signature become corrupted *)
  let unit_patt = { cpatt_desc = CP_unit; cpatt_type = TY_unit; cpatt_loc = loc } in
  let (Box_c_patt n_temp) = List.fold_left add_var (Box_c_patt unit_patt) vars_list in
  let (Box_c_patt n_temp) = concat_c_patt temp n_temp in

  ( node_map,
    {
      nn_name = cnode.cn_name;
      nn_desc = CF_desc (input, output, n_temp, n_abs_clocks);
      nn_equs = List.rev eq_list;
      nn_loc = loc;
    } )

let norm_file node_list =
  let _, node_list =
    List.fold_left
      (fun (node_map, node_list) (Box_c_node node) ->
        let node_map, n_node = get_nnode node_map node in
        (node_map, Box_n_node n_node :: node_list))
      (VMap.empty, []) node_list
  in
  List.rev node_list
