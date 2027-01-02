open Asttypes
open Typed_ast
open Clocked_ast
open Objc_ast
open Norm_ast
open Format

type error =
  | UnknownVar of Ident.t
  | InvalidClockIndex of int
  | InvalidClockArgType of (Ident.t * Ident.t)
  | NonStateFby of Ident.t
  | FbyWithReset
  | ObjcError of string

exception Error of location * error

let error loc err = raise (Error (loc, err))
let error_other loc fmt = kasprintf (fun s -> raise (Error (loc, ObjcError s))) fmt

let report fmt = function
  | UnknownVar id -> fprintf fmt "internal error in objc: unknown variable %a" Ident.print_full id
  | InvalidClockIndex i ->
      fprintf fmt "internal error in objc: clock index %d out of range of abstract clocks" i
  | InvalidClockArgType (var, id) ->
      fprintf fmt
        "internal error in objc: clock signature of var %a refers to non-boolean variable %a"
        Ident.print_full var Ident.print_full id
  | NonStateFby id ->
      fprintf fmt
        "internal error in objc: variable %a is on the left side of an FBY equation, but is not a \
         state variable"
        Ident.print_full id
  | FbyWithReset ->
      fprintf fmt "internal error in objc: found a NEQ_fby with a non-empty reset list"
  | ObjcError s -> fprintf fmt "internal error in objc: %s" s

let find_var loc vars_type id =
  match VMap.find_opt id vars_type with None -> error loc (UnknownVar id) | Some s -> s

let rec control loc ctx ck instr =
  match ck with
  | CK_var abs_ck ->
      if ctx.occ_is_single_clock then instr
      else OCS_case (OCE_var ctx.occ_abs_clocks.(abs_ck), [ instr ], [])
  | CK_on (ck', true, v) -> control loc ctx ck' (OCS_case (OCE_var v, [ instr ], []))
  | CK_on (ck', false, v) -> control loc ctx ck' (OCS_case (OCE_var v, [], [ instr ]))

let rec translate_expr : type a. oc_context -> a n_expr -> a oc_expr =
 fun ctx ne ->
  match ne.nexpr_desc with
  | NE_const c -> OCE_const c
  | NE_ident x -> OCE_var x
  | NE_unop (u, ne) ->
      let oce = translate_expr ctx ne in
      OCE_unop (u, oce)
  | NE_binop (b, ne1, ne2) ->
      let oce1 = translate_expr ctx ne1 and oce2 = translate_expr ctx ne2 in
      OCE_binop (b, oce1, oce2)
  | NE_when (ne, _, _) -> translate_expr ctx ne
  (* here, we drop the when and the variable because the clock is already taken into account (the whole expression will end up in a case) *)
  | NE_if (cond, ne1, ne2) ->
      let oce_cond = translate_expr ctx cond
      and oce1 = translate_expr ctx ne1
      and oce2 = translate_expr ctx ne2 in
      OCE_if (oce_cond, oce1, oce2)

let rec ck_to_expr loc ctx = function
  | CK_var a ->
      if ctx.occ_is_single_clock then
        error_other loc
          "ck_to_expr received un-handled CK_var argument (when ctx.occ_is_single_clock)"
        (* this should be handled by the caller, as we should return an empty expression *)
      else
        (* printf "accessing (2!!) abs clock %d in node %a n_abs_clocks %d\n" a Ident.print_full
                ctx.occ_node_name (Array.length ctx.occ_abs_clocks); *)
        OCE_var ctx.occ_abs_clocks.(a)
  | CK_on (CK_var _, b, x) when ctx.occ_is_single_clock ->
      if b then OCE_var x else OCE_unop (Unop_not, OCE_var x)
  | CK_on (ck, b, x) ->
      OCE_binop
        (Binop_and, ck_to_expr loc ctx ck, if b then OCE_var x else OCE_unop (Unop_not, OCE_var x))

let translate_reset loc ctx = function
  | [] -> None
  | e0 :: exprs ->
      (* since the clock of a reset condition is unrelated to the clock of the condition, for a condition (expr1, ..., expr_n), we reset if ((ck_1 && expr1) || ... || (ck_n && expr_n)) *)
      let translate_e_with_ck ctx (e : bool n_expr) =
        let ck =
          match (e.nexpr_clock, e.nexpr_ty) with NEC_shape (NECK_ck ck, _), _ -> ck | _ -> .
        in
        match ck with
        | CK_var _ when ctx.occ_is_single_clock -> translate_expr ctx e
        | _ -> OCE_binop (Binop_and, ck_to_expr loc ctx ck, translate_expr ctx e)
      in
      let reset_expr =
        List.fold_left
          (fun full_expr e -> OCE_binop (Binop_or, full_expr, translate_e_with_ck ctx e))
          (translate_e_with_ck ctx e0) exprs
      in
      Some reset_expr

let rec translate_assign ctx x nce resets =
  let loc = nce.ncexpr_loc in
  match nce.ncexpr_desc with
  | NCE_expr ne ->
      begin match resets with
      | None -> OCS_assign (x, translate_expr ctx ne)
      | Some (resets, v) ->
          begin match translate_reset loc ctx resets with
          | None -> OCS_assign (x, translate_expr ctx ne)
          | Some reset_expr ->
              OCS_case
                ( reset_expr,
                  [ OCS_assign (x, OCE_const v) ],
                  [ OCS_assign (x, translate_expr ctx ne) ] )
          end
      end
  | NCE_merge (var, nceT, nceF) ->
      OCS_case
        (OCE_var var, [ translate_assign ctx x nceT resets ], [ translate_assign ctx x nceF resets ])

let rec translate_ne_patt : type a. oc_context -> a n_ne_expr_patt -> a oc_ne_expr_patt =
 fun ctx nep ->
  match nep with
  | NEXPNEP_exp e -> OCEXPNEP_exp (translate_expr ctx e)
  | NEXPNEP_patt (e, nep') -> OCEXPNEP_patt (translate_expr ctx e, translate_ne_patt ctx nep')

let translate_patt : type a. oc_context -> a n_expr_patt -> a oc_expr_patt =
 fun ctx p ->
  match p with NEXPP_unit -> OCEXPP_unit | NEXPP_patt e -> OCEXPP_patt (translate_ne_patt ctx e)

let translate_eq eq ctx =
  match eq with
  | NEQ_ce (x, nce, resets) ->
      let ck = match (nce.ncexpr_clock, snd x) with NEC_shape (NECK_ck ck, _), _ -> ck | _ -> . in
      {
        ctx with
        occ_stmts =
          control nce.ncexpr_loc ctx ck (translate_assign ctx x nce resets) :: ctx.occ_stmts;
      }
  | NEQ_fby (x, c, ne, []) ->
      (* replace x (which should be a local variable) by a state variable, and add it to the memory *)
      let id, _ = x in
      let loc = ne.nexpr_loc in
      let ty, ck = find_var loc ctx.occ_vars_type id in
      if ty <> Vlocal then error loc (NonStateFby id);
      let update = function None -> error loc (UnknownVar id) | Some _ -> Some (Vstate, ck) in
      {
        ctx with
        occ_mem = TVSet.add (Box_typed_var x) ctx.occ_mem;
        occ_init = OCS_assign (x, OCE_const c) :: ctx.occ_init;
        occ_vars = TVSet.remove (Box_typed_var x) ctx.occ_vars;
        occ_stmts =
          control ne.nexpr_loc ctx ck (OCS_assign (x, translate_expr ctx ne)) :: ctx.occ_stmts;
        occ_vars_type = VMap.update id update ctx.occ_vars_type;
      }
  | NEQ_fby (_, _, ne, _) -> error ne.nexpr_loc FbyWithReset
  | NEQ_app (patt, f, args, insts_ck, resets) ->
      let oce_args = translate_patt ctx args in
      let o = (Ident.make_obj f.nn_name.name ctx.occ_node_name, f) in
      (* to include less IF's, if the function has only one clock argument, we could move it to base and here control the step call on this clock instead *)
      let loc = patt.tnepatt_loc in
      let call_stmt =
        match insts_ck with
        | [] -> error_other loc "application call with 0 clock variable"
        | [ CK_var _ ] when ctx.occ_is_single_clock -> OCS_step (patt, o, oce_args, [])
        | [ ck ] -> OCS_case (ck_to_expr loc ctx ck, [ OCS_step (patt, o, oce_args, []) ], [])
        | cks -> OCS_step (patt, o, oce_args, List.map (ck_to_expr loc ctx) cks)
      in
      let full_stmts =
        match translate_reset loc ctx resets with
        | None -> call_stmt :: ctx.occ_stmts
        | Some reset_expr ->
            OCS_case (reset_expr, [ OCS_reset o ], []) :: call_stmt :: ctx.occ_stmts
      in
      {
        ctx with
        occ_init = OCS_reset o :: ctx.occ_init;
        occ_insts = Box_oc_node_inst o :: ctx.occ_insts;
        occ_stmts = full_stmts;
      }

let rec join_stmt = function
  | [] -> []
  | [ s ] -> [ s ]
  | OCS_case (x1, s1T, s1F) :: OCS_case (x2, s2T, s2F) :: l when x1 = x2 ->
      let merged = OCS_case (x1, join_stmt (s1T @ s2T), join_stmt (s1F @ s2F)) in
      join_stmt (merged :: l)
  | s :: l -> s :: join_stmt l

let rec ocnepatt_of_cnepatt : type a.
    (Ident.t -> clock_arg -> clock) -> a c_ne_patt -> a oc_ne_c_patt =
 fun f nep ->
  match nep.cnepatt_desc with
  | CPNE_var (x, ck_a) -> OCCNEP_var (x, f (fst x) ck_a)
  | CPNE_cons (x, ck_a, nep') -> OCCNEP_cons (x, f (fst x) ck_a, ocnepatt_of_cnepatt f nep')

let ocpatt_of_cpatt : type a. (Ident.t -> clock_arg -> clock) -> a c_patt -> a oc_c_patt =
 fun f patt ->
  match patt.cpatt_desc with
  | CP_unit -> OCCP_unit
  | CP_patt nep -> OCCP_patt (ocnepatt_of_cnepatt f nep)

let translate_node node =
  let (CF_desc (input, output, vars, n_abs_clocks)) = node.nn_desc in
  let loc = node.nn_loc in

  (* first, we build the map from ident to var_type and instantiated clock *)
  (* we will need to go back and forth from clock argument (i.e. referring to variables by their index) and actual clocks (referring to actual variables) *)
  let rec clock_arg_to_clock id = function
    | CKA_var ckv -> CK_var ckv
    | CKA_on (ack, b, io, ind) ->
        let ck = clock_arg_to_clock id ack in
        let (Box_typed_var var) =
          match io with
          | Vinput -> Clocking.nth_cpatt ind input loc
          | Voutput -> Clocking.nth_cnepatt ind output loc
          | Vlocal -> Clocking.nth_cpatt ind vars loc
        in
        begin match eq_bty (snd var) BTY_bool with
        | Some Refl -> CK_on (ck, b, var)
        | None -> error loc (InvalidClockArgType (id, fst var))
        end
  in

  let rec add_var_nepatt : type a.
      (var_type * clock) VMap.t -> a c_ne_patt -> var_type -> (var_type * clock) VMap.t =
   fun vars_map patt kind ->
    match patt.cnepatt_desc with
    | CPNE_var ((id, _), ck_a) -> VMap.add id (kind, clock_arg_to_clock id ck_a) vars_map
    | CPNE_cons ((id, _), ck_a, nep) ->
        let vars_map = VMap.add id (kind, clock_arg_to_clock id ck_a) vars_map in
        add_var_nepatt vars_map nep kind
  in
  let add_var_patt : type a.
      (var_type * clock) VMap.t -> a c_patt -> var_type -> (var_type * clock) VMap.t =
   fun vars_map patt kind ->
    match patt.cpatt_desc with
    | CP_unit -> vars_map
    | CP_patt nep -> add_var_nepatt vars_map nep kind
  in

  let vars_map = add_var_patt VMap.empty input Vinput in
  let vars_map = add_var_nepatt vars_map output Voutput in
  let vars_map = add_var_patt vars_map vars Vlocal in

  let mk_clock_var i : bool typed_var =
    (Ident.make_stream ("ck_" ^ string_of_int i) node.nn_name, BTY_bool)
  in
  let abs_clocks = if n_abs_clocks > 1 then Array.init n_abs_clocks mk_clock_var else [||] in

  let add_ck vars_map (id, _) = VMap.add id (Vclock, CK_var (-1)) vars_map in
  (* clocks instances have no well-defined clocks as they do not correspond to a lustre stream *)
  let vars_map = Array.fold_left add_ck vars_map abs_clocks in

  let init_ctx =
    {
      occ_mem = TVSet.empty;
      occ_init = [];
      occ_insts = [];
      occ_vars = TVSet.of_list (List.map fst (list_of_cpatt vars));
      occ_stmts = [];
      occ_vars_type = vars_map;
      occ_is_single_clock = n_abs_clocks = 1;
      occ_abs_clocks = abs_clocks;
      occ_node_name = node.nn_name;
    }
  in

  (* we must fold from end to beginning!! this way, state variables are necessarily written to (with fby) before they get read, and they appear correctly in the context *)
  let ctx = List.fold_right translate_eq node.nn_equs init_ctx in

  {
    ocd_name = node.nn_name;
    ocd_mem = ctx.occ_mem;
    ocd_insts = ctx.occ_insts;
    ocd_reset = ctx.occ_init;
    ocd_input = ocpatt_of_cpatt clock_arg_to_clock input;
    ocd_output = ocnepatt_of_cnepatt clock_arg_to_clock output;
    ocd_vars = ctx.occ_vars;
    ocd_vars_type = VMap.map fst ctx.occ_vars_type;
    ocd_is_single_clock = ctx.occ_is_single_clock;
    ocd_abs_clocks = ctx.occ_abs_clocks;
    ocd_stmts = join_stmt ctx.occ_stmts;
  }

let translate_boxed_node (Box_n_node node) = Box_oc_definition (translate_node node)
