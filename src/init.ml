open Asttypes
open Typed_ast
open Init_ast
open Typed_ast_printer
open Format

type error =
  | IncoherentSignature of string
  | InvalidInit
  | UnknownVar of Ident.t
  | UnknownInitVar of int
  | UnexpectedINodeType of Ident.t
  | Other of string

exception Error of location * error

let main_node : string Option.t ref = ref None

let print_init_var fmt var =
  let alphabet = "αβγδεζηθικλμνξοπρστυφχψω" in
  if var < 0 then eprintf "ERROR in printer: negative clock var!"
    (* we should not raise an error as this function is itself used to report errors *)
  else
    let print_num fmt () = if var >= 24 then fprintf fmt "%d" (var / 24) in
    (* greek letter take 2 bytes, so we have to take chunks of 2 consecutive chars *)
    fprintf fmt "%s%a" (String.sub alphabet (var mod 24 * 2) 2) print_num ()

let print_init fmt = function
  | IN_init -> fprintf fmt "0"
  | IN_notinit -> fprintf fmt "1"
  | IN_var v -> print_init_var fmt v

let report fmt = function
  | IncoherentSignature s ->
      fprintf fmt "internal error in init analysis: incoherent init vs. type signature: %s" s
  | InvalidInit ->
      fprintf fmt
        "this expression is ill-initialized (expected an initialized expression, got a possibly \
         uninitialized expression). (note: the init checker might occasionally reject valid \
         programs; if there is a main node, it is also expected that all its outputs are \
         initialized)"
  | UnknownVar i -> fprintf fmt "internal error in init analysis: unknown var %a" Ident.print_full i
  | UnknownInitVar i ->
      fprintf fmt
        "internal error in init analysis: unknown abstract init var %d (not present in varMap)" i
  | UnexpectedINodeType id ->
      fprintf fmt "internal error in init: t_node -> i_node map has incoherent types for node %a"
        Ident.print_full id
  | Other s -> fprintf fmt "internal error in init analysis: %s" s

let error loc e = raise (Error (loc, e))
let init_file _ = []

module ISet = Set.Make (Int)
module IMap = Map.Make (Int)

let get_var_ind loc id vmap =
  match VMap.find_opt id vmap with None -> error loc (UnknownVar id) | Some init -> init

(* environment for the init variables *)
(* operations are in-place *)
module InitEnv = struct
  (* clock variables are either resolved to init (0) or notinit (1), or variables with constraints *)
  (* like in the paper, we store constraints as a list of predecessors and successors for each variable *)
  type initKind = ResInit | ResNotInit | Var of int list * int list
  type fullInitKind = FResInit | FResNotInit | FResVar of int | FVar of int list * int list
  type posKind = Absent | Covariant | Contravariant | Both
  type t = initKind array ref * int ref
  (* we have to use ref because the size might grow *)

  let empty () : t = (ref (Array.make 16 (Var ([], []))), ref 0)

  let new_var ((arr, n) : t) : int =
    if !n = Array.length !arr then
      arr := Array.init (2 * !n) (fun i -> if i < !n then !arr.(i) else Var ([], []));
    incr n;
    !n - 1

  let printInitKind fmt = function
    | ResInit -> fprintf fmt "ResInit"
    | ResNotInit -> fprintf fmt "ResNotInit"
    | Var (pred, succ) ->
        fprintf fmt "Var (pred: %a; succ: %a)" (print_list pp_print_int ", ") pred
          (print_list pp_print_int ", ") succ

  let printFullInitKind fmt = function
    | FResInit -> fprintf fmt "FResInit"
    | FResNotInit -> fprintf fmt "FResNotInit"
    | FVar (pred, succ) ->
        fprintf fmt "FVar (pred: %a; succ: %a)" (print_list pp_print_int ", ") pred
          (print_list pp_print_int ", ") succ
    | FResVar i -> fprintf fmt "FResVar (%d)" i

  let printPosKind fmt pos =
    let s =
      match pos with
      | Absent -> "Absent"
      | Covariant -> "Covariant"
      | Contravariant -> "Contravariant"
      | Both -> "Both"
    in
    fprintf fmt "%s" s

  let rec unify0 loc ((arr, n) : t) iVar =
    (* printf "unify %d with 0\n" iVar; *)
    begin match !arr.(iVar) with
    | Var (pred, _) -> List.iter (unify0 loc (arr, n)) pred
    | ResInit -> () (* if our pred is 0, fine *)
    | ResNotInit -> error loc InvalidInit
    end;
    !arr.(iVar) <- ResInit

  let rec unify1 loc ((arr, n) : t) iVar =
    (* printf "unify %d with 1\n" iVar; *)
    begin match !arr.(iVar) with
    | Var (_, succ) -> List.iter (unify1 loc (arr, n)) succ
    | ResInit -> error loc InvalidInit
    | ResNotInit -> ()
    end;
    !arr.(iVar) <- ResNotInit

  let addConstraint loc ((arr, n) : t) init1 init2 =
    (* add a constraint init1 <= init2 *)
    match (init1, init2) with
    | IN_init, _ | _, IN_notinit -> () (* trivial constraint *)
    | IN_notinit, IN_init -> error loc InvalidInit
    | IN_var i, IN_init -> unify0 loc (arr, n) i
    | IN_notinit, IN_var j -> unify1 loc (arr, n) j
    | IN_var i, IN_var j ->
        (* add i <= j *)
        begin match (!arr.(i), !arr.(j)) with
        | ResInit, _ | _, ResNotInit -> ()
        | ResNotInit, ResInit -> error loc InvalidInit
        | _, ResInit -> unify0 loc (arr, n) i
        | ResNotInit, _ -> unify1 loc (arr, n) j
        | Var (pred1, succ1), Var (pred2, succ2) ->
            (* printf "adding constraint %d <= %d\n" i j; *)
            !arr.(i) <- Var (pred1, j :: succ1);
            !arr.(j) <- Var (i :: pred2, succ2)
        end

  (* from the indexes of the variable of the input & output variables, simplifies the signature, returns it as well as a map from old abstract variables (before simplification & resolve) to final init values (either resolved, or new abstract variables of the signature) *)
  let genSignature : type a b c.
      t -> a t_patt -> b t_ne_patt -> c t_patt -> int VMap.t -> init IMap.t * (a, b) i_fun_desc =
   fun (oarr, nFullAbsVars) input_patt output_nep temp_patt vmap ->
    (* during simplification, we will need to replace vars by another (i.e. δ_1 <- δ_0), so we use a new type *)
    (* this is sort of Union-Find, and we do path compression *)
    let oarr_cropped = Array.sub !oarr 0 !nFullAbsVars in

    let initToFinit = function
      | ResInit -> FResInit
      | ResNotInit -> FResNotInit
      | Var (pred, succ) -> FVar (pred, succ)
    in
    let arr = Array.map initToFinit oarr_cropped in

    (* printf "oarr: %a\narr: %a\n" (print_list printInitKind "; ") (Array.to_list oarr_cropped)
      (print_list printFullInitKind "; ")
      (Array.to_list arr); *)
    let rec getRoot i =
      (* printf "getRoot %d\n" i; *)
      match arr.(i) with
      | FResVar j ->
          let root = getRoot j in
          arr.(i) <- FResVar root;
          root
      | _ -> i
    in

    (* for each variable, if they are present only in a covariant (i.e. output) position, and if they appear on the right-side of (at most) 1 non-trivial inequality, then we can replace it by its lower bound *)
    (* likewise, if they are present only in a contravariant (i.e. input) position, and if they appear on the left-side of (at most) 1 non-trivial inequality, then we can replace it by its upper bound *)
    (* at each simplification step, we will store this information in the following array *)
    let varPosKind = Array.make !nFullAbsVars Absent in

    let reset_pos () = Array.fill varPosKind 0 !nFullAbsVars Absent in

    (* we call this function with pos = Contravariant for each input variable, and pos = Covariant for each output variable (if pos = Both, output is set to Both; if pos = Absent, output is unchanged) *)
    (* we can assume that preds are not 1 and succs are not 0, otherwise we would also be unified *)
    let add_var_aux pos j =
      let j = getRoot j in

      match (arr.(j), varPosKind.(j)) with
      | FVar _, Absent -> varPosKind.(j) <- pos
      | FVar _, kind when kind = pos || pos = Absent -> ()
      | FVar _, _ -> varPosKind.(j) <- Both
      | _, _ -> ()
    in
    let add_var loc pos (Box_typed_var (id, _)) = add_var_aux pos (get_var_ind loc id vmap) in

    (* from a list of pred or succ at index i, cleans it (remove trivial Init/NotInit or reflexive inequalities, replaces FResInit by actual variables, removes duplicates) *)
    let filter_list var list =
      let add set j =
        let root = getRoot j in
        match arr.(root) with FVar _ when root <> var -> ISet.add root set | _ -> set
      in
      let set = List.fold_left add ISet.empty list in
      List.of_seq (ISet.to_seq set)
    in

    let simpl_var_covariant j =
      match arr.(j) with
      | FVar (pred, succ) ->
          let f_pred = filter_list j pred and f_succ = filter_list j succ in
          begin match (f_pred, f_succ) with
          | [], [] ->
              arr.(j) <- FResInit;
              true
          | [ j' ], [] ->
              arr.(j) <- FResVar j';
              true
          | _ ->
              arr.(j) <- FVar (f_pred, f_succ);
              false
          end
      | _ -> false
    in

    let simpl_var_contravariant i =
      match arr.(i) with
      | FVar (pred, succ) ->
          let f_pred = filter_list i pred and f_succ = filter_list i succ in
          begin match (f_pred, f_succ) with
          | [], [] ->
              arr.(i) <- FResNotInit;
              true
          | [], [ i' ] ->
              arr.(i) <- FResVar i';
              true
          | _ ->
              arr.(i) <- FVar (f_pred, f_succ);
              false
          end
      | _ -> false
    in

    let simpl_var i =
      (* if a variable has been resolved or is present in both covariant & contravariant positions, we do not simplify it further *)
      match (varPosKind.(i), arr.(i)) with
      | Absent, FVar _ ->
          (* absent variables can be simplified in both ways (but not both at once!) (thanksfully, lazy evaluation of or is guaranteed, so if 1 simplification works, the other is not done) *)
          simpl_var_covariant i || simpl_var_contravariant i
      | Covariant, FVar _ -> simpl_var_covariant i
      | Contravariant, FVar _ -> simpl_var_contravariant i
      | _ -> false
    in

    let rec simpl_all () =
      reset_pos ();
      iter_tpatt (add_var input_patt.tpatt_loc Contravariant) input_patt;
      iter_tpatt (add_var temp_patt.tpatt_loc Contravariant) temp_patt;
      iter_tnepatt (add_var output_nep.tnepatt_loc Covariant) output_nep;
      (* printf "before simpl step: %a\n%a\n\n"
        (print_list printFullInitKind "; ")
        (Array.to_list arr) (print_list printPosKind "; ") (Array.to_list varPosKind); *)
      let change = ref false in
      for i = 0 to !nFullAbsVars - 1 do
        (* if the variable was simplified, we might need to change the location of the var it was changed to! *)
        (* i.e. if a covariant var is resolved to a contravariant var, then the latter must now be considered as a Both var (and thus not simplified further) *)
        if simpl_var i then begin
          (* printf "simplified %d\n" i; *)

          (* printf "%a\n%a\n\n"
            (print_list printFullInitKind "; ")
            (Array.to_list arr) (print_list printPosKind "; ") (Array.to_list varPosKind); *)
          begin match arr.(i) with FResVar j -> add_var_aux varPosKind.(i) j | _ -> ()
          end;
          (* printf "done\n"; *)
          change := true
        end
      done;
      if !change then simpl_all ()
    in

    simpl_all ();

    (* printf "\nafter simpl: %a\n\n" (print_list printFullInitKind "; ") (Array.to_list arr); *)

    (* now, we have to reconstruct the signature *)
    (* we keep constraints and old var index -> init in references *)
    let constraints = ref [] and varMap = ref IMap.empty and n_abs_var = ref 0 in

    (* first, we build varMap, and then add all constraints *)
    let rec getVar loc i =
      match IMap.find_opt i !varMap with
      | None ->
          let j = getRoot i in
          if j <> i then begin
            let init = getVar loc j in
            varMap := IMap.add i init !varMap;
            init
          end
          else begin
            let init =
              match arr.(i) with
              | FVar _ ->
                  let ind = !n_abs_var in
                  incr n_abs_var;
                  IN_var ind
              | FResInit -> IN_init
              | FResNotInit -> IN_notinit
              | FResVar _ -> error loc (Other "getRoot returns fResVar")
            in
            varMap := IMap.add i init !varMap;
            init
          end
      | Some j -> j
    in

    (* assumes that varMap has been filled *)
    (* to avoid duplicates, we only add predecessors *)
    let addConstraint loc i =
      if i = getRoot i then
        match getVar loc i with
        | IN_var ind ->
            begin match arr.(i) with
            | FVar (pred, _) ->
                let addPred p =
                  match getVar loc p with
                  | IN_var p' when p' <> ind -> constraints := (p', ind) :: !constraints
                  | IN_notinit ->
                      error loc
                        (Other "error in build_nepatt: found a pred 1 for a non-resolved variable")
                  | _ -> ()
                in
                List.iter addPred pred
                (* List.iter addSucc succ *)
            | _ -> ()
            end
        | _ -> ()
    in

    (* we have to make sure to build the vars corresponding to all abstract clocks, even if they are not in the input/output/temp pattern, since we will need to rebuild the expressions later *)
    for i = 0 to !nFullAbsVars - 1 do
      ignore (getVar input_patt.tpatt_loc i)
    done;
    for i = 0 to !nFullAbsVars - 1 do
      addConstraint input_patt.tpatt_loc i
    done;

    let rec build_nepatt : type a. a t_ne_patt -> a i_ne_patt =
     fun nep ->
      let loc = nep.tnepatt_loc in
      (* function to construct the init_kind corresponding to an abs var (and add it and the constraints to the map if necessary) *)
      let mk desc = { inepatt_desc = desc; inepatt_type = nep.tnepatt_type; inepatt_loc = loc } in
      match nep.tnepatt_desc with
      | TPNE_var v -> mk (IPNE_var (v, getVar loc (get_var_ind loc (fst v) vmap)))
      | TPNE_cons (v, nep') ->
          mk (IPNE_cons (v, getVar loc (get_var_ind loc (fst v) vmap), build_nepatt nep'))
    in

    let build_patt : type a. a t_patt -> a i_patt =
     fun patt ->
      let mk desc =
        { ipatt_desc = desc; ipatt_type = patt.tpatt_type; ipatt_loc = patt.tpatt_loc }
      in
      match patt.tpatt_desc with
      | TP_patt nep -> mk (IP_patt (build_nepatt nep))
      | TP_unit -> mk IP_unit
    in

    let input = build_patt input_patt in
    let output = build_nepatt output_nep in
    let temp = build_patt temp_patt in

    (!varMap, IF_desc (input, output, temp, !n_abs_var, !constraints))
end

let build_prim_desc : type a b. (a, b) typed_prim -> a nety -> b nety -> location -> (a, b) i_prim =
 fun prim nty_in nty_out loc ->
  (* aux function to build the return spec for complex primitives *)
  let mk input output nVars =
    let input_patt =
      {
        ipatt_desc = IP_patt { inepatt_desc = input; inepatt_type = nty_in; inepatt_loc = loc };
        ipatt_type = TY_nty nty_in;
        ipatt_loc = loc;
      }
    in
    let output_patt = { inepatt_desc = output; inepatt_type = nty_out; inepatt_loc = loc } in
    let temp_patt = { ipatt_desc = IP_unit; ipatt_type = TY_unit; ipatt_loc = loc } in
    { ip_prim = prim; ip_desc = IF_desc (input_patt, output_patt, temp_patt, nVars, []) }
  in

  (* we need to name the variables in the signature, since this is the same type as nodes *)
  let dummy_node =
    Ident.make_node ("__internal_init_dummy_node_" ^ Typed_ast_printer.prim_name prim)
  in
  let vbool = (Ident.make_stream "DUMMY_bool" dummy_node, BTY_bool) in
  let vint = (Ident.make_stream "DUMMY_int" dummy_node, BTY_int) in
  let vreal = (Ident.make_stream "DUMMY_real" dummy_node, BTY_real) in
  let getv : type a. a bty -> a typed_var = function
    | BTY_bool -> vbool
    | BTY_int -> vint
    | BTY_real -> vreal
  in

  (* for simple primitives (not init or clock-related), we can automatically build the annotation depending on the nety with all arguments / output on the same init variable : e.g. +: ∀δ, δ * δ -> δ *)
  (* this can even handle polymorphic primitives such as eq :) *)
  (* e.g. for TYP_not, this builds mk (IPNE_var (vbool, IN_var 0)) (IPNE_var (vbool, IN_var 0)) 1 [] *)
  let build_op_annotation () =
    let rec build_ipatt : type a. a nety -> a i_ne_patt =
     fun nty ->
      let desc =
        match nty with
        | NTY_bty bty -> IPNE_var (getv bty, IN_var 0)
        | NTY_pair (bty, nty') ->
            let rest = build_ipatt nty' in
            IPNE_cons (getv bty, IN_var 0, rest)
      in
      { inepatt_desc = desc; inepatt_type = nty; inepatt_loc = loc }
    in
    let input_patt =
      { ipatt_desc = IP_patt (build_ipatt nty_in); ipatt_type = TY_nty nty_in; ipatt_loc = loc }
    in
    let output_patt = build_ipatt nty_out in
    let temp_patt = { ipatt_desc = IP_unit; ipatt_type = TY_unit; ipatt_loc = loc } in
    { ip_prim = prim; ip_desc = IF_desc (input_patt, output_patt, temp_patt, 1, []) }
  in

  (* div, mod and div_f must have their second operand initialized, otherwise we might (depending on the value the compiler chooses for nil) get unexpected divisions by 0 (even if we choose a non-zero value c, we could still do e.g. 1 / (c - pre 0) which would involve a division by zero even if the result would later be unused *)
  let build_div_annotation () =
    (* ∀δ, δ * 0 -> δ *)
    let rec build_inepatt : type a. bool -> a nety -> a i_ne_patt =
     (* if should_init, builds δ * ... * δ * 0; if not, δ * ... * δ *)
     fun should_init nty ->
      let mk desc = { inepatt_desc = desc; inepatt_type = nty; inepatt_loc = loc } in
      match nty with
      | NTY_bty bty -> mk (IPNE_var (getv bty, if should_init then IN_init else IN_var 0))
      | NTY_pair (bty, nty') -> mk (IPNE_cons (getv bty, IN_var 0, build_inepatt should_init nty'))
    in
    let build_ipatt : type a. bool -> a nety -> a i_patt =
     fun should_init nty ->
      {
        ipatt_desc = IP_patt (build_inepatt should_init nty);
        ipatt_type = TY_nty nty;
        ipatt_loc = loc;
      }
    in
    let temp_patt = { ipatt_desc = IP_unit; ipatt_type = TY_unit; ipatt_loc = loc } in

    {
      ip_prim = prim;
      ip_desc = IF_desc (build_ipatt true nty_in, build_inepatt false nty_out, temp_patt, 1, []);
    }
  in

  match prim with
  | TYP_not | TYP_neg | TYP_neg_f | TYP_eq | TYP_neq | TYP_lt | TYP_le | TYP_gt | TYP_ge | TYP_lt_f
  | TYP_le_f | TYP_gt_f | TYP_ge_f | TYP_add | TYP_sub | TYP_mul | TYP_add_f | TYP_sub_f | TYP_mul_f
  | TYP_and | TYP_or | TYP_impl | TYP_if | TYP_int_of_real | TYP_real_of_int ->
      build_op_annotation ()
  | TYP_mod | TYP_div | TYP_div_f -> build_div_annotation ()
  | TYP_arrow ->
      (* ∀δ, δ * 1 -> δ *)
      let (NTY_pair (bty, _)) = nty_in in
      let subpatt =
        {
          inepatt_desc = IPNE_var (getv bty, IN_notinit);
          inepatt_type = NTY_bty bty;
          inepatt_loc = loc;
        }
      in
      mk (IPNE_cons (getv bty, IN_var 0, subpatt)) (IPNE_var (getv bty, IN_var 0)) 1
  | TYP_fby ->
      (* ∀δ, δ * 0 -> δ *)
      let (NTY_pair (bty, _)) = nty_in in
      let subpatt =
        {
          inepatt_desc = IPNE_var (getv bty, IN_init);
          inepatt_type = NTY_bty bty;
          inepatt_loc = loc;
        }
      in
      mk (IPNE_cons (getv bty, IN_var 0, subpatt)) (IPNE_var (getv bty, IN_var 0)) 1
  | TYP_pre bty ->
      (* 0 -> 1 *)
      mk (IPNE_var (getv bty, IN_init)) (IPNE_var (getv bty, IN_notinit)) 0
  | TYP_when (_, bty) ->
      (* ∀δ, 0 * δ -> δ (clock must be initialized) *)
      let subpatt =
        {
          inepatt_desc = IPNE_var (getv bty, IN_var 0);
          inepatt_type = NTY_bty bty;
          inepatt_loc = loc;
        }
      in
      mk (IPNE_cons (getv BTY_bool, IN_init, subpatt)) (IPNE_var (getv bty, IN_var 0)) 1
  | TYP_merge ->
      (* ∀δ, 0 * δ * δ -> δ (clock must be initialized)*)
      let (NTY_pair (_, NTY_pair (bty, _))) = nty_in in
      let subsubpatt =
        {
          inepatt_desc = IPNE_var (getv bty, IN_var 0);
          inepatt_type = NTY_bty bty;
          inepatt_loc = loc;
        }
      in
      let subpatt =
        {
          inepatt_desc = IPNE_cons (getv bty, IN_var 0, subsubpatt);
          inepatt_type = NTY_pair (bty, NTY_bty bty);
          inepatt_loc = loc;
        }
      in
      mk (IPNE_cons (getv BTY_bool, IN_init, subpatt)) (IPNE_var (getv bty, IN_var 0)) 1

let rec init_expr : type a.
    InitEnv.t -> int VMap.t -> boxed_i_node VMap.t -> a t_expr -> boxed_i_node VMap.t * a i_expr =
 fun env vmap node_map expr ->
  let loc = expr.texpr_loc in
  let mk desc inits proofs =
    {
      iexpr_desc = desc;
      iexpr_ty = expr.texpr_ty;
      iexpr_init = NEI_shape (inits, proofs);
      iexpr_loc = loc;
    }
  in
  let handle_fun : type a b. (a, b) init_func -> a i_expr -> (a, b) i_fun_desc -> b i_expr =
   fun ifun iargs (IF_desc (f_input, f_output, _, n_abs_vars, f_constraints)) ->
    let new_vars = Array.init n_abs_vars (fun _ -> InitEnv.new_var env) in
    let add_constraint (i, j) =
      InitEnv.addConstraint loc env (IN_var new_vars.(i)) (IN_var new_vars.(j))
    in
    List.iter add_constraint f_constraints;

    let transform_sign_init = function
      | IN_var var -> IN_var new_vars.(var)
      | IN_init -> IN_init
      | IN_notinit -> IN_notinit
    in

    (* we need to add new abstract variables to the environnement, the constraints of the function signature on these variables, and constraints corresponding to the input *)

    (* handle (args, input_signature) : we must have init(arg) <= init(signature) (contravariant) *)
    let rec handle_nep : type a. a neinits_shape -> a i_ne_patt -> unit =
     fun shape nep ->
      let loc = nep.inepatt_loc in
      match (shape, nep.inepatt_desc, nep.inepatt_type) with
      | NEI_shape (NEI_in initArg, _), IPNE_var (_, initSign), _ ->
          InitEnv.addConstraint loc env initArg (transform_sign_init initSign)
      | ( NEI_shape (NEI_pair (initArg, initArg'), Shape_pair (_, proof')),
          IPNE_cons (_, initSign, nep'),
          _ ) ->
          InitEnv.addConstraint loc env initArg (transform_sign_init initSign);
          handle_nep (NEI_shape (initArg', proof')) nep'
      | NEI_shape (NEI_in _, Shape_bty _), _, NTY_bty _ -> .
      | _ -> .
    in
    begin match f_input.ipatt_desc with
    | IP_unit -> ()
    | IP_patt nep -> handle_nep iargs.iexpr_init nep
    end;

    let rec build_output_init : type a. a i_ne_patt -> a neinits_shape * a nety =
     fun nep ->
      match nep.inepatt_desc with
      | IPNE_var ((_, bty), init) ->
          (NEI_shape (NEI_in (transform_sign_init init), Shape_bty bty), NTY_bty bty)
      | IPNE_cons ((_, bty), init, nep') ->
          let NEI_shape (init', proof'), nty' = build_output_init nep' in
          ( NEI_shape (NEI_pair (transform_sign_init init, init'), Shape_pair (bty, proof')),
            NTY_pair (bty, nty') )
    in
    let output_shape, output_ty = build_output_init f_output in
    (* now we can build the return expression *)
    {
      iexpr_desc = IE_app (ifun, iargs, List.map (fun i -> IN_var i) (Array.to_list new_vars));
      iexpr_ty = output_ty;
      iexpr_init = output_shape;
      iexpr_loc = loc;
    }
  in

  match expr.texpr_desc with
  | TE_const c -> (node_map, mk (IE_const c) (NEI_in IN_init) (Shape_bty (bty_of_const c)))
  | TE_ident (id, bty) ->
      (node_map, mk (IE_ident (id, bty)) (NEI_in (IN_var (get_var_ind loc id vmap))) (Shape_bty bty))
  | TE_pair (e1, e2) -> begin
      let node_map, ie1 = init_expr env vmap node_map e1 in
      let node_map, ie2 = init_expr env vmap node_map e2 in
      match (ie1.iexpr_init, ie2.iexpr_init, expr.texpr_ty) with
      | NEI_shape (NEI_in init1, Shape_bty bty1), NEI_shape (init2, proof2), _ ->
          (node_map, mk (IE_pair (ie1, ie2)) (NEI_pair (init1, init2)) (Shape_pair (bty1, proof2)))
      | _, _, NTY_bty _ -> .
      | _ -> .
    end
  | TE_app (TYF_prim prim, args) ->
      let node_map, iargs = init_expr env vmap node_map args in
      let iprim = build_prim_desc prim args.texpr_ty expr.texpr_ty args.texpr_loc in
      (node_map, handle_fun (ITYF_prim iprim) iargs iprim.ip_desc)
  | TE_app (TYF_node node, args) ->
      let node_map, inode = get_inode node_map node in
      let node_map, iargs = init_expr env vmap node_map args in
      (node_map, handle_fun (ITYF_node inode) iargs inode.in_desc)
  | TE_null_app node ->
      (* same, except there are no input arguments nor args *)
      let node_map, inode = get_inode node_map node in
      let loc = expr.texpr_loc in
      (* we need to add new abstract variables to the environnement, the constraints of the function signature on these variables *)
      let (IF_desc (_, f_output, _, n_abs_vars, f_constraints)) = inode.in_desc in
      let new_vars = Array.init n_abs_vars (fun _ -> InitEnv.new_var env) in
      let add_constraint (i, j) =
        InitEnv.addConstraint loc env (IN_var new_vars.(i)) (IN_var new_vars.(j))
      in
      List.iter add_constraint f_constraints;

      let rec build_output_init : type a. a i_ne_patt -> a neinits_shape * a nety =
       fun nep ->
        match nep.inepatt_desc with
        | IPNE_var ((_, bty), init) -> (NEI_shape (NEI_in init, Shape_bty bty), NTY_bty bty)
        | IPNE_cons ((_, bty), init, nep') ->
            let NEI_shape (init', proof'), nty' = build_output_init nep' in
            (NEI_shape (NEI_pair (init, init'), Shape_pair (bty, proof')), NTY_pair (bty, nty'))
      in
      let output_shape, output_ty = build_output_init f_output in
      (* now we can build the return expression *)
      ( node_map,
        {
          iexpr_desc =
            IE_null_app (ITYF_node inode, List.map (fun i -> IN_var i) (Array.to_list new_vars));
          iexpr_ty = output_ty;
          iexpr_init = output_shape;
          iexpr_loc = loc;
        } )
  | _ -> .

and init_eq env vmap node_map = function
  | TQ_eq (vars, expr) ->
      (* we type the right-hand side, and add contravariant constraints : if x [δ_x] = e [δ_e], then we must have δ_e <= δ_x *)
      let node_map, i_expr = init_expr env vmap node_map expr in
      let loc = expr.texpr_loc in
      let rec handle_nep : type a. a t_ne_patt -> a neinits_shape -> unit =
       fun nep (NEI_shape (inits, proof)) ->
        match (nep.tnepatt_desc, inits, proof) with
        | TPNE_var (id, _), NEI_in init, _ ->
            InitEnv.addConstraint loc env init (IN_var (get_var_ind loc id vmap))
        | TPNE_cons ((id, _), nep'), NEI_pair (init, inits'), Shape_pair (_, proof') ->
            InitEnv.addConstraint loc env init (IN_var (get_var_ind loc id vmap));
            handle_nep nep' (NEI_shape (inits', proof'))
        | TPNE_cons (_, _), NEI_in _, Shape_bty _ -> .
        | _ -> .
      in
      handle_nep vars i_expr.iexpr_init;
      (node_map, IQ_eq (vars, i_expr))
  | TQ_reset (eqs, reset) ->
      (* a reset expression should always be defined *)
      let node_map, i_reset = init_expr env vmap node_map reset in
      let loc = reset.texpr_loc in
      let init =
        match (i_reset.iexpr_init, i_reset.iexpr_ty) with
        | NEI_shape (NEI_in init, _), _ -> init
        | _ -> .
      in
      begin match init with
      | IN_init -> ()
      | IN_notinit -> error loc InvalidInit
      | IN_var i -> InitEnv.unify0 loc env i
      end;
      let node_map, init_eqs =
        List.fold_left
          (fun (node_map, eq_list) eq ->
            let node_map, i_eq = init_eq env vmap node_map eq in
            (node_map, i_eq :: eq_list))
          (node_map, []) eqs
      in
      (node_map, IQ_reset (List.rev init_eqs, i_reset))

and rebuild_single_init loc varMap = function
  | IN_init -> IN_init
  | IN_notinit -> IN_notinit
  | IN_var i ->
      begin match IMap.find_opt i varMap with
      | None -> error loc (UnknownInitVar i)
      | Some init -> init
      end

and rebuild_inits : type a. location -> init IMap.t -> a neinits -> a neinits =
 fun loc varMap -> function
  | NEI_in init -> NEI_in (rebuild_single_init loc varMap init)
  | NEI_pair (init, rest) ->
      NEI_pair (rebuild_single_init loc varMap init, rebuild_inits loc varMap rest)

and rebuild_shape : type a. location -> init IMap.t -> a neinits_shape -> a neinits_shape =
 fun loc varMap (NEI_shape (inits, proof)) -> NEI_shape (rebuild_inits loc varMap inits, proof)

and rebuild_expr : type a. init IMap.t -> a i_expr -> a i_expr =
 fun varMap expr ->
  let mk desc =
    {
      iexpr_desc = desc;
      iexpr_ty = expr.iexpr_ty;
      iexpr_init = rebuild_shape expr.iexpr_loc varMap expr.iexpr_init;
      iexpr_loc = expr.iexpr_loc;
    }
  in
  match expr.iexpr_desc with
  | IE_const _ | IE_ident _ -> mk expr.iexpr_desc
  | IE_pair (e1, e2) -> mk (IE_pair (rebuild_expr varMap e1, rebuild_expr varMap e2))
  | IE_app (f, args, inits) ->
      mk
        (IE_app
           (f, rebuild_expr varMap args, List.map (rebuild_single_init args.iexpr_loc varMap) inits))
  | IE_null_app (f, inits) ->
      mk (IE_null_app (f, List.map (rebuild_single_init expr.iexpr_loc varMap) inits))

and rebuild_eq : type a. init IMap.t -> i_equation -> i_equation =
 fun varMap -> function
  | IQ_eq (vars, expr) -> IQ_eq (vars, rebuild_expr varMap expr)
  | IQ_reset (eqs, cond) -> IQ_reset (List.map (rebuild_eq varMap) eqs, rebuild_expr varMap cond)

(* same remark as expansion: we are essentially memoizing the nodes we have already constructed. note that currently, at typing phase, all nodes must refer to previously typed node, so when we look up a node it should already exist. but in the future, it might be interesting to allow calls to nodes defined further down, as long as there is no cycle. *)
and get_inode : type a b.
    boxed_i_node VMap.t -> (a, b) t_node -> boxed_i_node VMap.t * (a, b) i_node =
 fun node_map node ->
  match VMap.find_opt node.tn_name node_map with
  | None ->
      let node_map, inode = init_node node_map node in
      (VMap.add node.tn_name (Box_i_node inode) node_map, inode)
  | Some (Box_i_node inode) -> (
      (* by construction, these nodes have the same type, but I'm not sure how to maintain this invariant in node_map *)
      let (TN_desc (t_in, t_out, _)) = node.tn_desc in
      let (IF_desc (i_in, i_out, _, _, _)) = inode.in_desc in
      match
        (eq_ty t_in.tpatt_type i_in.ipatt_type, eq_nety t_out.tnepatt_type i_out.inepatt_type)
      with
      | Some Refl, Some Refl -> (node_map, inode)
      | _ -> error dummy_loc (UnexpectedINodeType node.tn_name))
(* should not happen *)

and init_node : type a b.
    boxed_i_node VMap.t -> (a, b) t_node -> boxed_i_node VMap.t * (a, b) i_node =
 fun node_map node ->
  let env = InitEnv.empty () in
  let (TN_desc (input, output, temp)) = node.tn_desc in

  (* create new init variables for each input/output/temp argument *)
  (* we store this both in a map from variable to abs var, and as individual lists to later reconstruct the signature *)
  let add_var vmap (Box_typed_var (id, _)) = VMap.add id (InitEnv.new_var env) vmap in

  let vmap = fold_tpatt add_var VMap.empty input in
  let vmap = fold_tnepatt add_var vmap output in
  let vmap = fold_tpatt add_var vmap temp in

  (* clock all equations *)
  let node_map, init_eqs =
    List.fold_left
      (fun (node_map, eq_list) eq ->
        let node_map, i_eq = init_eq env vmap node_map eq in
        (node_map, i_eq :: eq_list))
      (node_map, []) node.tn_equs
  in

  (* generate signature, and replace init variables (since we resolved and simplified the signature, most variables will change) *)
  let varMap, desc = InitEnv.genSignature env input output temp vmap in

  let init_eqs = List.rev_map (rebuild_eq varMap) init_eqs in

  (* if we are the main node, check that all outputs are initialized *)
  (* i.e. we unify all output variables with 0; if the system does not admit a solution, then an error will be raised at some point *)
  if Option.is_some !main_node && Option.get !main_node = node.tn_name.name then begin
    iter_tnepatt
      (fun (Box_typed_var (id, _)) ->
        InitEnv.unify0 output.tnepatt_loc env (get_var_ind output.tnepatt_loc id vmap))
      output
  end;
  (node_map, { in_name = node.tn_name; in_desc = desc; in_equs = init_eqs; in_loc = node.tn_loc })

let init_nodes node_list =
  let _, node_list =
    List.fold_left
      (fun (node_map, node_list) (Box_t_node node) ->
        let node_map, i_node = get_inode node_map node in
        (node_map, Box_i_node i_node :: node_list))
      (VMap.empty, []) node_list
  in
  let node_list = List.rev node_list in
  (* TODO: check *)
  node_list
