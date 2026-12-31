(* the clock calculus and normalization process creates a lot of useless temp variables, e.g. a = temp and temp = ... (or (temp1, temp2) = ...) that we can replace if one of them is a local var *)
(* TODO: we also should simplify variables with the same definition (if e1, e2 are local variables with the same definition, then we should merge them) *)

(* the idea is that each local variable which is defined alone (i.e. not an expression (x, y, ...) = f(...)) and only used once is replaced by its definition, if it is compatible with a context *)
(* from most permissive to most constraining, a definition can be another local variable, an expression, a merge cexpr, or an function call/fby (i.e. full eq) *)
(* for example, if y is defined by y = z, then we can always replace it, even in an expression such as `expr when y`, but not if it is simply an expr; if y is defined by y = f(...), we can only replace it in an expression z = y (but not z = y + y) *)

(* step 1: traverse the equations; for each variable, add its definition in a map (with one single match) *)
(* step 2: traverse the equations again; for each variable, count the number of usages and its kind (clocks can affect the var_use but not the count) *)
(* step 3: for each variable, determine whether we can replace it (i.e. if it is local, only used once OR is replaced by another variable (which does not increase the complexity), and if its definition is lower than its use) (e.g. make a function 'a var_def -> int, var_use -> int, and compare) *)
(* step 4: remove all equations defining now replaced local variables *)
(* step 5: traverse the equations again; for each read of a replacable variable (including in clocks!), overwrite it by the stored definition. IMPORTANT !! we must also recursively build the definitions themselves (to include cases such as x=1; y=x; z=y) *)
(* step 6: remove the now unused variables from the signature *)

open Asttypes
open Typed_ast
open Clocked_ast
open Norm_ast
open Typing
open Typed_ast_printer
open Format

(* represents the definition of a variable of type 'a *)
type _ var_def =
  | Def_ident : 'a typed_var -> 'a var_def
  | Def_expr : 'a n_expr -> 'a var_def
  | Def_cexpr : 'a n_cexpr -> 'a var_def (* only a merge *)
  | Def_fby : 'a const * 'a n_expr * bool n_expr list -> 'a var_def
  | Def_app :
      'b bty * ('a, 'b) n_node * 'a n_expr_patt * clock list * bool n_expr list
      -> 'b var_def
  | Def_patt_app : 'a var_def (* (x, y) = f(...): we cannot replace the variable *)

and boxed_var_def = Box_var_def : 'a var_def -> boxed_var_def

(* from most permissive to most restrictive *)
let var_def_rank (Box_var_def v) =
  match v with
  | Def_ident _ -> 0
  | Def_expr _ -> 1
  | Def_cexpr _ -> 2
  | Def_fby _ | Def_app _ -> 3
  | Def_patt_app -> 4

(* represents the usage of a variable of type 'a : for example, Use_expr means that we can replace this variable by an ident or an expr (but not a cexpr or an eq) *)
type var_use = Use_ident | Use_expr | Use_cexpr | Use_eq

(* from most restrictive to less restrictive *)
(* we can replace a variable if var_def_rank <= var_use_rank *)
let var_use_rank = function Use_ident -> 0 | Use_expr -> 1 | Use_cexpr -> 2 | Use_eq -> 3

let most_restrictive_use use1 use2 =
  let rank1 = var_use_rank use1 and rank2 = var_use_rank use2 in
  if rank1 < rank2 then use1 else use2

type error =
  | UnfilledDefMap of Ident.t
  | IncoherentReplace of Ident.t * string * boxed_var_def
  | IncoherentReplaceType : Ident.t * 'a bty * 'b bty -> error
  | UnknownClockVar of int
  | UnknownNode of Ident.t
  | UnexpectedNNodeType of Ident.t
  | Other of string

exception Error of location * error

let error loc err = raise (Error (loc, err))
let error_ loc fmt = kasprintf (fun s -> raise (Error (loc, Other s))) fmt

let report fmt = function
  | UnfilledDefMap x ->
      fprintf fmt "internal error in simpl_dataflow: definition map not filled for variable %a"
        Ident.print_full x
  | IncoherentReplace (x, ctx, Box_var_def def) ->
      let def_str =
        match def with
        | Def_ident _ -> "ident"
        | Def_expr _ -> "expr"
        | Def_cexpr _ -> "cexpr"
        | Def_fby _ -> "fby"
        | Def_app _ -> "app"
        | Def_patt_app -> "patt_app"
      in
      fprintf fmt
        "internal error in simpl_dataflow: incoherent replacement for variable %a: found %s in \
         context %s"
        Ident.print_full x def_str ctx
  | IncoherentReplaceType (x, bty1, bty2) ->
      fprintf fmt
        "internal error in simpl_dataflow: type mismatch for replacement of variable %a of type \
         %a: found %a"
        Ident.print_full x print_bty bty1 print_bty bty2
  | UnknownClockVar i ->
      fprintf fmt "internal error in simpl_dataflow: unknown clock variable %d (not in clock_map)" i
  | UnknownNode id ->
      fprintf fmt "internal error in simpl_dataflow: unknown node %a (not in nodes_map)"
        Ident.print_full id
  | UnexpectedNNodeType id ->
      fprintf fmt "internal error in simpl_dataflow: nodes_map has incoherent types for node %a"
        Ident.print_full id
  | Other s -> fprintf fmt "%s" s

module EMap = Map.Make (struct
  type t = n_eq

  let compare = compare
end)

module ISet = Set.Make (Int)
module IMap = Map.Make (Int)

let rec fold_cnepatt : type b. ('a -> boxed_typed_var -> 'a) -> 'a -> b c_ne_patt -> 'a =
 fun f init nep ->
  match nep.cnepatt_desc with
  | CPNE_var (x, _) -> f init (Box_typed_var x)
  | CPNE_cons (x, _, nep') -> fold_cnepatt f (f init (Box_typed_var x)) nep'

let fold_cpatt : type b. ('a -> boxed_typed_var -> 'a) -> 'a -> b c_patt -> 'a =
 fun f init patt ->
  match patt.cpatt_desc with CP_unit -> init | CP_patt nep -> fold_cnepatt f init nep

let rec fold_neexprpatt : type b. ('a -> boxed_n_expr -> 'a) -> 'a -> b n_ne_expr_patt -> 'a =
 fun f init -> function
  | NEXPNEP_exp e -> f init (Box_n_expr e)
  | NEXPNEP_patt (e, nep) -> fold_neexprpatt f (f init (Box_n_expr e)) nep

let fold_exprpatt : type b. ('a -> boxed_n_expr -> 'a) -> 'a -> b n_expr_patt -> 'a =
 fun f init -> function NEXPP_unit -> init | NEXPP_patt nep -> fold_neexprpatt f init nep

let fold_tpatt : type b. ('a -> boxed_typed_var -> 'a) -> 'a -> b t_patt -> 'a =
 fun f init patt ->
  match patt.tpatt_desc with TP_unit -> init | TP_patt nep -> fold_tnepatt f init nep

let find_rep : type a. location -> a typed_var -> boxed_var_def VMap.t -> a var_def Option.t =
 fun loc (x, bty) replace_map ->
  match VMap.find_opt x replace_map with
  | None | Some (Box_var_def Def_patt_app) -> None
  | Some (Box_var_def (Def_ident (x', bty'))) ->
      let Refl = eq_bty_err bty bty' loc "find_rep with ident" in
      Some (Def_ident (x', bty'))
  | Some (Box_var_def (Def_expr e)) ->
      let Refl = eq_bty_err bty e.nexpr_ty loc "find_rep with expr" in
      Some (Def_expr e)
  | Some (Box_var_def (Def_cexpr ce)) ->
      let Refl = eq_bty_err bty ce.ncexpr_ty loc "find_rep with ncexpr" in
      Some (Def_cexpr ce)
  | Some (Box_var_def (Def_fby (cst, e, resets))) ->
      let Refl = eq_bty_err bty e.nexpr_ty loc "find_rep with fby" in
      Some (Def_fby (cst, e, resets))
  | Some (Box_var_def (Def_app (bty', f, args, cks, resets))) ->
      let Refl = eq_bty_err bty bty' loc "find_rep with app" in
      Some (Def_app (bty', f, args, cks, resets))

let find_rep_ck loc ckv clock_map =
  match IMap.find_opt ckv clock_map with
  | None -> error loc (UnknownClockVar ckv)
  | Some ckv' -> ckv'

(* step 1: construct the definition of each local & output variable *)
let build_def_eq def_map eq =
  let mk x desc def_map = VMap.add x (Box_var_def desc) def_map in
  match eq with
  | NEQ_ce
      ( (x, _),
        { ncexpr_desc = NCE_expr { nexpr_desc = NE_ident var; _ }; ncexpr_loc = loc; _ },
        None ) ->
      (* here, we have to be careful, because if we have e.g. a = . fby . and b = a, b should be defined as a fby (i.e. the def of a) and not just an ident *)
      begin match find_rep loc var def_map with
      | None -> mk x (Def_ident var) def_map
      | Some def -> mk x def def_map
      end
  | NEQ_ce ((x, _), { ncexpr_desc = NCE_expr e; _ }, None) -> mk x (Def_expr e) def_map
  | NEQ_ce ((x, _), nce, None) -> mk x (Def_cexpr nce) def_map
  | NEQ_ce (_, ce, Some _) -> error_ ce.ncexpr_loc "found a NEQ_ce with non-None reset"
  | NEQ_fby ((x, _), c, e, resets) -> mk x (Def_fby (c, e, resets)) def_map
  | NEQ_app ({ tnepatt_desc = TPNE_var (x, bty); _ }, f, args, cks, resets) ->
      mk x (Def_app (bty, f, args, cks, resets)) def_map
  | NEQ_app (nep, _, _, _, _) ->
      fold_tnepatt (fun def_map (Box_typed_var (x, _)) -> mk x Def_patt_app def_map) def_map nep

(* step 2: examine the usage of each variable *)
(* we keep a map from Ident to (var_use, count) *)

let add_use x use use_map =
  let update = function
    | None -> Some (use, 1)
    | Some (old_use, old_count) -> Some (most_restrictive_use old_use use, old_count + 1)
  in
  VMap.update x update use_map

(* for clock, we set the use to Use_ident but we do not increase the count *)
let add_use_clock x use_map =
  let update = function
    | None -> Some (Use_ident, 0)
    | Some (_, old_count) -> Some (Use_ident, old_count)
  in
  VMap.update x update use_map

let rec build_use_clock use_map = function
  | CK_var _ -> use_map
  | CK_on (ck', _, (x, _)) -> build_use_clock (add_use_clock x use_map) ck'

let rec build_use_neclocks : type a. (var_use * int) VMap.t -> a neclocks -> (var_use * int) VMap.t
    =
 fun use_map -> function
  | NECK_ck ck -> build_use_clock use_map ck
  | NECK_pair (ck, cks) -> build_use_neclocks (build_use_clock use_map ck) cks

let build_use_neclocks_shape : type a.
    (var_use * int) VMap.t -> a neclocks_shape -> (var_use * int) VMap.t =
 fun use_map (NEC_shape (neck, _)) -> build_use_neclocks use_map neck

let rec build_use_nexpr : type a. (var_use * int) VMap.t -> a n_expr -> (var_use * int) VMap.t =
 fun use_map expr ->
  let use_map = build_use_neclocks_shape use_map expr.nexpr_clock in
  match expr.nexpr_desc with
  | NE_const _ -> use_map
  | NE_ident (x, _) -> add_use x Use_expr use_map
  | NE_unop (_, e) -> build_use_nexpr use_map e
  | NE_binop (_, e1, e2) -> build_use_nexpr (build_use_nexpr use_map e1) e2
  | NE_if (cond, e1, e2) -> build_use_nexpr (build_use_nexpr (build_use_nexpr use_map cond) e1) e2
  | NE_when (e, _, (x, _)) -> build_use_nexpr (add_use x Use_ident use_map) e

let rec build_use_ncexpr : type a. (var_use * int) VMap.t -> a n_cexpr -> (var_use * int) VMap.t =
 fun use_map nce ->
  let use_map = build_use_neclocks_shape use_map nce.ncexpr_clock in
  match nce.ncexpr_desc with
  | NCE_expr { nexpr_desc = NE_ident (x, _); _ } -> add_use x Use_cexpr use_map
  | NCE_expr e -> build_use_nexpr use_map e
  | NCE_merge ((x, _), nce1, nce2) ->
      build_use_ncexpr (build_use_ncexpr (add_use x Use_ident use_map) nce1) nce2

let build_use_eq use_map = function
  | NEQ_ce (_, { ncexpr_desc = NCE_expr { nexpr_desc = NE_ident (x, _); _ }; _ }, None) ->
      add_use x Use_eq use_map
  | NEQ_ce (_, nce, None) -> build_use_ncexpr use_map nce
  | NEQ_ce (_, ce, Some _) -> error_ ce.ncexpr_loc "found a NEQ_ce with non-None reset"
  | NEQ_fby (_, _, ne, resets) -> List.fold_left build_use_nexpr (build_use_nexpr use_map ne) resets
  | NEQ_app (_, _, patt, _, resets) ->
      let use_map =
        fold_exprpatt (fun use_map (Box_n_expr e) -> build_use_nexpr use_map e) use_map patt
      in
      List.fold_left build_use_nexpr use_map resets

(* step 3: for each local variable satisfying the condition, add its replacement *)
let add_replace loc def_map use_map replace_map (Box_typed_var ((x, _) as var)) =
  match (VMap.find_opt x def_map, VMap.find_opt x use_map) with
  | None, _ -> error loc (UnfilledDefMap x)
  | def, None | def, Some (_, 0) ->
      (* the variable is unused: we can just order to remove it by adding it to the map, with an arbitrary replacement *)
      (* however, we cannot do that if the variable is defined in a pattern (e.g. (x, y) = f(), x is used but y unused) *)
      begin match def with
      | Some (Box_var_def Def_patt_app) -> replace_map
      | _ -> VMap.add x (Box_var_def (Def_ident var)) replace_map
      end
  | Some def, Some (use, 1) | Some (Box_var_def (Def_ident _) as def), Some (use, _) ->
      (* we can replace if var_def_rank <= var_use_rank *)
      if var_def_rank def <= var_use_rank use then VMap.add x def replace_map else replace_map
  | _ -> replace_map (* we do not replace a variable used at least 2 times *)

(* step 4: remove all equations defining a replaced local variable *)
let should_keep_eq replace_map = function
  | NEQ_ce ((x, _), _, _)
  | NEQ_fby ((x, _), _, _, _)
  | NEQ_app ({ tnepatt_desc = TPNE_var (x, _); _ }, _, _, _, _) ->
      not (VMap.mem x replace_map)
  | _ -> true (* always keep function calls with multiple return variable *)

(* step 5: replace all variables, as instructed by the map *)

(* helper functions to build a form of a lesser rank from a base definition and compatible definition *)
(* do NOT handle clocks *)

(* get an ident from an ident definition *)
let rec ident_of_rep : type a. location -> a typed_var -> boxed_var_def VMap.t -> a typed_var =
 fun loc var replace_map ->
  match find_rep loc var replace_map with
  | None -> var
  | Some (Def_ident nvar) -> nvar
  | Some def -> error loc (IncoherentReplace (fst var, "ident", Box_var_def def))

(* get an expr from an ident or expr definition *)
and expr_of_rep : type a.
    location -> a typed_var -> boxed_var_def VMap.t -> int IMap.t -> a n_expr -> a n_expr =
 fun loc var replace_map clock_map expr ->
  match find_rep loc var replace_map with
  | None -> expr
  | Some (Def_ident x) -> { expr with nexpr_desc = NE_ident x }
  | Some (Def_expr e) -> replace_use_nexpr replace_map clock_map e
  | Some def -> error expr.nexpr_loc (IncoherentReplace (fst var, "expr", Box_var_def def))

(* get a cexpr from an ident, expr or cexpr definition *)
and cexpr_of_rep : type a.
    location -> a typed_var -> boxed_var_def VMap.t -> int IMap.t -> a n_cexpr -> a n_cexpr =
 fun loc var replace_map clock_map ce ->
  match find_rep loc var replace_map with
  | None -> ce
  | Some (Def_ident x) ->
      let expr =
        {
          nexpr_desc = NE_ident x;
          nexpr_ty = snd x;
          nexpr_loc = ce.ncexpr_loc;
          nexpr_clock = ce.ncexpr_clock;
        }
      in
      { ce with ncexpr_desc = NCE_expr expr }
  | Some (Def_expr e) ->
      { ce with ncexpr_desc = NCE_expr (replace_use_nexpr replace_map clock_map e) }
  | Some (Def_cexpr cexpr) -> replace_use_ncexpr replace_map clock_map cexpr
  | Some def -> error ce.ncexpr_loc (IncoherentReplace (fst var, "cexpr", Box_var_def def))

(* get an eq from any definition (to handle an equation x = y, call eq_of_rep loc y replace_map clocks x) *)
and eq_of_rep : type a.
    location ->
    a typed_var ->
    boxed_var_def VMap.t ->
    int IMap.t ->
    a neclocks_shape ->
    a typed_var ->
    n_eq =
 fun loc y replace_map clock_map ck x ->
  (* original equation: x = y *)
  let ck = replace_use_neclocks_shape loc replace_map clock_map ck in
  let bty = snd x in
  let mk_cexpr cexpr = NEQ_ce (x, cexpr, None) in
  let mk_expr expr =
    mk_cexpr { ncexpr_desc = NCE_expr expr; ncexpr_ty = bty; ncexpr_loc = loc; ncexpr_clock = ck }
  in
  let mk_var var =
    mk_expr { nexpr_desc = NE_ident var; nexpr_ty = bty; nexpr_loc = loc; nexpr_clock = ck }
  in
  match find_rep loc y replace_map with
  | None -> mk_var y
  | Some (Def_ident x) -> mk_var x
  | Some (Def_expr expr) -> mk_expr (replace_use_nexpr replace_map clock_map expr)
  | Some (Def_cexpr cexpr) -> mk_cexpr (replace_use_ncexpr replace_map clock_map cexpr)
  | Some (Def_fby (c, e, resets)) ->
      NEQ_fby (x, c, replace_use_nexpr replace_map clock_map e, resets)
  | Some (Def_app (_, f, args, cks, resets)) ->
      let nep = { tnepatt_desc = TPNE_var x; tnepatt_type = NTY_bty bty; tnepatt_loc = loc } in
      replace_use_eq replace_map clock_map (NEQ_app (nep, f, args, cks, resets))
  | Some def -> error loc (IncoherentReplace (fst x, "eq", Box_var_def def))

and replace_use_clock loc replace_map clock_map = function
  | CK_var ck -> CK_var (find_rep_ck loc ck clock_map)
  | CK_on (ck', b, var) -> (
      let ck' = replace_use_clock loc replace_map clock_map ck' in
      match find_rep loc var replace_map with
      | None -> CK_on (ck', b, var)
      | Some (Def_ident n_var) -> CK_on (ck', b, n_var)
      | Some def -> error loc (IncoherentReplace (fst var, "ident (in clock)", Box_var_def def)))

and replace_use_neclocks : type a.
    location -> boxed_var_def VMap.t -> int IMap.t -> a neclocks -> a neclocks =
 fun loc replace_map clock_map -> function
  | NECK_ck ck -> NECK_ck (replace_use_clock loc replace_map clock_map ck)
  | NECK_pair (ck, cks) ->
      NECK_pair
        ( replace_use_clock loc replace_map clock_map ck,
          replace_use_neclocks loc replace_map clock_map cks )

and replace_use_neclocks_shape : type a.
    location -> boxed_var_def VMap.t -> int IMap.t -> a neclocks_shape -> a neclocks_shape =
 fun loc replace_map clock_map (NEC_shape (neck, proof)) ->
  NEC_shape (replace_use_neclocks loc replace_map clock_map neck, proof)

and replace_use_nexpr : type a. boxed_var_def VMap.t -> int IMap.t -> a n_expr -> a n_expr =
 fun replace_map clock_map expr ->
  let loc = expr.nexpr_loc in
  let mk desc = { expr with nexpr_desc = desc } in
  let n_expr =
    match expr.nexpr_desc with
    | NE_const _ -> expr
    | NE_ident x -> expr_of_rep loc x replace_map clock_map expr
    | NE_unop (u, e) -> mk (NE_unop (u, replace_use_nexpr replace_map clock_map e))
    | NE_binop (b, e1, e2) ->
        mk
          (NE_binop
             ( b,
               replace_use_nexpr replace_map clock_map e1,
               replace_use_nexpr replace_map clock_map e2 ))
    | NE_if (cond, e1, e2) ->
        mk
          (NE_if
             ( replace_use_nexpr replace_map clock_map cond,
               replace_use_nexpr replace_map clock_map e1,
               replace_use_nexpr replace_map clock_map e2 ))
    | NE_when (e, b, var) ->
        mk
          (NE_when (replace_use_nexpr replace_map clock_map e, b, ident_of_rep loc var replace_map))
  in
  {
    n_expr with
    nexpr_clock = replace_use_neclocks_shape loc replace_map clock_map n_expr.nexpr_clock;
  }

and replace_use_ncexpr : type a. boxed_var_def VMap.t -> int IMap.t -> a n_cexpr -> a n_cexpr =
 fun replace_map clock_map nce ->
  let loc = nce.ncexpr_loc in
  let mk desc = { nce with ncexpr_desc = desc } in
  let n_nce =
    match nce.ncexpr_desc with
    | NCE_expr { nexpr_desc = NE_ident x; _ } -> cexpr_of_rep loc x replace_map clock_map nce
    | NCE_expr e -> mk (NCE_expr (replace_use_nexpr replace_map clock_map e))
    | NCE_merge (x, nce1, nce2) ->
        mk
          (NCE_merge
             ( ident_of_rep loc x replace_map,
               replace_use_ncexpr replace_map clock_map nce1,
               replace_use_ncexpr replace_map clock_map nce2 ))
  in
  {
    n_nce with
    ncexpr_clock = replace_use_neclocks_shape loc replace_map clock_map n_nce.ncexpr_clock;
  }

and replace_use_eq replace_map clock_map = function
  | NEQ_ce
      ( x,
        {
          ncexpr_desc = NCE_expr { nexpr_desc = NE_ident y; _ };
          ncexpr_loc = loc;
          ncexpr_clock = ck;
          _;
        },
        None ) ->
      eq_of_rep loc y replace_map clock_map ck x
  | NEQ_ce (x, nce, None) -> NEQ_ce (x, replace_use_ncexpr replace_map clock_map nce, None)
  | NEQ_ce (_, ce, Some _) -> error_ ce.ncexpr_loc "found a NEQ_ce with non-None reset"
  | NEQ_fby (x, c, ne, resets) ->
      NEQ_fby
        ( x,
          c,
          replace_use_nexpr replace_map clock_map ne,
          List.map (replace_use_nexpr replace_map clock_map) resets )
  | NEQ_app (vars, f, args, cks, resets) ->
      let rec map_nepatt : type a. a n_ne_expr_patt -> a n_ne_expr_patt = function
        | NEXPNEP_exp e -> NEXPNEP_exp (replace_use_nexpr replace_map clock_map e)
        | NEXPNEP_patt (e, nep) ->
            NEXPNEP_patt (replace_use_nexpr replace_map clock_map e, map_nepatt nep)
      in
      let map_patt : type a. a n_expr_patt -> a n_expr_patt = function
        | NEXPP_unit -> NEXPP_unit
        | NEXPP_patt nep -> NEXPP_patt (map_nepatt nep)
      in
      NEQ_app
        ( vars,
          f,
          map_patt args,
          List.map (replace_use_clock vars.tnepatt_loc replace_map clock_map) cks,
          List.map (replace_use_nexpr replace_map clock_map) resets )

(* now, there might be some unused clock variables since we removed local variables: we have to replace them *)
let rec add_ck_clock set = function
  | CK_var x -> ISet.add x set
  | CK_on (ck', _, _) -> add_ck_clock set ck'

let rec add_ck_neclocks : type a. ISet.t -> a neclocks -> ISet.t =
 fun set -> function
  | NECK_ck ck -> add_ck_clock set ck
  | NECK_pair (ck, cks) -> add_ck_neclocks (add_ck_clock set ck) cks

let add_ck_neclocks_shape : type a. ISet.t -> a neclocks_shape -> ISet.t =
 fun set (NEC_shape (neck, _)) -> add_ck_neclocks set neck

let rec add_ck_nexpr : type a. ISet.t -> a n_expr -> ISet.t =
 fun set expr ->
  let set = add_ck_neclocks_shape set expr.nexpr_clock in
  match expr.nexpr_desc with
  | NE_const _ | NE_ident _ -> set
  | NE_unop (_, e) -> add_ck_nexpr set e
  | NE_binop (_, e1, e2) -> add_ck_nexpr (add_ck_nexpr set e1) e2
  | NE_if (cond, e1, e2) -> add_ck_nexpr (add_ck_nexpr (add_ck_nexpr set cond) e1) e2
  | NE_when (e, _, _) -> add_ck_nexpr set e

let rec add_ck_ncexpr : type a. ISet.t -> a n_cexpr -> ISet.t =
 fun set nce ->
  let set = add_ck_neclocks_shape set nce.ncexpr_clock in
  match nce.ncexpr_desc with
  | NCE_expr e -> add_ck_nexpr set e
  | NCE_merge (_, nce1, nce2) -> add_ck_ncexpr (add_ck_ncexpr set nce1) nce2

let add_ck_eq set = function
  | NEQ_ce (_, nce, None) -> add_ck_ncexpr set nce
  | NEQ_ce (_, ce, Some _) -> error_ ce.ncexpr_loc "found a NEQ_ce with non-None reset"
  | NEQ_fby (_, _, ne, resets) -> List.fold_left add_ck_nexpr (add_ck_nexpr set ne) resets
  | NEQ_app (_, _, patt, cks, resets) ->
      let set = fold_exprpatt (fun use_map (Box_n_expr e) -> add_ck_nexpr use_map e) set patt in
      let set = List.fold_left add_ck_clock set cks in
      List.fold_left add_ck_nexpr set resets

let rem_unused_clocks node =
  let (CF_desc (input, output, temp, _)) = node.nn_desc in

  let rec add_cka set = function
    | CKA_var a -> ISet.add a set
    | CKA_on (ck', _, _, _) -> add_cka set ck'
  in
  let add_var_cka set (_, ck_a) = add_cka set ck_a in

  (* first, build the set of all used clocks (both in the signature and the equations) *)
  let set = List.fold_left add_var_cka ISet.empty (list_of_cpatt input) in
  let set = List.fold_left add_var_cka set (list_of_cnepatt output) in
  let set = List.fold_left add_var_cka set (list_of_cpatt temp) in
  let set = List.fold_left add_ck_eq set node.nn_equs in

  (* from this set, compute a map of replacements *)
  let add_ck ck map =
    match IMap.find_opt ck map with None -> IMap.add ck (IMap.cardinal map) map | Some _ -> map
  in

  let map = ISet.fold add_ck set IMap.empty in

  (* replace all the variables in the signature and equations *)
  let rec update_ck_arg loc = function
    | CKA_var v -> CKA_var (find_rep_ck loc v map)
    | CKA_on (cka, b, kind, index) -> CKA_on (update_ck_arg loc cka, b, kind, index)
  in
  let rec update_args_nepatt : type a. a c_ne_patt -> a c_ne_patt =
   fun nep ->
    let mk desc = { nep with cnepatt_desc = desc } in
    match nep.cnepatt_desc with
    | CPNE_var (x, ck) -> mk (CPNE_var (x, update_ck_arg nep.cnepatt_loc ck))
    | CPNE_cons (x, ck, nep') ->
        mk (CPNE_cons (x, update_ck_arg nep.cnepatt_loc ck, update_args_nepatt nep'))
  in
  let update_args_patt : type a. a c_patt -> a c_patt =
   fun patt ->
    match patt.cpatt_desc with
    | CP_unit -> patt
    | CP_patt nep -> { patt with cpatt_desc = CP_patt (update_args_nepatt nep) }
  in

  let n_abs_cks = ISet.cardinal set in

  ( {
      node with
      nn_desc =
        CF_desc (update_args_patt input, update_args_nepatt output, update_args_patt temp, n_abs_cks);
      nn_equs = List.map (replace_use_eq VMap.empty map) node.nn_equs;
    },
    set )

(* then, replace all the clocks in the signature and the equations *)
(* ck_set is the set of clock that we keep for the node (e.g. if we remove clocks 1 & 3 counting from 0, ck_set = {0, 2, 4, 5, ...}) *)

let rec simpl_dataflow node ck_set =
  let loc = node.nn_loc in
  let (CF_desc (input, output, locals, n_abs_ck)) = node.nn_desc in

  let def_map = List.fold_left build_def_eq VMap.empty node.nn_equs in

  let use_map = List.fold_left build_use_eq VMap.empty node.nn_equs in

  let replace_map = fold_cpatt (add_replace loc def_map use_map) VMap.empty locals in

  let new_equs = List.filter (should_keep_eq replace_map) node.nn_equs in

  (* for now, we keep the same clock variables *)
  let id_map = ref IMap.empty in
  for i = 0 to n_abs_ck - 1 do
    id_map := IMap.add i i !id_map
  done;
  let new_equs = List.map (replace_use_eq replace_map !id_map) new_equs in

  (* now, some clock variables might be unused. we have to find them and remove them, and update the signature and all equations *)

  (* Format.printf "for node %a, replace_map keys %a\n" Ident.print_full node.nn_name
    (print_list Ident.print_full ", ")
    (List.map fst (List.of_seq (VMap.to_seq replace_map))); *)

  (* we also have to remove all the replaced variables from the locals signature, and update all the clock arguments indices (since they refer to a position in the list of locals, we have to shift whenever necessary) *)
  let locals_list = list_of_cpatt locals in
  (* this maps old indices in the list of locals to new indices *)
  let updated_index = Array.make (List.length locals_list) 0 in
  let rec rem_patt old_index new_index (Box_c_patt cpatt) =
    (* if we keep the first variable, then updated_index.(old_index) <- new_index *)
    let loc = cpatt.cpatt_loc in
    match cpatt.cpatt_desc with
    | CP_unit -> Box_c_patt cpatt
    | CP_patt { cnepatt_desc = CPNE_var ((x, _), _); _ } ->
        if VMap.mem x replace_map then
          Box_c_patt { cpatt_desc = CP_unit; cpatt_type = TY_unit; cpatt_loc = loc }
        else begin
          updated_index.(old_index) <- new_index;
          Box_c_patt cpatt
        end
    | CP_patt { cnepatt_desc = CPNE_cons (x, ck, nep); _ } -> begin
        let p_nep =
          { cpatt_desc = CP_patt nep; cpatt_type = TY_nty nep.cnepatt_type; cpatt_loc = loc }
        in
        if VMap.mem (fst x) replace_map then rem_patt (old_index + 1) new_index (Box_c_patt p_nep)
        else begin
          updated_index.(old_index) <- new_index;
          match rem_patt (old_index + 1) (new_index + 1) (Box_c_patt p_nep) with
          | Box_c_patt { cpatt_desc = CP_unit; _ } ->
              let nep =
                {
                  cnepatt_desc = CPNE_var (x, ck);
                  cnepatt_type = NTY_bty (snd x);
                  cnepatt_loc = loc;
                }
              in
              Box_c_patt
                { cpatt_desc = CP_patt nep; cpatt_type = ty_of_bty (snd x); cpatt_loc = loc }
          | Box_c_patt { cpatt_desc = CP_patt nep; _ } ->
              let nep' =
                {
                  cnepatt_desc = CPNE_cons (x, ck, nep);
                  cnepatt_type = NTY_pair (snd x, nep.cnepatt_type);
                  cnepatt_loc = loc;
                }
              in
              Box_c_patt
                {
                  cpatt_desc = CP_patt nep';
                  cpatt_type = TY_nty nep'.cnepatt_type;
                  cpatt_loc = loc;
                }
        end
      end
  in

  let (Box_c_patt locals) = rem_patt 0 0 (Box_c_patt locals) in

  let rec update_ck_arg = function
    | CKA_var v -> CKA_var v
    | CKA_on (cka, b, Vlocal, index) -> CKA_on (update_ck_arg cka, b, Vlocal, updated_index.(index))
    | CKA_on (cka, b, kind, index) -> CKA_on (update_ck_arg cka, b, kind, index)
  in
  let rec update_args_nepatt : type a. a c_ne_patt -> a c_ne_patt =
   fun nep ->
    let mk desc = { nep with cnepatt_desc = desc } in
    match nep.cnepatt_desc with
    | CPNE_var (x, ck) -> mk (CPNE_var (x, update_ck_arg ck))
    | CPNE_cons (x, ck, nep') -> mk (CPNE_cons (x, update_ck_arg ck, update_args_nepatt nep'))
  in
  let update_args_patt : type a. a c_patt -> a c_patt =
   fun patt ->
    match patt.cpatt_desc with
    | CP_unit -> patt
    | CP_patt nep -> { patt with cpatt_desc = CP_patt (update_args_nepatt nep) }
  in

  let locals = update_args_patt locals in

  let new_node, new_ck_set =
    rem_unused_clocks
      { node with nn_desc = CF_desc (input, output, locals, n_abs_ck); nn_equs = new_equs }
  in
  (* we must keep the intersection of ck_set and new_ck_set (i.e. keep the elements of ck_set whose indices are in new_ck_set: if ck_set = {1, 2, 3, 5} and new_ck_set = {0, 2, 3}, we have final_set = {1, 3, 5}) *)
  let add_ck_var ck (final_set, index) =
    if ISet.mem index new_ck_set then (ISet.add ck final_set, index + 1) else (final_set, index + 1)
  in
  let final_set, _ = ISet.fold add_ck_var ck_set (ISet.empty, 0) in

  if VMap.is_empty replace_map then (new_node, final_set) else simpl_dataflow new_node final_set

let simpl_dataflows node_list =
  (* for simplicity, we assume that the nodes are in order, this is already annoying enough *)
  (* we keep a map from ident to (simplified node, ck_set) *)
  let mk_default_set node =
    let (CF_desc (_, _, _, n_abs_clocks)) = node.nn_desc in
    let set = ref ISet.empty in
    for i = 0 to n_abs_clocks - 1 do
      set := ISet.add i !set
    done;
    !set
  in

  let replace_eq (Box_n_node rep_node) rep_ck_set = function
    | NEQ_app (patt, f, args, cks, reset) when f.nn_name = rep_node.nn_name ->
        (* by construction, these nodes have the same type *)
        let (CF_desc (n_in, n_out, _, _)) = f.nn_desc in
        let (CF_desc (n_in', n_out', _, _)) = rep_node.nn_desc in
        begin match
          (eq_ty n_in.cpatt_type n_in'.cpatt_type, eq_nety n_out.cnepatt_type n_out'.cnepatt_type)
        with
        | Some Refl, Some Refl ->
            NEQ_app
              ( patt,
                rep_node,
                args,
                List.filteri (fun index _ -> ISet.mem index rep_ck_set) cks,
                reset )
        | _ -> error dummy_loc (UnexpectedNNodeType f.nn_name)
        end
    | eq -> eq
  in
  let replace_node rep_node rep_ck_set (Box_n_node node) =
    Box_n_node
      { node with nn_equs = List.map (replace_eq (Box_n_node rep_node) rep_ck_set) node.nn_equs }
  in

  let rec simpl_nodes = function
    | [] -> []
    | Box_n_node node :: nodes ->
        let s_node, ck_set = simpl_dataflow node (mk_default_set node) in
        Box_n_node s_node :: simpl_nodes (List.map (replace_node s_node ck_set) nodes)
  in

  simpl_nodes node_list
