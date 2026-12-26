(* this module duplicates fbys and schedules the equations to compute sequential code *)
(* we replace x = a fby v by x = x' and x' = a fby v to make scheduling possible. otherwise, for example, x = 0 fby y and y = 0 fby x is well-defined but not schedulable *)
(* at the end of this pass, we have the guarantee that equations x = v fby a are scheduled after all reads of x, and that equations x+ = e+ are scheduled before all reads of x *)
(* as long as the equations are statically schedulable (which is ensured by the schedule pass) and we duplicate fbys, this is possible *)
(* the resets should be placed on the x = x' [reset with v every ...] instead of the fby in this step! *)

(* TODO: add a verification pass to ensure the read property *)
(* TODO: remove unnecessary duplication *)

open Asttypes
open Clocked_ast
open Typed_ast
open Norm_ast
open Norm
open Format

type error = UnknownVar of Ident.t | DependencyError of n_eq | ScheduleFbyError of string

exception Error of location * error

let error loc err = raise (Error (loc, err))
let error_ loc fmt = kasprintf (fun s -> raise (Error (loc, ScheduleFbyError s))) fmt

let report fmt = function
  | UnknownVar id -> fprintf fmt "internal error in norm: unknown variable %a" Ident.print_full id
  | ScheduleFbyError s -> fprintf fmt "%s" s
  | DependencyError eq ->
      fprintf fmt "failed to schedule! found a depencency cycle including equation %a"
        Norm_ast_printer.print_neq eq

type node_status = Unseen | Current | Seen

module ISet = Set.Make (Int)

let find_var (vars_map, _) id loc =
  match VMap.find_opt id vars_map with None -> error loc (UnknownVar id) | Some s -> s

let add_var (Box_c_patt patt) var ck_a =
  let loc = patt.cpatt_loc in
  let bty = snd var in
  let mk desc nty =
    let nep = { cnepatt_desc = desc; cnepatt_type = nty; cnepatt_loc = loc } in
    Box_c_patt { cpatt_desc = CP_patt nep; cpatt_type = TY_nty nty; cpatt_loc = loc }
  in
  match patt.cpatt_desc with
  | CP_unit -> mk (CPNE_var (var, ck_a)) (NTY_bty bty)
  | CP_patt nep -> mk (CPNE_cons (var, ck_a, nep)) (NTY_pair (bty, nep.cnepatt_type))

(* create a new variable with the same type and clock as the given one, and return it *)
(* we directly keep clock_arg (i.e. signature clocks) in our environment, because we can just re-use the same one for our new temporary variable *)
let copy_var node_name (vars_map, vars_patt) var =
  let id, bty = var in
  let (Box_c_patt { cpatt_loc = loc; _ }) = vars_patt in
  let ck_a = find_var (vars_map, vars_patt) id loc in
  let n_var = (Ident.make_stream (id.name ^ "_tmp") node_name, bty) in
  ((VMap.add (fst n_var) ck_a vars_map, add_var vars_patt n_var ck_a), n_var)

(* just like normalization, we might need to add local variables, so we have to pass around the environment (one map from ident to clock_arg, and the pattern of local variables which we extend along the way) *)
let duplicate_fby node_name (vars_map, vars_patt) eqs =
  let aux eq ((vars_map, vars_patt), eq_list) =
    match eq with
    | NEQ_fby (x, c, ne, resets) ->
        (* that's a lot of words just to say x = x'; x' = v fby ne... *)
        let (vars_map, vars_patt), x' = copy_var node_name (vars_map, vars_patt) x in
        let bty = snd x in
        let loc = ne.nexpr_loc in
        let x'_ne =
          {
            nexpr_desc = NE_ident x';
            nexpr_ty = bty;
            nexpr_loc = loc;
            nexpr_clock = ne.nexpr_clock;
          }
        in
        let x'_nce =
          {
            ncexpr_desc = NCE_expr x'_ne;
            ncexpr_ty = bty;
            ncexpr_loc = loc;
            ncexpr_clock = ne.nexpr_clock;
          }
        in
        ( (vars_map, vars_patt),
          NEQ_ce (x, x'_nce, Some (resets, c)) :: NEQ_fby (x', c, ne, []) :: eq_list )
    | eq -> ((vars_map, vars_patt), eq :: eq_list)
  in
  List.fold_right aux eqs ((vars_map, vars_patt), [])

(* call f x for each x which the expression reads *)
let rec iter_reads_ck f = function
  | CK_var _ -> ()
  | CK_on (ck, _, (v, _)) ->
      f v;
      iter_reads_ck f ck

let rec iter_reads_ned : type a. (Ident.t -> unit) -> a n_expr_desc -> unit =
 fun f ned ->
  match ned with
  | NE_const _ -> ()
  | NE_ident (x, _) -> f x
  | NE_unop (_, ne) -> iter_reads_ne f ne
  | NE_binop (_, ne1, ne2) ->
      iter_reads_ne f ne1;
      iter_reads_ne f ne2
  | NE_if (ne1, ne2, ne3) ->
      iter_reads_ne f ne1;
      iter_reads_ne f ne2;
      iter_reads_ne f ne3
  | NE_when (ne, _, (x, _)) ->
      f x;
      iter_reads_ne f ne

and iter_reads_ne : type a. (Ident.t -> unit) -> a n_expr -> unit =
 fun f ne ->
  let ck = match (ne.nexpr_clock, ne.nexpr_ty) with NEC_shape (NECK_ck ck, _), _ -> ck | _ -> . in
  iter_reads_ck f ck;
  iter_reads_ned f ne.nexpr_desc

and iter_reads_nced : type a. (Ident.t -> unit) -> a n_cexpr_desc -> unit =
 fun f nced ->
  match nced with
  | NCE_expr ne -> iter_reads_ne f ne
  | NCE_merge ((x, _), nce1, nce2) ->
      f x;
      iter_reads_nce f nce1;
      iter_reads_nce f nce2

and iter_reads_nce : type a. (Ident.t -> unit) -> a n_cexpr -> unit =
 fun f nce ->
  let ck =
    match (nce.ncexpr_clock, nce.ncexpr_ty) with NEC_shape (NECK_ck ck, _), _ -> ck | _ -> .
  in
  iter_reads_ck f ck;
  iter_reads_nced f nce.ncexpr_desc

and iter_neepatt : type a. (Ident.t -> unit) -> a n_ne_expr_patt -> unit =
 fun f nexpp ->
  match nexpp with
  | NEXPNEP_exp e -> iter_reads_ne f e
  | NEXPNEP_patt (e, nep) ->
      iter_reads_ne f e;
      iter_neepatt f nep

and iter_reads_eq f = function
  | NEQ_ce (_, nce, None) -> iter_reads_nce f nce
  | NEQ_ce (_, nce, Some (resets, _)) ->
      iter_reads_nce f nce;
      List.iter (iter_reads_ne f) resets
  | NEQ_fby (_, _, ne, resets) ->
      iter_reads_ne f ne;
      List.iter (iter_reads_ne f) resets
  | NEQ_app (_, _, NEXPP_unit, _, resets) -> List.iter (iter_reads_ne f) resets
  | NEQ_app (_, _, NEXPP_patt nexpp, _, resets) ->
      iter_neepatt f nexpp;
      List.iter (iter_reads_ne f) resets

let build_reads equs =
  (* returns a map from variable to sets of int (representing equations), where reads(x) is the set of equations which read the value of x *)
  let reads = ref VMap.empty in

  let handle_eq i eq =
    let update = function
      | None -> Some (ISet.singleton i)
      | Some s -> if ISet.mem i s then Some s else Some (ISet.add i s)
    in
    iter_reads_eq (fun x -> reads := VMap.update x update !reads) eq
  in
  Array.iteri handle_eq equs;
  !reads

let schedule_equs loc node_name vars_map equs_l =
  (* this is mostly like scheduling.ml, except the dependencies are a bit different *)

  (* step 0: duplicate fby introducing temp variables *)
  (* since we will do a quite heavy use of equations as graph structure, it is more convenient to store them as integers and use an int-indexed graph *)
  (* we need to introduce the new variables at the end of the pattern, otherwise the references to local variables by their index in the signature might not work *)
  let unit_patt = { cpatt_desc = CP_unit; cpatt_type = TY_unit; cpatt_loc = loc } in
  let (_, vars_patt), equs_l = duplicate_fby node_name (vars_map, Box_c_patt unit_patt) equs_l in
  let equs = Array.of_list equs_l in
  let n_equs = Array.length equs in

  (* step 1: for each var x, build the list of expression reading the value x *)
  let (reads : ISet.t VMap.t) = build_reads equs in

  (* step 2: construct the graph *)
  (* we add an edge from i to j if equation j must be scheduled AFTER equation i *)
  let graph = Graph.create n_equs in

  (* apply f i for all equations i which read the value of x *)
  let iter_reads f x = match VMap.find_opt x reads with None -> () | Some s -> ISet.iter f s in

  let rec iter_patt : type a. (Ident.t -> unit) -> a t_ne_patt -> unit =
   fun f nep ->
    match nep.tnepatt_desc with
    | TPNE_var (x, _) -> f x
    | TPNE_cons ((x, _), nep') ->
        f x;
        iter_patt f nep'
  in

  (* we need edges reads(x) -> x = v fby a and edges x+ = e+ -> reads(x+) *)
  let handle_eq i = function
    | NEQ_ce ((x, _), _, _) ->
        (* x = e: we must add edges from eq to reads(x) *)
        iter_reads (fun j -> Graph.add_edge i j graph) x
    | NEQ_fby ((x, _), _, _, _) ->
        (* x = v fby a: we must add edges from reads(x) to eq *)
        iter_reads (fun j -> Graph.add_edge j i graph) x
    | NEQ_app (patt, _, _, _, _) ->
        (* x+ = f(e+): we must add edges from eq to all reads(x_i) *)
        iter_patt (fun x -> iter_reads (fun j -> Graph.add_edge i j graph) x) patt
  in
  Array.iteri handle_eq equs;

  (* step 3: construct a topological sort *)
  let topo =
    match Graph.topo graph with Error n -> error loc (DependencyError equs.(n)) | Topo l -> l
  in

  (* step 4: rebuild the original graph *)
  (vars_patt, List.map (fun i -> equs.(i)) topo)

let schedule node =
  let (CF_desc (input, output, temp, n_abs_clock)) = node.nn_desc in

  (* first, we build the map from ident to typed_var/clock/var_kind/index (and return the length of the patt)*)
  let rec add_var_nepatt : type a. clock_arg VMap.t -> a c_ne_patt -> clock_arg VMap.t =
   fun vars_map patt ->
    match patt.cnepatt_desc with
    | CPNE_var ((id, _), ck_a) -> VMap.add id ck_a vars_map
    | CPNE_cons ((id, _), ck_a, nep) -> add_var_nepatt (VMap.add id ck_a vars_map) nep
  in
  let add_var_patt : type a. clock_arg VMap.t -> a c_patt -> clock_arg VMap.t =
   fun vars_map patt ->
    match patt.cpatt_desc with CP_unit -> vars_map | CP_patt nep -> add_var_nepatt vars_map nep
  in

  let vars_map = add_var_patt VMap.empty input in
  let vars_map = add_var_nepatt vars_map output in
  let vars_map = add_var_patt vars_map temp in

  let Box_c_patt new_temp, equs = schedule_equs node.nn_loc node.nn_name vars_map node.nn_equs in
  let (Box_c_patt temp) = concat_c_patt temp new_temp in
  { node with nn_equs = equs; nn_desc = CF_desc (input, output, temp, n_abs_clock) }

let schedule_boxed (Box_n_node node) = Box_n_node (schedule node)
