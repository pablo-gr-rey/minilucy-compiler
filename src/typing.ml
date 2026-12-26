open Asttypes
open Parse_ast
open Typed_ast
open Typed_ast_printer
open Format
module S = Set.Make (Ident)
module M = Map.Make (String)

type error =
  | ExpectedBaseType : 'a bty * 'b bty * string -> error (* (has type 'a bty, expected 'b bty) *)
  | ExpectedNeType : 'a nety * 'b nety * string -> error
  | ExpectedType : 'a ty * 'b ty * string -> error
  | UnexpectedNonBaseNEType : 'a nety * string -> error
  | UnexpectedNonBaseType : 'a ty * string -> error
  | UnexpectedUnit
  | UnexpectedBaseType : 'a bty * string -> error
  | UnexpectedNeType : 'a nety * string -> error
  | UnexpectedType : 'a ty * string -> error
  | InvalidPatternType : 'a ty -> error
  | InvalidArity of int
  | InvalidMerge of bool * bool
  | EmptyOutput of Ident.t
  | UnboundVar of string
  | UnboundNode of string
  | UndefinedVars of Ident.t list
  | RedefVar of string
  | RedefNode of string
  | DefinedTwice of Ident.t
  | Other of string

exception Error of location * error

let error loc e = raise (Error (loc, e))
let errors loc s = error loc (Other s)

let warning loc fmt =
  report_loc loc;
  Format.kasprintf (fun s -> eprintf "Warning: %s\n@." s) fmt

let print_op_int = function
  | Op_add -> "+"
  | Op_sub -> "-"
  | Op_mul -> "*"
  | Op_div -> "/"
  | _ -> ""

let print_op_real = function
  | Op_add -> "+."
  | Op_sub -> "-."
  | Op_mul -> "*."
  | Op_div -> "/."
  | _ -> ""

let report fmt = function
  | ExpectedBaseType (bty1, bty2, str) ->
      fprintf fmt "(base) type mismatch while typing %s: got type %a, expected type %a" str
        print_bty bty1 print_bty bty2
  | ExpectedNeType (nty1, nty2, str) ->
      fprintf fmt "(non-empty) type mismatch while typing %s: got type %a, expected type %a" str
        print_nety nty1 print_nety nty2
  | ExpectedType (ty1, ty2, str) ->
      fprintf fmt "type mismatch while typing %s: got type %a, expected type %a" str print_ty ty1
        print_ty ty2
  | UnexpectedNonBaseType (ty, str) ->
      fprintf fmt
        "type mismatch while typing %s: got type %a but expected a base type (int, real or bool)"
        str print_ty ty
  | UnexpectedNonBaseNEType (nety, str) ->
      fprintf fmt
        "type mismatch while typing %s: got type %a but expected a base type (int, real or bool)"
        str print_nety nety
  | UnexpectedUnit -> fprintf fmt "unexpected unit expression"
  | UnexpectedBaseType (bty, str) ->
      fprintf fmt "unexpected (base) type %a while typing %s" print_bty bty str
  | UnexpectedNeType (nety, str) ->
      fprintf fmt "unexpected (non-empty) type %a while typing %s" print_nety nety str
  | UnexpectedType (ty, str) -> fprintf fmt "unexpected type %a while typing %s" print_ty ty str
  | InvalidPatternType ty ->
      begin match ty with
      | TY_unit -> fprintf fmt "this expression has type unit but is part of a pattern"
      | TY_nty nety ->
          fprintf fmt "nested patterns are not allowed (got %a instead of a base type)" print_nety
            nety
      end
  | InvalidArity n -> fprintf fmt "invalid arity for function call (expected %d arguments)" n
  | InvalidMerge (b1, b2) ->
      fprintf fmt "invalid merge: got cases (%b, %b) but expected (true, false) or (false, true)" b1
        b2
  | EmptyOutput n -> fprintf fmt "node %a has no output variable" Ident.print_full n
  | UnboundVar id -> fprintf fmt "unbound variable %s" id
  | UnboundNode id -> fprintf fmt "unbound node %s" id
  | UndefinedVars l ->
      fprintf fmt "these output or local variables were not defined: %a"
        (print_list Ident.print_full "; ")
        l
  | RedefVar x -> fprintf fmt "variable %s already exists" x
  | RedefNode x -> fprintf fmt "node %s already exists" x
  | DefinedTwice x -> fprintf fmt "variable %a defined in several equations" Ident.print_full x
  | Other s -> fprintf fmt "%s" s

(* env for the variables *)
module Gamma = struct
  type t = boxed_typed_var M.t

  let empty = M.empty

  let add loc env name var =
    if M.mem name env then error loc (RedefVar name);

    M.add name var env

  let adds loc = List.fold_left (fun env (name, var) -> add loc env name var)
  let find loc env x = try M.find x env with Not_found -> error loc (UnboundVar x)
end

let eq_bty_err : type a b. a bty -> b bty -> location -> string -> (a, b) eq =
 fun x y loc str ->
  match eq_bty x y with None -> error loc (ExpectedBaseType (x, y, str)) | Some Refl -> Refl

let eq_nety_err : type a b. a nety -> b nety -> location -> string -> (a, b) eq =
 fun x y loc str ->
  match eq_nety x y with None -> error loc (ExpectedNeType (x, y, str)) | Some Refl -> Refl

let eq_ty_err : type a b. a ty -> b ty -> location -> string -> (a, b) eq =
 fun x y loc str ->
  match eq_ty x y with None -> error loc (ExpectedType (x, y, str)) | Some Refl -> Refl

(* quite often, the type inferred by OCaml is less general than it should, so we have to add annotations *)
let ty_of_bty : type a. a bty -> a ty = fun bty -> TY_nty (NTY_bty bty)

let nety_of_ty : type a. a ty -> location -> a nety =
 fun ty loc -> match ty with TY_nty nety -> nety | _ -> error loc UnexpectedUnit

let bty_of_ty : type a. a ty -> location -> string -> a bty =
 fun ty loc str ->
  match ty with TY_nty (NTY_bty bty) -> bty | _ -> error loc (UnexpectedNonBaseType (ty, str))

let bty_of_nety : type a. a nety -> location -> string -> a bty =
 fun nty loc str ->
  match nty with NTY_bty bty -> bty | _ -> error loc (UnexpectedNonBaseNEType (nty, str))

let ty_of_pair a b = TY_nty (NTY_pair (a, NTY_bty b))
let nty_of_pair a b = NTY_pair (a, NTY_bty b)

let bty_of_pty = function
  | Tint -> Box_bty BTY_int
  | Treal -> Box_bty BTY_real
  | Tbool -> Box_bty BTY_bool

module Prims = struct
  (* we have to create runtime specifications for the functions to store runtime descriptions of the input and output types (for the simple information of e.g.   | TYP_eq : ('a * 'a, bool) typed_prim we cannot extract a function that verifies that the input type is TY_nty (NTY_pair (ne, ne)) and builds a runtime description of the return type, so we do that here *)
  (* since we only have a few polymorphic primitives, we handle them by hand (e.g. a specification that takes the unknown argument and returns the corresponding spec) and not in a general way, but we'll have to do that for clocks anyway *)
  let box func input_ty output_ty = Box_fun_spec { func = TYF_prim func; input_ty; output_ty }

  (* unop *)
  let not_spec = box TYP_not (ty_of_bty BTY_bool) (NTY_bty BTY_bool)
  let neg_spec = box TYP_neg (ty_of_bty BTY_int) (NTY_bty BTY_int)
  let neg_f_spec = box TYP_neg_f (ty_of_bty BTY_real) (NTY_bty BTY_real)

  (* equality (polymorphic) *)
  let eq_spec bty = box TYP_eq (TY_nty (NTY_pair (bty, NTY_bty bty))) (NTY_bty BTY_bool)
  let neq_spec bty = box TYP_neq (TY_nty (NTY_pair (bty, NTY_bty bty))) (NTY_bty BTY_bool)

  (* comparisons (may work on integer and real) *)
  let lt_spec : type a. a bty -> location -> boxed_fun_spec =
   fun bty loc ->
    match bty with
    | BTY_int -> box TYP_lt (ty_of_pair BTY_int BTY_int) (NTY_bty BTY_bool)
    | BTY_real -> box TYP_lt_f (ty_of_pair BTY_real BTY_real) (NTY_bty BTY_bool)
    | _ -> error loc (UnexpectedBaseType (bty, "operator <"))

  let le_spec : type a. a bty -> location -> boxed_fun_spec =
   fun bty loc ->
    match bty with
    | BTY_int -> box TYP_le (ty_of_pair BTY_int BTY_int) (NTY_bty BTY_bool)
    | BTY_real -> box TYP_le_f (ty_of_pair BTY_real BTY_real) (NTY_bty BTY_bool)
    | _ -> error loc (UnexpectedBaseType (bty, "operator <="))

  let gt_spec : type a. a bty -> location -> boxed_fun_spec =
   fun bty loc ->
    match bty with
    | BTY_int -> box TYP_gt (ty_of_pair BTY_int BTY_int) (NTY_bty BTY_bool)
    | BTY_real -> box TYP_gt_f (ty_of_pair BTY_real BTY_real) (NTY_bty BTY_bool)
    | _ -> error loc (UnexpectedBaseType (bty, "operator >"))

  let ge_spec : type a. a bty -> location -> boxed_fun_spec =
   fun bty loc ->
    match bty with
    | BTY_int -> box TYP_ge (ty_of_pair BTY_int BTY_int) (NTY_bty BTY_bool)
    | BTY_real -> box TYP_ge_f (ty_of_pair BTY_real BTY_real) (NTY_bty BTY_bool)
    | _ -> error loc (UnexpectedBaseType (bty, "operator >="))

  (* arithmetic (integer and real) *)
  let add_spec = box TYP_add (ty_of_pair BTY_int BTY_int) (NTY_bty BTY_int)
  let sub_spec = box TYP_sub (ty_of_pair BTY_int BTY_int) (NTY_bty BTY_int)
  let mul_spec = box TYP_mul (ty_of_pair BTY_int BTY_int) (NTY_bty BTY_int)
  let div_spec = box TYP_div (ty_of_pair BTY_int BTY_int) (NTY_bty BTY_int)
  let mod_spec = box TYP_mod (ty_of_pair BTY_int BTY_int) (NTY_bty BTY_int)
  let add_f_spec = box TYP_add_f (ty_of_pair BTY_real BTY_real) (NTY_bty BTY_real)
  let sub_f_spec = box TYP_sub_f (ty_of_pair BTY_real BTY_real) (NTY_bty BTY_real)
  let mul_f_spec = box TYP_mul_f (ty_of_pair BTY_real BTY_real) (NTY_bty BTY_real)
  let div_f_spec = box TYP_div_f (ty_of_pair BTY_real BTY_real) (NTY_bty BTY_real)

  (* boolean operators *)
  let and_spec = box TYP_and (ty_of_pair BTY_bool BTY_bool) (NTY_bty BTY_bool)
  let or_spec = box TYP_or (ty_of_pair BTY_bool BTY_bool) (NTY_bty BTY_bool)
  let impl_spec = box TYP_impl (ty_of_pair BTY_bool BTY_bool) (NTY_bty BTY_bool)

  (* if *)
  let if_spec bty =
    box TYP_if (TY_nty (NTY_pair (BTY_bool, NTY_pair (bty, NTY_bty bty)))) (NTY_bty bty)

  (* conversions *)
  let int_of_real_spec = box TYP_int_of_real (ty_of_bty BTY_real) (NTY_bty BTY_int)
  let real_of_int_spec = box TYP_real_of_int (ty_of_bty BTY_int) (NTY_bty BTY_real)

  (* clock primitives *)
  let arrow_spec bty = box TYP_arrow (ty_of_pair bty bty) (NTY_bty bty)
  let fby_spec bty = box TYP_fby (ty_of_pair bty bty) (NTY_bty bty)
  let pre_spec bty = box (TYP_pre bty) (ty_of_bty bty) (NTY_bty bty)
  let when_spec b bty = box (TYP_when (b, bty)) (ty_of_pair BTY_bool bty) (NTY_bty bty)

  let merge_spec bty =
    box TYP_merge (TY_nty (NTY_pair (BTY_bool, nty_of_pair bty bty))) (NTY_bty bty)
end

(* add a variable to a pattern *)
let cons_patt var (Box_t_patt patt) =
  let bty = snd var in
  match patt.tpatt_desc with
  | TP_unit ->
      Box_t_patt
        {
          tpatt_desc =
            TP_patt
              {
                tnepatt_desc = TPNE_var var;
                tnepatt_type = NTY_bty bty;
                tnepatt_loc = patt.tpatt_loc;
              };
          tpatt_type = ty_of_bty bty;
          tpatt_loc = patt.tpatt_loc;
        }
  | TP_patt spatt ->
      let nety = NTY_pair (bty, spatt.tnepatt_type) in
      Box_t_patt
        {
          tpatt_desc =
            TP_patt
              {
                tnepatt_desc = TPNE_cons (var, spatt);
                tnepatt_type = nety;
                tnepatt_loc = patt.tpatt_loc;
              };
          tpatt_type = TY_nty nety;
          tpatt_loc = patt.tpatt_loc;
        }

(* add a new var to an environnement and a pattern of locals *)
let add_var env node_name n_locs bty loc =
  let new_var = (Ident.make_stream "tmp" node_name, bty) in
  (Gamma.add loc env (fst new_var).name (Box_typed_var new_var), cons_patt new_var n_locs, new_var)

(* builds a pattern of the given nety, adding the variables to the env *)
let rec make_patt : type c.
    boxed_typed_var M.t ->
    Ident.t ->
    boxed_t_patt ->
    c nety ->
    location ->
    boxed_typed_var M.t * boxed_t_patt * c t_ne_patt =
 fun env node_name n_locs nety loc ->
  match nety with
  | NTY_bty bty ->
      let env, n_locs, new_var = add_var env node_name n_locs bty loc in
      ( env,
        n_locs,
        { tnepatt_desc = TPNE_var new_var; tnepatt_type = NTY_bty bty; tnepatt_loc = loc } )
  | NTY_pair (bty, n_nety) ->
      let env, n_locs, new_var = add_var env node_name n_locs bty loc in
      let env, n_locs, n_patt = make_patt env node_name n_locs n_nety loc in
      ( env,
        n_locs,
        { tnepatt_desc = TPNE_cons (new_var, n_patt); tnepatt_type = nety; tnepatt_loc = loc } )

(* build an expression containing nested pairs of idents from a pattern *)
let rec expr_of_patt : type a. a t_ne_patt -> a t_expr =
 fun patt ->
  match patt.tnepatt_desc with
  | TPNE_var v ->
      { texpr_desc = TE_ident v; texpr_ty = patt.tnepatt_type; texpr_loc = patt.tnepatt_loc }
  | TPNE_cons (v, npatt) ->
      let nexpr = expr_of_patt npatt in
      {
        texpr_desc =
          TE_pair
            ( { texpr_desc = TE_ident v; texpr_ty = NTY_bty (snd v); texpr_loc = patt.tnepatt_loc },
              nexpr );
        texpr_ty = patt.tnepatt_type;
        texpr_loc = patt.tnepatt_loc;
      }

(* extract a pair from an expression of type a bty * b nety (introducing aux variables if necessary) *)
let unpack_pair : type a b.
    boxed_typed_var M.t ->
    Ident.t ->
    boxed_t_patt ->
    t_equation list ->
    (a * b) t_expr ->
    boxed_typed_var M.t * boxed_t_patt * t_equation list * a t_expr * b t_expr =
 fun env node_name n_locs n_equs te ->
  match te.texpr_desc with
  | TE_pair (te1, te2) -> (env, n_locs, n_equs, te1, te2)
  | TE_app _ | TE_null_app _ ->
      (* we add an equation (tmp1, ..., tmpk) = f(args) and return (tmp1, ..., tmpk) *)
      let nety = te.texpr_ty in
      let env, n_locs, patt = make_patt env node_name n_locs nety te.texpr_loc in
      let n_equs = TQ_eq (patt, te) :: n_equs in
      let (TPNE_cons (var, n_patt)) = patt.tnepatt_desc in
      (* we split the pattern between the first variable and the rest *)
      ( env,
        n_locs,
        n_equs,
        { texpr_desc = TE_ident var; texpr_ty = NTY_bty (snd var); texpr_loc = patt.tnepatt_loc },
        expr_of_patt n_patt )
  | _ -> . (* all other cases are impossible, as they cannot produce a a*b ty *)

(* can be instancied with either eq or neq to simplify polymorphic equality handling *)
type eq_prim_wrapper = { eq_prim : 'a. 'a bty -> ('a * 'a, bool) typed_prim }

(* handler for eq and neq: automatically builds (a1=b1) && (a2=b2) && ... for an equality, or (a1!=b1) || (a2!=b2) || ... for a != with only primitives types *)
(* uses an eq_prim_wrapper which can represent TYP_eq or TYP_neq, and a boolean relation to chain the result (&& for eq, || for neq) *)
let rec handle_eq_neq_aux : type a.
    boxed_typed_var M.t ->
    Ident.t ->
    boxed_t_patt ->
    t_equation list ->
    a t_expr ->
    a t_expr ->
    eq_prim_wrapper ->
    (bool * bool, bool) typed_prim ->
    boxed_typed_var M.t * boxed_t_patt * t_equation list * bool t_expr =
 fun env node_name n_locs n_equs te1 te2 prim rel ->
  let loc = te1.texpr_loc in
  let mk desc = { texpr_desc = desc; texpr_ty = NTY_bty BTY_bool; texpr_loc = loc } in
  let mk_pair : type b c. b bty -> b t_expr -> c bty -> c t_expr -> (b * c) t_expr =
   fun bty1 e1 bty2 e2 ->
    { texpr_desc = TE_pair (e1, e2); texpr_ty = nty_of_pair bty1 bty2; texpr_loc = loc }
  in
  match te1.texpr_ty with
  | NTY_bty bty ->
      (* if we have a bty, we simply return TE_app (eq/neq, pair(e1, e2)) *)
      (env, n_locs, n_equs, mk (TE_app (TYF_prim (prim.eq_prim bty), mk_pair bty te1 bty te2)))
  | NTY_pair (bty, _) ->
      let env, n_locs, n_equs, te1A, te1B = unpack_pair env node_name n_locs n_equs te1 in
      let env, n_locs, n_equs, te2A, te2B = unpack_pair env node_name n_locs n_equs te2 in
      let env, n_locs, n_equs, rest =
        handle_eq_neq_aux env node_name n_locs n_equs te1B te2B prim rel
      in
      (* we get (te1A = te2A) rel (handle(te1B, te2B)) *)
      let exprA = mk (TE_app (TYF_prim (prim.eq_prim bty), mk_pair bty te1A bty te2A)) in
      let pair_full = mk_pair BTY_bool exprA BTY_bool rest in
      (env, n_locs, n_equs, mk (TE_app (TYF_prim rel, pair_full)))

(* can be instancied pre or when ('a -> 'a) *)
type polymorph_unary_prim_handler = { poly_unary_prim : 'a. 'a bty -> 'a t_expr -> 'a t_expr }

(* handler for polymorphic primitives of the form 'a -> 'a : automatically builds e.g. (pre a1, pre a2, pre a3, ...) from pre (a1, a2, a3) *)
let rec handle_poly_unary_prim_aux : type a.
    boxed_typed_var M.t ->
    Ident.t ->
    boxed_t_patt ->
    t_equation list ->
    polymorph_unary_prim_handler ->
    a t_expr ->
    boxed_typed_var M.t * boxed_t_patt * t_equation list * a t_expr =
 fun env node_name n_locs n_equs handler te ->
  let loc = te.texpr_loc in
  let mk desc = { texpr_desc = desc; texpr_ty = te.texpr_ty; texpr_loc = loc } in
  match te.texpr_ty with
  | NTY_bty bty -> (env, n_locs, n_equs, handler.poly_unary_prim bty te)
  | NTY_pair (bty, _) ->
      let env, n_locs, n_equs, teA, teB = unpack_pair env node_name n_locs n_equs te in
      let env, n_locs, n_equs, rest =
        handle_poly_unary_prim_aux env node_name n_locs n_equs handler teB
      in
      let first = handler.poly_unary_prim bty teA in
      (env, n_locs, n_equs, mk (TE_pair (first, rest)))

let handle_poly_unary_prim env node_name n_locs n_equs handler te =
  let env, n_locs, n_equs, expr =
    handle_poly_unary_prim_aux env node_name n_locs n_equs handler te
  in
  (env, n_locs, n_equs, Box_t_expr expr)

(* can be instancied by e.g. if, fby, arrow... *)
type polymorph_prim_handler = { poly_prim : 'a. 'a bty -> 'a t_expr -> 'a t_expr -> 'a t_expr }

(* handler for polymorphic primitives of the form 'a * 'a -> 'a : automatically builds e.g. (if cond then a1 else b1, if cond then a2 else b2, ...) from if cond then (a1, a2) else (b1, b2) *)
let rec handle_poly_prim_aux : type a.
    boxed_typed_var M.t ->
    Ident.t ->
    boxed_t_patt ->
    t_equation list ->
    polymorph_prim_handler ->
    a t_expr ->
    a t_expr ->
    boxed_typed_var M.t * boxed_t_patt * t_equation list * a t_expr =
 fun env node_name n_locs n_equs handler te1 te2 ->
  let loc = te1.texpr_loc in
  let mk desc = { texpr_desc = desc; texpr_ty = te1.texpr_ty; texpr_loc = loc } in
  match te1.texpr_ty with
  | NTY_bty bty -> (env, n_locs, n_equs, handler.poly_prim bty te1 te2)
  | NTY_pair (bty, _) ->
      let env, n_locs, n_equs, te1A, te1B = unpack_pair env node_name n_locs n_equs te1 in
      let env, n_locs, n_equs, te2A, te2B = unpack_pair env node_name n_locs n_equs te2 in
      let env, n_locs, n_equs, rest =
        handle_poly_prim_aux env node_name n_locs n_equs handler te1B te2B
      in
      let first = handler.poly_prim bty te1A te2A in
      (env, n_locs, n_equs, mk (TE_pair (first, rest)))

let handle_poly_prim env node_name n_locs n_equs handler te1 te2 =
  let env, n_locs, n_equs, expr =
    handle_poly_prim_aux env node_name n_locs n_equs handler te1 te2
  in
  (env, n_locs, n_equs, Box_t_expr expr)

(* typing might introduce additional locals & equations: e.g. to type f() = (x, y), we introduce (tmp1, tmp2) = f() and return (tmp1 = x && tmp2 = y) *)
(* so we have to return updated environnement, local and new equations *)
let rec type_expr_list nodes env node_name n_locs n_equs expr_l =
  let nodes, env, n_locs, n_equs =
    List.fold_left
      (fun (env, n_locs, n_equs, arg_list) pe ->
        let env, n_locs, n_equs, te = type_expr nodes env node_name n_locs n_equs pe in
        (env, n_locs, n_equs, te :: arg_list))
      (env, n_locs, n_equs, []) expr_l
  in
  (nodes, env, n_locs, List.rev n_equs)

and type_expr nodes env node_name n_locs n_equs pexpr =
  let loc = pexpr.pexpr_loc in
  let mk : type a.
      a t_expr_desc -> a nety -> boxed_typed_var M.t * boxed_t_patt * t_equation list * boxed_t_expr
      =
   fun ted ty ->
    (env, n_locs, n_equs, Box_t_expr { texpr_desc = ted; texpr_ty = ty; texpr_loc = loc })
  in
  let mk_simp : type a. a t_expr_desc -> a nety -> boxed_t_expr =
   fun ted ty -> Box_t_expr { texpr_desc = ted; texpr_ty = ty; texpr_loc = loc }
  in

  (* check that the expression has the input type of the function, and build an expr of the output type of the function *)
  let mk_fun : type a. a t_expr -> boxed_fun_spec -> string -> boxed_t_expr =
   (* we use the runtime description of the input & return types provided by the spec *)
   fun te (Box_fun_spec spec) str ->
    let Refl = eq_ty_err (TY_nty te.texpr_ty) spec.input_ty loc ("arguments of " ^ str) in
    Box_t_expr { texpr_desc = TE_app (spec.func, te); texpr_ty = spec.output_ty; texpr_loc = loc }
  in
  let mk_null_fun node =
    let (TN_desc (_, output_patt, _)) = node.tn_desc in
    Box_t_expr
      { texpr_desc = TE_null_app node; texpr_ty = output_patt.tnepatt_type; texpr_loc = loc }
  in

  let mk_pair : type a b. a bty -> a t_expr -> b nety -> b t_expr -> (a * b) t_expr =
   fun bty1 e1 nety2 e2 ->
    { texpr_desc = TE_pair (e1, e2); texpr_ty = NTY_pair (bty1, nety2); texpr_loc = e1.texpr_loc }
  in

  let error_ err = error loc err in

  (* builds a single expression, expecting n arguments from arg_list (e.g. [e1; e2; e3] -> (e1, (e2, e3))).  fails if the type of the arguments is not basic (so this cannot be used for polymorphic functions). see use below *)
  let rec get_n_arg_aux l n base_n op_desc =
    match (n, l) with
    | 0, _ | _, [] -> error_ (InvalidArity base_n) (* too many / few arguments *)
    | 1, [ a ] -> a
    | n, Box_t_expr a :: l ->
        let (Box_t_expr rest) = get_n_arg_aux l (n - 1) base_n op_desc in
        Box_t_expr
          {
            texpr_desc = TE_pair (a, rest);
            texpr_ty = NTY_pair (bty_of_nety a.texpr_ty loc op_desc, rest.texpr_ty);
            texpr_loc = loc;
          }
  in

  match pexpr.pexpr_desc with
  | PE_const c ->
      begin match c with
      | PC_int i -> mk (TE_const (TC_int i)) (NTY_bty BTY_int)
      | PC_bool b -> mk (TE_const (TC_bool b)) (NTY_bty BTY_bool)
      | PC_real b -> mk (TE_const (TC_real b)) (NTY_bty BTY_real)
      end
  | PE_ident name ->
      let (Box_typed_var var) = Gamma.find loc env name in
      let _, bty = var in
      mk (TE_ident var) (NTY_bty bty)
  | PE_op (op, pel) ->
      (* we could also provide handle polymorphism in a general way, as a fun extension of the project, but since here it's only a couple of primitives (eq, neq, if and clock) we can do it by hand *)
      (* note that we reject here expressions theoretically valid but which cannot be parsed such as e.g. PE_op (Op_lt, cond, PE_app(f, ...))) if f returns a pair, which would choose between the two return values of f. this should not matter in practice (even if the syntax was updated, typing would just reject this code, which is anyway kind of weird) *)
      let env, n_locs, n_equs, arg_list = type_expr_list nodes env node_name n_locs n_equs pel in

      let op_desc = "operator " ^ op_name op in

      let get_n_arg n = get_n_arg_aux arg_list n n op_desc in

      let mk_prim arity spec =
        let (Box_t_expr arg) = get_n_arg arity in
        (env, n_locs, n_equs, mk_fun arg spec op_desc)
      in

      (* tries to write the type of the first argument as a bty (for comparison functions) *)
      let get_arg_bty () =
        if arg_list = [] then error_ (InvalidArity 2);
        let (Box_t_expr e) = List.hd arg_list in
        Box_bty (bty_of_nety e.texpr_ty loc op_desc)
      in

      let handle_eq_neq prim rel =
        let Box_t_expr te1, Box_t_expr te2 =
          match arg_list with [ te1; te2 ] -> (te1, te2) | _ -> error_ (InvalidArity 2)
        in
        (* both arguments should have the same type *)
        let Refl = eq_nety_err te1.texpr_ty te2.texpr_ty loc op_desc in
        let env, n_locs, n_equs, expr =
          handle_eq_neq_aux env node_name n_locs n_equs te1 te2 prim rel
        in
        (env, n_locs, n_equs, Box_t_expr expr)
      in

      begin match op with
      | Op_eq -> handle_eq_neq { eq_prim = (fun _ -> TYP_eq) } TYP_and
      | Op_neq -> handle_eq_neq { eq_prim = (fun _ -> TYP_neq) } TYP_or
      | Op_lt ->
          (* comparison might take int*int or float*float *)
          let (Box_bty bty) = get_arg_bty () in
          mk_prim 2 (Prims.lt_spec bty loc)
      | Op_le ->
          let (Box_bty bty) = get_arg_bty () in
          mk_prim 2 (Prims.le_spec bty loc)
      | Op_gt ->
          let (Box_bty bty) = get_arg_bty () in
          mk_prim 2 (Prims.gt_spec bty loc)
      | Op_ge ->
          let (Box_bty bty) = get_arg_bty () in
          mk_prim 2 (Prims.ge_spec bty loc)
      | Op_add -> mk_prim 2 Prims.add_spec
      | Op_sub -> mk_prim 2 Prims.sub_spec
      | Op_mul -> mk_prim 2 Prims.mul_spec
      | Op_div -> mk_prim 2 Prims.div_spec
      | Op_mod -> mk_prim 2 Prims.mod_spec
      | Op_neg -> mk_prim 1 Prims.neg_spec
      | Op_add_f -> mk_prim 2 Prims.add_f_spec
      | Op_sub_f -> mk_prim 2 Prims.sub_f_spec
      | Op_mul_f -> mk_prim 2 Prims.mul_f_spec
      | Op_div_f -> mk_prim 2 Prims.div_f_spec
      | Op_neg_f -> mk_prim 1 Prims.neg_f_spec
      | Op_not -> mk_prim 1 Prims.not_spec
      | Op_and -> mk_prim 2 Prims.and_spec
      | Op_or -> mk_prim 2 Prims.or_spec
      | Op_impl -> mk_prim 2 Prims.impl_spec
      | Op_if ->
          let Box_t_expr cond, Box_t_expr te1, Box_t_expr te2 =
            match arg_list with
            | [ cond; te1; te2 ] -> (cond, te1, te2)
            | _ -> error_ (InvalidArity 3)
          in
          (* first argument must be bool, 2nd and 3rd should have the same type *)
          let Refl = eq_nety_err cond.texpr_ty (NTY_bty BTY_bool) loc op_desc in
          let Refl = eq_nety_err te1.texpr_ty te2.texpr_ty loc op_desc in
          let mk_if bty e1 e2 =
            let arg =
              mk_pair BTY_bool cond (NTY_pair (bty, NTY_bty bty)) (mk_pair bty e1 (NTY_bty bty) e2)
            in
            { texpr_desc = TE_app (TYF_prim TYP_if, arg); texpr_ty = NTY_bty bty; texpr_loc = loc }
          in
          handle_poly_prim env node_name n_locs n_equs { poly_prim = mk_if } te1 te2
      end
  | PE_app (name, pel) ->
      let env, n_locs, n_equs, arg_list = type_expr_list nodes env node_name n_locs n_equs pel in

      let get_n_arg n = get_n_arg_aux arg_list n n name in

      let mk_prim arity spec =
        let (Box_t_expr arg) = get_n_arg arity in
        (env, n_locs, n_equs, mk_fun arg spec ("primitive " ^ name))
      in

      (* name can be either a primitive or a node *)
      if name = "int_of_real" || name = "int" then mk_prim 1 Prims.int_of_real_spec
      else if name = "real_of_int" || name = "real" then mk_prim 1 Prims.real_of_int_spec
      else
        let (Box_t_node node) =
          match M.find_opt name nodes with None -> error_ (UnboundNode name) | Some node -> node
        in
        let (TN_desc (intput_patt, output_patt, _)) = node.tn_desc in
        let node_name = "node " ^ name in
        let node_spec =
          Box_fun_spec
            {
              func = TYF_node node;
              input_ty = intput_patt.tpatt_type;
              output_ty = output_patt.tnepatt_type;
            }
        in
        (* compact all arguments in one single tuple *)
        let rec build_arg = function
          | [] -> error_ UnexpectedUnit
          | [ a ] -> a
          | Box_t_expr a :: rest ->
              let (Box_t_expr expr) = build_arg rest in
              mk_simp
                (TE_pair (a, expr))
                (NTY_pair (bty_of_nety a.texpr_ty loc node_name, expr.texpr_ty))
        in
        begin match intput_patt.tpatt_desc with
        | TP_patt _ ->
            let (Box_t_expr arg) = build_arg arg_list in
            (env, n_locs, n_equs, mk_fun arg node_spec node_name)
        | TP_unit -> (env, n_locs, n_equs, mk_null_fun node)
        end
  | PE_arrow (pe1, pe2) ->
      let env, n_locs, n_equs, Box_t_expr te1 = type_expr nodes env node_name n_locs n_equs pe1 in
      let env, n_locs, n_equs, Box_t_expr te2 = type_expr nodes env node_name n_locs n_equs pe2 in
      let Refl = eq_nety_err te1.texpr_ty te2.texpr_ty loc "operator arrow" in
      let mk_arrow bty e1 e2 =
        let arg = mk_pair bty e1 (NTY_bty bty) e2 in
        { texpr_desc = TE_app (TYF_prim TYP_arrow, arg); texpr_ty = NTY_bty bty; texpr_loc = loc }
      in
      handle_poly_prim env node_name n_locs n_equs { poly_prim = mk_arrow } te1 te2
  | PE_pre pe ->
      let env, n_locs, n_equs, Box_t_expr te = type_expr nodes env node_name n_locs n_equs pe in
      let mk_pre bty e =
        { texpr_desc = TE_app (TYF_prim (TYP_pre bty), e); texpr_ty = NTY_bty bty; texpr_loc = loc }
      in
      handle_poly_unary_prim env node_name n_locs n_equs { poly_unary_prim = mk_pre } te
  | PE_tuple el ->
      (* we build the canonical representation : NTY_pair (e1, NTY_pair (e2, NTY_pair ...)) *)
      (* without adding a unit at the end, unless the list is empty *)
      let rec handle env n_locs n_equs = function
        | [] -> error_ UnexpectedUnit
        | [ pe ] -> type_expr nodes env node_name n_locs n_equs pe
        | pe :: pel ->
            let env, n_locs, n_equs, Box_t_expr e =
              type_expr nodes env node_name n_locs n_equs pe
            in
            let env, n_locs, n_equs, Box_t_expr el = handle env n_locs n_equs pel in
            (* neither e nor el must have unit type, otherwise the tuple is ill-formed *)
            ( env,
              n_locs,
              n_equs,
              mk_simp (TE_pair (e, el)) (NTY_pair (bty_of_nety e.texpr_ty loc "tuple", el.texpr_ty))
            )
      in
      handle env n_locs n_equs el
  | PE_when (pe, b, name) ->
      (* thanks to GADTs, this is very quick and we get a nicely typed AST! *)
      let (Box_typed_var var) = Gamma.find loc env name in
      let Refl = eq_bty_err (snd var) BTY_bool loc "operator when" in
      let var_expr = { texpr_desc = TE_ident var; texpr_ty = NTY_bty BTY_bool; texpr_loc = loc } in
      let env, n_locs, n_equs, Box_t_expr te = type_expr nodes env node_name n_locs n_equs pe in
      let mk_when bty e =
        let arg =
          {
            texpr_desc = TE_pair (var_expr, e);
            texpr_ty = NTY_pair (BTY_bool, e.texpr_ty);
            texpr_loc = e.texpr_loc;
          }
        in
        {
          texpr_desc = TE_app (TYF_prim (TYP_when (b, bty)), arg);
          texpr_ty = NTY_bty bty;
          texpr_loc = loc;
        }
      in
      handle_poly_unary_prim env node_name n_locs n_equs { poly_unary_prim = mk_when } te
  | PE_merge (name, b1, pe1, b2, pe2) ->
      (* merge x (b1 -> e, ..., e) (b2 -> e, ..., e) *)
      let (Box_typed_var var) = Gamma.find loc env name in
      let Refl = eq_bty_err (snd var) BTY_bool loc "operator merge" in
      let var_expr = { texpr_desc = TE_ident var; texpr_ty = NTY_bty BTY_bool; texpr_loc = loc } in
      let env, n_locs, n_equs, Box_t_expr te1 = type_expr nodes env node_name n_locs n_equs pe1 in
      let env, n_locs, n_equs, Box_t_expr te2 = type_expr nodes env node_name n_locs n_equs pe2 in
      let Refl = eq_nety_err te1.texpr_ty te2.texpr_ty loc "operator merge" in
      if b1 = b2 then error_ (InvalidMerge (b1, b2));
      let swap = b2 in
      (* we have to swap if (b1, b2) = (false, true) *)
      let mk_merge bty e1 e2 =
        let arg =
          if swap then mk_pair bty e2 (NTY_bty bty) e1 else mk_pair bty e1 (NTY_bty bty) e2
        in
        let full_arg =
          {
            texpr_desc = TE_pair (var_expr, arg);
            texpr_ty = NTY_pair (BTY_bool, arg.texpr_ty);
            texpr_loc = arg.texpr_loc;
          }
        in
        {
          texpr_desc = TE_app (TYF_prim TYP_merge, full_arg);
          texpr_ty = NTY_bty bty;
          texpr_loc = loc;
        }
      in
      handle_poly_prim env node_name n_locs n_equs { poly_prim = mk_merge } te1 te2
  | PE_fby (pe1, pe2) ->
      let env, n_locs, n_equs, Box_t_expr te1 = type_expr nodes env node_name n_locs n_equs pe1 in
      let env, n_locs, n_equs, Box_t_expr te2 = type_expr nodes env node_name n_locs n_equs pe2 in
      let Refl = eq_nety_err te1.texpr_ty te2.texpr_ty loc "operator fby" in
      let mk_fby bty e1 e2 =
        let arg = mk_pair bty e1 (NTY_bty bty) e2 in
        { texpr_desc = TE_app (TYF_prim TYP_fby, arg); texpr_ty = NTY_bty bty; texpr_loc = loc }
      in
      handle_poly_prim env node_name n_locs n_equs { poly_prim = mk_fby } te1 te2

(* non-empty pattern for equations *)
let type_ppatt env patt =
  let loc = patt.ppatt_loc in
  let mk ne_patt nety =
    Box_t_ne_patt { tnepatt_desc = ne_patt; tnepatt_type = nety; tnepatt_loc = loc }
  in
  match patt.ppatt_desc with
  | PP_ident id ->
      let (Box_typed_var var) = Gamma.find loc env id in
      let _, bty = var in
      mk (TPNE_var var) (NTY_bty bty)
  | PP_tuple idl ->
      let rec handle = function
        | [] -> error loc UnexpectedUnit
        | [ id ] ->
            let (Box_typed_var var) = Gamma.find loc env id in
            let _, bty = var in
            mk (TPNE_var var) (NTY_bty bty)
        | id :: idl ->
            let (Box_typed_var var) = Gamma.find loc env id in
            let _, bty = var in
            let (Box_t_ne_patt tpatt) = handle idl in
            mk (TPNE_cons (var, tpatt)) (NTY_pair (bty, tpatt.tnepatt_type))
      in
      handle idl

let rec type_equation nodes env node_name n_locs equs = function
  | PEQ_eq (patt, expr) ->
      let (Box_t_ne_patt patt) = type_ppatt env patt in
      let env, n_locs, equs, Box_t_expr expr = type_expr nodes env node_name n_locs equs expr in
      let Refl = eq_nety_err expr.texpr_ty patt.tnepatt_type patt.tnepatt_loc "equation" in
      (env, n_locs, TQ_eq (patt, expr) :: equs)
  | PEQ_reset (eq_list, cond) ->
      let env, n_locs, n_equs =
        List.fold_right
          (fun eq (env, n_locs, n_equs) -> type_equation nodes env node_name n_locs n_equs eq)
          eq_list (env, n_locs, [])
      in
      let env, n_locs, equs, Box_t_expr cond = type_expr nodes env node_name n_locs equs cond in
      let Refl = eq_nety_err cond.texpr_ty (NTY_bty BTY_bool) cond.texpr_loc "reset condition" in
      (env, n_locs, TQ_reset (n_equs, cond) :: equs)
  | _ -> .

let build_var env loc node_name name pty =
  let (Box_bty bty) = bty_of_pty pty in
  let ty_var = Box_typed_var (Ident.make_stream name node_name, bty) in
  (Gamma.add loc env name ty_var, ty_var)

(* to type input/output/temp lists (returns both the updated env and the patt) *)
let rec build_nepatt env node_name loc patt =
  let mk ne_patt nety =
    Box_t_ne_patt { tnepatt_desc = ne_patt; tnepatt_type = nety; tnepatt_loc = loc }
  in
  match patt with
  | [] -> error loc (EmptyOutput node_name)
  | [ (name, pty, _) ] ->
      let env, Box_typed_var var = build_var env loc node_name name pty in
      (env, mk (TPNE_var var) (NTY_bty (snd var)))
  | (name, pty, _) :: p ->
      let env, Box_typed_var var = build_var env loc node_name name pty in
      let env, Box_t_ne_patt tpatt = build_nepatt env node_name loc p in
      (env, mk (TPNE_cons (var, tpatt)) (NTY_pair (snd var, tpatt.tnepatt_type)))

let build_patt env node_name loc l =
  let mk patt ty = Box_t_patt { tpatt_desc = patt; tpatt_type = ty; tpatt_loc = loc } in
  match l with
  | [] -> (env, mk TP_unit TY_unit)
  | l ->
      let env, Box_t_ne_patt nep = build_nepatt env node_name loc l in
      (env, mk (TP_patt nep) (TY_nty nep.tnepatt_type))

let check_outputs loc equs temp output =
  let add id set =
    if S.mem id set then error loc (DefinedTwice id);
    S.add id set
  in
  let rec extract_ne_patt : type a. S.t -> a t_ne_patt_desc -> S.t =
   fun set nep ->
    match nep with
    | TPNE_var (id, _) -> add id set
    | TPNE_cons ((id, _), nepp) -> extract_ne_patt (add id set) nepp.tnepatt_desc
  in
  let extract_patt : type a. S.t -> a t_patt -> S.t =
   fun set p ->
    match p.tpatt_desc with TP_unit -> set | TP_patt nep -> extract_ne_patt set nep.tnepatt_desc
  in
  let vars = extract_ne_patt (extract_patt S.empty temp) output.tnepatt_desc in
  let rec add_defined set = function
    | TQ_eq (nep, _) -> extract_ne_patt set nep.tnepatt_desc
    | TQ_reset (eq_list, _) -> List.fold_left add_defined set eq_list
  in
  let defined = List.fold_left add_defined S.empty equs in
  (* List.fold_left (fun set (TQ_eq (nep, _)) -> extract_ne_patt set nep.tnepatt_desc) S.empty equs *)
  let not_defined = S.diff vars defined in
  if not (S.is_empty not_defined) then error loc (UndefinedVars (S.elements not_defined))

(* TODO: for now, we do not consider clock annotations, so we emit a warning if we encounter some *)
let check_base_clock =
  let warning_emitted = ref false in
  fun loc (id, _, ck) ->
    if ck <> PC_base && not !warning_emitted then begin
      warning_emitted := true;
      report_loc loc;
      eprintf
        "Warning: clock annotations are currently not taken into account and are not checked \
         against the inferred clock (for variable %s). This warning will be only shown once\n\
         @."
        id
    end

let type_node nodes n =
  let node_name = Ident.make_node n.pn_name in

  (* build env and input/temp/output patterns *)
  let env, Box_t_patt input_patt = build_patt M.empty node_name n.pn_loc n.pn_input in
  let env, Box_t_patt temp_patt = build_patt env node_name n.pn_loc n.pn_local in
  let env, Box_t_ne_patt output_nepatt = build_nepatt env node_name n.pn_loc n.pn_output in

  let _, Box_t_patt temp_patt, equs =
    List.fold_left
      (fun (env, n_locs, equs) eq -> type_equation nodes env node_name n_locs equs eq)
      (env, Box_t_patt temp_patt, []) n.pn_equs
  in
  check_outputs n.pn_loc equs temp_patt output_nepatt;

  (* emit a warning if clock annotations are found *)
  List.iter (check_base_clock n.pn_loc) n.pn_input;
  List.iter (check_base_clock n.pn_loc) n.pn_local;
  List.iter (check_base_clock n.pn_loc) n.pn_output;

  (* causality check & scheduling is now done after normalization, so we can return the node *)
  let node =
    Box_t_node
      {
        tn_name = node_name;
        tn_desc = TN_desc (input_patt, output_nepatt, temp_patt);
        tn_equs = List.rev equs;
        tn_loc = n.pn_loc;
      }
  in
  if M.mem n.pn_name nodes then error n.pn_loc (RedefNode n.pn_name);
  (M.add n.pn_name node nodes, node)

let type_file f =
  let type_aux (env_nodes, node_l) n =
    let env_nodes, new_n = type_node env_nodes n in
    (env_nodes, new_n :: node_l)
  in
  let _, nodes = List.fold_left type_aux (M.empty, []) f in
  List.rev nodes
