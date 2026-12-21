open Asttypes
open Typed_ast
open Objc_ast
open Norm

type error = CPrintError of string

exception Error of location * error

let error loc fmt = Format.kasprintf (fun s -> raise (Error (loc, CPrintError s))) fmt
let report fmt = function CPrintError s -> Format.fprintf fmt "%s" s

type struct_info = {
  struct_name : Ident.t;
  struct_fields : boxed_typed_var list;
  struct_insts : (Ident.t * struct_info) list;
}

type node_info = {
  node_step : Ident.t; (* name of step function *)
  node_reset : Ident.t option; (* name of reset function, if node has memory *)
  node_ret : struct_info; (* return struct *)
  node_mem : struct_info option; (* memory struct, if node has memory *)
  ret_name : Ident.t; (* name of the local variable used to store the result of the node *)
  var_map : var_type VMap.t;
  node_origin : boxed_oc_definition;
}

let rec list_of_nepatt : type a. a t_ne_patt -> boxed_typed_var list =
 fun nep ->
  match nep.tnepatt_desc with
  | TPNE_var x -> [ Box_typed_var x ]
  | TPNE_cons (x, nep') -> Box_typed_var x :: list_of_nepatt nep'

let list_of_patt : type a. a t_patt -> boxed_typed_var list =
 fun ne -> match ne.tpatt_desc with TP_unit -> [] | TP_patt nep -> list_of_nepatt nep

let rec list_of_ocnepatt : type a. a oc_ne_c_patt -> (boxed_typed_var * Clocked_ast.clock) list =
  function
  | OCCNEP_var (x, ck) -> [ (Box_typed_var x, ck) ]
  | OCCNEP_cons (x, ck, nep') -> (Box_typed_var x, ck) :: list_of_ocnepatt nep'

let list_of_ocpatt : type a. a oc_c_patt -> (boxed_typed_var * Clocked_ast.clock) list = function
  | OCCP_unit -> []
  | OCCP_patt nep -> list_of_ocnepatt nep

let build_def_info (defs_map, defs_list) (Box_oc_definition def) =
  (* a node has a memory if it has state variables (e.g. uses fbys) or calls a stateful node *)
  let has_inst_mem (Box_oc_node_inst (_, nn)) =
    if not (VMap.mem nn.nn_name defs_map) then
      error dummy_loc "unknown instance type %a in node %a" Ident.print_full nn.nn_name
        Ident.print_full def.ocd_name;
    let node_inf = VMap.find nn.nn_name defs_map in
    Option.is_some node_inf.node_mem
  in

  let has_mem = def.ocd_mem <> TVSet.empty || List.exists has_inst_mem def.ocd_insts in
  let mem_name =
    if has_mem then Some (Ident.make (def.ocd_name.name ^ "_mem") Ident.Struct) else None
  in
  let ret_name = Ident.make (def.ocd_name.name ^ "_ret") Ident.Struct in

  (* since we expect node to refer to previous nodes only (which also ensures there is no mutually recursive calls without having to compute a topological order), we can assume each instances refers to a previous node, which has already been added to defs_map *)
  (* we remove instances of memoryless nodes *)
  let handle_inst (Box_oc_node_inst (obj, nn)) =
    if not (VMap.mem nn.nn_name defs_map) then
      error dummy_loc "unknown instance type %a in node %a" Ident.print_full nn.nn_name
        Ident.print_full def.ocd_name;
    let node_inf = VMap.find nn.nn_name defs_map in
    match node_inf.node_mem with None -> None | Some mem -> Some (obj, mem)
  in

  let n_def =
    {
      node_step = Ident.make (def.ocd_name.name ^ "_step") Ident.Function;
      node_reset =
        (if has_mem then Some (Ident.make (def.ocd_name.name ^ "_reset") Ident.Function) else None);
      node_ret =
        {
          struct_name = ret_name;
          struct_fields = List.map fst (list_of_ocnepatt def.ocd_output);
          struct_insts = [];
        };
      node_mem =
        (if has_mem then
           Some
             {
               struct_name = Option.get mem_name;
               struct_fields = List.of_seq (TVSet.to_seq def.ocd_mem);
               struct_insts = List.filter_map handle_inst def.ocd_insts;
             }
         else None);
      node_origin = Box_oc_definition def;
      ret_name = Ident.make (def.ocd_name.name ^ "_result") Ident.Object;
      var_map = def.ocd_vars_type;
      (* we also need ret_name and var_type *)
    }
  in
  (VMap.add def.ocd_name n_def defs_map, n_def :: defs_list)
