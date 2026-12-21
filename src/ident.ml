(* to make the easier code more readable, we try to keep the original names as much as possible (e.g. when there is no conflict) *)
(* names are guaranteed to never hold conflicts *)
type t = { id : int; name : string; kind : kind }
and kind = Stream | Node | Object | Function | Struct | Field

module SMap = Map.Make (String)
module SSet = Set.Make (String)

let print_id = ref false

let make_stream, make_node, make_obj, make_fun, make_struct, make_field =
  let cpt = ref 0 in
  let funcs_set = ref SSet.empty in
  let node_vars = ref SMap.empty in
  let node_objs = ref SMap.empty in
  let struct_fields = ref SMap.empty in
  ( (fun s node_scope ->
      incr cpt;
      match SMap.find_opt node_scope.name !node_vars with
      | None -> failwith "error in make_stream: unknown node"
      | Some set ->
          let n_name = if SSet.mem s set then s ^ "__" ^ string_of_int !cpt else s in
          node_vars := SMap.update node_scope.name (fun _ -> Some (SSet.add n_name set)) !node_vars;
          { id = !cpt; name = n_name; kind = Stream }),
    (fun s ->
      incr cpt;
      let n_name = if SMap.mem s !node_vars then s ^ "__" ^ string_of_int !cpt else s in
      node_vars := SMap.add n_name SSet.empty !node_vars;
      node_objs := SMap.add n_name SSet.empty !node_objs;
      { id = !cpt; name = n_name; kind = Node }),
    (fun s node_scope ->
      incr cpt;
      match SMap.find_opt node_scope.name !node_objs with
      | None -> failwith "error in make_obj: unknown node"
      | Some set ->
          let n_name = if SSet.mem s set then s ^ "__" ^ string_of_int !cpt else s in
          node_objs := SMap.update node_scope.name (fun _ -> Some (SSet.add n_name set)) !node_objs;
          { id = !cpt; name = n_name; kind = Object }),
    (fun s ->
      incr cpt;
      let n_name = if SSet.mem s !funcs_set then s ^ "__" ^ string_of_int !cpt else s in
      funcs_set := SSet.add n_name !funcs_set;
      { id = !cpt; name = n_name; kind = Function }),
    (fun s ->
      incr cpt;
      let n_name = if SMap.mem s !struct_fields then s ^ "__" ^ string_of_int !cpt else s in
      struct_fields := SMap.add n_name SSet.empty !struct_fields;
      { id = !cpt; name = n_name; kind = Node }),
    fun s node_scope ->
      incr cpt;
      match SMap.find_opt node_scope.name !struct_fields with
      | None -> failwith "error in make_field: unknown struct"
      | Some set ->
          let n_name = if SSet.mem s set then s ^ "__" ^ string_of_int !cpt else s in
          struct_fields :=
            SMap.update node_scope.name (fun _ -> Some (SSet.add n_name set)) !struct_fields;
          { id = !cpt; name = n_name; kind = Object } )

(* let compare = Pervasives.compare *)
let compare = Stdlib.compare (* changed for compatibility *)

let print fmt x =
  if !print_id then Format.fprintf fmt "%s__%i" x.name x.id else Format.fprintf fmt "%s" x.name

let print_full fmt x = Format.fprintf fmt "%s" x.name
let get_full x = x.name

(* Utils *)
let print_to_string print x =
  ignore (Format.flush_str_formatter ());
  print Format.str_formatter x;
  Format.fprintf Format.str_formatter "@?";
  Format.flush_str_formatter ()

let string_of x = print_to_string print x
