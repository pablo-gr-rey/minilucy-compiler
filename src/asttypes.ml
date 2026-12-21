type location = Lexing.position * Lexing.position

let dummy_loc = (Lexing.dummy_pos, Lexing.dummy_pos)

let set_file, report_loc =
  let file = ref "" in
  let set_file s = file := s in
  let report_loc ((b, e) : location) =
    let l = b.pos_lnum in
    let fc = b.pos_cnum - b.pos_bol + 1 in
    let lc = e.pos_cnum - b.pos_bol + 1 in
    Printf.eprintf "File \"%s\", line %d, characters %d-%d:\n" !file l fc lc
  in
  (set_file, report_loc)

module VMap = Map.Make (struct
  type t = Ident.t

  let compare (v1 : Ident.t) (v2 : Ident.t) = compare v1.id v2.id
end)

module VSet = Set.Make (struct
  type t = Ident.t

  let compare (v1 : Ident.t) (v2 : Ident.t) = compare v1.id v2.id
end)
