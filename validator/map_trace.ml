open Validation
open Yojson.Safe.Util

exception Missing_evidence
exception Mismatch of string

let require condition message = if not condition then raise (Mismatch message)
let available condition = if not condition then raise Missing_evidence
let required key json = match List.assoc_opt key (to_assoc json) with
  | Some value -> value
  | None -> raise Missing_evidence
let int_field key json = member key json |> to_int
let list_field key json = member key json |> to_list

type region = { id : int; block : block; base : int64; size : int; info : Yojson.Safe.t }
type snapshot = { region : region; offset : int; id : int; bytes : string }

let unique what = function
  | [x] -> x
  | [] -> raise Missing_evidence
  | _ -> raise (Mismatch ("ambiguous " ^ what))

let live_at seq json =
  int_field "born_seq" json <= seq &&
  match member "dead_seq" json with
  | `Null | `Int 0 -> true
  | last -> seq < to_int last

let layout ~uint64 ~z run seq =
  List.fold_left (fun (mem, regions) info ->
    let size = int_field "size" info and id = int_field "region_id" info in
    require (size >= 0 && not (List.exists (fun (r : region) -> r.id = id) regions))
      "invalid memory block";
    let mem, block = Mem.alloc mem Z0 (z size) in
    let base = uint64 (member "base_addr" info) in
    mem, {id; block; base; size; info} :: regions
  ) (Mem.empty, []) (list_field "mem_blocks" run |> List.filter (live_at seq))

let by_region regions id =
  List.filter (fun (r : region) -> r.id = id) regions |> unique "region"

let hex_digit = function
  | '0'..'9' as c -> Char.code c - Char.code '0'
  | 'a'..'f' as c -> Char.code c - Char.code 'a' + 10
  | 'A'..'F' as c -> Char.code c - Char.code 'A' + 10
  | _ -> raise (Mismatch "invalid snapshot byte")

let snapshot regions json =
  available (member "read_status" json = `String "ok");
  let region = by_region regions (int_field "region_id" json) in
  let offset = int_field "offset" json and len = int_field "length" json in
  let hex = member "bytes" json |> to_string in
  require (len > 0 && offset >= 0 && len <= region.size - offset &&
           String.length hex mod 2 = 0 && String.length hex / 2 = len)
    "snapshot length or offset";
  let first = int_field "first_seq" json and last = int_field "last_seq" json in
  available (first <= last && live_at first region.info && live_at last region.info);
  let bytes = String.init len (fun i ->
    Char.chr (hex_digit hex.[2 * i] * 16 + hex_digit hex.[2 * i + 1])) in
  {region; offset; id = int_field "snapshot_id" json; bytes}

let byte_list z s =
  List.init (String.length s) (fun i -> Byte.repr (z (Char.code s.[i])))

(* Overlapping argument ranges refer to the same bytes of one CompCert block. *)
let consistent snapshots =
  let seen = Hashtbl.create 32 in
  List.iter (fun s -> String.iteri (fun i byte ->
    let addr = s.region.id, s.offset + i in
    match Hashtbl.find_opt seen addr with
    | Some old -> require (old = byte) "conflicting snapshot bytes"
    | None -> Hashtbl.add seen addr byte
  ) s.bytes) snapshots

let snapshot_memory z empty phase snapshots =
  consistent snapshots;
  List.fold_left (fun mem s ->
    let bytes = inj_bytes (byte_list z s.bytes) in
    match Mem.storebytes mem s.region.block (z s.offset) bytes with
    | Some mem -> mem
    | None -> raise (Mismatch ("cannot store " ^ phase))
  ) empty snapshots

let address r offset = Stdlib.Int64.add r.base (Stdlib.Int64.of_int offset)

let array_layout ~z regions map_id map =
  let handle = by_region regions (int_field "map_region_id" map) in
  let size = int_field "value_size" map and stride = int_field "value_stride" map in
  let entries = List.filter (fun r ->
    member "type" r.info = `String "map_value" && member "map_id" r.info = `Int map_id
  ) regions |> List.sort (fun a b -> compare (int_field "element_index" a.info)
                                             (int_field "element_index" b.info)) in
  require (member "type" handle.info = `String "map_fd" && size > 0 && stride >= size &&
           List.length entries = int_field "max_entries" map && entries <> []) "array layout";
  List.iteri (fun i r ->
    require (int_field "element_index" r.info = i && r.size = size &&
             r.base = Stdlib.Int64.add (List.hd entries).base
               (Stdlib.Int64.mul (Stdlib.Int64.of_int i) (Stdlib.Int64.of_int stride)))
      "array entry layout"
  ) entries;
  handle, {array_handle = handle.block; array_value_size = z size;
           array_entries = List.map (fun r -> r.block) entries}

let pair_snapshots pre post =
  available (List.length pre = List.length post);
  let pairs = List.combine pre post in
  List.iter (fun (x,y) -> require (x.region.id = y.region.id && x.offset = y.offset &&
    String.length x.bytes = String.length y.bytes) "pre/post snapshot range") pairs;
  pairs

let check_state map_effect size phase selected =
  let state = member phase map_effect in
  match selected with
  | None ->
      require (member "state" state = `String "absent" && member "entry_id" state = `Null &&
               member "value_snapshot_id" state = `Null) "expected absent entry"
  | Some (s, block) ->
      require (member "state" state = `String "present" && s.region.block = block &&
               s.offset = 0 && String.length s.bytes = size &&
               int_field "entry_id" state = int_field "entry_id" s.region.info &&
               int_field "value_snapshot_id" state = s.id) "entry snapshot"

let decode_result ~uint64 ~word ~z op regions map_effect event =
  let ret = uint64 (member "ret" event) in
  match op, required "return_ref" map_effect with
    | MapLookup, (`Assoc _ as ref_) ->
        let r = by_region regions (int_field "region_id" ref_) in
        let off = int_field "offset" ref_ in
        require (off >= 0 && off < r.size && ret = address r off) "lookup return reference";
        Vptr (r.block, Ptrofs.repr (z off))
    | _, `Null -> Vlong (word ret)
    | _, _ -> raise (Mismatch "unexpected return reference")

let validate ~uint64 ~word ~z op run event =
  try
    available (member "execution_assumption" run = `String "exclusive_fixture" &&
               member "byte_order" run = `String "little" && int_field "pointer_size" run = 8);
    let map_effect = member "map_effect" event in
    let map_id = int_field "map_id" map_effect in
    let map = list_field "maps" run |> List.filter (fun m -> int_field "map_id" m = map_id)
              |> unique "map" in
    available (int_field "map_type" map = 2 && int_field "key_size" map = 4 &&
               int_field "map_flags" map = 0 &&
               member "status" (member "initial_state" map) = `String "complete");
    let pre = list_field "premem" event and post = list_field "postmem" event in
    let seq = match pre with h :: _ -> int_field "first_seq" h | [] -> raise Missing_evidence in
    available (live_at seq map);
    let empty, regions = layout ~uint64 ~z run seq in
    let handle, desc = array_layout ~z regions map_id map in
    let size = int_field "value_size" map in
    let args = list_field "args" event |> List.map uint64 |> Array.of_list in
    require (Array.length args = 5 && args.(0) = handle.base) "map argument";
    let pre = List.map (snapshot regions) pre and post = List.map (snapshot regions) post in
    let m = snapshot_memory z empty "premem" pre in
    let m' = snapshot_memory z empty "postmem" post in
    let pairs = pair_snapshots pre post in
    let argument addr length id s =
      require (s.id = id && String.length s.bytes = length &&
               address s.region s.offset = addr) "argument snapshot";
      Vptr (s.region.block, Ptrofs.repr (z s.offset)) in
    let key, rest = match pairs with (k,_) :: rest -> k, rest | [] -> raise Missing_evidence in
    let key_ptr = argument args.(1) 4 (int_field "key_snapshot_id" map_effect) key in
    let input, target = match op, rest with
      | MapUpdate, (s,_) :: tail ->
          argument args.(2) size (int_field "input_value_snapshot_id" map_effect) s, tail
      | MapUpdate, [] -> raise Missing_evidence
      | _, tail ->
          require (required "input_value_snapshot_id" map_effect = `Null) "unexpected value argument";
          Vundef, tail in
    let selected = array_entry desc (byte_list z key.bytes) in
    (match selected, target with
     | Some b, [x,y] ->
         check_state map_effect size "before" (Some (x,b));
         check_state map_effect size "after" (Some (y,b));
         if op = MapUpdate then
           available (key.region.block <> b &&
             match input with Vptr (v, _) -> v <> b | _ -> false)
     | None, [] ->
         check_state map_effect size "before" None;
         check_state map_effect size "after" None
     | Some _, [] -> raise Missing_evidence
     | _ -> raise (Mismatch "unexpected entry snapshots"));
    let result = decode_result ~uint64 ~word ~z op regions map_effect event in
    let regs = function
      | IR R1 -> Vptr (handle.block, Ptrofs.zero) | IR R2 -> key_ptr
      | IR R3 -> input | IR R4 -> Vlong (word args.(3)) | _ -> Vundef in
    let spec = map_helper_spec op desc in
    Some (helper_pre_holds spec regs m && helper_post_holds spec regs m result m')
  with
  | Missing_evidence | Type_error _ -> None
  | Mismatch message | Failure message ->
      Printf.eprintf "Map helper call %d: %s.\n%!" (int_field "call_id" event) message;
      Some false
