From Coq Require Import List ZArith.
From compcert Require Import Coqlib Integers Values Memory Memdata.
From bpf.semantics Require Import ebpfSyntax ebpfState.

Open Scope bool_scope.
Open Scope Z_scope.

(* Ordinary preallocated ARRAYs with plain byte values, in an exclusive fixture.
   Entry blocks are ordered by array index. Padding is outside the value. *)
Record array_map := {
  array_handle: block;
  array_value_size: Z;
  array_entries: list block
}.

Definition bytes_at (m: mem) (p: val) (size: Z) : option (list byte) :=
  match p with
  | Vptr b ofs =>
      match Mem.loadbytes m b (Ptrofs.unsigned ofs) size with
      | Some bytes => proj_bytes bytes
      | None => None
      end
  | _ => None
  end.

Definition array_pre (op: map_operation) (rs: regset) (m: mem) : bool :=
  match rs R1, bytes_at m (rs R2) 4 with
  | Vptr _ ofs, Some _ =>
      Ptrofs.eq ofs Ptrofs.zero &&
      match op with
      | MapUpdate =>
          match rs R3, rs R4 with Vptr _ _, Vlong _ => true | _, _ => false end
      | _ => true
      end
  | _, _ => false
  end.

Definition array_entry (map: array_map) (key: list byte) : option block :=
  let index := decode_int key in
  if index <? Z.of_nat (length (array_entries map))
  then nth_error (array_entries map) (Z.to_nat index)
  else None.

Definition reg_equals (v expected: val) : bool :=
  if Val.eq v expected then true else false.

Definition same_bytes (a b: option (list byte)) : bool :=
  match a, b with
  | Some xs, Some ys => if list_eq_dec Byte.eq_dec xs ys then true else false
  | _, _ => false
  end.

Definition BPF_NOEXIST : Z := 1.
Definition BPF_EXIST : Z := 2.
Definition BPF_F_LOCK : Z := 4.

Definition E2BIG : Z := 7.
Definition EEXIST : Z := 17.
Definition EINVAL : Z := 22.

(* The kernel checks unknown flags, index bounds, NOEXIST and LOCK in order.
   The supported arrays have no spin-lock field. *)
Definition array_update_status (flags: int64) (entry: option block) : Z :=
  let f := Int64.unsigned flags in
  if BPF_EXIST <? Z.land f (Z.lnot BPF_F_LOCK) then -EINVAL else
  match entry with
  | None => -E2BIG
  | Some _ =>
      if negb (Z.land f BPF_NOEXIST =? 0) then -EEXIST
      else if negb (Z.land f BPF_F_LOCK =? 0) then -EINVAL
      else 0
  end.

Definition array_post (op: map_operation) (map: array_map)
    (rs: regset) (m: mem) (result: val) (m': mem) : bool :=
  match bytes_at m (rs R2) 4 with
  | None => false
  | Some key =>
      let entry := array_entry map key in
      let size := array_value_size map in
      reg_equals (rs R1) (Vptr (array_handle map) Ptrofs.zero) &&
      same_bytes (Some key) (bytes_at m' (rs R2) 4) &&
      match op with
      | MapLookup =>
          reg_equals result (match entry with
                             | Some b => Vptr b Ptrofs.zero
                             | None => Vnullptr
                             end) && contents_unchanged m m'
      | MapDelete =>
          reg_equals result (Vlong (Int64.repr (-EINVAL))) && contents_unchanged m m'
      | MapUpdate =>
          match rs R4 with
          | Vlong flags =>
              let status := array_update_status flags entry in
              let input := bytes_at m (rs R3) size in
              reg_equals result (Vlong (Int64.repr status)) &&
              same_bytes input (bytes_at m' (rs R3) size) &&
              match entry, status with
              | Some b, 0 =>
                  same_bytes input (bytes_at m' (Vptr b Ptrofs.zero) size) &&
                  if Mem.range_perm_dec m b 0 size Cur Writable then
                    contents_unchanged_outside
                      (fun b' ofs => Pos.eqb b b' && (0 <=? ofs) && (ofs <? size)) m m'
                  else contents_unchanged m m'
              | _, _ => contents_unchanged m m'
              end
          | _ => false
          end
      end
  end.
