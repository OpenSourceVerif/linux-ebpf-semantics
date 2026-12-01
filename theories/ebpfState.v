From Coq Require Import List ZArith.

(** Abstract syntax and semantics for RISC-V assembly language. *)

From compcert Require Import Coqlib Ctypes AST Integers.
From compcert Require Import Maps Values Memory Memdata.  (*
From compcert.common Require Import Globalenvs. *) (*
From compcert Require Import Locations. *)

From compcert Require Import Conventions Events Smallstep.
From compcert Require Stacklayout.
From compcert Require Import Op.

From bpf.semantics Require Import GlobalSem ebpfSyntax.

Import ListNotations.

(*
Definition dummy_function := mkfunction signature_main 0 nil. *)

(** * Operational semantics *)

(** The semantics operates over a single mapping from registers
  (type [preg]) to values.  We maintain (but do not enforce)
  the convention that integer registers are mapped to values of
  type [Tint], float registers to values of type [Tfloat],
  and condition bits to either [Vzero] or [Vone]. *)

Definition regset := Pregmap.t val. (*
Definition genv := Genv.t fundef unit. *)

Notation "a # b" := (a b) (at level 1, only parsing) : asm.
Notation "a # b <- c" := (Pregmap.set b c a) (at level 1, b at next level) : asm.
Open Scope asm.

Inductive map_operation := MapLookup | MapUpdate | MapDelete.

Definition memval_eqb (x y: memval) : bool :=
  match x, y with
  | Undef, Undef => true
  | Memdata.Byte b, Memdata.Byte b' => Byte.eq b b'
  | Fragment v q n, Fragment v' q' n' =>
      (Val.eq v v' && quantity_eq q q' && Nat.eqb n n')%bool
  | _, _ => false
  end.

Definition contents_unchanged_outside (may_write: block -> Z -> bool) (m m': mem) : bool :=
  let before := Mem.mem_contents m in
  let after := Mem.mem_contents m' in
  let cells_agree (allowed: positive -> bool) (xs ys: ZMap.t memval) :=
    let agrees (a b: ZMap.t memval) :=
      forallb (fun '(i, v) => (memval_eqb v (PMap.get i b) || allowed i)%bool)
              (PTree.elements (snd a)) in
    (agrees xs ys && agrees ys xs)%bool in
  let blocks_agree blocks :=
    forallb (fun '(b, _) =>
      cells_agree (fun i => may_write b
        (match i with xH => Z0 | xO p => Zpos p | xI p => Zneg p end))
        (PMap.get b before) (PMap.get b after)) (PTree.elements blocks) in
  (* Check the defaults and every block or cell explicitly present in either memory. *)
  (cells_agree (fun _ => false) (fst before) (fst after) &&
   blocks_agree (snd before) && blocks_agree (snd after))%bool.

Definition contents_unchanged := contents_unchanged_outside (fun _ _ => false).

(** Undefining some registers *)

Fixpoint undef_regs (l: list preg) (rs: regset) : regset :=
  match l with
  | nil => rs
  | r :: l' => undef_regs l' (rs#r <- Vundef)
  end.

(** Assigning a register pair *)

Definition set_pair (p: rpair preg) (v: val) (rs: regset) : regset :=
  match p with
  | One r => rs#r <- v
  | Twolong rhi rlo => rs#rhi <- (Val.hiword v) #rlo <- (Val.loword v)
  end.

(** Assigning the result of a builtin *)

Fixpoint set_res (res: builtin_res preg) (v: val) (rs: regset) : regset :=
  match res with
  | BR r => rs#r <- v
  | BR_none => rs
  | BR_splitlong hi lo => set_res lo (Val.loword v) (set_res hi (Val.hiword v) rs)
  end.


(*
Variable ge: genv. *)


Record cstk' := mk_cstk' {
  stk_ra: val;
  stk_r6: val;
  stk_r7: val;
  stk_r8: val;
  stk_r9: val;
  stk_r10: val;
}.

Definition cstk := list cstk'.

(** The semantics is purely small-step and defined as a function
  from the current state (a register set + a memory state)
  to either [Next rs' m'] where [rs'] and [m'] are the updated register
  set and memory state after execution of the instruction at [rs#PC],
  or [Stuck] if the processor is stuck. *)
  
Inductive outcome : Type :=
  | Next: regset -> cstk -> option nat -> nat -> mem -> outcome
  | Stuck: outcome.


Record addr_region := {
  base_blk: block;
  size_blk: Z;
  base_addr: int64;
}.
