(** Completeness of the pass [Allocation]: the number of the arguments
  of an addressing mode. *)

Require Import Coqlib AST Op Registers RTLtyping.

(** A load and a store take the arguments of an addressing mode.  The
  block that the register allocation computed in Coq builds for such
  an instruction reloads these arguments into the machine registers
  of [Spillalloc.scratch_regs], where every argument has a register
  when the instruction has at most seven of them
  ([Allocationcomplete_scratchregs.scratch_regs_some]).  This file
  bounds the number of the arguments of an addressing mode. *)

(** An addressing mode has at most two arguments. *)

Lemma type_of_addressing_length:
  forall addr, (length (type_of_addressing addr) <= 2)%nat.
Proof.
  destruct addr; simpl; lia.
Qed.

(** The pseudo-registers whose types are the types of the arguments
  of an addressing mode are at most two. *)

Lemma addressing_args_length:
  forall (env: regenv) addr (args: list reg),
  map env args = type_of_addressing addr -> (length args <= 2)%nat.
Proof.
  intros env addr args TY.
  rewrite <- (map_length env args), TY. apply type_of_addressing_length.
Qed.
