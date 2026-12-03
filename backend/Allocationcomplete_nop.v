(** Completeness of the pass [Allocation]: the validation of the block
  of a no-operation. *)

Require Import Coqlib RTL LTL.
Require Import Spillalloc Allocation.
Require Import Allocationcomplete_validation.

(** The block that [Spillalloc.transf_instr] builds for [Inop s] is
  [Lbranch s :: nil].  The validator pairs it with the block shape
  [BSnop nil s], which has the successor [s] and no move: its
  transfer function returns the equations that it receives. *)

Theorem nop_validated_holds: nop_validated.
Proof.
  intros f env pc i WFF WT GET (s & EQ). subst i.
  exists (BSnop nil s), (e_slots f).
  split.
  - simpl. rewrite proj_sumbool_is_true by reflexivity. reflexivity.
  - split. reflexivity. split. reflexivity.
    red; auto.
Qed.
