(** Completeness of the pass [Stacking]: shared lemmas.

  This file holds what the proofs of the two clauses of
  [Asmgencomplete.wf_function] share: the facts about the registers
  that [Stacking] saves at the entry of a function and restores before
  every return.
  - On x86-64, every machine register has the type [Tany64], and
    [Asmgen] has an instruction that reads or writes a slot of this
    type for every callee-save register.
  - The registers that a frame saves are callee-save registers, and
    their number is at most [CleanupLabelscomplete.callee_save_count].

  [Conventions1.is_callee_save] reads [Archi.win64], which is declared
  without a definition.  The lemmas hold for either value. *)

Require Import Coqlib AST Machregs Conventions.
Require Import Bounds Stacklayout.
Require Import Completeness_transform Asmgencomplete CleanupLabelscomplete.

(** * The slot of a callee-save register *)

(** [Stacking] saves the register [r] in a slot of type [mreg_type r]. *)

Lemma mreg_type_any64:
  forall r, mreg_type r = Tany64.
Proof.
  destruct r; reflexivity.
Qed.

(** A callee-save register is an integer register or an XMM register,
  so [Asmgen] translates its save and its restore. *)

Lemma callee_save_slot_access:
  forall r, is_callee_save r = true -> wf_slot_access (mreg_type r) r.
Proof.
  intros r CS. rewrite mreg_type_any64.
  destruct r; simpl in CS; try discriminate; simpl;
  first [exact I | reflexivity].
Qed.

(** * The registers that a frame saves *)

Lemma fe_used_callee_save_callee_save:
  forall (b: bounds) r,
  In r (fe_used_callee_save (make_env b)) -> is_callee_save r = true.
Proof.
  intros b r IN. exact (used_callee_save_prop b r IN).
Qed.

(** These registers are distinct, so there are at most as many of them
  as there are callee-save registers. *)

Lemma fe_used_callee_save_count:
  forall (b: bounds),
  list_length_z (fe_used_callee_save (make_env b)) <= callee_save_count.
Proof.
  intros b. unfold callee_save_count. rewrite ! list_length_z_nat.
  apply inj_le. apply NoDup_incl_length.
- apply list_norepet_nodup. exact (used_callee_save_norepet b).
- intros r IN. apply filter_In. split.
  + apply all_mregs_complete.
  + exact (used_callee_save_prop b r IN).
Qed.
