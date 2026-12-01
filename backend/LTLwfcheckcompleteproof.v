(** Completeness of the check of the well-formedness of LTL functions:
  if an LTL function satisfies [Tunnelingcomplete.wf_function],
  [LTLwfcheck.check_function] returns [true] on it, and
  [Allocation.transf_function] returns the answer of the external
  register allocator whenever the validator accepts this answer and
  the answer satisfies this predicate. *)

Require Import Coqlib Maps Integers AST Iteration.
Require Import Op Machregs Locations Conventions Asm.
Require Import Bounds Stacklayout LTL.
Require Linear Lineartyping.
Require Import Asmgencomplete CleanupLabelscomplete Tunnelingcomplete.
Require Import LTLwfcheck LTLwfchecksoundproof.
Require Allocationtarget Allocation.
Require Import LTLwfcheckcomplete_statements.

(** * The registers of an instruction *)

Lemma int_register_dec_complete:
  forall r, int_register r -> int_register_dec r = true.
Proof.
  unfold int_register_dec, int_register; intros r (ir & EQ). rewrite EQ; auto.
Qed.

Lemma xmm_register_dec_complete:
  forall r, xmm_register r -> xmm_register_dec r = true.
Proof.
  unfold xmm_register_dec, xmm_register; intros r (fr & EQ). rewrite EQ; auto.
Qed.

Lemma wf_slot_access_dec_complete:
  forall ty r, wf_slot_access ty r -> wf_slot_access_dec ty r = true.
Proof.
  unfold wf_slot_access_dec, wf_slot_access; intros.
  destruct ty; destruct (preg_of r);
  first [contradiction | reflexivity | assumption | rewrite H; reflexivity].
Qed.

Lemma forallb_int_register_complete:
  forall l, Forall int_register l -> forallb int_register_dec l = true.
Proof.
  intros. rewrite Forall_forall in H. apply forallb_forall.
  intros; apply int_register_dec_complete; auto.
Qed.

Lemma forallb_xmm_register_complete:
  forall l, Forall xmm_register l -> forallb xmm_register_dec l = true.
Proof.
  intros. rewrite Forall_forall in H. apply forallb_forall.
  intros; apply xmm_register_dec_complete; auto.
Qed.

Lemma wf_addressing_dec_complete:
  forall addr args, wf_addressing addr args -> wf_addressing_dec addr args = true.
Proof.
  unfold wf_addressing_dec, wf_addressing; intros addr args (LEN & REGS).
  apply andb_true_intro; split.
  apply Nat.eqb_eq; auto. apply forallb_int_register_complete; auto.
Qed.

Lemma wf_condition_dec_complete:
  forall c args, wf_condition c args -> wf_condition_dec c args = true.
Proof.
  unfold wf_condition_dec, wf_condition; intros c args (LEN & REGS).
  apply andb_true_intro; split.
  apply Nat.eqb_eq; auto.
  destruct c;
  first [apply forallb_xmm_register_complete; assumption
        | apply forallb_int_register_complete; assumption].
Qed.

Lemma sel_condition_supported_dec_complete:
  forall c, sel_condition_supported c -> sel_condition_supported_dec c = true.
Proof.
  unfold sel_condition_supported_dec, sel_condition_supported; intros.
  destruct c; auto; destruct c; auto; contradiction.
Qed.

Lemma mreg_eqb_refl: forall a, mreg_eqb a a = true.
Proof. unfold mreg_eqb; intros. destruct (mreg_eq a a); auto; congruence. Qed.

Ltac decide_wf_complete :=
  repeat match goal with
  | [ H: _ /\ _ |- _ ] => destruct H
  | [ H: _ \/ _ |- _ ] => destruct H
  end;
  subst;
  repeat match goal with
  | [ H: int_register _ |- _ ] => apply int_register_dec_complete in H
  | [ H: xmm_register _ |- _ ] => apply xmm_register_dec_complete in H
  | [ H: wf_addressing _ _ |- _ ] => apply wf_addressing_dec_complete in H
  | [ H: wf_condition _ _ |- _ ] => apply wf_condition_dec_complete in H
  | [ H: sel_condition_supported _ |- _ ] =>
      apply sel_condition_supported_dec_complete in H
  end;
  rewrite ? mreg_eqb_refl;
  repeat match goal with
  | [ H: ?b = true |- _ ] => rewrite H; clear H
  end;
  rewrite ? orb_true_r; reflexivity.

Lemma wf_op_dec_complete:
  forall op args res, wf_op op args res -> wf_op_dec op args res = true.
Proof.
  unfold wf_op_dec, wf_op; intros.
  destruct op; destruct args as [| a1 [| a2 [| a3 args]]]; try contradiction;
  decide_wf_complete.
Qed.

Lemma wf_data_reg_dec_complete:
  forall chunk r, wf_data_reg chunk r -> wf_data_reg_dec chunk r = true.
Proof.
  unfold wf_data_reg_dec, wf_data_reg; intros. destruct chunk; try contradiction;
  first [apply int_register_dec_complete; assumption
        | apply xmm_register_dec_complete; assumption].
Qed.

Lemma wf_instr_dec_complete:
  forall i, CleanupLabelscomplete.wf_instr i -> wf_instr_dec i = true.
Proof.
  unfold wf_instr_dec, CleanupLabelscomplete.wf_instr; intros.
  destruct i; auto.
- apply wf_slot_access_dec_complete; auto.
- apply wf_slot_access_dec_complete; auto.
- apply wf_op_dec_complete; auto.
- destruct H. apply andb_true_intro; split.
  apply wf_addressing_dec_complete; auto. apply wf_data_reg_dec_complete; auto.
- destruct H. apply andb_true_intro; split.
  apply wf_addressing_dec_complete; auto. apply wf_data_reg_dec_complete; auto.
- destruct s0; auto. apply int_register_dec_complete; auto.
- destruct s0; auto. apply int_register_dec_complete; auto.
- apply wf_condition_dec_complete; auto.
- apply int_register_dec_complete; auto.
Qed.

(** * The check of a function *)

Lemma proj_zle_complete:
  forall a b, a <= b -> proj_sumbool (zle a b) = true.
Proof. intros. destruct (zle a b); auto; contradiction. Qed.

Theorem check_function_complete_holds: check_function_complete.
Proof.
  intros f (TYPED & FRAME & INSTRS & SIZE & DEBUG).
  unfold check_function. rewrite ! count_distinct_nodup.
  repeat (apply andb_true_intro; split).
- exact TYPED.
- apply proj_zle_complete. exact FRAME.
- apply forallb_forall. intros li IN.
  unfold ltl_as_linear in IN; simpl in IN. apply in_flat_map in IN.
  destruct IN as ((pc & b) & IN1 & IN2). simpl in IN2.
  apply list_in_map_inv in IN2. destruct IN2 as (i & EQ & IN2). subst li.
  apply wf_instr_dec_complete. apply (INSTRS pc b i); auto.
  apply PTree.elements_complete; auto.
- apply proj_zle_complete. exact SIZE.
- apply proj_zle_complete. exact DEBUG.
Qed.

(** * The answer of the external register allocator *)

Theorem allocator_answer_kept_holds: allocator_answer_kept.
Proof.
  intros f env tf u TYPE ALLOC VALID WF.
  unfold Allocation.transf_function. rewrite TYPE, ALLOC, VALID.
  unfold Allocationtarget.check_wf.
  rewrite (check_function_complete_holds tf WF). auto.
Qed.
