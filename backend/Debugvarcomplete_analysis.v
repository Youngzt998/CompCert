(** Completeness of the pass [Debugvar]: the analysis of a function
  ends within the number of steps of the bounded iteration.

  One step of the iteration, [ana_iter], runs the transfer function
  over the code once and asks for another step when the label map
  changed.  A change is made by [update_label] alone: it records a
  state at a label that had none, or replaces the state of a label by
  its join with another state, a shorter list.  The measure
  [lm_measure] of the label map therefore decreases at each step that
  asks for another one.  The measure of the empty map is the product
  of the number of labels by the number of variables plus one, which
  the clause [wf_debug_budget] of the predicate of Linear bounds. *)

Require Import Coqlib Maps Iteration.
Require Import AST Machregs Locations Linear.
Require Import Completeness_transform.
Require Import Debugvar CleanupLabelscomplete.
Require Import Debugvarcomplete_support.

(** * One update of the label map *)

(** What a function of the analysis that returns a label map [lm']
  from a label map [lm] does to the invariant, to the measure and to
  the flag that records a change: the map keeps the invariant, the
  measure does not increase, and if the flag is set in [lm'], it was
  set in [lm] or the measure decreased. *)

Definition lm_step (c: code) (lm lm': labelmap) : Prop :=
  lm_ok c lm'
  /\ (lm_measure c lm' <= lm_measure c lm)%nat
  /\ (snd lm' = true -> snd lm = true \/ (lm_measure c lm' < lm_measure c lm)%nat).

Lemma lm_step_refl:
  forall c lm, lm_ok c lm -> lm_step c lm lm.
Proof.
  intros c lm OK. split; auto.
Qed.

Lemma lm_step_trans:
  forall c lm1 lm2 lm3, lm_step c lm1 lm2 -> lm_step c lm2 lm3 -> lm_step c lm1 lm3.
Proof.
  intros c lm1 lm2 lm3 (A & B & C) (A' & B' & C').
  split; auto. split. lia.
  intros FLAG. destruct (C' FLAG) as [F | LT].
- destruct (C F) as [F' | LT']; auto. right; lia.
- right; lia.
Qed.

Lemma update_label_ok:
  forall c lbl s lm,
  lm_ok c lm -> state_ok c s -> In lbl (labels_of_code c) ->
  lm_step c lm (fst (update_label lbl s lm))
  /\ state_ok c (snd (update_label lbl s lm)).
Proof.
  intros c lbl s lm OK SOK IN. unfold update_label, get_label.
  destruct ((fst lm)!lbl) as [s2 | ] eqn:G; cbv zeta.
- (* the label has a state *)
  assert (SOK2: state_ok c s2) by (eapply OK; eauto).
  destruct (eq_state (join s s2) s2) as [E | NE]; simpl.
  + (* the join is this state: no change *)
    split; auto. apply lm_step_refl; auto.
  + (* the join is a shorter state *)
    assert (LT: (length (join s s2) < weight (length (debug_vars c)) (fst lm) lbl)%nat).
    { unfold weight. rewrite G. apply subseq_neq_length; auto. apply join_subseq. }
    assert (JOK: state_ok c (join s s2)) by (apply state_ok_join; auto).
    split; auto. split. apply lm_ok_set; auto.
    unfold lm_measure; simpl. split. apply measure_set_le. lia.
    intros _. right. apply measure_set_lt; auto.
- (* the label has no state *)
  simpl.
  assert (LT: (length s < weight (length (debug_vars c)) (fst lm) lbl)%nat).
  { unfold weight. rewrite G. generalize (state_ok_length _ _ SOK). lia. }
  split; auto. split. apply lm_ok_set; auto.
  unfold lm_measure; simpl. split. apply measure_set_le. lia.
  intros _. right. apply measure_set_lt; auto.
Qed.

Lemma update_labels_ok:
  forall c s lbls lm,
  lm_ok c lm -> state_ok c s -> (forall l, In l lbls -> In l (labels_of_code c)) ->
  lm_step c lm (update_labels lbls s lm).
Proof.
  induction lbls as [ | lbl lbls IH]; simpl; intros lm OK SOK INCL.
- apply lm_step_refl; auto.
- destruct (update_label_ok c lbl s lm) as [A B]; auto.
  eapply lm_step_trans. eexact A. apply IH; auto. apply A.
Qed.

(** * The transfer function *)

Lemma is_debug_setvar_inv:
  forall ef v,
  is_debug_setvar ef = Some v -> exists targs, ef = EF_debug 2%positive v targs.
Proof.
  intros ef v H. destruct ef; simpl in H; try discriminate.
  repeat match goal with
  | H: match ?k with _ => _ end = Some _ |- _ => destruct k; try discriminate
  end.
  inv H. eauto.
Qed.

(** One step of the transfer function, on an instruction of the code
  [c]: the state after the instruction satisfies the invariant, and
  the label map changes as [lm_step] says. *)

Theorem transfer_ok:
  forall c lm before i,
  lm_ok c lm -> ostate_ok c before -> In i c ->
  lm_step c lm (fst (transfer lm before i))
  /\ ostate_ok c (snd (transfer lm before i)).
Proof.
  intros c lm before i OK BOK IN.
  assert (SAME: forall os, ostate_ok c os ->
            lm_step c lm (fst (lm, os)) /\ ostate_ok c (snd (lm, os))).
  { intros; simpl; split; auto. apply lm_step_refl; auto. }
  unfold transfer. destruct before as [s | ].
- simpl in BOK.
  destruct i as [sl ofs ty rd | rs sl ofs ty | op args dst | chunk addr args dst
                | chunk addr args src | sg ros | sg ros | ef args res
                | lbl | lbl | cond args lbl | r lbls | ];
  try (apply SAME; simpl; auto using state_ok_kill, state_ok_kill_at_call; fail).
  + (* Lbuiltin *)
    apply SAME. simpl. apply state_ok_kill_res.
    destruct (is_debug_setvar ef) as [v | ] eqn:DS; auto.
    destruct (is_debug_setvar_inv _ _ DS) as [targs E]. subst ef.
    eapply state_ok_set_debug_info; eauto.
  + (* Llabel *)
    destruct (update_label_ok c lbl s lm) as [A B]; auto.
    { eapply in_labels_of_code; eauto. simpl; auto. }
    destruct (update_label lbl s lm) as [lm1 s1]; simpl in *; auto.
  + (* Lgoto *)
    destruct (update_label_ok c lbl s lm) as [A B]; auto.
    { eapply in_labels_of_code; eauto. simpl; auto. }
    destruct (update_label lbl s lm) as [lm1 s1]; simpl in *; auto.
  + (* Lcond *)
    destruct (update_label_ok c lbl s lm) as [A B]; auto.
    { eapply in_labels_of_code; eauto. simpl; auto. }
    destruct (update_label lbl s lm) as [lm1 s1]; simpl in *; auto.
  + (* Ljumptable *)
    simpl. split; auto. apply update_labels_ok; auto.
    intros l' IN'. eapply in_labels_of_code; eauto.
- destruct i as [ | | | | | | | | lbl | | | | ]; try (apply SAME; simpl; auto; fail).
  (* Llabel *)
  apply SAME. unfold get_label. destruct ((fst lm)!lbl) as [s | ] eqn:G; simpl; auto.
  eapply OK; eauto.
Qed.

(** * One pass of the analysis over the code *)

Lemma ana_code_ok:
  forall c c' lm before,
  (forall i, In i c' -> In i c) -> lm_ok c lm -> ostate_ok c before ->
  lm_step c lm (ana_code lm before c').
Proof.
  induction c' as [ | i c' IH]; simpl; intros lm before INCL OK BOK.
- apply lm_step_refl; auto.
- destruct (transfer_ok c lm before i) as [A B]; auto.
  destruct (transfer lm before i) as [lm1 after]; simpl in *.
  eapply lm_step_trans. eexact A. apply IH; auto. apply A.
Qed.

(** A step of the iteration keeps the invariant of the label map, and
  decreases its measure when it asks for another step. *)

Lemma ana_iter_ok:
  forall c lm, lm_ok c lm ->
  match ana_iter c lm with
  | inl lm' => lm_ok c lm'
  | inr lm' => lm_ok c lm' /\ (lm_measure c lm' < lm_measure c lm)%nat
  end.
Proof.
  intros c lm OK. unfold ana_iter.
  assert (STEP: lm_step c (fst lm, false) (ana_code (fst lm, false) (Some top) c)).
  { apply ana_code_ok; auto using lm_ok_fst, ostate_ok_top. }
  destruct STEP as (A & B & C).
  destruct (snd (ana_code (fst lm, false) (Some top) c)) eqn:FLAG; auto.
  split; auto. destruct (C eq_refl) as [F | LT].
  simpl in F; discriminate. exact LT.
Qed.

(** * The analysis of a function *)

(** The analysis of a function that satisfies the clause
  [wf_debug_budget] returns a label map, and the states of this map
  satisfy the invariant. *)

Theorem ana_function_ok:
  forall f,
  label_count f * (debug_var_count f + 1) + 2 <= Zpos PrimIter.num_iterations ->
  exists lm, ana_function f = Some lm /\ lm_ok f.(fn_code) lm.
Proof.
  intros f BUDGET. unfold ana_function.
  apply iterate_converges
    with (P := lm_ok f.(fn_code)) (Q := lm_ok f.(fn_code)) (m := lm_measure f.(fn_code)).
- intros lm OK. exact (ana_iter_ok _ lm OK).
- apply lm_ok_empty.
- unfold lm_measure. simpl. rewrite measure_empty.
  rewrite label_count_eq, debug_var_count_eq, ! list_length_z_nat in BUDGET.
  lia.
Qed.
