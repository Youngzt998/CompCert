(** Limits of the back end on RTL: the checker decides the predicate.

  [RTLlimitscomplete_checker] proves that [RTLlimits.check_limits] is
  sound: if it returns [true] on a budget and a program, the program
  is within the limits for this budget.  This file proves that the
  checker is complete: it returns [true] on every budget and every
  program such that the program is within the limits for the budget.
  The checker therefore returns [true] exactly when the predicate
  [RTLlimits.wf_limits] holds.  The function that decides the clause
  on the size is proved correct in [RTLsize] ([wf_size_dec_correct]),
  and the function that decides the condition on a signature is
  proved correct in [RTLlimitscomplete_checker]
  ([sig_no_any32_dec_correct]). *)

Require Import Coqlib Maps AST RTL.
Require Import RTLlimits RTLlimitscomplete RTLlimitscomplete_checker.

(** * The clause on the signatures *)

(** [instr_sig_ok_dec] returns [true] on every instruction that
  satisfies [instr_sig_ok]. *)

Lemma instr_sig_ok_dec_complete:
  forall i, instr_sig_ok i -> instr_sig_ok_dec i = true.
Proof.
  intros i SIG.
  destruct i; simpl in *; auto; apply sig_no_any32_dec_correct; auto.
Qed.

(** A conjunction that [PTree.fold] computes over a code is [true] if
  every instruction of the code satisfies the conjunct.  The converse
  is [RTLlimitscomplete_checker.fold_andb_true]. *)

Lemma fold_andb_complete:
  forall (A: Type) (g: A -> bool) (c: PTree.t A),
  (forall pc i, c!pc = Some i -> g i = true) ->
  PTree.fold (fun b pc i => b && g i) c true = true.
Proof.
  intros A g c ALL. rewrite PTree.fold_spec.
  assert (REC: forall l,
            (forall pi, In pi l -> g (snd pi) = true) ->
            fold_left (fun b (pi: positive * A) => b && g (snd pi)) l true
            = true).
  { induction l as [|a l IHl]; simpl; intros H.
    - auto.
    - rewrite (H a) by auto. apply IHl. intros pi IN; apply H; auto. }
  apply (REC (PTree.elements c)).
  intros (pc & i) IN; simpl.
  apply (ALL pc). apply PTree.elements_complete; auto.
Qed.

(** [wf_sigs_dec] returns [true] on every function that satisfies the
  clause on the signatures. *)

Lemma wf_sigs_dec_complete:
  forall f, wf_sigs f -> wf_sigs_dec f = true.
Proof.
  unfold wf_sigs_dec, wf_sigs; intros f (SIG & CODE).
  apply andb_true_intro; split.
- apply sig_no_any32_dec_correct; auto.
- apply fold_andb_complete. intros pc i GET.
  apply instr_sig_ok_dec_complete. exact (CODE pc i GET).
Qed.

(** * The predicate *)

(** [check_limits_function] returns [true] on every function that is
  within the limits. *)

Lemma check_limits_function_complete:
  forall B f, wf_limits_function B f -> check_limits_function B f = true.
Proof.
  intros B f [SIZE SIGS]. unfold check_limits_function.
  apply andb_true_intro; split.
- apply wf_size_dec_correct; auto.
- apply wf_sigs_dec_complete; auto.
Qed.

(** [check_limits] is complete: it returns [true] on every program
  that is within the limits. *)

Theorem check_limits_complete:
  forall B p, wf_limits B p -> check_limits B p = true.
Proof.
  unfold check_limits, wf_limits; intros B p WF.
  rewrite forallb_forall. intros (id & gd) IN.
  destruct gd as [[f | ef] | v]; auto.
  apply check_limits_function_complete. exact (WF id f IN).
Qed.

(** [check_limits] decides [wf_limits].  The first direction is
  [RTLlimitscomplete_checker.check_limits_sound]. *)

Theorem check_limits_decides:
  forall B p, check_limits B p = true <-> wf_limits B p.
Proof.
  intros B p; split.
- exact (check_limits_sound B p).
- apply check_limits_complete.
Qed.
