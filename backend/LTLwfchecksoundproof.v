(** Soundness of the check of the well-formedness of LTL functions:
  if [LTLwfcheck.check_function] returns [true] on an LTL function,
  the function satisfies [Tunnelingcomplete.wf_function]. *)

Require Import Coqlib Maps Integers AST Iteration.
Require Import Op Machregs Locations Conventions Asm.
Require Import Bounds Stacklayout LTL.
Require Linear Lineartyping.
Require Import Asmgencomplete CleanupLabelscomplete Tunnelingcomplete.
Require Completeness_transform.
Require Import LTLwfcheck.

(** * The registers of an instruction *)

Lemma int_register_dec_correct:
  forall r, int_register_dec r = true -> int_register r.
Proof.
  unfold int_register_dec, int_register; intros.
  destruct (preg_of r) eqn:P; try discriminate. eauto.
Qed.

Lemma xmm_register_dec_correct:
  forall r, xmm_register_dec r = true -> xmm_register r.
Proof.
  unfold xmm_register_dec, xmm_register; intros.
  destruct (preg_of r) eqn:P; try discriminate. eauto.
Qed.

Lemma wf_slot_access_dec_correct:
  forall ty r, wf_slot_access_dec ty r = true -> wf_slot_access ty r.
Proof.
  unfold wf_slot_access_dec, wf_slot_access; intros.
  destruct ty; destruct (preg_of r); try discriminate; auto;
  destruct Archi.ptr64; simpl in H; congruence.
Qed.

Lemma forallb_int_register:
  forall l, forallb int_register_dec l = true -> Forall int_register l.
Proof.
  intros. rewrite forallb_forall in H. apply Forall_forall.
  intros; apply int_register_dec_correct; auto.
Qed.

Lemma forallb_xmm_register:
  forall l, forallb xmm_register_dec l = true -> Forall xmm_register l.
Proof.
  intros. rewrite forallb_forall in H. apply Forall_forall.
  intros; apply xmm_register_dec_correct; auto.
Qed.

Lemma wf_addressing_dec_correct:
  forall addr args, wf_addressing_dec addr args = true -> wf_addressing addr args.
Proof.
  unfold wf_addressing_dec, wf_addressing; intros. apply andb_prop in H. destruct H.
  split. apply Nat.eqb_eq; auto. apply forallb_int_register; auto.
Qed.

Lemma wf_condition_dec_correct:
  forall c args, wf_condition_dec c args = true -> wf_condition c args.
Proof.
  unfold wf_condition_dec, wf_condition; intros. apply andb_prop in H. destruct H.
  split. apply Nat.eqb_eq; auto.
  destruct c; first [apply forallb_xmm_register; auto | apply forallb_int_register; auto].
Qed.

Lemma sel_condition_supported_dec_correct:
  forall c, sel_condition_supported_dec c = true -> sel_condition_supported c.
Proof.
  unfold sel_condition_supported_dec, sel_condition_supported; intros.
  destruct c; auto; destruct c; auto; discriminate.
Qed.

Lemma mreg_eqb_eq: forall a b, mreg_eqb a b = true -> a = b.
Proof. unfold mreg_eqb; intros. destruct (mreg_eq a b); auto; discriminate. Qed.

Ltac decide_wf :=
  repeat match goal with
  | [ H: _ && _ = true |- _ ] => apply andb_prop in H; destruct H
  | [ H: _ || _ = true |- _ ] => apply orb_prop in H; destruct H
  | [ H: mreg_eqb _ _ = true |- _ ] => apply mreg_eqb_eq in H; subst
  | [ H: int_register_dec _ = true |- _ ] => apply int_register_dec_correct in H
  | [ H: xmm_register_dec _ = true |- _ ] => apply xmm_register_dec_correct in H
  | [ H: wf_addressing_dec _ _ = true |- _ ] => apply wf_addressing_dec_correct in H
  | [ H: wf_condition_dec _ _ = true |- _ ] => apply wf_condition_dec_correct in H
  | [ H: wf_addressing _ _ |- _ ] => destruct H
  | [ H: wf_condition _ _ |- _ ] => destruct H
  | [ H: sel_condition_supported_dec _ = true |- _ ] =>
      apply sel_condition_supported_dec_correct in H
  end;
  repeat split; auto;
  try solve [ left; repeat split; auto | right; repeat split; auto ].

Lemma wf_op_dec_correct:
  forall op args res, wf_op_dec op args res = true -> wf_op op args res.
Proof.
  unfold wf_op_dec, wf_op; intros.
  destruct op; destruct args as [| a1 [| a2 [| a3 args]]]; try discriminate; decide_wf.
Qed.

Lemma wf_data_reg_dec_correct:
  forall chunk r, wf_data_reg_dec chunk r = true -> wf_data_reg chunk r.
Proof.
  unfold wf_data_reg_dec, wf_data_reg; intros. destruct chunk; try discriminate;
  first [apply int_register_dec_correct; auto | apply xmm_register_dec_correct; auto].
Qed.

Lemma wf_instr_dec_correct:
  forall i, wf_instr_dec i = true -> CleanupLabelscomplete.wf_instr i.
Proof.
  unfold wf_instr_dec, CleanupLabelscomplete.wf_instr; intros.
  destruct i; auto.
- apply wf_slot_access_dec_correct; auto.
- apply wf_slot_access_dec_correct; auto.
- apply wf_op_dec_correct; auto.
- apply andb_prop in H; destruct H. split.
  apply wf_addressing_dec_correct; auto. apply wf_data_reg_dec_correct; auto.
- apply andb_prop in H; destruct H. split.
  apply wf_addressing_dec_correct; auto. apply wf_data_reg_dec_correct; auto.
- destruct s0; auto. apply int_register_dec_correct; auto.
- destruct s0; auto. apply int_register_dec_correct; auto.
- apply wf_condition_dec_correct; auto.
- apply int_register_dec_correct; auto.
Qed.

(** * The number of distinct elements of a list *)

Lemma fold_set_charact:
  forall l s x,
  (fold_left (fun s x => PTree.set x tt s) l s)!x = Some tt <-> In x l \/ s!x = Some tt.
Proof.
  induction l as [|a l IHl]; simpl; intros.
- tauto.
- rewrite IHl. rewrite PTree.gsspec. destruct (peq x a).
  + subst; tauto.
  + intuition congruence.
Qed.

Lemma count_distinct_nodup:
  forall l, count_distinct l = list_length_z (nodup peq l).
Proof.
  intros. unfold count_distinct.
  set (s := fold_left (fun s x => PTree.set x tt s) l (PTree.empty unit)).
  assert (KEYS: forall x, In x (map fst (PTree.elements s)) <-> In x l).
  { intros; split; intros IN.
    - apply list_in_map_inv in IN. destruct IN as ([y []] & EQ & IN). simpl in EQ; subst y.
      apply PTree.elements_complete in IN. apply fold_set_charact in IN.
      destruct IN as [IN | IN]; auto. rewrite PTree.gempty in IN; discriminate.
    - assert (GET: s!x = Some tt) by (apply fold_set_charact; auto).
      apply PTree.elements_correct in GET.
      change x with (fst (x, tt)). apply in_map; auto. }
  assert (ND1: NoDup (map fst (PTree.elements s))).
  { apply Completeness_transform.list_norepet_nodup. apply PTree.elements_keys_norepet. }
  assert (ND2: NoDup (nodup peq l)) by (apply NoDup_nodup).
  assert (LE1: (length (map fst (PTree.elements s)) <= length (nodup peq l))%nat).
  { apply NoDup_incl_length; auto. intros x IN. apply nodup_In. apply KEYS; auto. }
  assert (LE2: (length (nodup peq l) <= length (map fst (PTree.elements s)))%nat).
  { apply NoDup_incl_length; auto. intros x IN. apply KEYS. eapply nodup_In; eauto. }
  rewrite <- (list_length_z_map (@fst positive unit) (PTree.elements s)).
  rewrite ! Completeness_transform.list_length_z_nat. lia.
Qed.

(** * The check of a function *)

Lemma proj_zle:
  forall a b, proj_sumbool (zle a b) = true -> a <= b.
Proof. intros. destruct (zle a b); auto; discriminate. Qed.

Theorem check_function_sound:
  forall f, check_function f = true -> Tunnelingcomplete.wf_function f.
Proof.
  unfold check_function; intros f CHECK.
  rewrite ! count_distinct_nodup in CHECK.
  repeat match goal with [ H: _ && _ = true |- _ ] => apply andb_prop in H; destruct H end.
  unfold Tunnelingcomplete.wf_function.
  split; [|split; [|split; [|split]]].
- exact H.
- red. apply proj_zle; auto.
- red; intros pc b i GET IN.
  apply wf_instr_dec_correct. rewrite forallb_forall in H2. apply H2.
  unfold ltl_as_linear; simpl. apply in_flat_map. exists (pc, b); split.
  apply PTree.elements_correct; auto.
  simpl. apply in_map; auto.
- red. unfold code_size_fits, debug_var_count. apply proj_zle; auto.
- red. unfold debug_var_count. apply proj_zle; auto.
Qed.
