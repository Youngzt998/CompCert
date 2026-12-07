(** Instruction selection for [switch] statements: properties of the
  decision trees that [Selection] uses. *)

Require Import Coqlib Integers Switch Selection.

(** * Splitting a table at a key *)

(** [split_eq pivot cases] keeps the cases of [cases] whose key is not
  [pivot].  On a table that starts with a case of key [pivot], it
  returns the action of this case. *)

Lemma split_eq_snd:
  forall pivot cases,
  snd (split_eq pivot cases) = filter (fun c => negb (zeq (fst c) pivot)) cases.
Proof.
  induction cases as [ | [key act] rem]; simpl.
- auto.
- destruct (split_eq pivot rem) as [same others]; simpl in *.
  destruct (zeq key pivot); simpl; congruence.
Qed.

Lemma split_eq_head:
  forall key act rem,
  split_eq key ((key, act) :: rem) = (Some act, snd (split_eq key rem)).
Proof.
  intros; simpl. destruct (split_eq key rem) as [same others]. rewrite zeq_true. auto.
Qed.

(** * Validation of the chain of equality tests *)

(** [not_seen seen c] says that the key of the case [c] is not in
  [seen].  The table that the validator checks the tree
  [chain_switch dfl seen cases] against is
  [filter (not_seen seen) cases]. *)

Definition not_seen (seen: list Z) (c: Z * nat) : bool :=
  negb (In_dec zeq (fst c) seen).

Lemma not_seen_false:
  forall seen c, In (fst c) seen -> not_seen seen c = false.
Proof.
  unfold not_seen; intros. destruct (In_dec zeq (fst c) seen); simpl; auto; contradiction.
Qed.

Lemma not_seen_true:
  forall seen c, ~ In (fst c) seen -> not_seen seen c = true.
Proof.
  unfold not_seen; intros. destruct (In_dec zeq (fst c) seen); simpl; auto; contradiction.
Qed.

Lemma not_seen_cons:
  forall key seen c, not_seen (key :: seen) c = (negb (zeq (fst c) key) && not_seen seen c).
Proof.
  unfold not_seen; intros.
  destruct (In_dec zeq (fst c) (key :: seen)) as [IN|NIN];
  destruct (In_dec zeq (fst c) seen) as [IN'|NIN'];
  destruct (zeq (fst c) key) as [EQ|NEQ]; simpl; auto.
- destruct IN as [E|I]; [elim NEQ; congruence | contradiction].
- elim NIN; right; auto.
- elim NIN; right; auto.
- elim NIN; left; congruence.
Qed.

Lemma filter_not_seen_cons:
  forall key seen cases,
  filter (not_seen (key :: seen)) cases
  = filter (fun c => negb (zeq (fst c) key)) (filter (not_seen seen) cases).
Proof.
  induction cases as [ | c rem]; auto.
  cbn [filter]. rewrite not_seen_cons.
  destruct (not_seen seen c); cbn [filter]; destruct (zeq (fst c) key); simpl; congruence.
Qed.

Lemma filter_not_seen_nil:
  forall cases, filter (not_seen nil) cases = cases.
Proof.
  induction cases as [ | c rem]; auto.
  cbn [filter]. rewrite not_seen_true by (simpl; tauto). congruence.
Qed.

Lemma chain_switch_validate:
  forall modulus dfl cases seen lo hi,
  (forall key act, In (key, act) cases -> 0 <= key < modulus) ->
  validate modulus dfl (filter (not_seen seen) cases) (chain_switch dfl seen cases) lo hi = true.
Proof.
  induction cases as [ | [key act] rem]; intros seen lo hi RANGE.
- simpl. rewrite Nat.eqb_refl. auto.
- assert (RANGE': forall key act, In (key, act) rem -> 0 <= key < modulus).
  { intros. eapply RANGE. right; eauto. }
  cbn [chain_switch filter]. destruct (In_dec zeq key seen) as [IN | NIN].
  + rewrite not_seen_false by auto. apply IHrem; auto.
  + rewrite not_seen_true by auto.
    exploit (RANGE key act). left; auto. intros [A B].
    cbn [validate]. rewrite split_eq_head. rewrite split_eq_snd. rewrite <- filter_not_seen_cons.
    simpl. destruct (zle 0 key); [ | extlia]. destruct (zlt key modulus); [ | extlia].
    rewrite Nat.eqb_refl. simpl. apply IHrem; auto.
Qed.

(** The chain passes validation on every table whose keys are in
  range. *)

Theorem chain_switch_valid:
  forall modulus dfl cases,
  (forall key act, In (key, act) cases -> 0 <= key < modulus) ->
  validate_switch modulus dfl cases (chain_switch dfl nil cases) = true.
Proof.
  intros. unfold validate_switch.
  rewrite <- (filter_not_seen_nil cases) at 1. apply chain_switch_validate; auto.
Qed.

Lemma chain_switch_bounded:
  forall dfl seen cases, jumptables_bounded (chain_switch dfl seen cases) = true.
Proof.
  intros dfl seen cases; revert seen.
  induction cases as [ | [key act] rem]; simpl; intros; auto.
  destruct (In_dec zeq key seen); simpl; auto.
Qed.

(** The chain has at most one comparison per case of the table: its
  size is at most twice the number of cases. *)

Lemma chain_switch_size:
  forall dfl cases seen,
  comptree_size (chain_switch dfl seen cases) <= 2 * list_length_z cases.
Proof.
  induction cases as [ | [key act] rem]; intros seen; cbn [chain_switch].
- change (list_length_z (@nil (Z * nat))) with 0. cbn [comptree_size]. lia.
- rewrite list_length_z_cons. destruct (In_dec zeq key seen); cbn [comptree_size].
  + generalize (IHrem seen); lia.
  + generalize (IHrem (key :: seen)); lia.
Qed.

(** * The decision tree of a switch *)

(** The tree that [sel_switch_tree] returns passes validation, its jump
  tables are not too long, and its size is at most four times the
  number of cases of the table, plus five. *)

Lemma sel_switch_tree_valid:
  forall modulus dfl cases t,
  sel_switch_tree modulus dfl cases = Some t ->
  validate_switch modulus dfl cases t = true.
Proof.
  unfold sel_switch_tree; intros.
  destruct (validate_switch modulus dfl cases (compile_switch modulus dfl cases)
            && jumptables_bounded (compile_switch modulus dfl cases)
            && comptree_small (compile_switch modulus dfl cases) cases) eqn:T1.
- inv H. InvBooleans. auto.
- destruct (validate_switch modulus dfl cases (chain_switch dfl nil cases)) eqn:T2; inv H. auto.
Qed.

Lemma sel_switch_tree_bounded:
  forall modulus dfl cases t,
  sel_switch_tree modulus dfl cases = Some t ->
  jumptables_bounded t = true.
Proof.
  unfold sel_switch_tree; intros.
  destruct (validate_switch modulus dfl cases (compile_switch modulus dfl cases)
            && jumptables_bounded (compile_switch modulus dfl cases)
            && comptree_small (compile_switch modulus dfl cases) cases) eqn:T1.
- inv H. InvBooleans. auto.
- destruct (validate_switch modulus dfl cases (chain_switch dfl nil cases)); inv H.
  apply chain_switch_bounded.
Qed.

Lemma sel_switch_tree_small:
  forall modulus dfl cases t,
  sel_switch_tree modulus dfl cases = Some t ->
  comptree_size t <= 4 * list_length_z cases + 5.
Proof.
  unfold sel_switch_tree; intros.
  destruct (validate_switch modulus dfl cases (compile_switch modulus dfl cases)
            && jumptables_bounded (compile_switch modulus dfl cases)
            && comptree_small (compile_switch modulus dfl cases) cases) eqn:T1.
- inv H. apply andb_prop in T1. destruct T1 as [_ SMALL].
  exact (proj_sumbool_true _ SMALL).
- destruct (validate_switch modulus dfl cases (chain_switch dfl nil cases)); inv H.
  generalize (chain_switch_size dfl cases nil) (list_length_z_pos cases); lia.
Qed.

(** [sel_switch_tree] returns a tree on every table whose keys are in
  range, whatever [compile_switch] returns. *)

Lemma sel_switch_tree_defined:
  forall modulus dfl cases,
  (forall key act, In (key, act) cases -> 0 <= key < modulus) ->
  exists t, sel_switch_tree modulus dfl cases = Some t.
Proof.
  unfold sel_switch_tree; intros.
  destruct (validate_switch modulus dfl cases (compile_switch modulus dfl cases)
            && jumptables_bounded (compile_switch modulus dfl cases)
            && comptree_small (compile_switch modulus dfl cases) cases).
- eauto.
- rewrite chain_switch_valid by auto. eauto.
Qed.
