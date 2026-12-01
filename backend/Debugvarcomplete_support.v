(** Completeness of the pass [Debugvar]: shared definitions and lemmas.

  The pass has one error: the analysis of a function, a bounded
  iteration, does not end within its number of steps.  The proof that
  it ends rests on an invariant of the states of the analysis and on
  a measure of the label map, both defined here.  The proof that the
  output is well formed rests on a relation between the code of a
  function and its image, also defined here.

  This file contains:
  - subsequences of lists, and the two functions of the pass that
    return one, [join] and [diff];
  - the invariant [state_ok c s] of a state [s] of the analysis of
    the code [c], and the operations of the analysis that keep it;
  - the measure [lm_measure c lm] of a label map;
  - the instructions that [add_delta_ranges] inserts;
  - the relation [tcode c0 c tc] between a code and its image;
  - a bounded iteration returns a result when a measure decreases at
    each step;
  - three facts on the typing, the frame and the size of Linear code
    that do not depend on the pass. *)

Require Import Coqlib Wfsimpl Maps Iteration.
Require Import AST Machregs Locations Linear.
Require Import Lineartyping Bounds Stacklayout.
Require Import Debugvar Debugvarproof CleanupLabelscomplete.

(** * Subsequences *)

(** [subseq l1 l2]: the list [l1] is the list [l2] with some elements
  removed. *)

Inductive subseq {A: Type} : list A -> list A -> Prop :=
  | subseq_nil: subseq nil nil
  | subseq_skip: forall x l1 l2, subseq l1 l2 -> subseq l1 (x :: l2)
  | subseq_take: forall x l1 l2, subseq l1 l2 -> subseq (x :: l1) (x :: l2).

Lemma subseq_nil_l:
  forall (A: Type) (l: list A), subseq nil l.
Proof.
  induction l; constructor; auto.
Qed.

Lemma subseq_refl:
  forall (A: Type) (l: list A), subseq l l.
Proof.
  induction l. constructor. apply subseq_take; auto.
Qed.

Lemma subseq_In:
  forall (A: Type) (l1 l2: list A) x, subseq l1 l2 -> In x l1 -> In x l2.
Proof.
  induction 1; simpl; intros; tauto.
Qed.

Lemma subseq_length:
  forall (A: Type) (l1 l2: list A), subseq l1 l2 -> (length l1 <= length l2)%nat.
Proof.
  induction 1; simpl; lia.
Qed.

(** A subsequence that differs from the list is shorter. *)

Lemma subseq_neq_length:
  forall (A: Type) (l1 l2: list A),
  subseq l1 l2 -> l1 <> l2 -> (length l1 < length l2)%nat.
Proof.
  induction 1 as [ | x l1 l2 SUB IH | x l1 l2 SUB IH]; intros NE.
- congruence.
- apply subseq_length in SUB. simpl. lia.
- simpl. assert (NE': l1 <> l2) by congruence. specialize (IH NE'). lia.
Qed.

(** The join of two states is a subsequence of the second one, and
  the difference of two states is a subsequence of the first one,
  whatever the two lists are. *)

Lemma join_subseq:
  forall s1 s2, subseq (join s1 s2) s2.
Proof.
  induction s1 as [ | [v1 i1] s1 IH]; intros s2.
- simpl. apply subseq_nil_l.
- induction s2 as [ | [v2 i2] s2 IH2].
  + simpl. constructor.
  + simpl. destruct (Pos.compare v1 v2) eqn:C.
    * apply Pos.compare_eq in C. subst v2.
      destruct (eq_debuginfo i1 i2).
      -- subst i2. apply subseq_take. apply IH.
      -- apply subseq_skip. apply IH.
    * apply (IH ((v2, i2) :: s2)).
    * apply subseq_skip. simpl in IH2. exact IH2.
Qed.

Lemma diff_subseq:
  forall s1 s2, subseq (diff s1 s2) s1.
Proof.
  induction s1 as [ | [v1 i1] s1 IH]; intros s2.
- simpl. constructor.
- induction s2 as [ | [v2 i2] s2 IH2].
  + simpl. apply subseq_refl.
  + simpl. destruct (Pos.compare v1 v2) eqn:C.
    * destruct (eq_debuginfo i1 i2).
      -- apply subseq_skip. apply IH.
      -- apply subseq_take. apply IH.
    * apply subseq_take. apply IH.
    * simpl in IH2. exact IH2.
Qed.

(** * The states of the analysis *)

(** The labels for which the analysis of the code [c] records a state,
  and the variables that its states name.  The counts [label_count]
  and [debug_var_count] of the predicate of Linear are the lengths of
  these two lists. *)

Definition labels_of_code (c: code) : list label :=
  nodup peq (flat_map labels_of_instr c).

Definition debug_vars (c: code) : list ident :=
  nodup peq (flat_map debug_setvar_ident c).

Lemma label_count_eq:
  forall f, label_count f = list_length_z (labels_of_code f.(fn_code)).
Proof.
  reflexivity.
Qed.

Lemma debug_var_count_eq:
  forall f, debug_var_count f = list_length_z (debug_vars f.(fn_code)).
Proof.
  reflexivity.
Qed.

Lemma in_labels_of_code:
  forall c i l, In i c -> In l (labels_of_instr i) -> In l (labels_of_code c).
Proof.
  intros. unfold labels_of_code. apply nodup_In. apply in_flat_map. exists i; auto.
Qed.

(** [entry_from c v i]: the code [c] contains a builtin [EF_debug 2]
  that names the variable [v] and has the argument of the debug
  information [i] among its arguments.  Every entry of a state of the
  analysis of [c] is of this kind. *)

Definition entry_from (c: code) (v: ident) (i: debuginfo) : Prop :=
  exists targs args res,
    In (Lbuiltin (EF_debug 2%positive v targs) args res) c /\ In (proj1_sig i) args.

Lemma entry_from_var:
  forall c v i, entry_from c v i -> In v (debug_vars c).
Proof.
  intros c v i (targs & args & res & IN & _). unfold debug_vars.
  apply nodup_In. apply in_flat_map.
  exists (Lbuiltin (EF_debug 2%positive v targs) args res). split; auto. simpl; auto.
Qed.

(** The debug information that [normalize_debug] returns is one of
  the arguments of the list. *)

Lemma normalize_debug_1_inv:
  forall a i, normalize_debug_1 a = Some i -> proj1_sig i = a.
Proof.
  intros a i H. destruct a; simpl in H; try discriminate; try (inv H; reflexivity).
  repeat match goal with
  | H: match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate
  end.
  inv H; reflexivity.
Qed.

Lemma normalize_debug_in:
  forall l i, normalize_debug l = Some i -> In (proj1_sig i) l.
Proof.
  induction l as [ | a l IH]; simpl; intros i H.
- discriminate.
- destruct a;
  try solve [left; symmetry; apply normalize_debug_1_inv; auto];
  (destruct (normalize_debug l) eqn:N;
   [inv H; right; apply IH; auto | left; symmetry; apply normalize_debug_1_inv; auto]).
Qed.

(** [state_ok c s]: the state [s] is sorted by increasing variable and
  each of its entries comes from a builtin [EF_debug 2] of [c]. *)

Definition state_ok (c: code) (s: avail) : Prop :=
  wf_avail s /\ forall v i, In (v, i) s -> entry_from c v i.

Definition ostate_ok (c: code) (os: option avail) : Prop :=
  match os with None => True | Some s => state_ok c s end.

Lemma state_ok_nil:
  forall c, state_ok c nil.
Proof.
  intros; split. constructor. simpl; contradiction.
Qed.

Lemma ostate_ok_top:
  forall c, ostate_ok c (Some top).
Proof.
  intros. apply state_ok_nil.
Qed.

(** A sorted state names each variable once, so that a state of the
  analysis of [c] has at most one entry for each variable of [c]. *)

Lemma wf_avail_nodup:
  forall s, wf_avail s -> NoDup (map fst s).
Proof.
  induction 1; simpl; constructor; auto.
  intros IN. apply in_map_iff in IN. destruct IN as ([v' i'] & E & IN).
  simpl in E. subst v'. apply (Plt_strict v). eapply H; eauto.
Qed.

Lemma state_ok_length:
  forall c s, state_ok c s -> (length s <= length (debug_vars c))%nat.
Proof.
  intros c s [WF FROM]. rewrite <- (map_length fst s).
  apply NoDup_incl_length. apply wf_avail_nodup; auto.
  intros v IN. apply in_map_iff in IN. destruct IN as ([v' i] & E & IN).
  simpl in E. subst v'. eapply entry_from_var; eauto.
Qed.

(** The operations of the analysis keep the invariant. *)

Lemma state_ok_filter:
  forall c pred s, state_ok c s -> state_ok c (List.filter pred s).
Proof.
  intros c pred s [WF FROM]. split. apply wf_filter; auto.
  intros v i IN. apply filter_In in IN. apply FROM. tauto.
Qed.

Lemma state_ok_kill:
  forall c l s, state_ok c s -> state_ok c (kill l s).
Proof.
  intros. unfold kill. apply state_ok_filter; auto.
Qed.

Lemma state_ok_kill_res:
  forall c r s, state_ok c s -> state_ok c (kill_res r s).
Proof.
  induction r; simpl; intros; auto using state_ok_kill.
Qed.

Lemma state_ok_kill_at_call:
  forall c s, state_ok c s -> state_ok c (kill_at_call s).
Proof.
  intros. unfold kill_at_call. apply state_ok_filter; auto.
Qed.

Lemma state_ok_set_debug_info:
  forall c v targs args res s,
  In (Lbuiltin (EF_debug 2%positive v targs) args res) c -> state_ok c s ->
  state_ok c (set_debug_info v args s).
Proof.
  intros c v targs args res s IN [WF FROM]. unfold set_debug_info.
  destruct (normalize_debug args) as [a | ] eqn:N.
- split. apply wf_set_state; auto.
  intros v' i' IN'. apply set_state_3 in IN'; auto.
  destruct IN' as [[E1 E2] | [NE IN']]; auto.
  subst v' i'. exists targs, args, res. split; auto. apply normalize_debug_in; auto.
- split. apply wf_remove_state; auto.
  intros v' i' IN'. apply remove_state_3 in IN'; auto. apply FROM. tauto.
Qed.

Lemma state_ok_join:
  forall c s1 s2, state_ok c s1 -> state_ok c s2 -> state_ok c (join s1 s2).
Proof.
  intros c s1 s2 [WF1 FROM1] [WF2 FROM2]. split. apply wf_join; auto.
  intros v i IN. apply join_2 in IN; auto. apply FROM1. tauto.
Qed.

(** * The label maps of the analysis *)

(** [lm_ok c lm]: every state that the label map [lm] records
  satisfies the invariant. *)

Definition lm_ok (c: code) (lm: labelmap) : Prop :=
  forall l s, (fst lm)!l = Some s -> state_ok c s.

Lemma lm_ok_empty:
  forall c b, lm_ok c (PTree.empty avail, b).
Proof.
  intros c b l s. simpl. rewrite PTree.gempty. discriminate.
Qed.

Lemma lm_ok_set:
  forall c lm l s b,
  lm_ok c lm -> state_ok c s -> lm_ok c (PTree.set l s (fst lm), b).
Proof.
  intros c lm l s b OK SOK l' s'. simpl. rewrite PTree.gsspec.
  destruct (peq l' l); intros E. inv E; auto. eapply OK; eauto.
Qed.

Lemma lm_ok_fst:
  forall c lm b, lm_ok c lm -> lm_ok c (fst lm, b).
Proof.
  intros c lm b OK l s. simpl. apply OK.
Qed.

(** The measure of a label map: the sum, over a list of labels, of
  [V + 1] for a label without a state and of the length of its state
  for a label with one.  A step of the analysis that changes the map
  records a state at a label that had none, or replaces a state by a
  shorter one.  When [V] bounds the length of the states, either
  change decreases the measure. *)

Definition weight (V: nat) (t: PTree.t avail) (l: label) : nat :=
  match t!l with None => Datatypes.S V | Some s => length s end.

Definition measure (V: nat) (lbls: list label) (t: PTree.t avail) : nat :=
  fold_right Nat.add 0%nat (map (weight V t) lbls).

Definition lm_measure (c: code) (lm: labelmap) : nat :=
  measure (length (debug_vars c)) (labels_of_code c) (fst lm).

Lemma weight_set:
  forall V t l s l',
  weight V (PTree.set l s t) l' = if peq l' l then length s else weight V t l'.
Proof.
  intros. unfold weight. rewrite PTree.gsspec. destruct (peq l' l); auto.
Qed.

Lemma measure_empty:
  forall V lbls, measure V lbls (PTree.empty avail) = (length lbls * (V + 1))%nat.
Proof.
  intros. unfold measure. induction lbls as [ | l lbls IH]; simpl. auto.
  rewrite IH. unfold weight. rewrite ? PTree.gempty. lia.
Qed.

Lemma measure_set_le:
  forall V lbls t l s,
  (length s <= weight V t l)%nat ->
  (measure V lbls (PTree.set l s t) <= measure V lbls t)%nat.
Proof.
  intros V lbls t l s LE. unfold measure.
  induction lbls as [ | l' lbls IH]; simpl. lia.
  rewrite weight_set. destruct (peq l' l). subst l'. lia. lia.
Qed.

Lemma measure_set_lt:
  forall V lbls t l s,
  In l lbls -> (length s < weight V t l)%nat ->
  (measure V lbls (PTree.set l s t) < measure V lbls t)%nat.
Proof.
  intros V lbls t l s IN LT.
  induction lbls as [ | l' lbls IH]; simpl in IN. contradiction.
  assert (LE: (measure V lbls (PTree.set l s t) <= measure V lbls t)%nat).
  { apply measure_set_le. lia. }
  unfold measure in *. simpl. rewrite weight_set. destruct (peq l' l).
- subst l'. lia.
- destruct IN as [E | IN]. congruence. specialize (IH IN). lia.
Qed.

(** * The instructions that the pass inserts *)

(** [inserted_from c i]: the instruction [i] is a builtin [EF_debug 3]
  whose argument comes from a builtin [EF_debug 2] of [c], or a
  builtin [EF_debug 4] without argument. *)

Definition inserted_from (c: code) (i: instruction) : Prop :=
  (exists v a, entry_from c v a
               /\ i = Lbuiltin (EF_debug 3%positive v nil) (proj1_sig a :: nil) BR_none)
  \/ (exists v, i = Lbuiltin (EF_debug 4%positive v nil) nil BR_none).

Remark in_add_start_ranges:
  forall i c born,
  In i (fold_right add_start_range c born) ->
  In i c
  \/ exists v a, In (v, a) born
                 /\ i = Lbuiltin (EF_debug 3%positive v nil) (proj1_sig a :: nil) BR_none.
Proof.
  induction born as [ | [v a] born IH]; simpl; intros IN. auto.
  destruct IN as [E | IN].
- right. exists v, a. auto.
- destruct (IH IN) as [A | (v' & a' & A & B)]; auto. right. exists v', a'. auto.
Qed.

Remark in_add_end_ranges:
  forall i c killed,
  In i (fold_right add_end_range c killed) ->
  In i c \/ exists v, i = Lbuiltin (EF_debug 4%positive v nil) nil BR_none.
Proof.
  induction killed as [ | [v a] killed IH]; simpl; intros IN. auto.
  destruct IN as [E | IN]; auto. right. exists v. auto.
Qed.

Remark length_add_start_ranges:
  forall c born,
  length (fold_right add_start_range c born) = (length born + length c)%nat.
Proof.
  induction born as [ | [v a] born IH]; simpl; auto.
Qed.

Remark length_add_end_ranges:
  forall c killed,
  length (fold_right add_end_range c killed) = (length killed + length c)%nat.
Proof.
  induction killed as [ | [v a] killed IH]; simpl; auto.
Qed.

(** The instructions of [add_delta_ranges before after c] are those
  of [c], preceded by one builtin [EF_debug 4] for each entry of the
  first list of [delta_state before after] and one builtin
  [EF_debug 3] for each entry of the second list. *)

Lemma in_add_delta_ranges:
  forall i before after c,
  In i (add_delta_ranges before after c) ->
  In i c
  \/ (exists v a, In (v, a) (snd (delta_state before after))
                  /\ i = Lbuiltin (EF_debug 3%positive v nil) (proj1_sig a :: nil) BR_none)
  \/ (exists v, i = Lbuiltin (EF_debug 4%positive v nil) nil BR_none).
Proof.
  intros i before after c. unfold add_delta_ranges.
  destruct (delta_state before after) as [killed born]; simpl. intros IN.
  apply in_add_end_ranges in IN. destruct IN as [IN | IN]; auto.
  apply in_add_start_ranges in IN. tauto.
Qed.

Lemma add_delta_ranges_incl:
  forall i before after c,
  In i c -> In i (add_delta_ranges before after c).
Proof.
  intros i before after c IN. unfold add_delta_ranges.
  destruct (delta_state before after) as [killed born].
  induction killed as [ | [v a] killed IH]; simpl; auto.
  induction born as [ | [v a] born IH]; simpl; auto.
Qed.

Lemma length_add_delta_ranges:
  forall before after c,
  length (add_delta_ranges before after c)
  = (length (fst (delta_state before after))
     + length (snd (delta_state before after)) + length c)%nat.
Proof.
  intros. unfold add_delta_ranges.
  destruct (delta_state before after) as [killed born]; simpl.
  rewrite length_add_end_ranges, length_add_start_ranges. lia.
Qed.

(** The two lists of [delta_state before after]: each is empty, one
  of the two states, or the difference of one and the other. *)

Lemma delta_state_born_from:
  forall c before after v a,
  ostate_ok c after -> In (v, a) (snd (delta_state before after)) -> entry_from c v a.
Proof.
  intros c before after v a OK IN.
  destruct before as [b | ], after as [s | ]; simpl in *; try contradiction.
- destruct OK as [_ FROM]. apply FROM. eapply subseq_In; eauto. apply diff_subseq.
- destruct OK as [_ FROM]. auto.
Qed.

Lemma delta_state_length:
  forall c before after,
  ostate_ok c before -> ostate_ok c after ->
  (length (fst (delta_state before after)) <= length (debug_vars c))%nat
  /\ (length (snd (delta_state before after)) <= length (debug_vars c))%nat.
Proof.
  intros c before after OKB OKA.
  assert (D: forall s1 s2, state_ok c s1 ->
             (length (diff s1 s2) <= length (debug_vars c))%nat).
  { intros. eapply Nat.le_trans. apply subseq_length. apply diff_subseq.
    apply state_ok_length; auto. }
  destruct before as [b | ], after as [s | ]; simpl in *; split;
  auto using state_ok_length; lia.
Qed.

(** * The image of a code *)

(** [tcode c0 c tc]: the code [tc] consists of the instructions of [c]
  in their order, each followed by the instructions of one
  [add_delta_ranges before after], for two states [before] and
  [after] that satisfy the invariant of the analysis of [c0].  This
  is the relation [Debugvarproof.match_code] with the invariant on
  the states. *)

Inductive tcode (c0: code) : code -> code -> Prop :=
  | tcode_nil:
      tcode c0 nil nil
  | tcode_cons: forall i before after c c',
      ostate_ok c0 before -> ostate_ok c0 after -> tcode c0 c c' ->
      tcode c0 (i :: c) (i :: add_delta_ranges before after c').

(** * Bounded iteration *)

(** [PrimIter.iter step n a] returns a result that satisfies [Q] if
  [step] keeps an invariant [P], decreases a measure [m] each time it
  asks for another step, and returns results that satisfy [Q], and if
  the number of steps [n] exceeds the measure of [a] by two. *)

Section ITER_CONVERGES.

Variables A B: Type.
Variable step: A -> B + A.
Variable P: A -> Prop.
Variable Q: B -> Prop.
Variable m: A -> nat.

Hypothesis step_decr:
  forall a, P a ->
  match step a with inl b => Q b | inr a' => P a' /\ (m a' < m a)%nat end.

Lemma iter_converges:
  forall n a, P a -> (m a + 2 <= Pos.to_nat n)%nat ->
  exists b, PrimIter.iter A B step n a = Some b /\ Q b.
Proof.
  apply (well_founded_ind Plt_wf
          (fun n => forall a, P a -> (m a + 2 <= Pos.to_nat n)%nat ->
                    exists b, PrimIter.iter A B step n a = Some b /\ Q b)).
  intros n IH a PA BOUND.
  unfold PrimIter.iter. rewrite unroll_Fix. unfold PrimIter.iter_step.
  destruct (peq n 1) as [E | NE].
- subst n. simpl in BOUND. extlia.
- generalize (step_decr a PA). destruct (step a) as [b | a'] eqn:STEP.
  + intros QB. exists b; auto.
  + intros [PA' DECR].
    assert (LT: (1 < n)%positive).
    { destruct (Pos.lt_total 1 n) as [X | [X | X]]; auto. congruence. extlia. }
    apply IH. apply Ppred_Plt; auto. auto.
    rewrite Pos2Nat.inj_pred by auto. extlia.
Qed.

Lemma iterate_converges:
  forall a, P a -> Z.of_nat (m a) + 2 <= Zpos PrimIter.num_iterations ->
  exists b, PrimIter.iterate A B step a = Some b /\ Q b.
Proof.
  intros a PA BOUND. apply iter_converges; auto.
  rewrite <- positive_nat_Z in BOUND. extlia.
Qed.

End ITER_CONVERGES.

(** * Typing, frame and size of Linear code *)

(** The type check of an instruction reads the function through its
  signature alone, and the check of a location does not read it. *)

Lemma wt_instr_sig:
  forall f1 f2 i, f1.(fn_sig) = f2.(fn_sig) -> wt_instr f1 i = wt_instr f2 i.
Proof.
  intros f1 f2 i SIG. destruct i; simpl; auto.
  unfold slot_valid. rewrite SIG. auto.
  unfold slot_valid. rewrite SIG. auto.
Qed.

Lemma loc_valid_fun:
  forall f1 f2 l, loc_valid f1 l = loc_valid f2 l.
Proof.
  intros. destruct l as [r | sl ofs ty]; simpl; auto.
Qed.

(** The layout of the activation record reads four fields of the
  bounds of a function. *)

Lemma make_env_ext:
  forall b1 b2,
  used_callee_save b1 = used_callee_save b2 ->
  bound_local b1 = bound_local b2 ->
  bound_outgoing b1 = bound_outgoing b2 ->
  bound_stack_data b1 = bound_stack_data b2 ->
  make_env b1 = make_env b2.
Proof.
  intros b1 b2 E1 E2 E3 E4. unfold make_env, size_callee_save_area.
  rewrite E1, E2, E3, E4. auto.
Qed.

(** The bound on the size of the code: [code_size_fits k n] gives
  [code_size_fits 1 n'] for [n'] at most [k * n]. *)

Lemma callee_save_count_pos:
  callee_save_count >= 0.
Proof.
  unfold callee_save_count. apply list_length_z_pos.
Qed.

Lemma code_size_fits_mono:
  forall k n n',
  0 <= n' -> n' <= k * n -> code_size_fits k n -> code_size_fits 1 n'.
Proof.
  unfold code_size_fits; intros k n n' POS LE FITS.
  generalize callee_save_count_pos; intro CS.
  assert (A: (1 + callee_save_count) * (1 * n') <= (1 + callee_save_count) * (k * n)).
  { apply Z.mul_le_mono_nonneg_l; lia. }
  lia.
Qed.
