(** Completeness of the pass [Unusedglob]: bounded iteration.

  [PrimIter.iter A B step n a acc], of [Iteration], applies the function
  [step] from the state [a] until an application returns a result,
  [n - 1] times at most, and returns no result if none of these
  applications does.  Its argument [acc] is a proof that [n] is
  accessible for the order [Plt].  The lemmas of [Iteration] are about
  a result that was returned.  This file gives a condition under which
  a result is returned. *)

Require Import Coqlib Iteration.

Section BOUNDED_ITERATION.

Variables A B: Type.
Variable step: A -> B + A.

(** One unfolding of [PrimIter.iter]. *)

Remark iter_unroll:
  forall n a acc,
  PrimIter.iter A B step n a acc =
  match peq n xH with
  | left _ => None
  | right NE =>
      match step a with
      | inl b => Some b
      | inr a' =>
          PrimIter.iter A B step (Pos.pred n) a'
                        (Acc_inv acc (Ppred_Plt n NE))
      end
  end.
Proof.
  intros. destruct acc. reflexivity.
Qed.

(** [P] is an invariant of the states of the iteration and [m] a
  measure of these states.  On a state that satisfies [P], the
  measure is nonnegative, and [step] returns a result that satisfies
  [Q], or a state that satisfies [P] and has a smaller measure. *)

Variable P: A -> Prop.
Variable Q: B -> Prop.
Variable m: A -> Z.

Hypothesis step_decreases:
  forall a, P a ->
  0 <= m a
  /\ match step a with inl b => Q b | inr a' => P a' /\ m a' < m a end.

(** From a state [a] that satisfies [P], an application of [step]
  returns a result after [m a] applications at most have returned a
  state.  These are [m a + 1] applications, and [PrimIter.iter n]
  allows [n - 1]. *)

Lemma iter_succeeds:
  forall n a acc,
  P a -> m a + 1 < Zpos n ->
  exists b, PrimIter.iter A B step n a acc = Some b /\ Q b.
Proof.
  intros n. pattern n. apply (well_founded_ind Plt_wf). clear n.
  intros n IH a acc PA LT.
  destruct (step_decreases a PA) as [POS S].
  rewrite iter_unroll. destruct (peq n 1) as [E | NE].
- subst n. lia.
- destruct (step a) as [b | a'].
  + exists b; auto.
  + destruct S as [PA' DEC]. apply IH; auto.
    * apply Ppred_Plt; auto.
    * rewrite Pos2Z.inj_pred by auto. lia.
Qed.

(** The same, for the number of iterations of [PrimIter.iterate]. *)

Lemma iterate_succeeds:
  forall a,
  P a -> m a + 1 < Zpos PrimIter.num_iterations ->
  exists b, PrimIter.iterate A B step a = Some b /\ Q b.
Proof.
  intros a PA LT. unfold PrimIter.iterate. apply iter_succeeds; auto.
Qed.

End BOUNDED_ITERATION.
