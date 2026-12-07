(** Completeness of the pass [Allocation]: the machine registers that
  the register allocation computed in Coq gives to the arguments of
  an instruction. *)

Require Import Coqlib Maps AST Op Registers RTL RTLtyping.
Require Import Locations Machregs LTL.
Require Import Spillalloc.

(** [Spillalloc.assign tys cs ints floats] gives a machine register to
  each position of the list [tys]: the register that the constraints
  [cs] fix for the position, or the next register of [ints] or of
  [floats].  [Spillalloc.scratch_regs] calls it with the registers of
  [int_scratch] and of [float_scratch] that are not excluded.  A
  block reloads the arguments of its instruction into these
  registers.

  This file proves that the list has the length of [tys], that every
  position has a register when [ints] and [floats] are long enough,
  and that the registers are pairwise different when the registers of
  [cs], of [ints] and of [floats] are.  The lemmas
  [Allocationcomplete_slots.e_slots_use] and
  [Allocationcomplete_slots.e_slots_use_def] have these three facts
  as hypotheses. *)

(** * The registers of a list of optional registers *)

Remark somes_cons_some:
  forall m l, somes (Some m :: l) = m :: somes l.
Proof.
  reflexivity.
Qed.

Remark somes_cons_none:
  forall l, somes (None :: l) = somes l.
Proof.
  reflexivity.
Qed.

Lemma somes_charact:
  forall l m, In m (somes l) <-> In (Some m) l.
Proof.
  induction l as [ | [m1 | ] l IH]; intros m.
  - simpl. tauto.
  - rewrite somes_cons_some. simpl. rewrite IH. split.
    + intros [A | A]; [left; congruence | right; exact A].
    + intros [A | A]; [left; congruence | right; exact A].
  - rewrite somes_cons_none. simpl. rewrite IH. split.
    + intros A; right; exact A.
    + intros [A | A]; [discriminate | exact A].
Qed.

(** When every position has a register, [regs_of] gives these
  registers. *)

Lemma regs_of_somes:
  forall ml, (forall o, In o ml -> o <> None) -> regs_of ml = somes ml.
Proof.
  induction ml as [ | [m | ] ml IH]; intros SOME.
  - reflexivity.
  - rewrite somes_cons_some. change (regs_of (Some m :: ml)) with (m :: regs_of ml).
    f_equal. apply IH. intros o IN. apply SOME. right; exact IN.
  - elim (SOME None). left; reflexivity. reflexivity.
Qed.

(** * The registers that [assign] gives *)

(** One step of [assign]: the position takes the register that the
  constraints fix, or the first register of [floats] or of [ints], if
  there is one. *)

Remark assign_step:
  forall ty tys cs ints floats,
     (exists m cs',
        cs = Some m :: cs'
        /\ assign (ty :: tys) cs ints floats = Some m :: assign tys cs' ints floats)
  \/ (somes (tl cs) = somes cs
      /\ (   (floats = nil
              /\ assign (ty :: tys) cs ints floats = None :: assign tys (tl cs) ints nil)
          \/ (exists f fl,
                floats = f :: fl
                /\ assign (ty :: tys) cs ints floats = Some f :: assign tys (tl cs) ints fl)
          \/ (ints = nil
              /\ assign (ty :: tys) cs ints floats = None :: assign tys (tl cs) nil floats)
          \/ (exists i il,
                ints = i :: il
                /\ assign (ty :: tys) cs ints floats = Some i :: assign tys (tl cs) il floats))).
Proof.
  intros ty tys cs ints floats.
  assert (REST: forall cs0, (forall m cs', cs0 <> Some m :: cs') ->
            assign (ty :: tys) cs0 ints floats =
            (if is_float_type ty
             then hd_error floats :: assign tys (tl cs0) ints (tl floats)
             else hd_error ints :: assign tys (tl cs0) (tl ints) floats)).
  { intros cs0 NS. destruct cs0 as [ | [m | ] cs']; try reflexivity.
    elim (NS m cs'); reflexivity. }
  destruct cs as [ | [m | ] cs'].
  - right. split. reflexivity. rewrite REST by (intros; discriminate).
    destruct (is_float_type ty).
    + destruct floats as [ | f fl]; [left; split; reflexivity | right; left; exists f, fl; split; reflexivity].
    + destruct ints as [ | i il]; [right; right; left; split; reflexivity | right; right; right; exists i, il; split; reflexivity].
  - left. exists m, cs'. split; reflexivity.
  - right. split. reflexivity. rewrite REST by (intros; discriminate).
    destruct (is_float_type ty).
    + destruct floats as [ | f fl]; [left; split; reflexivity | right; left; exists f, fl; split; reflexivity].
    + destruct ints as [ | i il]; [right; right; left; split; reflexivity | right; right; right; exists i, il; split; reflexivity].
Qed.

(** The list has the length of the list of types. *)

Lemma assign_length:
  forall tys cs ints floats, length (assign tys cs ints floats) = length tys.
Proof.
  induction tys as [ | ty tys IH]; intros cs ints floats.
  - reflexivity.
  - destruct (assign_step ty tys cs ints floats)
      as [(m & cs' & A & B) | (S0 & [(A & B) | [(f & fl & A & B) | [(A & B) | (i & il & A & B)]]])];
    rewrite B; simpl; rewrite IH; reflexivity.
Qed.

(** Every position has a register when [ints] and [floats] each have
  as many registers as there are positions. *)

Lemma assign_some:
  forall tys cs ints floats,
  (length tys <= length ints)%nat -> (length tys <= length floats)%nat ->
  forall o, In o (assign tys cs ints floats) -> o <> None.
Proof.
  induction tys as [ | ty tys IH]; intros cs ints floats LI LF o IN.
  - elim IN.
  - simpl in LI, LF.
    destruct (assign_step ty tys cs ints floats)
      as [(m & cs' & A & B) | (S0 & [(A & B) | [(f & fl & A & B) | [(A & B) | (i & il & A & B)]]])];
    rewrite B in IN; destruct IN as [E | IN]; subst;
    simpl in LI, LF; try lia; try discriminate;
    (eapply IH; [ | | eexact IN]; simpl; lia).
Qed.

(** A register of the list is a register of the constraints, of
  [ints] or of [floats]. *)

Lemma assign_incl:
  forall tys cs ints floats m,
  In m (somes (assign tys cs ints floats)) -> In m (somes cs ++ ints ++ floats).
Proof.
  induction tys as [ | ty tys IH]; intros cs ints floats m IN.
  - elim IN.
  - destruct (assign_step ty tys cs ints floats)
      as [(m1 & cs' & A & B) | (S0 & [(A & B) | [(f & fl & A & B) | [(A & B) | (i & il & A & B)]]])];
    rewrite B in IN.
    + subst cs. rewrite somes_cons_some in *. destruct IN as [E | IN].
      * left; exact E.
      * right. apply IH; auto.
    + subst floats. rewrite somes_cons_none in IN. apply IH in IN. rewrite S0 in IN. exact IN.
    + subst floats. rewrite somes_cons_some in IN. destruct IN as [E | IN].
      * subst m. apply in_or_app; right. apply in_or_app; right. left; reflexivity.
      * apply IH in IN. rewrite S0 in IN.
        rewrite ! in_app_iff in *. simpl. tauto.
    + subst ints. rewrite somes_cons_none in IN. apply IH in IN. rewrite S0 in IN. exact IN.
    + subst ints. rewrite somes_cons_some in IN. destruct IN as [E | IN].
      * subst m. apply in_or_app; right. left; reflexivity.
      * apply IH in IN. rewrite S0 in IN.
        rewrite ! in_app_iff in *. simpl. tauto.
Qed.

Remark list_norepet_remove_mid:
  forall (A: Type) (l1 l2: list A) x,
  list_norepet (l1 ++ x :: l2) -> list_norepet (l1 ++ l2) /\ ~ In x (l1 ++ l2).
Proof.
  intros A l1 l2 x H. apply list_norepet_append_commut in H. simpl in H. inv H.
  split.
  - apply list_norepet_append_commut; auto.
  - intro IN. apply H2. apply in_app_or in IN. apply in_or_app. tauto.
Qed.

(** The registers of the list are pairwise different when those of
  the constraints, of [ints] and of [floats] are. *)

Lemma assign_norepet:
  forall tys cs ints floats,
  list_norepet (somes cs ++ ints ++ floats) ->
  list_norepet (somes (assign tys cs ints floats)).
Proof.
  induction tys as [ | ty tys IH]; intros cs ints floats NOREP.
  - constructor.
  - destruct (assign_step ty tys cs ints floats)
      as [(m1 & cs' & A & B) | (S0 & [(A & B) | [(f & fl & A & B) | [(A & B) | (i & il & A & B)]]])];
    rewrite B.
    + subst cs. rewrite somes_cons_some in *. simpl in NOREP. inv NOREP.
      constructor.
      * intro IN. apply H1. apply assign_incl in IN. exact IN.
      * apply IH; auto.
    + subst floats. rewrite somes_cons_none. apply IH. rewrite S0. exact NOREP.
    + subst floats. rewrite somes_cons_some.
      rewrite <- app_ass in NOREP. apply list_norepet_remove_mid in NOREP.
      rewrite app_ass in NOREP. destruct NOREP as [N1 N2].
      constructor.
      * intro IN. apply N2. apply assign_incl in IN. rewrite S0 in IN. exact IN.
      * apply IH. rewrite S0. exact N1.
    + subst ints. rewrite somes_cons_none. apply IH. rewrite S0. exact NOREP.
    + subst ints. rewrite somes_cons_some.
      change (somes cs ++ (i :: il) ++ floats) with (somes cs ++ i :: (il ++ floats)) in NOREP.
      apply list_norepet_remove_mid in NOREP. destruct NOREP as [N1 N2].
      constructor.
      * intro IN. apply N2. apply assign_incl in IN. rewrite S0 in IN. exact IN.
      * apply IH. rewrite S0. exact N1.
Qed.

(** * The registers that [scratch_regs] gives *)

Lemma scratch_regs_length:
  forall tys cs excl, length (scratch_regs tys cs excl) = length tys.
Proof.
  intros. apply assign_length.
Qed.

Remark filter_norepet:
  forall (A: Type) (f: A -> bool) (l: list A),
  list_norepet l -> list_norepet (filter f l).
Proof.
  induction 1; simpl.
  - constructor.
  - destruct (f hd); auto. constructor; auto. rewrite filter_In. tauto.
Qed.

Remark remove_regs_charact:
  forall excl l m, In m (remove_regs excl l) <-> In m l /\ ~ In m excl.
Proof.
  intros. unfold remove_regs. rewrite filter_In.
  destruct (In_dec mreg_eq m excl); intuition congruence.
Qed.

Remark scratch_norepet:
  list_norepet (int_scratch ++ float_scratch).
Proof.
  unfold int_scratch, float_scratch; simpl.
  repeat (constructor; [simpl; intuition congruence | ]). constructor.
Qed.

(** The registers that are left after the exclusion of a list of
  registers. *)

Lemma remove_regs_norepet:
  forall excl,
  list_norepet (remove_regs excl int_scratch ++ remove_regs excl float_scratch).
Proof.
  intros. unfold remove_regs. rewrite <- filter_app.
  apply filter_norepet. apply scratch_norepet.
Qed.

(** The registers of [scratch_regs tys cs excl] are pairwise different
  when the registers of the constraints are pairwise different and
  are excluded. *)

Lemma scratch_regs_norepet:
  forall tys cs excl,
  list_norepet (somes cs) ->
  (forall m, In m (somes cs) -> In m excl) ->
  list_norepet (somes (scratch_regs tys cs excl)).
Proof.
  intros tys cs excl NOREP EXCL. unfold scratch_regs. apply assign_norepet.
  apply list_norepet_app. split; [exact NOREP | split; [apply remove_regs_norepet | ]].
  intros x y INX INY. apply in_app_or in INY.
  destruct INY as [INY | INY]; apply remove_regs_charact in INY; destruct INY as [A B];
  intro E; subst y; elim B; apply EXCL; exact INX.
Qed.

(** Without constraints and without exclusions, every position has a
  register when there are at most seven positions. *)

Lemma scratch_regs_some:
  forall tys,
  (length tys <= 7)%nat ->
  forall o, In o (scratch_regs tys nil nil) -> o <> None.
Proof.
  intros tys LEN. unfold scratch_regs. apply assign_some; simpl; lia.
Qed.

(** The two facts in the form of the hypotheses of
  [Allocationcomplete_slots.e_slots_use] and of
  [Allocationcomplete_slots.e_slots_use_def]. *)

Lemma scratch_regs_regs_of_norepet:
  forall tys cs excl,
  list_norepet (somes cs) ->
  (forall m, In m (somes cs) -> In m excl) ->
  (forall o, In o (scratch_regs tys cs excl) -> o <> None) ->
  list_norepet (regs_of (scratch_regs tys cs excl)).
Proof.
  intros. rewrite regs_of_somes by assumption. apply scratch_regs_norepet; auto.
Qed.
