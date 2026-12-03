(** Completeness of the pass [Allocation]: the tests and the operations
  of the validator on sets of equations. *)

Require Import FSets.
Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Import Allocation Allocproof.

(** The transfer function of the validator, [Allocation.transfer_aux],
  computes the equations that must hold before a block from those
  that must hold after it.  It builds sets of equations with
  [add_equation], [remove_equation], [subst_reg], [subst_loc],
  [add_equations] and [track_moves], and it tests them with
  [reg_unconstrained], [loc_unconstrained], [can_undef] and other
  Boolean functions.  [Allocproof] proves what follows when a test
  returns [true] and when an operation returns a set.  This file
  proves the facts in the other direction, which a completeness proof
  needs: the condition on the equations of a set under which a test
  returns [true], the condition under which an operation returns a
  set, and the equations that this set holds.

  Every test is a condition on each equation of a set.  A test that
  accepts a set therefore accepts its subsets, and a completeness
  proof can follow a set through a block by the membership in it. *)

(** * Locations *)

(** A machine register overlaps no other location. *)

Remark diff_reg_charact:
  forall m l, Loc.diff (R m) l <-> l <> R m.
Proof.
  intros m l. destruct l as [m' | sl ofs ty]; simpl.
  - split; intros H; congruence.
  - split; intros H; auto. congruence.
Qed.

Remark diff_reg_or_eq:
  forall m l, Loc.diff (R m) l \/ l = R m.
Proof.
  intros m l. destruct (Loc.eq l (R m)); auto. left. apply diff_reg_charact; auto.
Qed.

(** A value of any type goes into a location of type [Tany64]. *)

Remark subtype_any64:
  forall ty, subtype ty Tany64 = true.
Proof.
  destruct ty; reflexivity.
Qed.

(** * Membership in the sets that the basic operations build *)

Lemma in_empty_eqs:
  forall q, ~ EqSet.In q empty_eqs.
Proof.
  intros q IN. exact (EqSet.empty_1 IN).
Qed.

Lemma in_add_equation:
  forall q q0 (e: eqs),
  EqSet.In q (add_equation q0 e) <-> q = q0 \/ EqSet.In q e.
Proof.
  intros. unfold add_equation; simpl. rewrite ESF.add_iff. split.
  - intros [A | A]; [left; exact (eq_sym A) | right; exact A].
  - intros [A | A]; [left; exact (eq_sym A) | right; exact A].
Qed.

Lemma in_remove_equation:
  forall q q0 (e: eqs),
  EqSet.In q (remove_equation q0 e) <-> EqSet.In q e /\ q <> q0.
Proof.
  intros. unfold remove_equation; simpl. rewrite ESF.remove_iff. split.
  - intros [A B]; split; [exact A | intro C; apply B; exact (eq_sym C)].
  - intros [A B]; split; [exact A | intro C; apply B; exact (eq_sym C)].
Qed.

(** * The tests *)

(** [reg_unconstrained r e] holds exactly when no equation of [e] is
  on the pseudo-register [r]. *)

Lemma reg_unconstrained_charact:
  forall r (e: eqs),
  reg_unconstrained r e = true <-> (forall q, EqSet.In q e -> ereg q <> r).
Proof.
  intros r e; split.
  - intros U q IN. eapply reg_unconstrained_sound; eauto.
  - intros H. unfold reg_unconstrained.
    destruct (EqSet.mem_between (select_reg_l r) (select_reg_h r) e) eqn:M; auto.
    destruct (EqSet.mem_between_1 _ _ _ M) as (q & IN & A & B).
    elim (H q IN). apply select_reg_charact; auto.
Qed.

(** [loc_unconstrained l e] holds exactly when the location of every
  equation of [e] is disjoint from [l]. *)

Lemma loc_unconstrained_charact:
  forall l (e: eqs),
  loc_unconstrained l e = true <-> (forall q, EqSet.In q e -> Loc.diff l (eloc q)).
Proof.
  intros l e; split.
  - intros U q IN. eapply loc_unconstrained_sound; eauto.
  - intros H. unfold loc_unconstrained.
    destruct (EqSet2.mem_between (select_loc_l l) (select_loc_h l) (eqs2 e)) eqn:M; auto.
    destruct (EqSet2.mem_between_1 _ _ _ M) as (q & IN & A & B).
    apply eqs_same in IN. generalize (H q IN); intros D.
    apply select_loc_charact in D. destruct D; congruence.
Qed.

Lemma reg_loc_unconstrained_charact:
  forall r l (e: eqs),
  reg_loc_unconstrained r l e = true <->
  (forall q, EqSet.In q e -> ereg q <> r /\ Loc.diff l (eloc q)).
Proof.
  intros r l e. unfold reg_loc_unconstrained.
  rewrite andb_true_iff, reg_unconstrained_charact, loc_unconstrained_charact.
  split.
  - intros [A B] q IN; auto.
  - intros H; split; intros q IN; apply (H q IN).
Qed.

(** [can_undef ml e] holds exactly when no equation of [e] is on a
  machine register of [ml]. *)

Lemma can_undef_charact:
  forall ml (e: eqs),
  can_undef ml e = true <->
  (forall m q, In m ml -> EqSet.In q e -> Loc.diff (R m) (eloc q)).
Proof.
  induction ml as [ | m1 ml IH]; intros e.
  - simpl. split; intros; auto. contradiction.
  - change (can_undef (m1 :: ml) e) with (loc_unconstrained (R m1) e && can_undef ml e).
    rewrite andb_true_iff, loc_unconstrained_charact, IH. split.
    + intros [A B] m q [E | IN] INQ.
      * subst m. exact (A q INQ).
      * exact (B m q IN INQ).
    + intros H; split.
      * intros q INQ. apply H; simpl; auto.
      * intros m q IN INQ. apply H; simpl; auto.
Qed.

Lemma can_undef_except_charact:
  forall l ml (e: eqs),
  can_undef_except l ml e = true <->
  (forall m q, In m ml -> R m <> l -> EqSet.In q e -> Loc.diff (R m) (eloc q)).
Proof.
  induction ml as [ | m1 ml IH]; intros e.
  - simpl. split; intros; auto. contradiction.
  - change (can_undef_except l (m1 :: ml) e)
      with ((Loc.eq l (R m1) || loc_unconstrained (R m1) e) && can_undef_except l ml e).
    rewrite andb_true_iff, orb_true_iff, loc_unconstrained_charact, IH. split.
    + intros [[A | A] B] m q [E | IN] NE INQ.
      * subst m. destruct (Loc.eq l (R m1)); try discriminate. congruence.
      * exact (B m q IN NE INQ).
      * subst m. exact (A q INQ).
      * exact (B m q IN NE INQ).
    + intros H; split.
      * destruct (Loc.eq l (R m1)); auto. right. intros q INQ. apply H; simpl; auto.
      * intros m q IN NE INQ. apply H; simpl; auto.
Qed.

(** A set of equations without an equation on a machine register
  passes the two tests for any list of registers. *)

Lemma can_undef_no_reg:
  forall ml (e: eqs),
  (forall q m, EqSet.In q e -> eloc q <> R m) ->
  can_undef ml e = true.
Proof.
  intros. apply can_undef_charact. intros. apply diff_reg_charact. eauto.
Qed.

Lemma can_undef_except_nil:
  forall l (e: eqs), can_undef_except l nil e = true.
Proof.
  reflexivity.
Qed.

(** [loc_type_compat env l e] holds when the type of every equation of
  [e] whose location overlaps [l] is a subtype of the type of [l]. *)

Lemma loc_type_compat_intro:
  forall env l (e: eqs),
  (forall q, EqSet.In q e -> ~ Loc.diff l (eloc q) ->
     subtype (sel_type (ekind q) (env (ereg q))) (Loc.type l) = true) ->
  loc_type_compat env l e = true.
Proof.
  intros env l e H. unfold loc_type_compat.
  rewrite EqSet2.for_all_between_iff.
  - intros q IN A B. apply H. apply eqs_same; auto.
    rewrite <- select_loc_charact. intros [C | C]; congruence.
  - intros; subst; auto.
  - exact (select_loc_l_monotone l).
  - exact (select_loc_h_monotone l).
Qed.

(** The test on the type of the destination of a move. *)

Lemma well_typed_move_intro:
  forall env dst (e: eqs),
  (forall q, EqSet.In q e -> ~ Loc.diff dst (eloc q) ->
     subtype (sel_type (ekind q) (env (ereg q))) (Loc.type dst) = true) ->
  well_typed_move env dst e = true.
Proof.
  intros. destruct dst; simpl; auto. apply loc_type_compat_intro; auto.
Qed.

Lemma well_typed_move_reg:
  forall env m (e: eqs), well_typed_move env (R m) e = true.
Proof.
  reflexivity.
Qed.

Lemma well_typed_move_any64:
  forall env sl ofs (e: eqs), well_typed_move env (S sl ofs Tany64) e = true.
Proof.
  intros. apply well_typed_move_intro. intros. apply subtype_any64.
Qed.

(** [no_caller_saves e] holds when the location of every equation of
  [e] is a callee-save register or a slot that is not an outgoing
  slot. *)

Lemma no_caller_saves_intro:
  forall (e: eqs),
  (forall q, EqSet.In q e ->
     match eloc q with
     | R r => is_callee_save r = true
     | S Outgoing _ _ => False
     | S _ _ _ => True
     end) ->
  no_caller_saves e = true.
Proof.
  intros e H. unfold no_caller_saves. apply EqSet.for_all_1.
  - hnf; intros x y E. simpl in E. rewrite E. auto.
  - intros q IN. generalize (H q IN). lazy beta.
    destruct (eloc q) as [r | sl ofs ty]; auto. destruct sl; intros; auto; contradiction.
Qed.

(** [compat_left r l e] holds when every equation of [e] on the
  pseudo-register [r] is the equation [Eq Full r l]. *)

Lemma compat_left_intro:
  forall r l (e: eqs),
  (forall q, EqSet.In q e -> ereg q = r -> ekind q = Full /\ eloc q = l) ->
  compat_left r l e = true.
Proof.
  intros r l e H. unfold compat_left.
  rewrite EqSet.for_all_between_iff.
  - intros q IN A B. destruct (H q IN) as [C D]. apply select_reg_charact; auto.
    rewrite C, D. destruct (Loc.eq l l); auto; congruence.
  - intros; subst; auto.
  - exact (select_reg_l_monotone r).
  - exact (select_reg_h_monotone r).
Qed.

(** * The operations *)

(** ** Renaming a pseudo-register *)

(** The equations of [subst_reg r1 r2 e] are the equations of [e] that
  are not on [r1], and the equations of [e] on [r1] with [r2] in the
  place of [r1]. *)

Lemma in_subst_reg_iff:
  forall r1 r2 q (e: eqs),
  EqSet.In q (subst_reg r1 r2 e) <->
     (EqSet.In q e /\ ereg q <> r1)
  \/ (exists q0, EqSet.In q0 e /\ ereg q0 = r1 /\ q = Eq (ekind q0) r2 (eloc q0)).
Proof.
  intros r1 r2 q e0. split.
  - unfold subst_reg.
    set (f := fun (q: EqSet.elt) e => add_equation (Eq (ekind q) r2 (eloc q)) (remove_equation q e)).
    generalize (in_elements_between_1 r1 e0).
    set (elt := EqSet.elements_between (select_reg_l r1) (select_reg_h r1) e0).
    intros IN_ELT.
    set (P := fun (s: EqSet.t) (e: eqs) =>
           forall q, EqSet.In q e ->
              (EqSet.In q e0 /\ ~ EqSet.In q s)
           \/ (exists q0, EqSet.In q0 s /\ q = Eq (ekind q0) r2 (eloc q0))).
    assert (A: P elt (EqSet.fold f elt e0)).
    { apply ESP.fold_rec; unfold P.
      - intros s' EMPTY q1 IN1. left; split; [exact IN1 | exact (EMPTY q1)].
      - intros x a s' s'' INX NOTIN ADD HP q1 IN1.
        unfold f in IN1. rewrite in_add_equation, in_remove_equation in IN1.
        destruct IN1 as [EQ | [IN1 NEQ]].
        + right. exists x. split; [apply ADD; left; exact (eq_refl x) | exact EQ].
        + destruct (HP q1 IN1) as [[B C] | (q2 & B & C)].
          * left; split; [exact B | ]. intro D. apply ADD in D. destruct D as [D | D].
            elim NEQ; exact (eq_sym D). contradiction.
          * right. exists q2; split; [apply ADD; right; exact B | exact C]. }
    intros IN. destruct (A q IN) as [[B C] | (q0 & B & C)].
    + left; split; auto. intro D. elim C. apply IN_ELT; auto.
    + right. exists q0. apply IN_ELT in B. destruct B; auto.
  - intros [[A B] | (q0 & A & B & C)].
    + destruct (in_subst_reg r1 r2 q e0 A) as [[D E] | [D E]]; auto. contradiction.
    + destruct (in_subst_reg r1 r2 q0 e0 A) as [[D E] | [D E]]. subst q; auto. contradiction.
Qed.

(** ** Renaming a location *)

(** The equations among which [subst_loc] renames. *)

Remark in_elements_between_2:
  forall l (e: eqs) q,
  EqSet2.In q (EqSet2.elements_between (select_loc_l l) (select_loc_h l) (eqs2 e))
  <-> EqSet.In q e /\ ~ Loc.diff l (eloc q).
Proof.
  intros. rewrite EqSet2.elements_between_iff.
  - rewrite (eqs_same e).
    assert (select_loc_l l q = true /\ select_loc_h l q = true <-> ~ Loc.diff l (eloc q)).
    { rewrite <- select_loc_charact.
      destruct (select_loc_l l q); destruct (select_loc_h l q); intuition congruence. }
    tauto.
  - exact (select_loc_l_monotone l).
  - exact (select_loc_h_monotone l).
Qed.

(** [subst_loc l1 l2 e] returns a set when the location of every
  equation of [e] is [l1] or is disjoint from [l1].  The equations of
  this set are the equations of [e] whose location is disjoint from
  [l1], and the equations of [e] on [l1] with [l2] in the place of
  [l1]. *)

Lemma subst_loc_charact:
  forall l1 l2 (e: eqs),
  (forall q, EqSet.In q e -> Loc.diff l1 (eloc q) \/ eloc q = l1) ->
  exists e',
     subst_loc l1 l2 e = Some e'
  /\ forall q, EqSet.In q e' <->
          (EqSet.In q e /\ Loc.diff l1 (eloc q))
       \/ (exists q0, EqSet.In q0 e /\ eloc q0 = l1 /\ q = Eq (ekind q0) (ereg q0) l2).
Proof.
  intros l1 l2 e0 OVL.
  set (elt := EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e0)).
  set (f := fun q0 e =>
             if Loc.eq l1 (eloc q0) then
                Some (add_equation
                     {| ekind := ekind q0; ereg := ereg q0; eloc := l2 |}
                     (remove_equation q0 e))
             else None).
  assert (ELT: forall q, EqSet2.In q elt <-> EqSet.In q e0 /\ eloc q = l1).
  { intros q. unfold elt. rewrite in_elements_between_2. split.
    - intros [A B]. split; auto. destruct (OVL q A); auto. contradiction.
    - intros [A B]. split; auto. rewrite B. apply Loc.same_not_diff. }
  assert (EX: exists e', subst_loc l1 l2 e0 = Some e').
  { unfold subst_loc. fold elt.
    set (P := fun (s: EqSet2.t) (opte: option eqs) => exists e', opte = Some e').
    match goal with |- exists e', ?X = Some e' => change (P elt X) end.
    apply ESP2.fold_rec; unfold P.
    - intros; eauto.
    - intros x a s' s'' INX NOTIN ADD [e' E]. subst a.
      destruct (Loc.eq l1 (eloc x)); eauto.
      elim n. symmetry. apply ELT; auto. }
  destruct EX as [e' SUBST]. exists e'; split; auto.
  intros q; split.
  - intros IN'.
    set (P := fun (s: EqSet2.t) (e: eqs) =>
           forall q, EqSet.In q e ->
              (EqSet.In q e0 /\ ~ EqSet2.In q s)
           \/ (exists q0, EqSet2.In q0 s /\ q = Eq (ekind q0) (ereg q0) l2)).
    assert (A: P elt e').
    { unfold subst_loc in SUBST. fold elt in SUBST.
      eapply partial_fold_ind with (f := f) (s := elt) (final := e'). eexact SUBST.
      - unfold P; intros s' EMPTY q1 IN1. left; split; [exact IN1 | exact (EMPTY q1)].
      - unfold P, f; intros x a' a'' s' s'' INX NOTIN ADD F HP q1 IN1.
        destruct (Loc.eq l1 (eloc x)); inversion F; subst a''; clear F.
        rewrite in_add_equation, in_remove_equation in IN1.
        destruct IN1 as [EQ | [IN1 NEQ]].
        + right. exists x. split; [apply ADD; left; exact (eq_refl x) | exact EQ].
        + destruct (HP q1 IN1) as [[B C] | (q2 & B & C)].
          * left; split; [exact B | ]. intro D. apply ADD in D. destruct D as [D | D].
            elim NEQ; exact (eq_sym D). contradiction.
          * right. exists q2; split; [apply ADD; right; exact B | exact C]. }
    destruct (A q IN') as [[B C] | (q0 & B & C)].
    + left; split; auto. destruct (OVL q B) as [D | D]; auto.
      elim C. apply ELT; auto.
    + right. exists q0. apply ELT in B. destruct B; auto.
  - intros [[A B] | (q0 & A & B & C)].
    + destruct (in_subst_loc l1 l2 q e0 e' A SUBST) as [[D E] | [D E]]; auto.
      elim (Loc.diff_not_eq _ _ B); auto.
    + destruct (in_subst_loc l1 l2 q0 e0 e' A SUBST) as [[D E] | [D E]]. subst q; auto.
      elim (Loc.diff_not_eq _ _ D); auto.
Qed.

(** ** Adding the equations of the arguments *)

(** [add_equations rl ml e] returns a set when the two lists have the
  same length: the equations of [e] and the equations between a
  pseudo-register of [rl] and the machine register at the same
  position of [ml]. *)

Lemma add_equations_charact:
  forall rl ml (e: eqs),
  length rl = length ml ->
  exists e',
     add_equations rl ml e = Some e'
  /\ forall q, EqSet.In q e' <->
       EqSet.In q e \/ exists r m, In (r, m) (combine rl ml) /\ q = Eq Full r (R m).
Proof.
  induction rl as [ | r1 rl IH]; destruct ml as [ | m1 ml]; simpl; intros e LEN; try discriminate.
  - exists e; split; auto. intros q; split; auto.
    intros [A | (r & m & A & _)]; auto. contradiction.
  - destruct (IH ml (add_equation (Eq Full r1 (R m1)) e)) as (e' & A & B). congruence.
    exists e'; split; auto. intros q. rewrite B, in_add_equation. split.
    + intros [[C | C] | (r & m & C & D)]; auto.
      * right. exists r1, m1; auto.
      * right. exists r, m; auto.
    + intros [C | (r & m & [C | C] & D)]; auto.
      * inv C. auto.
      * right. exists r, m; auto.
Qed.

(** [add_equations_args rl tyl ll e] returns a set when the three
  lists have the same length and when no argument is split in two
  locations: the equations of [e] and the equations between a
  pseudo-register of [rl] and the location at the same position of
  [ll]. *)

Lemma add_equations_args_charact:
  forall rl tyl ll (e: eqs),
  length rl = length tyl -> length rl = length ll ->
  (forall p, In p ll -> exists l, p = One l) ->
  exists e',
     add_equations_args rl tyl ll e = Some e'
  /\ forall q, EqSet.In q e' <->
       EqSet.In q e \/ exists r l, In (r, One l) (combine rl ll) /\ q = Eq Full r l.
Proof.
  induction rl as [ | r1 rl IH]; destruct tyl as [ | ty1 tyl]; destruct ll as [ | p1 ll];
  intros e LEN1 LEN2 ONE; try discriminate.
  - exists e; split; [reflexivity | ]. intros q; split; auto.
    intros [A | (r & l & A & _)]; auto. contradiction.
  - destruct (ONE p1) as [l1 E1]. left; auto. subst p1.
    assert (EQ: add_equations_args (r1 :: rl) (ty1 :: tyl) (One l1 :: ll) e =
                add_equations_args rl tyl ll (add_equation (Eq Full r1 l1) e))
      by (destruct ty1; reflexivity).
    rewrite EQ.
    destruct (IH tyl ll (add_equation (Eq Full r1 l1) e)) as (e' & A & B).
    { simpl in LEN1. congruence. }
    { simpl in LEN2. congruence. }
    { intros p IN. apply ONE. right; auto. }
    exists e'; split; [exact A | ]. intros q. rewrite B, in_add_equation.
    change (combine (r1 :: rl) (One l1 :: ll)) with ((r1, One l1) :: combine rl ll).
    split.
    + intros [[C | C] | (r & l & C & D)].
      * right. exists r1, l1; split; [left; reflexivity | exact C].
      * left; exact C.
      * right. exists r, l; split; [right; exact C | exact D].
    + intros [C | (r & l & [C | C] & D)].
      * left; right; exact C.
      * inv C. left; left; reflexivity.
      * right. exists r, l; split; [exact C | exact D].
Qed.

(** ** An instruction that uses and defines registers *)

(** [transfer_use_def args res args' res' undefs e] returns a set when
  the lists [args] and [args'] have the same length and when [e],
  without the equation between [res] and [res'], has no equation on
  the pseudo-register [res], on the machine register [res'] or on a
  machine register of [undefs].  The equations of this set are those
  of [e] other than the equation between [res] and [res'], and the
  equations between the arguments. *)

Lemma transfer_use_def_charact:
  forall args res args' res' undefs (e: eqs),
  length args = length args' ->
  (forall q, EqSet.In q e -> q <> Eq Full res (R res') ->
     ereg q <> res /\ Loc.diff (R res') (eloc q)) ->
  (forall m q, In m undefs -> EqSet.In q e -> q <> Eq Full res (R res') ->
     Loc.diff (R m) (eloc q)) ->
  exists e',
     transfer_use_def args res args' res' undefs e = Some e'
  /\ forall q, EqSet.In q e' <->
          (EqSet.In q e /\ q <> Eq Full res (R res'))
       \/ (exists r m, In (r, m) (combine args args') /\ q = Eq Full r (R m)).
Proof.
  intros args res args' res' undefs e LEN UNC UNDEF. unfold transfer_use_def.
  set (e1 := remove_equation (Eq Full res (R res')) e).
  assert (IN1: forall q, EqSet.In q e1 <-> EqSet.In q e /\ q <> Eq Full res (R res'))
    by (intros; apply in_remove_equation).
  assert (A: reg_loc_unconstrained res (R res') e1 = true).
  { apply reg_loc_unconstrained_charact. intros q IN. apply IN1 in IN. destruct IN; auto. }
  assert (B: can_undef undefs e1 = true).
  { apply can_undef_charact. intros m q INM IN. apply IN1 in IN. destruct IN; eauto. }
  rewrite A, B.
  destruct (add_equations_charact args args' e1 LEN) as (e' & C & D).
  exists e'; split; auto. intros q. rewrite D, IN1. tauto.
Qed.

(** ** Moves *)

(** The moves of a list are tracked from the last one to the first
  one. *)

Lemma track_moves_app:
  forall env mv1 mv2 (e: eqs),
  track_moves env (mv1 ++ mv2) e =
  match track_moves env mv2 e with
  | Some e1 => track_moves env mv1 e1
  | None => None
  end.
Proof.
  induction mv1 as [ | m mv1 IH]; intros.
  - simpl. destruct (track_moves env mv2 e); auto.
  - destruct m; simpl; rewrite IH; destruct (track_moves env mv2 e); auto;
    destruct (negb Archi.ptr64); auto.
Qed.

Lemma track_moves_cons:
  forall env m mv (e: eqs),
  track_moves env (m :: mv) e =
  match track_moves env mv e with
  | Some e1 => track_moves env (m :: nil) e1
  | None => None
  end.
Proof.
  intros. apply (track_moves_app env (m :: nil) mv e).
Qed.

(** One move from [src] to [dst] is tracked from a set [e] when [e]
  has no equation on a register that the move destroys, other than
  [dst], when the test on the type of [dst] accepts [e], and when the
  location of every equation of [e] is [dst] or is disjoint from
  [dst].  The equations before the move are the equations of [e]
  whose location is disjoint from [dst], and the equations of [e] on
  [dst] with [src] in the place of [dst]. *)

Lemma track_move_charact:
  forall env src dst (e: eqs),
  (forall m q, In m (destroyed_by_move src dst) -> R m <> dst -> EqSet.In q e ->
     Loc.diff (R m) (eloc q)) ->
  well_typed_move env dst e = true ->
  (forall q, EqSet.In q e -> Loc.diff dst (eloc q) \/ eloc q = dst) ->
  exists e',
     track_moves env (MV src dst :: nil) e = Some e'
  /\ forall q, EqSet.In q e' <->
          (EqSet.In q e /\ Loc.diff dst (eloc q))
       \/ (exists q0, EqSet.In q0 e /\ eloc q0 = dst /\ q = Eq (ekind q0) (ereg q0) src).
Proof.
  intros env src dst e UNDEF WT OVL. simpl.
  rewrite (proj2 (can_undef_except_charact dst (destroyed_by_move src dst) e) UNDEF), WT.
  apply subst_loc_charact; auto.
Qed.

(** A move into a machine register that destroys no register is
  tracked from every set. *)

Lemma track_move_to_reg:
  forall env src m (e: eqs),
  destroyed_by_move src (R m) = nil ->
  exists e',
     track_moves env (MV src (R m) :: nil) e = Some e'
  /\ forall q, EqSet.In q e' <->
          (EqSet.In q e /\ eloc q <> R m)
       \/ (exists q0, EqSet.In q0 e /\ eloc q0 = R m /\ q = Eq (ekind q0) (ereg q0) src).
Proof.
  intros env src m e NIL.
  destruct (track_move_charact env src (R m) e) as (e' & A & B).
  - rewrite NIL. intros m0 q IN; contradiction.
  - apply well_typed_move_reg.
  - intros q IN. apply diff_reg_or_eq.
  - exists e'; split; auto. intros q. rewrite B, diff_reg_charact. tauto.
Qed.
