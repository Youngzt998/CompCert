(** Completeness of the pass [Allocation]: the equations of the
  arguments of a builtin. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Import Spillalloc Allocation Allocproof.
Require Import Allocationcomplete_equations Allocationcomplete_slots.
Require Import Allocationcomplete_scratchregs.

(** The block that [Spillalloc.transf_builtin] builds for a builtin
  reloads pseudo-registers of the arguments of the builtin from their
  slots into machine registers.  [Spillalloc.subst_leaves_list]
  replaces every pseudo-register of the arguments by the machine
  register at its position in the list of these registers, or by its
  slot where the position has no register.  The transfer function of
  the validator adds one equation for every pseudo-register of the
  arguments, with [Allocation.add_equations_builtin_args] or with
  [Allocation.add_equations_debug_args], and then tracks the reloads.

  This file proves the facts on these steps that the validation of
  the block of a builtin uses:
  - [combine_somes_fun] and [mregs_for_builtin_norepet]: a register of
    a list of pairwise different registers is at one position of the
    list, and the registers that a builtin fixes for its arguments
    are pairwise different;
  - [leaf_locs] and [in_leaf_locs]: the location that
    [subst_leaves_list] gives to every pseudo-register of the
    arguments;
  - [add_equations_builtin_args_leaves] and
    [add_equations_debug_args_leaves]: the validator accepts the
    arguments that [subst_leaves_list] returns, and the equations
    that it adds are those between a pseudo-register of the arguments
    and its location;
  - [track_reloads_leaves]: when the registers of the reloads are
    pairwise different, the reloads turn these equations into
    equations between a pseudo-register of the arguments and its
    slot. *)

(** * The registers of the arguments *)

(** In a list of optional registers whose registers are pairwise
  different, a register is at one position: two elements of another
  list that are paired with it are equal. *)

Lemma combine_somes_fun:
  forall (A: Type) (rl: list A) (ml: list (option mreg)) r1 r2 m,
  list_norepet (somes ml) ->
  In (r1, Some m) (combine rl ml) -> In (r2, Some m) (combine rl ml) -> r1 = r2.
Proof.
  induction rl as [ | r rl IH]; destruct ml as [ | o ml]; simpl; intros r1 r2 m NOREP H1 H2;
  try contradiction.
  destruct o as [m1 | ].
  - inv NOREP.
    destruct H1 as [E1 | I1]; destruct H2 as [E2 | I2].
    + congruence.
    + inv E1. elim H3. apply somes_charact. eapply in_combine_r; eauto.
    + inv E2. elim H3. apply somes_charact. eapply in_combine_r; eauto.
    + eauto.
  - destruct H1 as [E1 | I1]; destruct H2 as [E2 | I2]; try discriminate. eauto.
Qed.

(** The registers that a builtin fixes for its arguments are pairwise
  different. *)

Local Transparent mregs_for_builtin.

Lemma mregs_for_builtin_norepet:
  forall ef, list_norepet (somes (fst (mregs_for_builtin ef))).
Proof.
  intros ef. unfold mregs_for_builtin.
  destruct ef;
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
  simpl; repeat (constructor; [simpl; intuition congruence | ]); constructor.
Qed.

Local Opaque mregs_for_builtin.

Section LEAVES.

Variable nb: PTree.t Z.

(** * The locations of the arguments *)

(** [leaf_locs rl ml] pairs every pseudo-register of [rl] with a
  location: the machine register at the same position of [ml], or
  the slot of the pseudo-register if this position holds [None] or
  if [ml] has no such position.  When [rl] is the list of the
  pseudo-registers of the arguments of a builtin, from left to right,
  this location is the one that [subst_leaves_list] puts in the place
  of the pseudo-register. *)

Fixpoint leaf_locs (rl: list reg) (ml: list (option mreg)) {struct rl} : list (reg * loc) :=
  match rl with
  | nil => nil
  | r :: rl' =>
      match ml with
      | Some m :: ml' => (r, R m) :: leaf_locs rl' ml'
      | _ => (r, slot_of nb r) :: leaf_locs rl' (tl ml)
      end
  end.

Lemma leaf_locs_app:
  forall rl1 rl2 ml,
  leaf_locs (rl1 ++ rl2) ml = leaf_locs rl1 ml ++ leaf_locs rl2 (skipn (length rl1) ml).
Proof.
  induction rl1 as [ | r rl1 IH]; intros rl2 ml.
  - reflexivity.
  - destruct ml as [ | [m | ] ml]; simpl; rewrite IH; auto.
    rewrite skipn_nil. auto.
Qed.

(** A pair of [leaf_locs rl ml] is a pseudo-register of [rl] with its
  slot, or a pseudo-register of [rl] with the machine register at
  its position of [ml]. *)

Lemma in_leaf_locs:
  forall rl ml r l,
  In (r, l) (leaf_locs rl ml) ->
  (In r rl /\ l = slot_of nb r) \/ (exists m, l = R m /\ In (r, Some m) (combine rl ml)).
Proof.
  induction rl as [ | r1 rl IH]; intros ml r l IN.
  - elim IN.
  - destruct ml as [ | [m1 | ] ml]; simpl in IN; destruct IN as [E | IN].
    + inv E. left; simpl; auto.
    + destruct (IH _ _ _ IN) as [[A B] | (m & A & B)].
      * left; simpl; auto.
      * rewrite combine_nil in B. contradiction.
    + inv E. right. exists m1; simpl; auto.
    + destruct (IH _ _ _ IN) as [[A B] | (m & A & B)].
      * left; simpl; auto.
      * right; exists m; simpl; auto.
    + inv E. left; simpl; auto.
    + destruct (IH _ _ _ IN) as [[A B] | (m & A & B)].
      * left; simpl; auto.
      * right; exists m; simpl; auto.
Qed.

(** * The equations of the arguments *)

(** The equation of one pseudo-register. *)

Remark in_add_leaf_equation:
  forall (x: reg) (l0: loc) q (e: eqs),
  EqSet.In q (add_equation (Eq Full x l0) e) <->
  EqSet.In q e \/ exists r l, In (r, l) ((x, l0) :: nil) /\ q = Eq Full r l.
Proof.
  intros. rewrite in_add_equation. split.
  - intros [E | IN]; auto. right. exists x, l0; split; auto. left; auto.
  - intros [IN | (r & l & [E | []] & F)]; auto. inv E. auto.
Qed.

(** The equations of two lists of pseudo-registers, added one list
  after the other. *)

Remark in_leaf_equations_app:
  forall rl1 rl2 ml (e e1 e2: eqs),
  (forall q, EqSet.In q e1 <->
     EqSet.In q e \/ exists r l, In (r, l) (leaf_locs rl1 ml) /\ q = Eq Full r l) ->
  (forall q, EqSet.In q e2 <->
     EqSet.In q e1
     \/ exists r l, In (r, l) (leaf_locs rl2 (skipn (length rl1) ml)) /\ q = Eq Full r l) ->
  forall q, EqSet.In q e2 <->
     EqSet.In q e \/ exists r l, In (r, l) (leaf_locs (rl1 ++ rl2) ml) /\ q = Eq Full r l.
Proof.
  intros rl1 rl2 ml e e1 e2 B1 B2 q. rewrite B2, B1, leaf_locs_app. split.
  - intros [[A | (r & l & A & B)] | (r & l & A & B)]; auto;
    right; exists r, l; split; auto; apply in_or_app; auto.
  - intros [A | (r & l & A & B)]; auto.
    apply in_app_or in A. destruct A as [A | A]; [left; right | right]; exists r, l; auto.
Qed.

(** The validator accepts the argument that [subst_leaves] returns for
  an argument [a] of a builtin and a list [ml] of optional registers.
  It adds the equations between the pseudo-registers of [a] and their
  locations in [leaf_locs].  The list that [subst_leaves] returns
  with the argument is [ml] without the positions of the
  pseudo-registers of [a]. *)

Lemma add_equations_builtin_arg_leaves:
  forall env a ml (e: eqs),
  snd (subst_leaves nb a ml) = skipn (length (params_of_builtin_arg a)) ml
  /\ exists e',
       add_equations_builtin_arg env a (fst (subst_leaves nb a ml)) e = Some e'
    /\ forall q, EqSet.In q e' <->
         EqSet.In q e
         \/ exists r l, In (r, l) (leaf_locs (params_of_builtin_arg a) ml) /\ q = Eq Full r l.
Proof.
  induction a; intros ml e; simpl;
  try (split; [reflexivity | exists e; split; [rewrite ! dec_eq_true; reflexivity | ]];
       intros q; split; [auto | intros [IN | (r & l & [] & _)]; exact IN]).
  - (* a pseudo-register *)
    destruct ml as [ | [m | ] ml]; simpl; (split; [reflexivity | ]);
    (eexists; split; [reflexivity | ]);
    intros q; apply in_add_leaf_equation.
  - (* the two halves of a 64-bit integer *)
    destruct (IHa1 ml e) as (S1 & e1 & A1 & B1).
    destruct (subst_leaves nb a1 ml) as [a1' ml1]. simpl in S1, A1. subst ml1.
    destruct (IHa2 (skipn (length (params_of_builtin_arg a1)) ml) e1) as (S2 & e2 & A2 & B2).
    destruct (subst_leaves nb a2 (skipn (length (params_of_builtin_arg a1)) ml)) as [a2' ml2].
    simpl in S2, A2. subst ml2. simpl. split.
    + rewrite skipn_skipn, app_length. f_equal. apply Nat.add_comm.
    + exists e2; split.
      * rewrite A1. exact A2.
      * eapply in_leaf_equations_app; eauto.
  - (* the sum of two pointers *)
    destruct (IHa1 ml e) as (S1 & e1 & A1 & B1).
    destruct (subst_leaves nb a1 ml) as [a1' ml1]. simpl in S1, A1. subst ml1.
    destruct (IHa2 (skipn (length (params_of_builtin_arg a1)) ml) e1) as (S2 & e2 & A2 & B2).
    destruct (subst_leaves nb a2 (skipn (length (params_of_builtin_arg a1)) ml)) as [a2' ml2].
    simpl in S2, A2. subst ml2. simpl. split.
    + rewrite skipn_skipn, app_length. f_equal. apply Nat.add_comm.
    + exists e2; split.
      * rewrite A1. exact A2.
      * eapply in_leaf_equations_app; eauto.
Qed.

(** The same for the list of the arguments of a builtin. *)

Lemma add_equations_builtin_args_leaves:
  forall env al ml (e: eqs),
  exists e',
     add_equations_builtin_args env al (subst_leaves_list nb al ml) e = Some e'
  /\ forall q, EqSet.In q e' <->
       EqSet.In q e
       \/ exists r l, In (r, l) (leaf_locs (params_of_builtin_args al) ml) /\ q = Eq Full r l.
Proof.
  induction al as [ | a al IH]; intros ml e.
  - exists e; split; [reflexivity | ].
    intros q; split; [auto | intros [IN | (r & l & [] & _)]; exact IN].
  - destruct (add_equations_builtin_arg_leaves env a ml e) as (S1 & e1 & A1 & B1).
    simpl. destruct (subst_leaves nb a ml) as [a' ml']. simpl in S1, A1. subst ml'.
    destruct (IH (skipn (length (params_of_builtin_arg a)) ml) e1) as (e2 & A2 & B2).
    exists e2; split.
    + simpl. rewrite A1. exact A2.
    + eapply in_leaf_equations_app; eauto.
Qed.

(** On the arguments that [subst_leaves_list] returns, the function
  of the validator for a debug builtin drops no argument: it returns
  the result of the function for the other builtins. *)

Lemma add_equations_debug_args_leaves:
  forall env al ml (e: eqs),
  add_equations_debug_args env al (subst_leaves_list nb al ml) e =
  add_equations_builtin_args env al (subst_leaves_list nb al ml) e.
Proof.
  induction al as [ | a al IH]; intros ml e.
  - reflexivity.
  - destruct (add_equations_builtin_arg_leaves env a ml e) as (S1 & e1 & A1 & B1).
    simpl. destruct (subst_leaves nb a ml) as [a' ml']. simpl in A1. simpl.
    rewrite A1. apply IH.
Qed.

(** * The reloads of the arguments *)

(** The reloads of the pseudo-registers [rl] into the registers of
  [ml], after the equations between these pseudo-registers and their
  locations in [leaf_locs rl ml] were added to a set whose other
  equations satisfy a predicate [P]: when the registers of [ml] are
  pairwise different and when no equation that satisfies [P] is on a
  machine register, an equation of the set before the reloads
  satisfies [P] or is between a pseudo-register of [rl] and its
  slot. *)

Lemma track_reloads_leaves:
  forall env rl ml (P: equation -> Prop) (e: eqs),
  (forall q, EqSet.In q e ->
     P q \/ exists r l, In (r, l) (leaf_locs rl ml) /\ q = Eq Full r l) ->
  list_norepet (somes ml) ->
  (forall q m, P q -> eloc q <> R m) ->
  exists e',
     track_moves env (reload_moves nb rl ml) e = Some e'
  /\ forall q, EqSet.In q e' ->
       P q \/ exists r, In r rl /\ q = Eq Full r (slot_of nb r).
Proof.
  intros env rl ml P e BOUND NOREP NOREG.
  destruct (track_reload_moves env nb rl ml e) as (e' & A & B).
  exists e'; split; auto. intros q IN.
  destruct (B q IN) as [[IN1 NE] | (q0 & r & m & IN1 & PAIR & LOC & EQ)].
  - destruct (BOUND q IN1) as [C | (r & l & C & D)]; auto.
    destruct (in_leaf_locs _ _ _ _ C) as [[F G] | (m & F & G)].
    + right. exists r; split; auto. congruence.
    + elim (NE r m G). subst q l; auto.
  - destruct (BOUND q0 IN1) as [C | (r0 & l0 & C & D)].
    + elim (NOREG q0 m C LOC).
    + destruct (in_leaf_locs _ _ _ _ C) as [[F G] | (m0 & F & G)].
      * subst q0 l0. simpl in LOC. elim (slot_of_not_reg _ _ _ LOC).
      * subst q0 l0. simpl in LOC, EQ. assert (m0 = m) by congruence. subst m0.
        assert (r0 = r) by (eapply combine_somes_fun; eauto). subst r0.
        right. exists r; split. eapply in_combine_l; eauto. exact EQ.
Qed.

End LEAVES.
