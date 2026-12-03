(** Completeness of the pass [Allocation]: the slots of the
  pseudo-registers in the register allocation computed in Coq, the
  equations [e_slots], and the moves of a block. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Import Spillalloc Allocation Allocproof.
Require Import Allocationcomplete_validation Allocationcomplete_equations.

(** [Spillalloc.transf_function] gives a number to every
  pseudo-register of a function and keeps the pseudo-register in the
  local slot of type [Tany64] at twice this number.  The block of an
  instruction reloads pseudo-registers from their slots into machine
  registers and spills a machine register into the slot of the
  pseudo-register that the instruction defines.  The validation is
  against the equations [e_slots f]: every pseudo-register that has a
  number is in its slot.

  This file proves the facts on the numbers and on the slots that the
  propositions of [Allocationcomplete_validation] share, and it
  follows a set of equations through the moves of a block: the store
  into a slot, the reload of one pseudo-register, and the reloads of
  the arguments of an instruction.  Its last section composes these
  steps for a block that reloads the arguments of its instruction,
  and for a block that also stores the result of its instruction:
  the transfer function maps [e_slots f] to a subset of [e_slots f]. *)

(** * The numbers of the pseudo-registers *)

(** The invariant of [number_reg]: the next number is not negative,
  the numbers given are below it, and two pseudo-registers have
  different numbers. *)

Definition numbering_ok (acc: PTree.t Z * Z) : Prop :=
     0 <= snd acc
  /\ (forall r n, (fst acc)!r = Some n -> 0 <= n < snd acc)
  /\ (forall r1 r2 n, (fst acc)!r1 = Some n -> (fst acc)!r2 = Some n -> r1 = r2).

Remark numbering_ok_init:
  numbering_ok (PTree.empty Z, 0).
Proof.
  split. simpl; lia.
  split; simpl; intros until n; rewrite PTree.gempty; discriminate.
Qed.

Remark number_reg_ok:
  forall (acc: PTree.t Z * Z) r, numbering_ok acc -> numbering_ok (number_reg acc r).
Proof.
  intros acc r (A & B & C). unfold number_reg.
  destruct ((fst acc)!r) as [n0|] eqn:G.
  - split; auto.
  - unfold numbering_ok; simpl. split. lia. split.
    + intros r0 n. rewrite PTree.gsspec. destruct (peq r0 r); intros E.
      * inv E. lia.
      * generalize (B _ _ E); lia.
    + intros r1 r2 n. rewrite ! PTree.gsspec.
      destruct (peq r1 r); destruct (peq r2 r); intros E1 E2.
      * congruence.
      * inv E1. generalize (B _ _ E2); lia.
      * inv E2. generalize (B _ _ E1); lia.
      * eauto.
Qed.

Remark number_reg_incr:
  forall (acc: PTree.t Z * Z) r x n,
  (fst acc)!x = Some n -> (fst (number_reg acc r))!x = Some n.
Proof.
  intros. unfold number_reg. destruct ((fst acc)!r) as [n0|] eqn:G; auto.
  simpl. rewrite PTree.gso; auto. congruence.
Qed.

Remark number_reg_same:
  forall (acc: PTree.t Z * Z) r, exists n, (fst (number_reg acc r))!r = Some n.
Proof.
  intros. unfold number_reg. destruct ((fst acc)!r) as [n0|] eqn:G.
  - exists n0; auto.
  - simpl. rewrite PTree.gss. eauto.
Qed.

Remark number_reg_inv:
  forall (acc: PTree.t Z * Z) r x n,
  (fst (number_reg acc r))!x = Some n -> x = r \/ (fst acc)!x = Some n.
Proof.
  intros acc r x n. unfold number_reg.
  destruct ((fst acc)!r) as [n0|] eqn:G; auto.
  simpl. rewrite PTree.gsspec. destruct (peq x r); auto.
Qed.

Remark number_regs_fold_ok:
  forall l (acc: PTree.t Z * Z),
  numbering_ok acc -> numbering_ok (fold_left number_reg l acc).
Proof.
  induction l; simpl; intros; auto. apply IHl. apply number_reg_ok; auto.
Qed.

Remark number_regs_fold_incr:
  forall l (acc: PTree.t Z * Z) x n,
  (fst acc)!x = Some n -> (fst (fold_left number_reg l acc))!x = Some n.
Proof.
  induction l; simpl; intros; auto. apply IHl. apply number_reg_incr; auto.
Qed.

Remark number_regs_fold_in:
  forall l (acc: PTree.t Z * Z) x,
  In x l -> exists n, (fst (fold_left number_reg l acc))!x = Some n.
Proof.
  induction l; simpl; intros acc x IN. contradiction.
  destruct IN as [E | IN].
  - subst a. destruct (number_reg_same acc x) as [n G]. exists n.
    apply number_regs_fold_incr; auto.
  - apply IHl; auto.
Qed.

Remark number_regs_fold_inv:
  forall l (acc: PTree.t Z * Z) x n,
  (fst (fold_left number_reg l acc))!x = Some n -> In x l \/ (fst acc)!x = Some n.
Proof.
  induction l; simpl; intros acc x n G; auto.
  destruct (IHl _ _ _ G) as [A | A]; auto.
  destruct (number_reg_inv _ _ _ _ A); auto.
Qed.

(** The pseudo-registers that have a number are those of the list. *)

Lemma number_regs_charact:
  forall l r, In r l <-> exists n, (number_regs l)!r = Some n.
Proof.
  intros; unfold number_regs; split.
  - intros IN. apply number_regs_fold_in; auto.
  - intros (n & G). destruct (number_regs_fold_inv _ _ _ _ G) as [A | A]; auto.
    simpl in A. rewrite PTree.gempty in A. discriminate.
Qed.

(** Two pseudo-registers have different numbers. *)

Lemma number_regs_inj:
  forall l r1 r2 n,
  (number_regs l)!r1 = Some n -> (number_regs l)!r2 = Some n -> r1 = r2.
Proof.
  intros l.
  destruct (number_regs_fold_ok l _ numbering_ok_init) as (A & B & C).
  exact C.
Qed.

(** * The pseudo-registers of a function *)

Remark regs_of_function_fold:
  forall (l: list (positive * RTL.instruction)) (acc: list reg) r,
  In r (fold_left (fun a p => regs_of_instr (snd p) ++ a) l acc) <->
  In r acc \/ (exists pc i, In (pc, i) l /\ In r (regs_of_instr i)).
Proof.
  induction l as [ | [pc1 i1] l IH]; simpl; intros acc r.
  - split; auto. intros [H | (pc & i & H & _)]; auto. contradiction.
  - rewrite IH. rewrite in_app_iff. split.
    + intros [[H | H] | (pc & i & H & INR)]; auto.
      * right. exists pc1, i1; auto.
      * right. exists pc, i; auto.
    + intros [H | (pc & i & [E | IN] & INR)]; auto.
      * inv E. auto.
      * right. exists pc, i; auto.
Qed.

(** The pseudo-registers of a function are its parameters and the
  pseudo-registers of its instructions. *)

Lemma in_regs_of_function:
  forall f r,
  In r (regs_of_function f) <->
  In r (RTL.fn_params f)
  \/ (exists pc i, (RTL.fn_code f)!pc = Some i /\ In r (regs_of_instr i)).
Proof.
  intros f r. unfold regs_of_function. rewrite PTree.fold_spec.
  rewrite (regs_of_function_fold (PTree.elements (RTL.fn_code f)) (RTL.fn_params f) r).
  split.
  - intros [H | (pc & i & A & B)]; auto.
    right. exists pc, i; split; auto. apply PTree.elements_complete; auto.
  - intros [H | (pc & i & A & B)]; auto.
    right. exists pc, i; split; auto. apply PTree.elements_correct; auto.
Qed.

(** [numbered nb r]: the pseudo-register [r] has a number in [nb]. *)

Definition numbered (nb: PTree.t Z) (r: reg) : Prop :=
  exists n, nb!r = Some n.

(** The parameters of a function and the pseudo-registers of its
  instructions have numbers. *)

Lemma params_numbered:
  forall f r,
  In r (RTL.fn_params f) -> numbered (number_regs (regs_of_function f)) r.
Proof.
  intros. apply number_regs_charact. apply in_regs_of_function. auto.
Qed.

Lemma instr_regs_numbered:
  forall f pc i r,
  (RTL.fn_code f)!pc = Some i -> In r (regs_of_instr i) ->
  numbered (number_regs (regs_of_function f)) r.
Proof.
  intros. apply number_regs_charact. apply in_regs_of_function. right. eauto.
Qed.

Lemma instr_uses_numbered:
  forall f pc i r,
  (RTL.fn_code f)!pc = Some i -> In r (instr_uses i) ->
  numbered (number_regs (regs_of_function f)) r.
Proof.
  intros. eapply instr_regs_numbered; eauto.
  unfold regs_of_instr. destruct (instr_defs i); simpl; auto.
Qed.

Lemma instr_defs_numbered:
  forall f pc i r,
  (RTL.fn_code f)!pc = Some i -> instr_defs i = Some r ->
  numbered (number_regs (regs_of_function f)) r.
Proof.
  intros. eapply instr_regs_numbered; eauto.
  unfold regs_of_instr. rewrite H0. simpl; auto.
Qed.

(** * The slots *)

Lemma slot_of_numbered:
  forall nb r n, nb!r = Some n -> slot_of nb r = S Local (2 * n) Tany64.
Proof.
  intros. unfold slot_of, slot_ofs. rewrite H. auto.
Qed.

(** Two pseudo-registers that have numbers have different slots, and
  these slots are disjoint. *)

Lemma slot_of_inj:
  forall l r1 r2,
  numbered (number_regs l) r1 -> numbered (number_regs l) r2 ->
  slot_of (number_regs l) r1 = slot_of (number_regs l) r2 -> r1 = r2.
Proof.
  intros l r1 r2 (n1 & A1) (n2 & A2) E.
  rewrite (slot_of_numbered _ _ _ A1), (slot_of_numbered _ _ _ A2) in E.
  assert (2 * n1 = 2 * n2) by congruence.
  assert (n1 = n2) by lia. subst n2.
  eapply number_regs_inj; eauto.
Qed.

Lemma slot_of_diff:
  forall l r1 r2,
  numbered (number_regs l) r1 -> numbered (number_regs l) r2 -> r1 <> r2 ->
  Loc.diff (slot_of (number_regs l) r1) (slot_of (number_regs l) r2).
Proof.
  intros l r1 r2 (n1 & A1) (n2 & A2) NE.
  rewrite (slot_of_numbered _ _ _ A1), (slot_of_numbered _ _ _ A2).
  assert (n1 <> n2).
  { intro; subst n2. elim NE. eapply number_regs_inj; eauto. }
  unfold Loc.diff. right. change (typesize Tany64) with 2. lia.
Qed.

(** [slot_like l]: the location [l] is not a local slot, or it is a
  local slot of type [Tany64] at an even offset.  The slot of a
  pseudo-register is such a location, and it overlaps no other such
  location. *)

Definition slot_like (l: loc) : Prop :=
  match l with
  | S Local ofs ty => ty = Tany64 /\ exists n, ofs = 2 * n
  | _ => True
  end.

Remark slot_ofs_twice:
  forall nb r, exists n, slot_ofs nb r = 2 * n.
Proof.
  intros. unfold slot_ofs. destruct (nb!r) as [n|]; [exists n | exists 0]; auto.
Qed.

Lemma slot_of_like:
  forall nb r, slot_like (slot_of nb r).
Proof.
  intros. unfold slot_of. split. reflexivity. apply slot_ofs_twice.
Qed.

Lemma slot_like_reg:
  forall m, slot_like (R m).
Proof.
  intros; exact I.
Qed.

Lemma slot_of_diff_or_eq:
  forall nb r l,
  slot_like l -> Loc.diff (slot_of nb r) l \/ l = slot_of nb r.
Proof.
  intros nb r l LIKE. unfold slot_of.
  destruct (slot_ofs_twice nb r) as [n E]. rewrite E.
  destruct l as [m | sl ofs ty].
  - left. exact I.
  - destruct sl.
    + destruct LIKE as [T [n' O]]. subst ty ofs.
      destruct (zeq n n').
      * right. congruence.
      * left. unfold Loc.diff. right. change (typesize Tany64) with 2. lia.
    + left. unfold Loc.diff. left. congruence.
    + left. unfold Loc.diff. left. congruence.
Qed.

Lemma slot_of_not_reg:
  forall nb r m, slot_of nb r <> R m.
Proof.
  intros; unfold slot_of; congruence.
Qed.

(** * The equations [e_slots] *)

Lemma in_eqs_of_locs:
  forall locs q,
  EqSet.In q (eqs_of_locs locs) <-> exists r l, In (r, l) locs /\ q = Eq Full r l.
Proof.
  induction locs as [ | [r1 l1] locs IH]; intros q.
  - simpl. split.
    + intros IN; elim (in_empty_eqs _ IN).
    + intros (r & l & A & _). contradiction.
  - change (eqs_of_locs ((r1, l1) :: locs))
      with (add_equation (Eq Full r1 l1) (eqs_of_locs locs)).
    rewrite in_add_equation, IH. split.
    + intros [A | (r & l & A & B)].
      * exists r1, l1; split; auto. left; auto.
      * exists r, l; split; auto. right; auto.
    + intros (r & l & [A | A] & B).
      * inv A; auto.
      * right; exists r, l; auto.
Qed.

Lemma in_slots:
  forall nb r l,
  In (r, l) (slots nb) <-> exists n, nb!r = Some n /\ l = S Local (2 * n) Tany64.
Proof.
  intros. unfold slots. rewrite in_map_iff. split.
  - intros ([r' n] & A & B). cbv beta iota delta [fst snd] in A.
    assert (r' = r) by congruence.
    assert (l = S Local (2 * n) Tany64) by congruence.
    subst r'. exists n; split; auto.
    apply PTree.elements_complete; auto.
  - intros (n & A & B). exists (r, n); split.
    + subst l. reflexivity.
    + apply PTree.elements_correct; auto.
Qed.

(** [slot_equation nb q]: the equation [q] is between a
  pseudo-register that has a number in [nb] and its slot. *)

Definition slot_equation (nb: PTree.t Z) (q: equation) : Prop :=
  exists r, numbered nb r /\ q = Eq Full r (slot_of nb r).

(** The equations of [e_slots f]. *)

Lemma in_e_slots:
  forall f q,
  EqSet.In q (e_slots f) <-> slot_equation (number_regs (regs_of_function f)) q.
Proof.
  intros. unfold e_slots, slot_equation. rewrite in_eqs_of_locs. split.
  - intros (r & l & A & B). apply in_slots in A. destruct A as (n & A & C).
    exists r; split. exists n; auto. rewrite (slot_of_numbered _ _ _ A). congruence.
  - intros (r & (n & A) & B). exists r, (S Local (2 * n) Tany64); split.
    + apply in_slots. exists n; auto.
    + rewrite (slot_of_numbered _ _ _ A) in B. auto.
Qed.

Lemma slot_equation_intro:
  forall nb r, numbered nb r -> slot_equation nb (Eq Full r (slot_of nb r)).
Proof.
  intros. exists r; auto.
Qed.

Lemma slot_equation_inv:
  forall nb q,
  slot_equation nb q ->
  numbered nb (ereg q) /\ ekind q = Full /\ eloc q = slot_of nb (ereg q).
Proof.
  intros nb q (r & A & B). subst q; simpl; auto.
Qed.

Lemma slot_equation_like:
  forall nb q, slot_equation nb q -> slot_like (eloc q).
Proof.
  intros nb q (r & A & B). subst q; simpl. apply slot_of_like.
Qed.

Lemma slot_equation_not_reg:
  forall nb q m, slot_equation nb q -> eloc q <> R m.
Proof.
  intros nb q m (r & A & B). subst q; simpl. apply slot_of_not_reg.
Qed.

(** The equation of [e_slots] on a given slot. *)

Lemma slot_equation_same_slot:
  forall l q r,
  slot_equation (number_regs l) q -> numbered (number_regs l) r ->
  eloc q = slot_of (number_regs l) r ->
  q = Eq Full r (slot_of (number_regs l) r).
Proof.
  intros l q r (r' & A & B) NUM E. subst q; simpl in E.
  assert (r' = r) by (eapply slot_of_inj; eauto). subst r'. auto.
Qed.

(** A set of equations between pseudo-registers and their slots is a
  subset of [e_slots f]. *)

Lemma subset_e_slots:
  forall f (e: eqs),
  (forall q, EqSet.In q e -> slot_equation (number_regs (regs_of_function f)) q) ->
  EqSet.Subset e (e_slots f).
Proof.
  intros f e H q IN. apply in_e_slots. auto.
Qed.

(** [e_slots f] has no equation on a machine register. *)

Lemma can_undef_e_slots:
  forall f ml, can_undef ml (e_slots f) = true.
Proof.
  intros. apply can_undef_no_reg. intros q m IN.
  apply in_e_slots in IN. eapply slot_equation_not_reg; eauto.
Qed.

(** * The moves of a block *)

(** The test on the branch that ends a block. *)

Lemma check_succ_branch:
  forall s b, check_succ s (Lbranch s :: b) = true.
Proof.
  intros. simpl. apply proj_sumbool_is_true. auto.
Qed.

(** ** One reload *)

(** The reload of [r] into [m] is tracked from every set: the
  equations on [m] become equations on the slot of [r]. *)

Lemma track_reload:
  forall env nb r m (e: eqs),
  exists e',
     track_moves env (MV (slot_of nb r) (R m) :: nil) e = Some e'
  /\ forall q, EqSet.In q e' <->
          (EqSet.In q e /\ eloc q <> R m)
       \/ (exists q0, EqSet.In q0 e /\ eloc q0 = R m
                   /\ q = Eq (ekind q0) (ereg q0) (slot_of nb r)).
Proof.
  intros. apply track_move_to_reg. reflexivity.
Qed.

(** ** The store into a slot *)

(** The store of [m] into the slot of [r] is tracked from a set whose
  equations are on locations that the slot does not overlap
  partially: the equations on the slot become equations on [m]. *)

Lemma track_spill:
  forall env nb m r (e: eqs),
  (forall q, EqSet.In q e -> slot_like (eloc q)) ->
  exists e',
     track_moves env (MV (R m) (slot_of nb r) :: nil) e = Some e'
  /\ forall q, EqSet.In q e' <->
          (EqSet.In q e /\ eloc q <> slot_of nb r)
       \/ (exists q0, EqSet.In q0 e /\ eloc q0 = slot_of nb r
                   /\ q = Eq (ekind q0) (ereg q0) (R m)).
Proof.
  intros env nb m r e LIKE.
  destruct (track_move_charact env (R m) (slot_of nb r) e) as (e' & A & B).
  - intros m0 q IN. simpl in IN. contradiction.
  - unfold slot_of. apply well_typed_move_any64.
  - intros q IN. apply slot_of_diff_or_eq; auto.
  - exists e'; split; auto. intros q. rewrite B. split.
    + intros [[C D] | H]; auto. left; split; auto.
      apply not_eq_sym. apply Loc.diff_not_eq; auto.
    + intros [[C D] | H]; auto. left; split; auto.
      destruct (slot_of_diff_or_eq nb r (eloc q)); auto. contradiction.
Qed.

(** The same from a set of equations between pseudo-registers and
  their slots, such as [e_slots f] and its subsets: the equation on
  [r] becomes the equation between [r] and [m], and the other
  equations stay. *)

Lemma track_spill_slots:
  forall env l m r (e: eqs),
  (forall q, EqSet.In q e -> slot_equation (number_regs l) q) ->
  numbered (number_regs l) r ->
  exists e',
     track_moves env (MV (R m) (slot_of (number_regs l) r) :: nil) e = Some e'
  /\ forall q, EqSet.In q e' ->
          (EqSet.In q e /\ ereg q <> r) \/ q = Eq Full r (R m).
Proof.
  intros env l m r e SLOTS NUM.
  destruct (track_spill env (number_regs l) m r e) as (e' & A & B).
  - intros q IN. eapply slot_equation_like; eauto.
  - exists e'; split; auto. intros q IN. apply B in IN.
    destruct IN as [[IN NE] | (q0 & IN & LOC & EQ)].
    + left; split; auto. intro E. elim NE.
      destruct (slot_equation_inv _ _ (SLOTS q IN)) as (C & D & F). congruence.
    + right. rewrite (slot_equation_same_slot l q0 r (SLOTS q0 IN) NUM LOC) in EQ.
      exact EQ.
Qed.

(** ** The reloads of the arguments *)

(** The moves of [reloads nb rl ml]. *)

Fixpoint reload_moves (nb: PTree.t Z) (rl: list reg) (ml: list (option mreg))
                      {struct rl} : moves :=
  match rl, ml with
  | r :: rl', Some m :: ml' => MV (slot_of nb r) (R m) :: reload_moves nb rl' ml'
  | r :: rl', None :: ml' => reload_moves nb rl' ml'
  | _, _ => nil
  end.

Lemma extract_moves_reloads:
  forall nb rl ml accu b,
  extract_moves accu (reloads nb rl ml ++ b) =
  extract_moves (rev (reload_moves nb rl ml) ++ accu) b.
Proof.
  induction rl as [ | r rl IH]; intros; simpl; auto.
  destruct ml as [ | [m | ] ml]; simpl; auto.
  rewrite IH. rewrite app_ass. auto.
Qed.

Lemma extract_moves_ext_reloads:
  forall nb rl ml accu b,
  extract_moves_ext accu (reloads nb rl ml ++ b) =
  extract_moves_ext (rev (reload_moves nb rl ml) ++ accu) b.
Proof.
  induction rl as [ | r rl IH]; intros; simpl; auto.
  destruct ml as [ | [m | ] ml]; simpl; auto.
  rewrite IH. rewrite app_ass. auto.
Qed.

(** The reloads before an instruction that is not a move. *)

Lemma extract_moves_reloads_stop:
  forall nb rl ml b,
  (forall accu, extract_moves accu b = (rev accu, b)) ->
  extract_moves nil (reloads nb rl ml ++ b) = (reload_moves nb rl ml, b).
Proof.
  intros. rewrite extract_moves_reloads, H, app_nil_r, rev_involutive. auto.
Qed.

Lemma extract_moves_ext_reloads_stop:
  forall nb rl ml b,
  (forall accu, extract_moves_ext accu b = (rev accu, b)) ->
  extract_moves_ext nil (reloads nb rl ml ++ b) = (reload_moves nb rl ml, b).
Proof.
  intros. rewrite extract_moves_ext_reloads, H, app_nil_r, rev_involutive. auto.
Qed.

(** The reloads are tracked from every set.  An equation of the set
  before the reloads is an equation of [e] on a location that is not
  a register of the reloads, or it comes from an equation of [e] on a
  register [m] of the reloads, with the slot of a pseudo-register
  that is reloaded into [m] in the place of [m]. *)

Lemma track_reload_moves:
  forall env nb rl ml (e: eqs),
  exists e',
     track_moves env (reload_moves nb rl ml) e = Some e'
  /\ forall q, EqSet.In q e' ->
          (EqSet.In q e /\ forall r m, In (r, Some m) (combine rl ml) -> eloc q <> R m)
       \/ (exists q0 r m, EqSet.In q0 e /\ In (r, Some m) (combine rl ml)
                       /\ eloc q0 = R m
                       /\ q = Eq (ekind q0) (ereg q0) (slot_of nb r)).
Proof.
  induction rl as [ | r rl IH]; intros ml e.
  - exists e; split; [reflexivity | ]. intros q IN. left; split; [exact IN | ].
    intros r m X. elim X.
  - destruct ml as [ | [m | ] ml].
    + exists e; split; [reflexivity | ]. intros q IN. left; split; [exact IN | ].
      intros r0 m X. elim X.
    + change (reload_moves nb (r :: rl) (Some m :: ml))
        with (MV (slot_of nb r) (R m) :: reload_moves nb rl ml).
      rewrite track_moves_cons.
      destruct (IH ml e) as (e1 & A & B). rewrite A.
      destruct (track_reload env nb r m e1) as (e' & C & D).
      exists e'; split; auto. intros q IN. apply D in IN.
      destruct IN as [[IN NE] | (q1 & IN & LOC & EQ)].
      * destruct (B q IN) as [[IN0 NE0] | (q0 & r0 & m0 & IN0 & P & LOC0 & EQ0)].
        -- left; split; auto. intros r0 m0 [X | X]. inv X; auto. eauto.
        -- right. exists q0, r0, m0. simpl; auto.
      * destruct (B q1 IN) as [[IN0 NE0] | (q0 & r0 & m0 & IN0 & P & LOC0 & EQ0)].
        -- right. exists q1, r, m. simpl; auto.
        -- subst q1. simpl in LOC. elim (slot_of_not_reg _ _ _ LOC).
    + change (reload_moves nb (r :: rl) (None :: ml)) with (reload_moves nb rl ml).
      destruct (IH ml e) as (e1 & A & B).
      exists e1; split; auto. intros q IN.
      destruct (B q IN) as [[IN0 NE0] | (q0 & r0 & m0 & IN0 & P & LOC0 & EQ0)].
      * left; split; auto. intros r0 m0 [X | X]. discriminate. eauto.
      * right. exists q0, r0, m0. simpl; auto.
Qed.

(** The registers of [regs_of ml] and the pairs of the reloads. *)

Remark in_combine_regs_of:
  forall (rl: list reg) ml r m,
  In (r, Some m) (combine rl ml) -> In (r, m) (combine rl (regs_of ml)).
Proof.
  induction rl as [ | r1 rl IH]; destruct ml as [ | o ml]; simpl; intros r m H;
  try contradiction.
  destruct H as [E | IN].
  - inv E. auto.
  - right. apply IH; auto.
Qed.

Remark in_combine_regs_of_inv:
  forall (rl: list reg) ml r m,
  (forall o, In o ml -> o <> None) ->
  In (r, m) (combine rl (regs_of ml)) -> In (r, Some m) (combine rl ml).
Proof.
  induction rl as [ | r1 rl IH]; destruct ml as [ | o ml]; simpl; intros r m SOME H;
  try contradiction.
  destruct H as [E | IN].
  - left. destruct o as [m1 | ].
    + inv E. auto.
    + elim (SOME None); auto.
  - right. apply IH; auto.
Qed.

Remark in_combine_fun:
  forall (A B: Type) (l1: list A) (l2: list B) a1 a2 b,
  list_norepet l2 ->
  In (a1, b) (combine l1 l2) -> In (a2, b) (combine l1 l2) -> a1 = a2.
Proof.
  induction l1 as [ | x l1 IH]; destruct l2 as [ | y l2]; simpl; intros a1 a2 b NOREP H1 H2;
  try contradiction.
  inv NOREP. destruct H1 as [E1 | I1]; destruct H2 as [E2 | I2].
  - congruence.
  - inv E1. elim H3. eapply in_combine_r; eauto.
  - inv E2. elim H3. eapply in_combine_r; eauto.
  - eauto.
Qed.

Lemma regs_of_length:
  forall ml, length (regs_of ml) = length ml.
Proof.
  intros. unfold regs_of. apply map_length.
Qed.

(** The reloads of the arguments [args] of an instruction into the
  machine registers [regs_of ml], after the equations between the
  arguments and these registers were added to a set whose other
  equations satisfy a predicate [P]: when every argument has a
  register, when the registers are pairwise different and when no
  equation that satisfies [P] is on one of them, an equation of the
  set before the reloads satisfies [P] or is between an argument and
  its slot. *)

Lemma track_reloads_args:
  forall env nb args ml (P: equation -> Prop) (e1: eqs),
  (forall q, EqSet.In q e1 ->
     P q \/ exists r m, In (r, m) (combine args (regs_of ml)) /\ q = Eq Full r (R m)) ->
  (forall o, In o ml -> o <> None) ->
  list_norepet (regs_of ml) ->
  (forall q m, P q -> In m (regs_of ml) -> eloc q <> R m) ->
  exists e2,
     track_moves env (reload_moves nb args ml) e1 = Some e2
  /\ forall q, EqSet.In q e2 ->
       P q \/ exists a, In a args /\ q = Eq Full a (slot_of nb a).
Proof.
  intros env nb args ml P e1 BOUND SOME NOREP NOREG.
  destruct (track_reload_moves env nb args ml e1) as (e2 & A & B).
  exists e2; split; auto. intros q IN.
  destruct (B q IN) as [[IN1 NE] | (q0 & r & m & IN1 & PAIR & LOC & EQ)].
  - destruct (BOUND q IN1) as [C | (r & m & C & D)]; auto.
    elim (NE r m). apply in_combine_regs_of_inv; auto. subst q; auto.
  - assert (PAIR': In (r, m) (combine args (regs_of ml))) by (apply in_combine_regs_of; auto).
    destruct (BOUND q0 IN1) as [C | (r0 & m0 & C & D)].
    + elim (NOREG q0 m C); auto. eapply in_combine_r; eauto.
    + subst q0. simpl in LOC. assert (m0 = m) by congruence. subst m0.
      assert (r0 = r) by (eapply in_combine_fun; eauto). subst r0.
      right. exists r; split. eapply in_combine_l; eauto. exact EQ.
Qed.

(** * From [e_slots] to a subset of [e_slots] *)

(** A block that reloads one pseudo-register [a] into a register [m]
  and executes an instruction that uses [m]: the equation between [a]
  and [m] is added to a set of equations between pseudo-registers and
  their slots, and the reload gives back a subset of [e_slots f]. *)

Lemma e_slots_use_one:
  forall env f a m (e: eqs),
  numbered (number_regs (regs_of_function f)) a ->
  (forall q, EqSet.In q e -> slot_equation (number_regs (regs_of_function f)) q) ->
  exists e',
     track_moves env (MV (slot_of (number_regs (regs_of_function f)) a) (R m) :: nil)
                 (add_equation (Eq Full a (R m)) e) = Some e'
  /\ EqSet.Subset e' (e_slots f).
Proof.
  intros env f a m e NA SLOTS.
  set (nb := number_regs (regs_of_function f)) in *.
  destruct (track_reload env nb a m (add_equation (Eq Full a (R m)) e)) as (e' & T & IN').
  exists e'; split; [exact T | ].
  apply subset_e_slots. fold nb. intros q IN. apply IN' in IN.
  destruct IN as [[IN NE] | (q0 & IN & LOC & EQ)].
  - apply in_add_equation in IN. destruct IN as [E | IN].
    + subst q. elim NE; reflexivity.
    + apply SLOTS; exact IN.
  - apply in_add_equation in IN. destruct IN as [E | IN].
    + subst q0. subst q. apply slot_equation_intro; exact NA.
    + elim (slot_equation_not_reg _ _ _ (SLOTS q0 IN) LOC).
Qed.

(** A block that reloads the arguments [args] of its instruction into
  the registers [regs_of ml] and executes an instruction that uses
  these registers: the equations between the arguments and the
  registers are added to [e_slots f], and the reloads give back a
  subset of [e_slots f].  The arguments have numbers, every argument
  has a register, and the registers are pairwise different. *)

Lemma e_slots_use:
  forall env f args ml,
  (forall a, In a args -> numbered (number_regs (regs_of_function f)) a) ->
  length ml = length args ->
  (forall o, In o ml -> o <> None) ->
  list_norepet (regs_of ml) ->
  exists e1 e2,
     add_equations args (regs_of ml) (e_slots f) = Some e1
  /\ track_moves env (reload_moves (number_regs (regs_of_function f)) args ml) e1 = Some e2
  /\ EqSet.Subset e2 (e_slots f).
Proof.
  intros env f args ml NARGS LEN SOME NOREP.
  set (nb := number_regs (regs_of_function f)) in *.
  destruct (add_equations_charact args (regs_of ml) (e_slots f)) as (e1 & T1 & IN1).
  { rewrite regs_of_length. auto. }
  destruct (track_reloads_args env nb args ml (slot_equation nb) e1) as (e2 & T2 & IN2).
  { intros q IN. apply IN1 in IN. destruct IN as [A | A]; auto.
    left. apply in_e_slots; auto. }
  { exact SOME. }
  { exact NOREP. }
  { intros q m A B. eapply slot_equation_not_reg; eauto. }
  exists e1, e2. split; [exact T1 | split; [exact T2 | ]].
  apply subset_e_slots. fold nb. intros q IN.
  destruct (IN2 q IN) as [A | (a & A & B)]; auto.
  subst q. apply slot_equation_intro; auto.
Qed.

(** A block that reloads the arguments [args] of its instruction into
  the registers [regs_of ml], executes an instruction that uses these
  registers, defines the register [mres] and destroys the registers
  [undefs], and stores [mres] into the slot of the pseudo-register
  [res]: the store turns the equation of [res] into the equation
  between [res] and [mres], [transfer_use_def] removes this equation
  and adds the equations between the arguments and the registers, and
  the reloads give back a subset of [e_slots f]. *)

Lemma e_slots_use_def:
  forall env f args res ml mres undefs,
  numbered (number_regs (regs_of_function f)) res ->
  (forall a, In a args -> numbered (number_regs (regs_of_function f)) a) ->
  length ml = length args ->
  (forall o, In o ml -> o <> None) ->
  list_norepet (regs_of ml) ->
  exists e1 e2 e3,
     track_moves env (MV (R mres) (slot_of (number_regs (regs_of_function f)) res) :: nil)
                 (e_slots f) = Some e1
  /\ transfer_use_def args res (regs_of ml) mres undefs e1 = Some e2
  /\ track_moves env (reload_moves (number_regs (regs_of_function f)) args ml) e2 = Some e3
  /\ EqSet.Subset e3 (e_slots f).
Proof.
  intros env f args res ml mres undefs NRES NARGS LEN SOME NOREP.
  set (nb := number_regs (regs_of_function f)) in *.
  destruct (track_spill_slots env (regs_of_function f) mres res (e_slots f))
    as (e1 & T1 & IN1).
  { intros q IN. apply in_e_slots; auto. }
  { exact NRES. }
  fold nb in T1.
  assert (IN1': forall q, EqSet.In q e1 -> q <> Eq Full res (R mres) ->
                slot_equation nb q /\ ereg q <> res).
  { intros q IN NE. destruct (IN1 q IN) as [[A B] | A].
    - split; auto. apply in_e_slots; auto.
    - contradiction. }
  destruct (transfer_use_def_charact args res (regs_of ml) mres undefs e1)
    as (e2 & T2 & IN2).
  { rewrite regs_of_length. auto. }
  { intros q IN NE. destruct (IN1' q IN NE) as [A B]. split; auto.
    apply diff_reg_charact. eapply slot_equation_not_reg; eauto. }
  { intros m q INM IN NE. destruct (IN1' q IN NE) as [A B].
    apply diff_reg_charact. eapply slot_equation_not_reg; eauto. }
  destruct (track_reloads_args env nb args ml (slot_equation nb) e2) as (e3 & T3 & IN3).
  { intros q IN. apply IN2 in IN. destruct IN as [[A B] | A]; auto.
    left. apply (IN1' q A B). }
  { exact SOME. }
  { exact NOREP. }
  { intros q m A B. eapply slot_equation_not_reg; eauto. }
  exists e1, e2, e3. split; [exact T1 | split; [exact T2 | split; [exact T3 | ]]].
  apply subset_e_slots. fold nb. intros q IN.
  destruct (IN3 q IN) as [A | (a & A & B)]; auto.
  subst q. apply slot_equation_intro; auto.
Qed.
