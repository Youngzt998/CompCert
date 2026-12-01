(** Completeness of the pass [Allocation]: the moves of the arguments
  of a call in the register allocation computed in Coq. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Import Spillalloc Allocation Allocproof.
Require Import Allocationcomplete_validation.
Require Import Allocationcomplete_equations Allocationcomplete_slots.

(** The block of a call and the block of a tail call start with
  [Spillalloc.arg_moves], which moves every argument from its slot
  into its location of the calling convention: a reload into the
  register of an argument that is passed in a register; a reload into
  the register [tmp_of ty] and a store into the outgoing slot for an
  argument that is passed on the stack.  The reload of the address of
  the function into [callee_tmp] follows for an indirect call.

  This file gives the moves that the validator extracts from this
  part of a block, and it follows a set of equations backward through
  them.  The validator adds the equation of the address of the
  function and the equations between the arguments and their
  locations to a set of equations between pseudo-registers and their
  slots; the moves then give back a subset of [e_slots f].  The
  hypotheses on the locations of the arguments are those of the
  predicate [arg_locs_ok]; [Allocationcomplete_arglocs] proves that the
  locations of a signature in the two calling conventions satisfy
  it. *)

(** * The moves *)

Fixpoint arg_move_list (nb: PTree.t Z) (args: list reg) (locs: list (rpair loc))
                       {struct args} : moves :=
  match args, locs with
  | a :: args', One (R m) :: locs' =>
      MV (slot_of nb a) (R m) :: arg_move_list nb args' locs'
  | a :: args', One (S sl ofs ty) :: locs' =>
      MV (slot_of nb a) (R (tmp_of ty)) :: MV (R (tmp_of ty)) (S sl ofs ty)
      :: arg_move_list nb args' locs'
  | _, _ => nil
  end.

Definition callee_moves (nb: PTree.t Z) (ros: reg + ident) : moves :=
  match ros with
  | inl r => MV (slot_of nb r) (R callee_tmp) :: nil
  | inr id => nil
  end.

Lemma extract_moves_ext_arg_moves:
  forall nb args locs accu b,
  extract_moves_ext accu (arg_moves nb args locs ++ b) =
  extract_moves_ext (rev (arg_move_list nb args locs) ++ accu) b.
Proof.
  induction args as [ | a args IH]; intros; simpl; auto.
  destruct locs as [ | [[m | sl ofs ty] | l1 l2] locs]; simpl; auto.
  - rewrite IH. rewrite app_ass. auto.
  - rewrite IH. rewrite ! app_ass. auto.
Qed.

Lemma extract_moves_ext_callee:
  forall nb ros accu b,
  extract_moves_ext accu (fst (callee_of nb ros) ++ b) =
  extract_moves_ext (rev (callee_moves nb ros) ++ accu) b.
Proof.
  intros. destruct ros; reflexivity.
Qed.

(** The moves before the call instruction of a block. *)

Lemma extract_moves_ext_call_args:
  forall nb args locs ros b,
  (forall accu, extract_moves_ext accu b = (rev accu, b)) ->
  extract_moves_ext nil (arg_moves nb args locs ++ fst (callee_of nb ros) ++ b) =
  (arg_move_list nb args locs ++ callee_moves nb ros, b).
Proof.
  intros. rewrite extract_moves_ext_arg_moves, extract_moves_ext_callee, H.
  rewrite app_nil_r, rev_app_distr, ! rev_involutive. reflexivity.
Qed.

(** * The locations of the arguments *)

(** [arg_loc_ok l]: the location [l] is a machine register that is
  not one of the registers through which a block moves a value,
  [tmp_of ty] and [callee_tmp], and that is not [FP0], or it is an
  outgoing slot. *)

Definition arg_loc_ok (l: loc) : Prop :=
  match l with
  | R m => m <> R10 /\ m <> R11 /\ m <> X15 /\ m <> FP0
  | S sl ofs ty => sl = Outgoing
  end.

(** [arg_locs_ok locs]: the locations [locs] of the arguments of a
  call are single locations that satisfy [arg_loc_ok], and they are
  pairwise disjoint. *)

Inductive arg_locs_ok: list (rpair loc) -> Prop :=
  | arg_locs_ok_nil:
      arg_locs_ok nil
  | arg_locs_ok_cons: forall l locs,
      arg_loc_ok l ->
      (forall l', In (One l') locs -> Loc.diff l' l) ->
      arg_locs_ok locs ->
      arg_locs_ok (One l :: locs).

Lemma arg_locs_ok_inv:
  forall locs p,
  arg_locs_ok locs -> In p locs -> exists l, p = One l /\ arg_loc_ok l.
Proof.
  induction 1; intros IN.
  - elim IN.
  - destruct IN as [E | IN].
    + exists l; split; [symmetry; exact E | assumption].
    + apply IHarg_locs_ok; exact IN.
Qed.

Remark arg_loc_ok_not_tmp:
  forall l ty, arg_loc_ok l -> l <> R (tmp_of ty).
Proof.
  intros l ty OK E. subst l. destruct OK as (A & B & C & D).
  unfold tmp_of in *. destruct (is_float_type ty); congruence.
Qed.

Remark arg_loc_ok_not_callee_tmp:
  forall l, arg_loc_ok l -> l <> R callee_tmp.
Proof.
  intros l OK E. subst l. destruct OK as (A & B & C & D). apply B; reflexivity.
Qed.

Remark arg_loc_ok_not_FP0:
  forall l, arg_loc_ok l -> l <> R FP0.
Proof.
  intros l OK E. subst l. destruct OK as (A & B & C & D). apply D; reflexivity.
Qed.

Remark arg_loc_ok_diff_slot:
  forall l nb r, arg_loc_ok l -> Loc.diff l (slot_of nb r).
Proof.
  intros l nb r OK. unfold slot_of. destruct l as [m | sl ofs ty].
  - exact I.
  - red in OK. subst sl. unfold Loc.diff. left; congruence.
Qed.

(** A store into a stack slot destroys no register other than [FP0]. *)

Remark setstack_destroys:
  forall ty m, In m (destroyed_by_setstack ty) -> m = FP0.
Proof.
  intros ty m IN.
  assert (E: destroyed_by_setstack ty = FP0 :: nil \/ destroyed_by_setstack ty = nil)
    by (destruct ty; auto).
  destruct E as [E | E]; rewrite E in IN.
  - destruct IN as [A | A]; [symmetry; exact A | elim A].
  - elim IN.
Qed.

(** * The moves of the arguments, backward *)

(** The set [e1] holds equations that satisfy a predicate [P] and
  equations between the arguments and their locations.  When no
  equation that satisfies [P] is on a location that overlaps a
  location of the arguments, on a register [tmp_of ty] or on [FP0],
  and when the type of an argument that is passed on the stack is a
  subtype of the type of its slot, the moves are tracked from [e1],
  and an equation of the set before the moves satisfies [P] or is
  between an argument and its slot. *)

Lemma track_arg_moves:
  forall env nb args locs (P: equation -> Prop) (e1: eqs),
  arg_locs_ok locs ->
  (forall a sl ofs ty, In (a, One (S sl ofs ty)) (combine args locs) ->
     subtype (env a) ty = true) ->
  (forall q, P q ->
        (forall l, In (One l) locs -> Loc.diff l (eloc q))
     /\ (forall ty, eloc q <> R (tmp_of ty))
     /\ eloc q <> R FP0) ->
  (forall q, EqSet.In q e1 ->
     P q \/ exists a l, In (a, One l) (combine args locs) /\ q = Eq Full a l) ->
  exists e2,
     track_moves env (arg_move_list nb args locs) e1 = Some e2
  /\ forall q, EqSet.In q e2 ->
       P q \/ exists a, In a args /\ q = Eq Full a (slot_of nb a).
Proof.
  induction args as [ | a1 args IH]; intros locs P e1 OK TY PROP BOUND.
  - exists e1; split; [reflexivity | ]. intros q IN.
    destruct (BOUND q IN) as [A | (a & l & A & B)]; [left; exact A | elim A].
  - destruct locs as [ | p1 locs].
    + exists e1; split; [reflexivity | ]. intros q IN.
      destruct (BOUND q IN) as [A | (a & l & A & B)]; [left; exact A | elim A].
    + inversion OK as [ | l1 locs' LOC1 DISJ OK' E]; subst.
      (* The moves of the other arguments. *)
      set (P' := fun q => P q \/ q = Eq Full a1 l1).
      destruct (IH locs P' e1) as (e' & T' & IN').
      { exact OK'. }
      { intros a sl ofs ty IN. apply (TY a sl ofs ty). right; exact IN. }
      { intros q [A | A].
        - destruct (PROP q A) as (B & C & D). split; [ | split; [exact C | exact D]].
          intros l IN. apply B. right; exact IN.
        - subst q. simpl. split; [ | split].
          + intros l IN. apply DISJ; exact IN.
          + intros ty. apply arg_loc_ok_not_tmp; exact LOC1.
          + apply arg_loc_ok_not_FP0; exact LOC1. }
      { intros q IN. destruct (BOUND q IN) as [A | (a & l & [A | A] & B)].
        - left; left; exact A.
        - inv A. left; right; reflexivity.
        - right. exists a, l; split; [exact A | exact B]. }
      assert (IN'': forall q, EqSet.In q e' ->
                P q \/ q = Eq Full a1 l1
                \/ exists a, In a args /\ q = Eq Full a (slot_of nb a)).
      { intros q IN. destruct (IN' q IN) as [[A | A] | A]; auto. }
      (* The moves of the first argument. *)
      destruct l1 as [m | sl ofs ty].
      * change (arg_move_list nb (a1 :: args) (One (R m) :: locs))
          with (MV (slot_of nb a1) (R m) :: arg_move_list nb args locs).
        rewrite track_moves_cons, T'.
        destruct (track_reload env nb a1 m e') as (e2 & T2 & IN2).
        exists e2; split; [exact T2 | ]. intros q IN. apply IN2 in IN.
        destruct IN as [[IN NE] | (q0 & IN & LOC & EQ)].
        -- destruct (IN'' q IN) as [A | [A | (a & A & B)]].
           ++ left; exact A.
           ++ subst q. elim NE; reflexivity.
           ++ right. exists a; split; [right; exact A | exact B].
        -- destruct (IN'' q0 IN) as [A | [A | (a & A & B)]].
           ++ destruct (PROP q0 A) as (B & C & D).
              assert (X: Loc.diff (R m) (eloc q0)) by (apply B; left; reflexivity).
              rewrite LOC in X. elim (Loc.same_not_diff _ X).
           ++ subst q0. right. exists a1; split; [left; reflexivity | exact EQ].
           ++ subst q0. simpl in LOC. elim (slot_of_not_reg _ _ _ LOC).
      * red in LOC1. subst sl.
        change (arg_move_list nb (a1 :: args) (One (S Outgoing ofs ty) :: locs))
          with (MV (slot_of nb a1) (R (tmp_of ty))
                :: MV (R (tmp_of ty)) (S Outgoing ofs ty)
                :: arg_move_list nb args locs).
        rewrite track_moves_cons.
        rewrite (track_moves_cons env (MV (R (tmp_of ty)) (S Outgoing ofs ty))), T'.
        destruct (track_move_charact env (R (tmp_of ty)) (S Outgoing ofs ty) e')
          as (e2 & T2 & IN2).
        -- intros m0 q INM NE IN. apply setstack_destroys in INM. subst m0.
           apply diff_reg_charact.
           destruct (IN'' q IN) as [A | [A | (a & A & B)]].
           ++ apply (PROP q A).
           ++ subst q; simpl; congruence.
           ++ subst q; simpl. apply slot_of_not_reg.
        -- apply well_typed_move_intro. intros q IN ND.
           destruct (IN'' q IN) as [A | [A | (a & A & B)]].
           ++ elim ND. apply (PROP q A). left; reflexivity.
           ++ subst q. simpl. apply (TY a1 Outgoing ofs ty). left; reflexivity.
           ++ subst q. elim ND. simpl. unfold slot_of, Loc.diff. left; congruence.
        -- intros q IN.
           destruct (IN'' q IN) as [A | [A | (a & A & B)]].
           ++ left. apply (PROP q A). left; reflexivity.
           ++ right. subst q; reflexivity.
           ++ left. subst q. simpl. unfold slot_of, Loc.diff. left; congruence.
        -- rewrite T2.
           assert (BOUND2: forall q, EqSet.In q e2 ->
                     P q \/ q = Eq Full a1 (R (tmp_of ty))
                     \/ exists a, In a args /\ q = Eq Full a (slot_of nb a)).
           { intros q2 X. apply IN2 in X. destruct X as [[X D] | (q0 & X & LOC & EQ)].
             - destruct (IN'' q2 X) as [A | [A | A]]; auto.
               subst q2. elim (Loc.same_not_diff (S Outgoing ofs ty) D).
             - destruct (IN'' q0 X) as [A | [A | (a & A & B)]].
               + destruct (PROP q0 A) as (B & C & D0).
                 assert (Y: Loc.diff (S Outgoing ofs ty) (eloc q0)) by (apply B; left; reflexivity).
                 rewrite LOC in Y. elim (Loc.same_not_diff _ Y).
               + subst q0. right; left. exact EQ.
               + subst q0. simpl in LOC. unfold slot_of in LOC. discriminate. }
           destruct (track_reload env nb a1 (tmp_of ty) e2) as (e3 & T3 & IN3).
           exists e3; split; [exact T3 | ]. intros q IN. apply IN3 in IN.
           destruct IN as [[IN NE] | (q0 & IN & LOC & EQ)].
           ++ destruct (BOUND2 q IN) as [A | [A | (a & A & B)]].
              ** left; exact A.
              ** subst q. elim NE; reflexivity.
              ** right. exists a; split; [right; exact A | exact B].
           ++ destruct (BOUND2 q0 IN) as [A | [A | (a & A & B)]].
              ** destruct (PROP q0 A) as (B & C & D). elim (C ty). exact LOC.
              ** subst q0. right. exists a1; split; [left; reflexivity | exact EQ].
              ** subst q0. simpl in LOC. elim (slot_of_not_reg _ _ _ LOC).
Qed.

(** * From a set of equations on slots to a subset of [e_slots] *)

(** The part of the transfer function of a call or of a tail call
  that precedes the call instruction, from a set [e] of equations
  between pseudo-registers and their slots: the equation of the
  address of the function and the equations of the arguments are
  added, and the moves give back a subset of [e_slots f].  The
  arguments and the pseudo-register of the address have numbers. *)

Lemma e_slots_call_args:
  forall env f ros args tyl locs (e: eqs),
  (forall q, EqSet.In q e -> slot_equation (number_regs (regs_of_function f)) q) ->
  (forall a, In a args -> numbered (number_regs (regs_of_function f)) a) ->
  match ros with
  | inl r => numbered (number_regs (regs_of_function f)) r
  | inr id => True
  end ->
  length args = length tyl -> length args = length locs ->
  arg_locs_ok locs ->
  (forall a sl ofs ty, In (a, One (S sl ofs ty)) (combine args locs) ->
     subtype (env a) ty = true) ->
  exists e1 e2 e3,
     add_equation_ros ros (snd (callee_of (number_regs (regs_of_function f)) ros)) e = Some e1
  /\ add_equations_args args tyl locs e1 = Some e2
  /\ track_moves env (arg_move_list (number_regs (regs_of_function f)) args locs
                      ++ callee_moves (number_regs (regs_of_function f)) ros) e2 = Some e3
  /\ EqSet.Subset e3 (e_slots f).
Proof.
  intros env f ros args tyl locs e SLOTS NARGS NROS LEN1 LEN2 OK TY.
  set (nb := number_regs (regs_of_function f)) in *.
  (* The equation of the address of the function. *)
  assert (ROS: exists e1,
               add_equation_ros ros (snd (callee_of nb ros)) e = Some e1
            /\ forall q, EqSet.In q e1 ->
                 slot_equation nb q
                 \/ (exists r, ros = inl r /\ q = Eq Full r (R callee_tmp))).
  { destruct ros as [r | id].
    - exists (add_equation (Eq Full r (R callee_tmp)) e); split; [reflexivity | ].
      intros q IN. apply in_add_equation in IN. destruct IN as [A | A].
      + right. exists r; split; [reflexivity | exact A].
      + left. apply SLOTS; exact A.
    - exists e; split.
      + simpl. destruct (ident_eq id id); [reflexivity | congruence].
      + intros q IN. left. apply SLOTS; exact IN. }
  destruct ROS as (e1 & T1 & IN1).
  (* The equations of the arguments. *)
  destruct (add_equations_args_charact args tyl locs e1 LEN1 LEN2) as (e2 & T2 & IN2).
  { intros p IN. destruct (arg_locs_ok_inv locs p OK IN) as (l & A & B). exists l; exact A. }
  (* The reload of the address of the function. *)
  assert (CALLEE: exists e3,
               track_moves env (callee_moves nb ros) e2 = Some e3
            /\ forall q, EqSet.In q e3 ->
                 slot_equation nb q
                 \/ exists a l, In (a, One l) (combine args locs) /\ q = Eq Full a l).
  { destruct ros as [r | id].
    - destruct (track_reload env nb r callee_tmp e2) as (e3 & T3 & IN3).
      exists e3; split; [exact T3 | ]. intros q IN. apply IN3 in IN.
      destruct IN as [[IN NE] | (q0 & IN & LOC & EQ)].
      + apply IN2 in IN. destruct IN as [IN | IN]; [ | right; exact IN].
        destruct (IN1 q IN) as [A | (r' & A & B)]; [left; exact A | ].
        subst q. elim NE; reflexivity.
      + apply IN2 in IN. destruct IN as [IN | (a & l & A & B)].
        * destruct (IN1 q0 IN) as [A | (r' & A & B)].
          -- elim (slot_equation_not_reg _ _ _ A LOC).
          -- inv A. left. apply slot_equation_intro. exact NROS.
        * subst q0. simpl in LOC. subst l.
          destruct (arg_locs_ok_inv locs (One (R callee_tmp)) OK) as (l & C & D).
          { eapply in_combine_r; eauto. }
          inv C. elim (arg_loc_ok_not_callee_tmp _ D). reflexivity.
    - exists e2; split; [reflexivity | ]. intros q IN. apply IN2 in IN.
      destruct IN as [IN | IN]; [ | right; exact IN].
      destruct (IN1 q IN) as [A | (r' & A & B)]; [left; exact A | discriminate]. }
  destruct CALLEE as (e3 & T3 & IN3).
  (* The moves of the arguments. *)
  destruct (track_arg_moves env nb args locs (slot_equation nb) e3) as (e4 & T4 & IN4).
  { exact OK. }
  { exact TY. }
  { intros q A. destruct (slot_equation_inv _ _ A) as (B & C & D). rewrite D.
    split; [ | split].
    - intros l IN. destruct (arg_locs_ok_inv locs (One l) OK IN) as (l' & E & F).
      inv E. apply arg_loc_ok_diff_slot; exact F.
    - intros ty. apply slot_of_not_reg.
    - apply slot_of_not_reg. }
  { exact IN3. }
  exists e1, e2, e4. split; [exact T1 | split; [exact T2 | split]].
  - rewrite track_moves_app, T3. exact T4.
  - apply subset_e_slots. fold nb. intros q IN.
    destruct (IN4 q IN) as [A | (a & A & B)]; [exact A | ].
    subst q. apply slot_equation_intro. apply NARGS; exact A.
Qed.
