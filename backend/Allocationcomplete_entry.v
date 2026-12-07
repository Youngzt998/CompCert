(** Completeness of the pass [Allocation]: the entry block is
  validated. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Tailcallcomplete.
Require Import Spillalloc Allocation Allocproof.
Require Import Allocationcomplete_validation.
Require Import Allocationcomplete_equations Allocationcomplete_slots.
Require Import Allocationcomplete_paramlocs.

(** The entry block of the LTL function that
  [Spillalloc.transf_function] computes moves every parameter from
  its location in the calling convention into its slot, and branches
  to the entry point of the RTL function.  A parameter that is passed
  in a machine register is stored from this register.  A parameter
  that is passed on the stack is loaded into the register
  [param_tmp], which is stored.

  The validator extracts these moves and tracks them from the last
  one to the first one, from a set of equations between
  pseudo-registers and their slots.  The moves of a parameter turn
  the equation between the parameter and its slot into the equation
  between the parameter and its location in the calling convention.
  The set before the moves therefore holds, for a parameter, no other
  equation than the one with its location, which is the test
  [compat_entry], and it holds no equation on a register that the
  entry of a function destroys. *)

(** * The moves of the entry block *)

(** The moves of [param_moves nb params locs]. *)

Fixpoint param_move_list (nb: PTree.t Z) (params: list reg) (locs: list (rpair loc))
                         {struct params} : moves :=
  match params, locs with
  | p :: params', One (R m) :: locs' =>
      MV (R m) (slot_of nb p) :: param_move_list nb params' locs'
  | p :: params', One (S sl ofs ty) :: locs' =>
      MV (S sl ofs ty) (R (param_tmp ty)) :: MV (R (param_tmp ty)) (slot_of nb p)
      :: param_move_list nb params' locs'
  | _, _ => nil
  end.

Lemma extract_moves_ext_param_moves:
  forall nb params locs accu b,
  extract_moves_ext accu (param_moves nb params locs ++ b) =
  extract_moves_ext (rev (param_move_list nb params locs) ++ accu) b.
Proof.
  induction params as [ | p params IH]; intros; simpl; auto.
  destruct locs as [ | [[m | sl ofs ty] | hi lo] locs]; simpl; auto.
  - rewrite IH. rewrite app_ass. auto.
  - rewrite IH. rewrite ! app_ass. auto.
Qed.

(** The moves before an instruction that is not a move. *)

Lemma extract_moves_ext_param_moves_stop:
  forall nb params locs b,
  (forall accu, extract_moves_ext accu b = (rev accu, b)) ->
  extract_moves_ext nil (param_moves nb params locs ++ b) = (param_move_list nb params locs, b).
Proof.
  intros. rewrite extract_moves_ext_param_moves, H, app_nil_r, rev_involutive. auto.
Qed.

(** * The registers of the entry block *)

(** The location of a parameter does not overlap the slot of a
  pseudo-register, and it is not such a slot. *)

Remark param_loc_slot_like:
  forall l, param_loc l -> slot_like l.
Proof.
  intros l. destruct l as [m | sl ofs ty]; simpl; auto.
  destruct sl; simpl; auto. contradiction.
Qed.

Remark param_loc_not_slot:
  forall nb r, ~ param_loc (slot_of nb r).
Proof.
  intros nb r H. exact H.
Qed.

(** The register through which a parameter goes from the stack into
  its slot, the register that the load of an incoming slot destroys
  and the registers that the entry of a function destroys pass no
  argument. *)

Remark param_tmp_not_arg:
  forall ty, ~ In (param_tmp ty) arg_regs.
Proof.
  intros ty. unfold param_tmp, arg_regs. destruct (is_float_type ty); simpl; intuition congruence.
Qed.

Local Transparent destroyed_at_function_entry temp_for_parent_frame.

Remark destroyed_by_getstack_not_arg:
  forall sl m, In m (destroyed_by_getstack sl) -> ~ In m arg_regs.
Proof.
  intros sl m. unfold destroyed_by_getstack, temp_for_parent_frame, arg_regs.
  destruct sl; simpl; intuition congruence.
Qed.

Remark destroyed_at_function_entry_not_arg:
  forall m, In m destroyed_at_function_entry -> ~ In m arg_regs.
Proof.
  intros m. unfold destroyed_at_function_entry, arg_regs. simpl. intuition congruence.
Qed.

Local Opaque destroyed_at_function_entry temp_for_parent_frame.

(** * The equations before the moves of the entry block *)

(** [entry_equation nb ps q]: [ps] pairs parameters with their
  locations in the calling convention.  The equation [q] is between
  a pseudo-register that is no parameter of [ps] and its slot, or
  between a parameter of [ps] and its location. *)

Definition entry_equation (nb: PTree.t Z) (ps: list (reg * rpair loc)) (q: equation) : Prop :=
     (slot_equation nb q /\ ~ In (ereg q) (map fst ps))
  \/ (exists p l, In (p, One l) ps /\ q = Eq Full p l).

(** The store of the register [m] into the slot of the parameter [p]:
  the equation between [p] and its slot becomes the equation between
  [p] and [m]. *)

Lemma track_param_spill:
  forall env l ps p m (e: eqs),
  numbered (number_regs l) p ->
  (forall p' l', In (p', One l') ps -> param_loc l') ->
  (forall q, EqSet.In q e -> entry_equation (number_regs l) ps q) ->
  exists e',
     track_moves env (MV (R m) (slot_of (number_regs l) p) :: nil) e = Some e'
  /\ forall q, EqSet.In q e' -> entry_equation (number_regs l) ((p, One (R m)) :: ps) q.
Proof.
  intros env l ps p m e NUM LOCS EQS.
  destruct (track_spill env (number_regs l) m p e) as (e' & T & IN').
  { intros q IN. destruct (EQS q IN) as [[A B] | (p' & l' & A & B)].
    - eapply slot_equation_like; eauto.
    - subst q. simpl. apply param_loc_slot_like. eauto. }
  exists e'; split; [exact T | ].
  intros q IN. apply IN' in IN. destruct IN as [[IN NE] | (q0 & IN & LOC & EQ)].
  - destruct (EQS q IN) as [[A B] | (p' & l' & A & B)].
    + left; split; [exact A | ]. simpl. intros [E | IN1]; [ | contradiction].
      elim NE. destruct (slot_equation_inv _ _ A) as (C & D & F). rewrite F. congruence.
    + right. exists p', l'; split; [right; exact A | exact B].
  - destruct (EQS q0 IN) as [[A B] | (p' & l' & A & B)].
    + right. exists p, (R m); split; [left; reflexivity | ].
      rewrite (slot_equation_same_slot l q0 p A NUM LOC) in EQ. exact EQ.
    + subst q0. simpl in LOC. elim (param_loc_not_slot (number_regs l) p).
      rewrite <- LOC. eauto.
Qed.

(** The load of the incoming slot of the parameter [p] into the
  register [param_tmp] and the store of this register into the slot
  of [p]: the equation between [p] and its slot becomes the equation
  between [p] and the incoming slot. *)

Lemma track_param_load:
  forall env l ps p sl ofs ty (e: eqs),
  numbered (number_regs l) p ->
  (forall p' l', In (p', One l') ps -> param_loc l') ->
  (forall q, EqSet.In q e -> entry_equation (number_regs l) ps q) ->
  exists e',
     track_moves env (MV (S sl ofs ty) (R (param_tmp ty))
                      :: MV (R (param_tmp ty)) (slot_of (number_regs l) p) :: nil) e = Some e'
  /\ forall q, EqSet.In q e' ->
       entry_equation (number_regs l) ((p, One (S sl ofs ty)) :: ps) q.
Proof.
  intros env l ps p sl ofs ty e NUM LOCS EQS.
  destruct (track_param_spill env l ps p (param_tmp ty) e NUM LOCS EQS) as (e1 & T1 & IN1).
  destruct (track_move_charact env (S sl ofs ty) (R (param_tmp ty)) e1) as (e' & T' & IN').
  { intros m q INM NE IN. apply diff_reg_charact.
    assert (NA: ~ In m arg_regs) by (exact (destroyed_by_getstack_not_arg sl m INM)).
    destruct (IN1 q IN) as [[A B] | (p' & l' & [A | A] & B)].
    - eapply slot_equation_not_reg; eauto.
    - assert (l' = R (param_tmp ty)) by congruence. subst q l'. simpl. congruence.
    - subst q. simpl. intro E. generalize (LOCS _ _ A). rewrite E. exact NA. }
  { apply well_typed_move_reg. }
  { intros q IN. apply diff_reg_or_eq. }
  exists e'; split.
  { rewrite track_moves_cons, T1. exact T'. }
  intros q IN. apply IN' in IN. destruct IN as [[IN D] | (q0 & IN & LOC & EQ)].
  - apply diff_reg_charact in D.
    destruct (IN1 q IN) as [[A B] | (p' & l' & [A | A] & B)].
    + left; split; [exact A | exact B].
    + assert (l' = R (param_tmp ty)) by congruence. subst q l'. elim D; reflexivity.
    + right. exists p', l'; split; [right; exact A | exact B].
  - destruct (IN1 q0 IN) as [[A B] | (p' & l' & [A | A] & B)].
    + elim (slot_equation_not_reg _ _ _ A LOC).
    + assert (p' = p) by congruence. subst q0 p'.
      right. exists p, (S sl ofs ty); split; [left; reflexivity | exact EQ].
    + subst q0. simpl in LOC. elim (param_tmp_not_arg ty).
      generalize (LOCS _ _ A). rewrite LOC. auto.
Qed.

(** The moves of the entry block are tracked from every set of
  equations between pseudo-registers and their slots, when the
  parameters have numbers and when their locations are those of a
  calling convention: an equation of the set before the moves is
  between a pseudo-register that is no parameter and its slot, or
  between a parameter and its location. *)

Lemma track_param_moves:
  forall env l params locs (e: eqs),
  length params = length locs ->
  (forall p, In p params -> numbered (number_regs l) p) ->
  (forall x, In x locs -> exists l', x = One l' /\ param_loc l') ->
  (forall q, EqSet.In q e -> slot_equation (number_regs l) q) ->
  exists e',
     track_moves env (param_move_list (number_regs l) params locs) e = Some e'
  /\ forall q, EqSet.In q e' -> entry_equation (number_regs l) (combine params locs) q.
Proof.
  induction params as [ | p params IH]; intros locs e LEN NUM LOCS EQS;
  destruct locs as [ | x locs]; try discriminate.
  - exists e; split; [reflexivity | ]. intros q IN. left; split; auto.
  - destruct (IH locs e) as (e1 & T1 & IN1).
    { simpl in LEN. congruence. }
    { intros; apply NUM; right; auto. }
    { intros; apply LOCS; right; auto. }
    { exact EQS. }
    assert (LOCS1: forall p' l', In (p', One l') (combine params locs) -> param_loc l').
    { intros p' l' IN. destruct (LOCS (One l')) as (l2 & A & B).
      - right. eapply in_combine_r; eauto.
      - inv A. exact B. }
    assert (NUMP: numbered (number_regs l) p) by (apply NUM; left; reflexivity).
    destruct (LOCS x) as (l0 & E & PL). left; reflexivity. subst x.
    destruct l0 as [m | sl ofs ty].
    + change (param_move_list (number_regs l) (p :: params) (One (R m) :: locs))
        with (MV (R m) (slot_of (number_regs l) p)
              :: param_move_list (number_regs l) params locs).
      rewrite track_moves_cons, T1.
      change (combine (p :: params) (One (R m) :: locs))
        with ((p, One (R m)) :: combine params locs).
      apply track_param_spill; auto.
    + change (param_move_list (number_regs l) (p :: params) (One (S sl ofs ty) :: locs))
        with ((MV (S sl ofs ty) (R (param_tmp ty))
               :: MV (R (param_tmp ty)) (slot_of (number_regs l) p) :: nil)
              ++ param_move_list (number_regs l) params locs).
      rewrite track_moves_app, T1.
      change (combine (p :: params) (One (S sl ofs ty) :: locs))
        with ((p, One (S sl ofs ty)) :: combine params locs).
      apply track_param_load; auto.
Qed.

(** * The tests at the entry point *)

(** A parameter that occurs once is paired with one location. *)

Remark in_combine_fun_l:
  forall (A B: Type) (l1: list A) (l2: list B) a b1 b2,
  list_norepet l1 ->
  In (a, b1) (combine l1 l2) -> In (a, b2) (combine l1 l2) -> b1 = b2.
Proof.
  induction l1 as [ | x l1 IH]; destruct l2 as [ | y l2]; simpl; intros a b1 b2 NOREP H1 H2;
  try contradiction.
  inversion NOREP as [ | x' l' NOTIN NOREP']; subst x' l'.
  destruct H1 as [E1 | I1]; destruct H2 as [E2 | I2].
  - congruence.
  - inv E1. elim NOTIN. eapply in_combine_l; eauto.
  - inv E2. elim NOTIN. eapply in_combine_l; eauto.
  - eauto.
Qed.

(** [compat_entry params locs e] holds when no parameter is split in
  two locations and when every equation of [e] on a parameter is
  between this parameter and its location. *)

Lemma compat_entry_intro:
  forall params locs (e: eqs),
  length params = length locs ->
  (forall x, In x locs -> exists l, x = One l) ->
  (forall p l q, In (p, One l) (combine params locs) -> EqSet.In q e -> ereg q = p ->
     ekind q = Full /\ eloc q = l) ->
  compat_entry params locs e = true.
Proof.
  induction params as [ | p params IH]; intros locs e LEN ONE H;
  destruct locs as [ | x locs]; try discriminate.
  - reflexivity.
  - destruct (ONE x) as (l & E). left; reflexivity. subst x.
    change (compat_entry (p :: params) (One l :: locs) e)
      with (compat_left p l e && compat_entry params locs e).
    apply andb_true_intro; split.
    + apply compat_left_intro. intros q IN E. eapply H; eauto. left; reflexivity.
    + apply IH.
      * simpl in LEN. congruence.
      * intros; apply ONE; right; auto.
      * intros p' l' q IN INQ E. eapply H; eauto. right; exact IN.
Qed.

(** * The entry block is validated *)

Theorem entry_validated_holds:
  entry_validated.
Proof.
  intros f env e1 WFF WT SUB.
  set (l := regs_of_function f).
  set (params := RTL.fn_params f).
  set (locs := loc_parameters (RTL.fn_sig f)).
  set (tf := fst (Spillalloc.transf_function f env)).
  assert (LEN: length params = length locs).
  { unfold locs. rewrite loc_parameters_length. rewrite <- (wt_params _ _ WT).
    rewrite map_length. reflexivity. }
  assert (NUM: forall p, In p params -> numbered (number_regs l) p).
  { intros p IN. apply params_numbered; exact IN. }
  assert (LOCS: forall x, In x locs -> exists l', x = One l' /\ param_loc l').
  { intros x IN. exact (loc_parameters_charact (RTL.fn_sig f) x IN). }
  (* The moves of the entry block. *)
  assert (PAIR: pair_entrypoints f tf = Some (param_move_list (number_regs l) params locs)).
  { unfold pair_entrypoints.
    change (LTL.fn_entrypoint tf) with (Pos.succ (max_pc_function f)).
    change (LTL.fn_code tf)
      with (PTree.set (Pos.succ (max_pc_function f))
              (param_moves (number_regs l) params locs ++ Lbranch (RTL.fn_entrypoint f) :: nil)
              (PTree.map1 (transf_instr env (number_regs l) (RTL.fn_sig f)) (RTL.fn_code f))).
    rewrite PTree.gss.
    rewrite extract_moves_ext_param_moves_stop by (intros; reflexivity).
    cbv beta iota. rewrite check_succ_branch. reflexivity. }
  (* The equations before the moves. *)
  destruct (track_param_moves env l params locs e1 LEN NUM LOCS) as (e2 & T & IN2).
  { intros q IN. apply in_e_slots. apply SUB. exact IN. }
  (* The equations on the parameters. *)
  assert (COMPAT: compat_entry params locs e2 = true).
  { apply compat_entry_intro.
    - exact LEN.
    - intros x IN. destruct (LOCS x IN) as (l' & A & B). exists l'; exact A.
    - intros p l0 q INP INQ E.
      destruct (IN2 q INQ) as [[A B] | (p' & l' & A & B)].
      + elim B. rewrite E. change p with (fst (p, One l0)). apply in_map. exact INP.
      + subst q. simpl in E. subst p'. simpl.
        assert (EQ: One l' = One l0).
        { eapply in_combine_fun_l; eauto. exact (wt_norepet _ _ WT). }
        split; congruence. }
  (* The registers that the entry of the function destroys. *)
  assert (UNDEF: can_undef destroyed_at_function_entry e2 = true).
  { apply can_undef_charact. intros m q INM INQ. apply diff_reg_charact.
    destruct (IN2 q INQ) as [[A B] | (p' & l' & A & B)].
    - eapply slot_equation_not_reg; eauto.
    - subst q. simpl. intro E. subst l'.
      elim (destroyed_at_function_entry_not_arg m INM).
      destruct (LOCS (One (R m))) as (l2 & C & D).
      + eapply in_combine_r; eauto.
      + inv C. exact D. }
  unfold check_entrypoints_aux. rewrite PAIR, T.
  fold params. fold locs. rewrite COMPAT, UNDEF.
  change (LTL.fn_stacksize tf) with (RTL.fn_stacksize f).
  change (LTL.fn_sig tf) with (RTL.fn_sig f).
  rewrite zeq_true. rewrite dec_eq_true. reflexivity.
Qed.
