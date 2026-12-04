(** Limits of the back end on RTL: [Inlining] keeps the limits for the
  budgets from [RTLsize.size_budget] on.

  This file proves [RTLlimitscomplete.inlining_keeps_limits].  The
  pass returns, for each function, the function built with its
  environment if this function satisfies the clause on the size at the
  budget [size_budget], and the function built with the empty
  environment otherwise ([Inliningspec.transf_function_inv]).
  - The clause on the size.  In the first case the clause holds at
    [size_budget], hence at every larger budget.  In the second case
    the function built has, at each node of the function transformed,
    an instruction of the same weight that names the same debug
    variable, and no other node: its size and the number of its debug
    variables are those of the function transformed.
  - The clause on the signatures.  In both cases the output is
    described by [Inliningcomplete_support.output_described]: it has
    the signature of the function transformed, and the instruction at
    each of its nodes is a move or stands for an instruction of an
    internal function of the program, of which it keeps the
    signature. *)

Require Import Coqlib Wfsimpl Maps Errors Integers.
Require Import AST Linking.
Require Import Op Registers RTL RTLtyping.
Require Import Completeness Completeness_transform.
Require Import Tailcallcomplete.
Require Import Inlining Inliningspec Inliningcomplete.
Require Import Inliningcomplete_support Inliningcomplete_described.
Require Import RTLlimits RTLlimitscomplete.

(** * The clause on the signatures *)

(** The instruction at a node of a copy has no signature, or it has the
  signature of the instruction copied. *)

Lemma tr_instr_sig_ok:
  forall fenv stk ctx pc i c i',
  tr_instr fenv stk ctx pc i c ->
  c!(spc ctx pc) = Some i' ->
  instr_sig_ok i -> instr_sig_ok i'.
Proof.
  intros fenv stk ctx pc i c i' TI A SIG.
  inv TI;
  repeat match goal with
  | H1: ?c0 ! ?n = Some ?x, H2: ?c0 ! ?n = Some ?y |- _ =>
      assert (x = y) by congruence; clear H2; subst
  end;
  simpl in *; auto.
  (* return, in a copy with a return point *)
  destruct rinfo as [rpc rreg]. destruct or; simpl; auto.
Qed.

(** A described function satisfies the clause on the signatures when
  the internal functions of the program do. *)

Lemma described_sigs:
  forall p env f F,
  (forall id g, In (id, Gfun (Internal g)) p.(prog_defs) -> wf_sigs g) ->
  wf_sigs f ->
  output_described p env f F ->
  wf_sigs F.
Proof.
  intros p env f F INT [SF _] (SIG & CTX0 & (N & ND)). split.
- rewrite SIG; auto.
- intros pc i A. generalize (ND pc i A); intros D.
  destruct D as [ctx h pc0 i0 i' CD LE A0 A' | pc0 a d n].
  + destruct (cd_internal _ _ _ _ _ CD) as [idh INH].
    destruct (INT idh h INH) as [_ SH].
    eapply tr_instr_sig_ok; eauto.
    eapply tr_funbody_instr; eauto. apply (cd_body _ _ _ _ _ CD).
  + exact I.
Qed.

(** * The clause on the size *)

(** What the clause on the size reads of an instruction: its weight
  and the debug variable that it names. *)

Definition same_size (i i': instruction) : Prop :=
  instr_weight i' = instr_weight i
  /\ debug_setvar_ident i' = debug_setvar_ident i.

(** Two codes that have, at the same nodes, instructions of the same
  weight that name the same debug variable give the same result to a
  traversal that reads nothing else of an instruction. *)

Lemma fold_same_size:
  forall (A: Type) (h: A -> positive -> instruction -> A),
  (forall a pc i i', same_size i i' -> h a pc i' = h a pc i) ->
  forall c c',
  (forall pc, option_rel same_size c!pc c'!pc) ->
  forall v, PTree.fold h c' v = PTree.fold h c v.
Proof.
  intros A h SAME c c' REL v. rewrite !PTree.fold_spec.
  generalize (PTree.elements_canonical_order' c c' REL).
  generalize (PTree.elements c) (PTree.elements c'). intros l l' ALL. revert v.
  induction ALL as [ | [pc i] l [pc' i'] l' [E S] ALL IH]; simpl in *; intros v.
- auto.
- subst pc'. rewrite (SAME v pc i i' S). apply IH.
Qed.

Lemma same_size_function:
  forall f f',
  list_length_z f'.(fn_params) = list_length_z f.(fn_params) ->
  (forall pc, option_rel same_size f.(fn_code)!pc f'.(fn_code)!pc) ->
  function_size f' = function_size f /\ debug_var_count f' = debug_var_count f.
Proof.
  intros f f' PAR REL. split.
- unfold function_size, code_weight. rewrite PAR. f_equal.
  apply fold_same_size; auto.
  intros a pc i i' [W _]. rewrite W; auto.
- unfold debug_var_count, debug_vars. do 2 f_equal.
  apply fold_same_size; auto.
  intros a pc i i' [_ D]. rewrite D; auto.
Qed.

(** The registers that a shifted builtin reads. *)

Lemma params_sbuiltinarg:
  forall ctx a,
  params_of_builtin_arg (sbuiltinarg ctx a) = sregs ctx (params_of_builtin_arg a).
Proof.
  unfold sregs. induction a; simpl; auto.
  rewrite IHa1, IHa2. rewrite map_app. auto.
  rewrite IHa1, IHa2. rewrite map_app. auto.
Qed.

Lemma params_sbuiltinargs:
  forall ctx al,
  params_of_builtin_args (map (sbuiltinarg ctx) al) = sregs ctx (params_of_builtin_args al).
Proof.
  unfold params_of_builtin_args, sregs. induction al as [ | a al IH]; simpl.
- auto.
- rewrite IH, params_sbuiltinarg. unfold sregs. rewrite map_app. auto.
Qed.

Lemma length_sregs:
  forall ctx rl, list_length_z (sregs ctx rl) = list_length_z rl.
Proof.
  intros. unfold sregs. apply list_length_z_map.
Qed.

(** ** The expansion with the empty environment *)

(** With the empty environment, in a copy whose nodes are not shifted
  and that has no return point, the expansion of an instruction writes
  at the node of this instruction an instruction of the same weight
  that names the same debug variable. *)

Section EMPTY.

Variable rec: forall fenv', (size_fenv fenv' < size_fenv (PTree.empty function))%nat ->
              context -> function -> mon unit.
Variable ctx: context.
Hypothesis DPC: ctx.(dpc) = 1%positive.
Hypothesis RET: ctx.(retinfo) = None.

Remark spc_same: forall pc, spc ctx pc = pc.
Proof.
  intros. unfold spc. rewrite DPC. apply shiftpos_one.
Qed.

Lemma expand_instr_empty:
  forall pc i s x s' I,
  expand_instr (PTree.empty function) rec ctx pc i s = R x s' I ->
  exists i', st_code s' = PTree.set pc i' (st_code s) /\ same_size i i'.
Proof.
  intros pc i s x s' I EXP.
  assert (BASE: forall i',
            set_instr (spc ctx pc) i' s = R x s' I ->
            same_size i i' ->
            exists i', st_code s' = PTree.set pc i' (st_code s) /\ same_size i i').
  { intros i' SET SAME. exists i'; split; auto.
    unfold set_instr in SET. inv SET. simpl. rewrite spc_same. auto. }
  unfold expand_instr in EXP.
  destruct i as [s0 | op args res s0 | chunk addr args dst s0 | chunk addr args src s0
                | sg ros args res s0 | sg ros args | ef args res s0 | cond args s1 s2
                | r tbl | or].
- (* nop *)
  eapply BASE; eauto. split; reflexivity.
- (* op *)
  eapply BASE; eauto. split; auto.
  unfold instr_weight; simpl. rewrite length_sregs. auto.
- (* load *)
  eapply BASE; eauto. split; auto.
  unfold instr_weight; simpl. rewrite length_sregs. auto.
- (* store *)
  eapply BASE; eauto. split; auto.
  unfold instr_weight; simpl. rewrite !list_length_z_cons, length_sregs. auto.
- (* call *)
  destruct (can_inline (PTree.empty function) ros) as [ | id g P Q].
  2: generalize Q; rewrite PTree.gempty; discriminate.
  eapply BASE; eauto. split; auto.
  unfold instr_weight; destruct ros; simpl;
  rewrite ?list_length_z_cons, length_sregs; auto.
- (* tail call *)
  destruct (can_inline (PTree.empty function) ros) as [ | id g P Q].
  2: generalize Q; rewrite PTree.gempty; discriminate.
  rewrite RET in EXP.
  eapply BASE; eauto. split; auto.
  unfold instr_weight; destruct ros; simpl;
  rewrite ?list_length_z_cons, length_sregs; auto.
- (* builtin *)
  eapply BASE; eauto. split; auto.
  unfold instr_weight; simpl. rewrite params_sbuiltinargs, length_sregs. auto.
- (* cond *)
  eapply BASE; eauto. split; auto.
  unfold instr_weight; simpl. rewrite length_sregs. auto.
- (* jumptable *)
  eapply BASE; eauto. split; reflexivity.
- (* return *)
  rewrite RET in EXP.
  eapply BASE; eauto. split; auto.
  destruct or; reflexivity.
Qed.

(** The expansion of the instructions of a list, one after the other:
  a node of the list holds an instruction of the same weight and debug
  variable as the instruction of the list, and the other nodes are
  unchanged. *)

Lemma iter_empty:
  forall l s x s' I,
  mlist_iter2 (expand_instr (PTree.empty function) rec ctx) l s = R x s' I ->
  list_norepet (map (@fst _ _) l) ->
  forall pc,
  (forall i, In (pc, i) l -> exists i', (st_code s')!pc = Some i' /\ same_size i i')
  /\ (~ In pc (map (@fst _ _) l) -> (st_code s')!pc = (st_code s)!pc).
Proof.
  induction l as [ | [pc1 i1] l IH]; intros s x s' I ITER NOREP pc.
- simpl in ITER. unfold ret in ITER. inv ITER.
  split. intros i IN; contradiction. auto.
- simpl in ITER.
  destruct (bind_inversion _ _ _ _ _ _ _ _ ITER) as (y & s1 & I1 & I2 & STEP & REST). clear ITER.
  simpl in NOREP. inv NOREP.
  destruct (expand_instr_empty _ _ _ _ _ _ STEP) as (i1' & CODE1 & SAME1).
  destruct (IH s1 x s' I2 REST H2 pc) as [IN1 OUT1].
  split.
  + intros i IN. destruct IN as [E | IN].
    * inv E. exists i1'; split; auto.
      rewrite OUT1 by auto. rewrite CODE1. apply PTree.gss.
    * auto.
  + intros NOTIN. simpl in NOTIN.
    rewrite OUT1 by tauto. rewrite CODE1. apply PTree.gso. intuition.
Qed.

End EMPTY.

(** The function built with the empty environment has the size and the
  number of debug variables of the function transformed. *)

Lemma build_function_empty_size:
  forall f f',
  build_function (PTree.empty function) f = OK f' ->
  function_size f' = function_size f /\ debug_var_count f' = debug_var_count f.
Proof.
  intros f f' BF. unfold build_function in BF.
  destruct (expand_function (PTree.empty function) f initstate) as [ctx0 s I] eqn:EF.
  destruct (zlt (st_stksize s) Ptrofs.max_unsigned); inv BF.
  unfold expand_function in EF. cbv zeta in EF.
  destruct (bind_inversion _ _ _ _ _ _ _ _ EF) as (dpc0 & s1 & i1 & i2 & A & B). clear EF.
  destruct (bind_inversion _ _ _ _ _ _ _ _ B) as (dreg0 & s2 & i3 & i4 & C & D). clear B.
  destruct (bind_inversion _ _ _ _ _ _ _ _ D) as (xx & s3 & i5 & i6 & E & G). clear D.
  unfold ret in G. inv G.
  unfold reserve_nodes in A. inv A. unfold reserve_regs in C. inv C.
  set (ctx := initcontext 1%positive 1%positive (max_reg_function f) (fn_stacksize f)) in *.
  rewrite expand_cfg_unroll in E. unfold expand_cfg_rec in E.
  destruct (bind_inversion _ _ _ _ _ _ _ _ E) as (y & s0 & I1 & I2 & REQ & FOLD). clear E.
  destruct (ptree_mfold_spec _ _ _ _ _ _ _ FOLD) as [I3 ITER].
  assert (S0: st_code s0 = PTree.empty instruction).
  { unfold request_stack in REQ. inv REQ. reflexivity. }
  apply same_size_function; simpl.
- apply length_sregs.
- intros pc.
  destruct (iter_empty _ ctx (eq_refl _) (eq_refl _) _ _ _ _ _ ITER
                       (PTree.elements_keys_norepet (fn_code f)) pc) as [IN OUT].
  destruct ((fn_code f)!pc) as [i | ] eqn:CODE.
  + destruct (IN i (PTree.elements_correct _ _ CODE)) as (i' & CODE' & SAME).
    rewrite CODE'. constructor; auto.
  + rewrite OUT. rewrite S0, PTree.gempty. constructor.
    intros IN'. apply list_in_map_inv in IN'. destruct IN' as ([pc0 i0] & E0 & IN0).
    simpl in E0. subst pc0. apply PTree.elements_complete in IN0. congruence.
Qed.

(** * The statement *)

Theorem inlining_keeps_limits_holds: inlining_keeps_limits.
Proof.
  intros B p p' LE WF LIM TP.
  destruct WF as (WFF & _).
  assert (REL: program_rel (fun g g' => transf_function (funenv_program p) g = OK g') p p').
  { apply transform_partial_program_rel. exact TP. }
  assert (TYP: forall id g, In (id, Gfun (Internal g)) p.(prog_defs) ->
               exists env, wt_function g env).
  { intros id g IN. destruct (WFF id g IN) as [WFG _]. apply (wf_typing _ WFG). }
  intros id f' IN'.
  destruct (program_rel_internal_inv REL id f' IN') as (f & IN & TF).
  destruct (LIM id f IN) as [SIZE SIGS].
  constructor.
- (* the size *)
  destruct (transf_function_inv _ _ _ TF) as [[BF W] | BF].
  + unfold wf_size in *. lia.
  + destruct (build_function_empty_size _ _ BF) as [E1 E2].
    unfold wf_size in *. rewrite E1, E2. auto.
- (* the signatures *)
  destruct (transf_function_described_holds p id f f' TYP IN TF) as [env D].
  apply described_sigs with p env f; auto.
  intros id0 g IN0. apply (LIM id0 g IN0).
Qed.
