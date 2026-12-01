(** Completeness of the pass [CSE]: the typing of the image of an
  instruction.

  The image of an instruction that the typing environment [env] of a
  function types, under a numbering that satisfies
  [numbering_typed env], is typed by [env] in the same function
  ([transf_instr_wt]), when a call to a known runtime function has the
  result type of this function:
  - a move written from [find_rhs] joins the result register of the
    instruction and a register that holds a compatible right-hand
    side; both have the type of this right-hand side;
  - a combined operation, addressing mode or condition takes the
    registers of value numbers whose types are its argument types:
    the lemmas on one step of the combination are lifted to the
    rounds of [CSE.reduce] by [reduce_inv], and [regs_valnums] returns
    registers that have the types of the value numbers;
  - the [Inop] written for a condition whose value is known names one
    of the two successors of the condition. *)

Require Import Coqlib Maps Errors Integers AST Builtins.
Require Import Op Registers RTL RTLtyping.
Require Import ValueDomain ValueAnalysis CSEdomain CombineOp CSE.
Require Import CSEcomplete_support CSEcomplete_combine CSEcomplete_typing.

(** * The rounds of the combination *)

(** The typing of an operation applied to value numbers, with the
  result type [ty]: the operation is not a move, its arguments have
  its argument types and its result type is [ty]; or it is a move of
  one value number of type [ty]. *)

Definition op_typed (tyv: valnum -> typ) (ty: typ) (op: operation) (args: list valnum) : Prop :=
  (op <> Omove /\ map tyv args = fst (type_of_operation op) /\ snd (type_of_operation op) = ty)
  \/ (exists x, op = Omove /\ args = x :: nil /\ tyv x = ty).

Definition addr_typed (tyv: valnum -> typ) (addr: addressing) (args: list valnum) : Prop :=
  map tyv args = type_of_addressing addr.

Definition cond_typed (tyv: valnum -> typ) (cond: condition) (args: list valnum) : Prop :=
  map tyv args = type_of_condition cond.

Section STEPS.

Variable env: regenv.
Variable tyv: valnum -> typ.
Variable n: numbering.
Hypothesis NT: num_typed env tyv n.

Lemma combine_op_typed_step:
  forall ty op0 args0 op1 args1,
  op_typed tyv ty op0 args0 ->
  combine_op (fun v => find_valnum_num v (num_eqs n)) op0 args0 = Some (op1, args1) ->
  op_typed tyv ty op1 args1.
Proof.
  intros ty op0 args0 op1 args1 [(A & B & C) | (x & A & B & C)] CO.
- destruct (combine_op_type _ _ (num_typed_get _ _ _ NT) _ _ _ _ CO B)
    as [(A' & B' & C') | (x & A' & B' & C')].
  + left. split; auto. split; auto. congruence.
  + right. exists x. split; auto. split; auto. congruence.
- subst op0. rewrite combine_op_move_none in CO. discriminate.
Qed.

Lemma combine_addr_typed_step:
  forall addr0 args0 addr1 args1,
  addr_typed tyv addr0 args0 ->
  combine_addr (fun v => find_valnum_num v (num_eqs n)) addr0 args0 = Some (addr1, args1) ->
  addr_typed tyv addr1 args1.
Proof.
  intros addr0 args0 addr1 args1 T0 CA. red.
  eapply combine_addr_type; eauto. eapply num_typed_get; eauto.
Qed.

Lemma combine_cond_typed_step:
  forall cond0 args0 cond1 args1,
  cond_typed tyv cond0 args0 ->
  combine_cond (fun v => find_valnum_num v (num_eqs n)) cond0 args0 = Some (cond1, args1) ->
  cond_typed tyv cond1 args1.
Proof.
  intros cond0 args0 cond1 args1 T0 CC. red.
  eapply combine_cond_type; eauto. eapply num_typed_get; eauto.
Qed.

(** The instruction built from a typed operation and from registers
  of its value numbers is typed. *)

Lemma op_typed_wt:
  forall f op vargs args res s,
  op_typed tyv (env res) op vargs ->
  regs_valnums n vargs = Some args ->
  valid_successor f s ->
  wt_instr f env (Iop op args res s).
Proof.
  intros f op vargs args res s OT RV VS.
  generalize (regs_valnums_typed _ _ _ NT _ _ RV); intros TA.
  destruct OT as [(A & B & C) | (x & A & B & C)].
- apply wt_Iop; auto. congruence.
- subst op vargs. destruct args as [ | r1 [ | r2 args]]; simpl in TA; try discriminate.
  apply wt_Iopmove; auto. congruence.
Qed.

End STEPS.

(** * The image of an instruction *)

Theorem transf_instr_wt:
  forall f dm env n i,
  numbering_typed env n ->
  call_result_types_ok dm i ->
  wt_instr f env i ->
  wt_instr f env (transf_instr dm n i).
Proof.
  intros f dm env n i [tyv NT] CR WT.
  destruct i as [s | op args res s | chunk addr args dst s | chunk addr args src s
                | sg ros args res s | sg ros args | ef args res s
                | cond args s1 s2 | arg tbl | optarg];
  simpl; auto.
- (* Iop *)
  destruct (is_trivial_op op) eqn:TRIV. exact WT.
  assert (TY: op <> Omove /\ map env args = fst (type_of_operation op)
              /\ env res = snd (type_of_operation op) /\ valid_successor f s).
  { inv WT. simpl in TRIV; discriminate. auto. }
  destruct TY as (NM & TY1 & TY2 & VS).
  destruct (valnum_regs n args) as [n1 vl] eqn:VR.
  destruct (valnum_regs_typed _ _ _ _ _ _ NT VR) as (tyv1 & NT1 & TV & _).
  destruct (find_rhs n1 (Op op vl)) as [r0 | ] eqn:FR.
  + apply wt_Iopmove; auto. rewrite (find_rhs_typed _ _ _ _ _ NT1 FR). exact TY2.
  + destruct (reduce _ combine_op n1 op args vl) as [op' args'] eqn:R.
    assert (OT: op_typed tyv1 (env res) op vl).
    { left. split; auto. split; auto. congruence. }
    destruct (reduce_inv _ combine_op n1 (op_typed tyv1 (env res))
                (combine_op_typed_step _ _ _ NT1 (env res)) _ _ _ _ _ OT R)
      as [[E1 E2] | (vargs & OT' & RV)].
    * subst op' args'. exact WT.
    * eapply op_typed_wt; eauto.
- (* Iload *)
  assert (TY: map env args = type_of_addressing addr
              /\ env dst = type_of_chunk chunk /\ valid_successor f s).
  { inv WT. auto. }
  destruct TY as (TY1 & TY2 & VS).
  destruct (valnum_regs n args) as [n1 vl] eqn:VR.
  destruct (valnum_regs_typed _ _ _ _ _ _ NT VR) as (tyv1 & NT1 & TV & _).
  destruct (find_rhs n1 (Load chunk addr vl Ptop)) as [r0 | ] eqn:FR.
  + apply wt_Iopmove; auto. rewrite (find_rhs_typed _ _ _ _ _ NT1 FR). exact TY2.
  + destruct (reduce _ combine_addr n1 addr args vl) as [addr' args'] eqn:R.
    assert (AT: addr_typed tyv1 addr vl) by (red; congruence).
    destruct (reduce_inv _ combine_addr n1 (addr_typed tyv1)
                (combine_addr_typed_step _ _ _ NT1) _ _ _ _ _ AT R)
      as [[E1 E2] | (vargs & AT' & RV)].
    * subst addr' args'. exact WT.
    * apply wt_Iload; auto. rewrite (regs_valnums_typed _ _ _ NT1 _ _ RV). exact AT'.
- (* Istore *)
  assert (TY: map env args = type_of_addressing addr
              /\ env src = type_of_chunk chunk /\ valid_successor f s).
  { inv WT. auto. }
  destruct TY as (TY1 & TY2 & VS).
  destruct (valnum_regs n args) as [n1 vl] eqn:VR.
  destruct (valnum_regs_typed _ _ _ _ _ _ NT VR) as (tyv1 & NT1 & TV & _).
  destruct (reduce _ combine_addr n1 addr args vl) as [addr' args'] eqn:R.
  assert (AT: addr_typed tyv1 addr vl) by (red; congruence).
  destruct (reduce_inv _ combine_addr n1 (addr_typed tyv1)
              (combine_addr_typed_step _ _ _ NT1) _ _ _ _ _ AT R)
    as [[E1 E2] | (vargs & AT' & RV)].
  + subst addr' args'. exact WT.
  + apply wt_Istore; auto. rewrite (regs_valnums_typed _ _ _ NT1 _ _ RV). exact AT'.
- (* Icall *)
  destruct (is_known_runtime_function dm ros) as [bf | ] eqn:KR; auto.
  destruct (valnum_builtin_args n (map (@BA _) args)) as [n1 args'] eqn:VB.
  destruct (valnum_builtin_args_typed _ _ _ _ _ _ NT VB) as (tyv1 & NT1 & _).
  destruct (find_rhs n1 (Builtin bf args')) as [r0 | ] eqn:FR; auto.
  assert (TY: env res = proj_sig_res sg /\ valid_successor f s) by (inv WT; auto).
  destruct TY as [TY VS].
  apply wt_Iopmove; auto. rewrite (find_rhs_typed _ _ _ _ _ NT1 FR). simpl.
  rewrite <- (CR bf KR). exact TY.
- (* Ibuiltin *)
  destruct ef; auto. destruct res as [res | | hi lo]; auto.
  destruct (lookup_builtin_function name sg) as [bf | ] eqn:LK; auto.
  destruct (valnum_builtin_args n args) as [n1 args'] eqn:VB.
  destruct (valnum_builtin_args_typed _ _ _ _ _ _ NT VB) as (tyv1 & NT1 & _).
  destruct (find_rhs n1 (Builtin bf args')) as [r0 | ] eqn:FR; auto.
  assert (TY: env res = proj_sig_res sg /\ valid_successor f s) by (inv WT; auto).
  destruct TY as [TY VS].
  apply wt_Iopmove; auto. rewrite (find_rhs_typed _ _ _ _ _ NT1 FR). simpl.
  rewrite (lookup_builtin_function_sig _ _ _ LK). exact TY.
- (* Icond *)
  assert (TY: map env args = type_of_condition cond
              /\ valid_successor f s1 /\ valid_successor f s2).
  { inv WT. auto. }
  destruct TY as (TY1 & VS1 & VS2).
  destruct (valnum_regs n args) as [n1 vl] eqn:VR.
  destruct (valnum_regs_typed _ _ _ _ _ _ NT VR) as (tyv1 & NT1 & TV & _).
  destruct (combine_cond' cond vl) as [b | ].
  + apply wt_Inop. destruct b; auto.
  + destruct (reduce _ combine_cond n1 cond args vl) as [cond' args'] eqn:R.
    assert (CT: cond_typed tyv1 cond vl) by (red; congruence).
    destruct (reduce_inv _ combine_cond n1 (cond_typed tyv1)
                (combine_cond_typed_step _ _ _ NT1) _ _ _ _ _ CT R)
      as [[E1 E2] | (vargs & CT' & RV)].
    * subst cond' args'. exact WT.
    * apply wt_Icond; auto. rewrite (regs_valnums_typed _ _ _ NT1 _ _ RV). exact CT'.
Qed.
