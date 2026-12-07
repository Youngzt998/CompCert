(** Completeness of the pass [Constprop]: the typing of the image of an
  instruction.

  The typing environment of a function types the image of each of its
  instructions ([transf_instr_wt]):
  - a strength reduction returns an operation, an addressing mode or a
    condition whose argument and result types are those of the
    registers it is applied to, for every list of abstract values;
    when it returns a move, the register that it moves has the type of
    the result;
  - the constant that replaces an operation, a load or a builtin
    function has the type of the result register: the kind of an exact
    abstract value is the type of the register that holds it, by the
    kind invariant of [Constpropcomplete_support] for an operation, by
    the chunk for a load, and by the signature for a builtin function;
  - a constant that replaces a register among the arguments of a
    builtin has the type of this register, by the kind invariant;
  - the nodes that the image names are nodes of the function. *)

Require Import Coqlib Maps Integers Floats Lattice Kildall.
Require Import AST Linking Values Builtins.
Require Compopts Machregs.
Require Import Op Registers RTL RTLtyping.
Require Import Liveness ValueDomain ValueAOp ValueAnalysis.
Require Import ConstpropOp Constprop.
Require Import Completeness Asmgencomplete Tailcallcomplete.
Require Import Constpropcomplete_support Constpropcomplete_ops.

(** * The typing of an operation *)

(** [op_typed env op args res]: the premises of the typing rules of
  [Iop op args res s] on the registers. *)

Definition op_typed (env: regenv) (op: operation) (args: list reg) (res: reg) : Prop :=
  match op, args with
  | Omove, r1 :: nil => env res = env r1
  | Omove, _ => False
  | _, _ =>
      map env args = fst (type_of_operation op) /\ env res = snd (type_of_operation op)
  end.

Lemma wt_Iop_inv:
  forall f env op args res s,
  wt_instr f env (Iop op args res s) ->
  op_typed env op args res /\ valid_successor f s.
Proof.
  intros f env op args res s WT. inv WT.
- simpl. auto.
- split; auto. destruct op; try congruence; simpl; auto.
Qed.

Lemma wt_Iop_intro:
  forall f env op args res s,
  op_typed env op args res -> valid_successor f s ->
  wt_instr f env (Iop op args res s).
Proof.
  intros f env op args res s T VS.
  destruct op;
  try (destruct T as [A B]; apply wt_Iop; [congruence | exact A | exact B | exact VS]).
  destruct args as [ | r1 [ | r2 args]]; simpl in T; try contradiction.
  apply wt_Iopmove; auto.
Qed.

(** * Strength reduction *)

(** ** Addressing modes *)

(** The lemmas on the two families of addressing modes are stated for
  the type [tyA] of the addresses: [Tint] under [Olea], [Tlong] under
  [Oleal], [Tptr] in a load and in a store. *)

Lemma addr_sr_32_typed:
  forall (env: regenv) tyA addr args vl,
  map env args = type_of_addressing_gen tyA addr ->
  map env (snd (addr_strength_reduction_32 addr args vl))
  = type_of_addressing_gen tyA (fst (addr_strength_reduction_32 addr args vl)).
Proof.
  intros env tyA addr args vl T. unfold addr_strength_reduction_32. rewrite ptr64_true.
  unfold addr_strength_reduction_32_generic.
  destruct (addr_strength_reduction_32_generic_match addr args vl); simpl in *; congruence.
Qed.

Lemma addr_sr_64_generic_typed:
  forall (env: regenv) tyA addr args vl,
  map env args = type_of_addressing_gen tyA addr ->
  map env (snd (addr_strength_reduction_64_generic addr args vl))
  = type_of_addressing_gen tyA (fst (addr_strength_reduction_64_generic addr args vl)).
Proof.
  intros env tyA addr args vl T. unfold addr_strength_reduction_64_generic.
  destruct (addr_strength_reduction_64_generic_match addr args vl); simpl in *; congruence.
Qed.

Lemma addr_sr_64_typed:
  forall (env: regenv) tyA addr args vl,
  map env args = type_of_addressing_gen tyA addr ->
  map env (snd (addr_strength_reduction_64 addr args vl))
  = type_of_addressing_gen tyA (fst (addr_strength_reduction_64 addr args vl)).
Proof.
  intros env tyA addr args vl T. unfold addr_strength_reduction_64. rewrite ptr64_true.
  cbn [negb].
  destruct (addr_strength_reduction_64_match addr args vl);
  try (apply addr_sr_64_generic_typed; auto; fail);
  reflexivity.
Qed.

Lemma addr_sr_typed:
  forall (env: regenv) addr args vl,
  map env args = type_of_addressing addr ->
  map env (snd (addr_strength_reduction addr args vl))
  = type_of_addressing (fst (addr_strength_reduction addr args vl)).
Proof.
  intros env addr args vl T. unfold addr_strength_reduction. rewrite ptr64_true.
  destruct (addressing_valid (fst (addr_strength_reduction_64 addr args vl))).
- apply addr_sr_64_typed; auto.
- exact T.
Qed.

(** ** Operations *)

(** [op_typed_goal] proves the typing of an operation on registers
  from the typing of another operation on the same registers. *)

Ltac op_typed_goal := simpl in *; intuition congruence.

Lemma make_cmp_base_typed:
  forall (env: regenv) c args vl res,
  map env args = type_of_condition c -> env res = Tint ->
  op_typed env (fst (make_cmp_base c args vl)) (snd (make_cmp_base c args vl)) res.
Proof.
  intros env c args vl res T R. unfold make_cmp_base.
  generalize (cond_sr_typed env c args vl T).
  destruct (cond_strength_reduction c args vl) as [c' args']. simpl. auto.
Qed.

Lemma make_cmp_typed:
  forall (env: regenv) c args vl res,
  map env args = type_of_condition c -> env res = Tint ->
  op_typed env (fst (make_cmp c args vl)) (snd (make_cmp c args vl)) res.
Proof.
  intros env c args vl res T R. unfold make_cmp.
  destruct (make_cmp_match c args vl);
  try (apply make_cmp_base_typed; auto; fail);
  unfold make_cmp_imm_eq, make_cmp_imm_ne;
  repeat (match goal with |- context [if ?x then _ else _] => destruct x end);
  try (apply make_cmp_base_typed; auto; fail);
  op_typed_goal.
Qed.

Lemma make_select_typed:
  forall (env: regenv) c ty r1 r2 args vl res,
  env r1 = ty -> env r2 = ty -> map env args = type_of_condition c -> env res = ty ->
  op_typed env (fst (make_select c ty r1 r2 args vl))
               (snd (make_select c ty r1 r2 args vl)) res.
Proof.
  intros env c ty r1 r2 args vl res T1 T2 T R. unfold make_select.
  destruct (resolve_branch (eval_static_condition c vl)) as [b | ].
- destruct b; simpl; congruence.
- generalize (cond_sr_typed env c args vl T).
  destruct (cond_strength_reduction c args vl) as [c' args']. simpl.
  intros T'. split; congruence.
Qed.

(** The typing of an operation on registers carries to its strength
  reduction, for every list of abstract values. *)

Lemma op_sr_typed:
  forall (env: regenv) op args vl res,
  op_typed env op args res ->
  op_typed env (fst (op_strength_reduction op args vl))
               (snd (op_strength_reduction op args vl)) res.
Proof.
  intros env op args vl res T. unfold op_strength_reduction.
  destruct (op_strength_reduction_match op args vl); simpl in T.
  all: try (exact T).
  all: try (sr_helpers; op_typed_goal; fail).
  (* Olea *)
  all: try (match goal with |- context [addr_strength_reduction_32 ?a ?l ?v] =>
         generalize (addr_sr_32_typed env Tint a l v (proj1 T));
         destruct (addr_strength_reduction_32 a l v); simpl; intros; split; tauto end; fail).
  (* Oleal *)
  all: try (match goal with |- context [addr_strength_reduction_64 ?a ?l ?v] =>
         generalize (addr_sr_64_typed env Tlong a l v (proj1 T));
         destruct (addr_strength_reduction_64 a l v); simpl; intros; split; tauto end; fail).
  (* Ocmp *)
  all: try (apply make_cmp_typed; tauto).
  (* Osel *)
  all: try (apply make_select_typed; simpl in T; intuition congruence).
Qed.

(** * Constants *)

(** The constant written for an exact abstract value that has the type
  of a register is typed with this register as its result. *)

Lemma const_typed:
  forall f (env: regenv) a cop res s,
  const_for_result a = Some cop ->
  aval_has_type a (env res) ->
  valid_successor f s ->
  wt_instr f env (Iop cop nil res s).
Proof.
  intros f env a cop res s C T VS.
  destruct (const_for_result_facts _ _ C) as (NM & ARGS & KIND & WF).
  apply wt_Iop; auto.
  symmetry. eapply aval_has_type_exact; eauto.
Qed.

(** * Arguments of builtins *)

(** The reduction of an argument of a builtin keeps its type: a
  constant replaces a register whose abstract value is exact, and the
  kind of this value is the type of the register. *)

Lemma builtin_arg_reduction_typed:
  forall env ae a,
  aenv_typed env ae ->
  type_of_builtin_arg env (builtin_arg_reduction ae a) = type_of_builtin_arg env a.
Proof.
  intros env ae a TE. induction a; simpl; auto.
- generalize (TE x). unfold areg, aval_has_type.
  destruct (AE.get x ae); simpl; auto;
  destruct (Compopts.generate_float_constants tt); simpl; auto.
- destruct (builtin_arg_reduction ae a1); destruct (builtin_arg_reduction ae a2); reflexivity.
Qed.

Lemma builtin_args_strength_reduction_typed:
  forall env ae al cl,
  aenv_typed env ae ->
  map (type_of_builtin_arg env) (builtin_args_strength_reduction ae al cl)
  = map (type_of_builtin_arg env) al.
Proof.
  intros env ae al. induction al as [ | a al IH]; simpl; intros cl TE; auto.
  f_equal; auto.
  unfold builtin_arg_strength_reduction.
  destruct (builtin_arg_ok (builtin_arg_reduction ae a) (hd OK_default cl)); auto.
  apply builtin_arg_reduction_typed; auto.
Qed.

(** * The image of an instruction *)

(** Under the kind invariant at a node, the image of the instruction
  of this node is typed by the typing environment of the function, in
  the function. *)

Theorem transf_instr_wt:
  forall f env an rm pc i,
  wt_function f env ->
  Tailcallcomplete.wf_instr i ->
  va_typed env (an!!pc) ->
  (fn_code f)!pc = Some i ->
  wt_instr f env (transf_instr f an rm pc i).
Proof.
  intros f env an rm pc i WT WF AN CODE.
  assert (WTI: wt_instr f env i) by (exact (wt_instrs _ _ WT pc i CODE)).
  unfold transf_instr. destruct (an!!pc) as [ | ae am]; auto.
  destruct AN as [TE TM].
  destruct i; auto.
- (* Iop *)
  destruct (wt_Iop_inv _ _ _ _ _ _ WTI) as [T VS].
  assert (VS': valid_successor f
                 (successor f (AE.set r (eval_static_operation o (aregs ae l)) ae) n)).
  { eapply successor_valid; eauto. }
  destruct (const_for_result (eval_static_operation o (aregs ae l))) as [cop | ] eqn:C.
  + eapply const_typed; eauto.
    apply eval_static_operation_areg_type with f n; auto.
  + generalize (op_sr_typed env o l (aregs ae l) r T).
    destruct (op_strength_reduction o l (aregs ae l)) as [op' args']. simpl. intros T'.
    apply wt_Iop_intro; auto.
- (* Iload *)
  inv WTI.
  destruct (const_for_result
              (loadv m rm am (eval_static_addressing a (aregs ae l)))) as [cop | ] eqn:C.
  + eapply const_typed; eauto.
    match goal with H: env r = type_of_chunk m |- _ => rewrite H end.
    apply loadv_type. exact WF.
  + match goal with H: map env l = type_of_addressing a |- _ =>
      generalize (addr_sr_typed env a l (aregs ae l) H) end.
    destruct (addr_strength_reduction a l (aregs ae l)) as [addr' args']. simpl. intros T'.
    constructor; auto.
- (* Istore *)
  inv WTI.
  match goal with H: map env l = type_of_addressing a |- _ =>
    generalize (addr_sr_typed env a l (aregs ae l) H) end.
  destruct (addr_strength_reduction a l (aregs ae l)) as [addr' args']. simpl. intros T'.
  constructor; auto.
- (* Icall *)
  inv WTI. constructor; auto.
  destruct s0 as [r0 | id]; simpl; auto.
  unfold areg. destruct (AE.get r0 ae); auto. destruct p; auto.
  destruct (Ptrofs.eq ofs Ptrofs.zero); auto.
- (* Itailcall *)
  inv WTI. constructor; auto.
  destruct s0 as [r0 | id]; simpl; auto.
  unfold areg. destruct (AE.get r0 ae); auto. destruct p; auto.
  destruct (Ptrofs.eq ofs Ptrofs.zero); auto.
- (* Ibuiltin *)
  assert (DFL: wt_instr f env (Ibuiltin e (builtin_strength_reduction ae e l) b n)).
  { inv WTI. constructor; auto.
    destruct e; auto; simpl; rewrite builtin_args_strength_reduction_typed; auto. }
  destruct e; auto. destruct b; auto.
  destruct (lookup_builtin_function name sg) as [bf | ] eqn:LK; auto.
  destruct (eval_static_builtin_function ae am rm bf l) as [a | ] eqn:EV; auto.
  destruct (const_for_result a) as [cop | ] eqn:C; auto.
  inv WTI. eapply const_typed; eauto.
  red. rewrite (eval_static_builtin_function_type _ _ _ _ _ _ _ _ LK EV).
  match goal with H: type_of_builtin_res env (BR x) = _ |- _ => simpl in H; rewrite H end.
  reflexivity.
- (* Icond *)
  inv WTI.
  destruct (resolve_branch (eval_static_condition c (aregs ae l))) as [b | ].
  + destruct b; constructor; auto.
  + match goal with H: map env l = type_of_condition c |- _ =>
      generalize (cond_sr_typed env c l (aregs ae l) H) end.
    destruct (cond_strength_reduction c l (aregs ae l)) as [cond' args']. simpl. intros T'.
    constructor; auto.
- (* Ijumptable *)
  destruct (areg ae r); auto.
  destruct (list_nth_z l (Int.unsigned n)) as [s | ] eqn:N; auto.
  inv WTI. constructor.
  match goal with H: forall s, In s l -> valid_successor f s |- _ => apply H end.
  eapply list_nth_z_in; eauto.
Qed.
