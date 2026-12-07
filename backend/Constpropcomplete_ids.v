(** Completeness of the pass [Constprop]: the identifiers that the
  image of an instruction names.

  The pass adds an identifier to an instruction in three places: the
  constant that replaces an operation or a load whose result is the
  address of a global symbol, the addressing mode that a strength
  reduction builds from such an address, and the call through a
  register that holds the address of a function, which becomes a call
  that names this function.  In the three places the identifier is the
  identifier of an abstract pointer of the abstract state or of the
  read-only memory.  Under the identifier invariant of
  [Constpropcomplete_support], for the identifiers that are usable in
  a program, the image of an instruction that names usable identifiers
  therefore names usable identifiers ([transf_instr_ids]).  The
  reductions of the arguments of a builtin add no identifier. *)

Require Import Coqlib Maps Integers Floats Lattice Kildall.
Require Import AST Linking Values Builtins.
Require Compopts Machregs.
Require Import Op Registers RTL RTLtyping.
Require Import Liveness ValueDomain ValueAOp ValueAnalysis.
Require Import ConstpropOp Constprop.
Require Import Completeness Asmgencomplete Tailcallcomplete.
Require Import Constpropcomplete_support Constpropcomplete_ops Constpropcomplete_memory.

(** * Strength reduction of addressing modes *)

(** [split_values] replaces a hypothesis on the identifiers of the
  abstract values of a list by one hypothesis per value of the list. *)

Ltac split_values :=
  repeat match goal with
  | HV: forall v, In v (?a :: ?l) -> aval_ids ?P v |- _ =>
      let H1 := fresh "V" in
      let H2 := fresh "HV" in
      assert (H1: aval_ids P a) by (apply HV; left; reflexivity);
      assert (H2: forall v, In v l -> aval_ids P v) by (intros; apply HV; right; assumption);
      clear HV; cbn [aval_ids aptr_ids] in H1
  end.

(** [ids_goal] proves that the identifiers of a list satisfy [P] when
  the list is empty, or holds identifiers that satisfy [P] by a
  hypothesis. *)

Ltac ids_goal :=
  simpl; intros;
  repeat match goal with
  | H: _ \/ _ |- _ => destruct H
  | H: False |- _ => contradiction
  end;
  subst; auto.

Lemma addr_sr_32_ids:
  forall (P: ident -> Prop) addr args vl,
  (forall id, In id (globals_addressing addr) -> P id) ->
  forall id,
  In id (globals_addressing (fst (addr_strength_reduction_32 addr args vl))) -> P id.
Proof.
  intros P addr args vl HG. unfold addr_strength_reduction_32. rewrite ptr64_true.
  unfold addr_strength_reduction_32_generic.
  destruct (addr_strength_reduction_32_generic_match addr args vl); ids_goal.
Qed.

Lemma addr_sr_64_generic_ids:
  forall (P: ident -> Prop) addr args vl,
  (forall id, In id (globals_addressing addr) -> P id) ->
  forall id,
  In id (globals_addressing (fst (addr_strength_reduction_64_generic addr args vl))) -> P id.
Proof.
  intros P addr args vl HG. unfold addr_strength_reduction_64_generic.
  destruct (addr_strength_reduction_64_generic_match addr args vl); ids_goal.
Qed.

Lemma addr_sr_64_ids:
  forall (P: ident -> Prop) addr args vl,
  (forall id, In id (globals_addressing addr) -> P id) ->
  (forall v, In v vl -> aval_ids P v) ->
  forall id,
  In id (globals_addressing (fst (addr_strength_reduction_64 addr args vl))) -> P id.
Proof.
  intros P addr args vl HG HV. unfold addr_strength_reduction_64. rewrite ptr64_true.
  cbn [negb].
  destruct (addr_strength_reduction_64_match addr args vl);
  try (apply addr_sr_64_generic_ids; auto; fail);
  split_values; ids_goal.
Qed.

Lemma addr_sr_ids:
  forall (P: ident -> Prop) addr args vl,
  (forall id, In id (globals_addressing addr) -> P id) ->
  (forall v, In v vl -> aval_ids P v) ->
  forall id,
  In id (globals_addressing (fst (addr_strength_reduction addr args vl))) -> P id.
Proof.
  intros P addr args vl HG HV. unfold addr_strength_reduction. rewrite ptr64_true.
  destruct (addressing_valid (fst (addr_strength_reduction_64 addr args vl))).
- apply addr_sr_64_ids; auto.
- exact HG.
Qed.

(** * Strength reduction of operations *)

Lemma op_sr_ids:
  forall (P: ident -> Prop) op args vl,
  (forall id, In id (globals_operation op) -> P id) ->
  (forall v, In v vl -> aval_ids P v) ->
  forall id,
  In id (globals_operation (fst (op_strength_reduction op args vl))) -> P id.
Proof.
  intros P op args vl HG HV. unfold op_strength_reduction.
  destruct (op_strength_reduction_match op args vl); simpl in HG.
  all: try (sr_helpers; ids_goal; fail).
  all: try (ids_goal; fail).
  (* Olea *)
  all: try (match goal with |- context [addr_strength_reduction_32 ?a ?l ?v] =>
         generalize (addr_sr_32_ids P a l v HG);
         destruct (addr_strength_reduction_32 a l v); simpl; auto end; fail).
  (* Oleal *)
  all: try (match goal with |- context [addr_strength_reduction_64 ?a ?l ?v] =>
         generalize (addr_sr_64_ids P a l v HG HV);
         destruct (addr_strength_reduction_64 a l v); simpl; auto end; fail).
  (* Ocmp *)
  all: try (unfold make_cmp;
         match goal with |- context [make_cmp_match ?c ?l ?v] =>
           destruct (make_cmp_match c l v) end;
         unfold make_cmp_imm_eq, make_cmp_imm_ne, make_cmp_base;
         repeat (match goal with |- context [if ?x then _ else _] => destruct x end);
         try (match goal with |- context [cond_strength_reduction ?c ?l ?v] =>
           destruct (cond_strength_reduction c l v) end);
         ids_goal; fail).
  (* Osel *)
  all: try (unfold make_select;
         match goal with |- context [resolve_branch ?x] => destruct (resolve_branch x) end;
         try (match goal with |- context [cond_strength_reduction ?c ?l ?v] =>
           destruct (cond_strength_reduction c l v) end);
         ids_goal; fail).
Qed.

(** * Arguments of builtins *)

(** The reductions of the arguments of a builtin name no identifier
  beyond those of the arguments. *)

Lemma builtin_arg_reduction_globals:
  forall ae a id,
  In id (globals_of_builtin_arg (builtin_arg_reduction ae a)) ->
  In id (globals_of_builtin_arg a).
Proof.
  intros ae a gid. revert gid.
  induction a; simpl; intros gid IN; auto.
- destruct (areg ae x); simpl in IN; auto;
  destruct (Compopts.generate_float_constants tt); simpl in IN; auto.
- assert (DFL: In gid (globals_of_builtin_arg
                         (BA_splitlong (builtin_arg_reduction ae a1)
                                       (builtin_arg_reduction ae a2))) ->
               In gid (globals_of_builtin_arg a1 ++ globals_of_builtin_arg a2)).
  { simpl. intros IN0. apply in_app_or in IN0. apply in_or_app. destruct IN0; auto. }
  revert IN.
  destruct (builtin_arg_reduction ae a1); auto;
  destruct (builtin_arg_reduction ae a2); auto.
- apply in_app_or in IN. apply in_or_app. destruct IN; auto.
Qed.

Lemma builtin_arg_strength_reduction_globals:
  forall ae a c id,
  In id (globals_of_builtin_arg (builtin_arg_strength_reduction ae a c)) ->
  In id (globals_of_builtin_arg a).
Proof.
  intros ae a c id IN. unfold builtin_arg_strength_reduction in IN.
  destruct (builtin_arg_ok (builtin_arg_reduction ae a) c); auto.
  eapply builtin_arg_reduction_globals; eauto.
Qed.

Lemma builtin_args_strength_reduction_globals:
  forall ae al cl id,
  In id (globals_of_builtin_args (builtin_args_strength_reduction ae al cl)) ->
  In id (globals_of_builtin_args al).
Proof.
  induction al as [ | a al IH]; simpl; intros cl id IN; auto.
  apply in_app_or in IN. apply in_or_app. destruct IN as [IN | IN].
- left. eapply builtin_arg_strength_reduction_globals; eauto.
- right. eapply IH; eauto.
Qed.

Lemma debug_strength_reduction_globals:
  forall ae al id,
  In id (globals_of_builtin_args (debug_strength_reduction ae al)) ->
  In id (globals_of_builtin_args al).
Proof.
  induction al as [ | a al IH]; simpl; intros id IN; auto.
  assert (DFL: In id (globals_of_builtin_args (a :: debug_strength_reduction ae al)) ->
               In id (globals_of_builtin_arg a ++ globals_of_builtin_args al)).
  { simpl. intros IN0. apply in_app_or in IN0. apply in_or_app. destruct IN0; auto. }
  revert IN. destruct a; auto.
  destruct (builtin_arg_reduction ae (BA x)); auto.
Qed.

Lemma builtin_strength_reduction_globals:
  forall ae ef al id,
  In id (globals_of_builtin_args (builtin_strength_reduction ae ef al)) ->
  In id (globals_of_builtin_args al).
Proof.
  intros ae ef al id IN. unfold builtin_strength_reduction in IN.
  destruct ef;
  eauto using builtin_args_strength_reduction_globals, debug_strength_reduction_globals.
Qed.

(** * The image of an instruction *)

(** Under the identifier invariant at a node, for the identifiers that
  are usable in a program [p], the image of an instruction that names
  usable identifiers and calls a usable function names usable
  identifiers and calls a usable function. *)

Theorem transf_instr_ids:
  forall (p: program) f an rm pc i,
  va_ids (global_usable p) (an!!pc) ->
  romem_ids (global_usable p) rm ->
  (forall id, In id (instr_globals i) -> global_usable p id) ->
  instr_calls_usable p i ->
  (forall id, In id (instr_globals (transf_instr f an rm pc i)) -> global_usable p id)
  /\ instr_calls_usable p (transf_instr f an rm pc i).
Proof.
  intros p f an rm pc i AN RI HG HC. unfold transf_instr.
  destruct (an!!pc) as [ | ae am]. split; auto.
  destruct AN as [IE IM].
  assert (VALS: forall args v, In v (aregs ae args) -> aval_ids (global_usable p) v).
  { intros args. apply aregs_ids; auto. }
  destruct i; try (split; auto; fail).
- (* Iop *)
  simpl in HG.
  destruct (const_for_result (eval_static_operation o (aregs ae l))) as [cop | ] eqn:C.
  + split; [ | exact Logic.I]. simpl. eapply const_for_result_ids; eauto.
    apply eval_static_operation_ids; auto. apply VALS.
  + generalize (op_sr_ids (global_usable p) o l (aregs ae l) HG (VALS l)).
    destruct (op_strength_reduction o l (aregs ae l)) as [op' args']. simpl.
    intros; split; auto.
- (* Iload *)
  simpl in HG.
  destruct (const_for_result
              (loadv m rm am (eval_static_addressing a (aregs ae l)))) as [cop | ] eqn:C.
  + split; [ | exact Logic.I]. simpl. eapply const_for_result_ids; eauto.
    apply loadv_ids; auto.
  + generalize (addr_sr_ids (global_usable p) a l (aregs ae l) HG (VALS l)).
    destruct (addr_strength_reduction a l (aregs ae l)) as [addr' args']. simpl.
    intros; split; auto.
- (* Istore *)
  simpl in HG.
  generalize (addr_sr_ids (global_usable p) a l (aregs ae l) HG (VALS l)).
  destruct (addr_strength_reduction a l (aregs ae l)) as [addr' args']. simpl.
  intros; split; auto.
- (* Icall *)
  split. simpl; intros; contradiction.
  destruct s0 as [r0 | id]; simpl in *; auto.
  unfold areg. generalize (IE r0). destruct (AE.get r0 ae); simpl; auto.
  destruct p0; simpl; auto. destruct (Ptrofs.eq ofs Ptrofs.zero); simpl; auto.
  intros U. apply global_usable_call_usable; auto.
- (* Itailcall *)
  split. simpl; intros; contradiction.
  destruct s0 as [r0 | id]; simpl in *; auto.
  unfold areg. generalize (IE r0). destruct (AE.get r0 ae); simpl; auto.
  destruct p0; simpl; auto. destruct (Ptrofs.eq ofs Ptrofs.zero); simpl; auto.
  intros U. apply global_usable_call_usable; auto.
- (* Ibuiltin *)
  assert (DFL: (forall id,
                In id (instr_globals (Ibuiltin e (builtin_strength_reduction ae e l) b n)) ->
                global_usable p id)
               /\ instr_calls_usable p (Ibuiltin e (builtin_strength_reduction ae e l) b n)).
  { split; [ | exact Logic.I]. simpl. intros id IN. apply HG. simpl.
    eapply builtin_strength_reduction_globals; eauto. }
  destruct e; auto. destruct b; auto.
  destruct (lookup_builtin_function name sg) as [bf | ]; auto.
  destruct (eval_static_builtin_function ae am rm bf l) as [a | ] eqn:EV; auto.
  destruct (const_for_result a) as [cop | ] eqn:C; auto.
  split; [ | exact Logic.I]. simpl. eapply const_for_result_ids; eauto.
  eapply eval_static_builtin_function_ids; eauto.
- (* Icond *)
  destruct (resolve_branch (eval_static_condition c (aregs ae l))) as [b | ].
  + destruct b; split; simpl; auto; intros; contradiction.
  + destruct (cond_strength_reduction c l (aregs ae l)) as [cond' args'].
    split; simpl; auto; intros; contradiction.
- (* Ijumptable *)
  destruct (areg ae r); try (split; auto; fail).
  destruct (list_nth_z l (Int.unsigned n)); split; simpl; auto; intros; contradiction.
Qed.
