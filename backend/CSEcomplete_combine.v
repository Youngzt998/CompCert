(** Completeness of the pass [CSE]: one step of the combination.

  [CSE.reduce] rewrites an operation, an addressing mode or a
  condition with the functions [combine_op], [combine_addr] and
  [combine_cond] of [CombineOp], which read the operation equations of
  a numbering through a function [get].  This file proves three facts
  on one step of these functions, for every [get]:
  - typing: under [get_typed get tyv], the result of [combine_op] on
    arguments that have the argument types of the operation is an
    operation other than [Omove] whose arguments have its argument
    types and whose result type is that of the input, or [Omove] on
    one value number of the result type of the input; the results of
    [combine_addr] and of [combine_cond] have arguments of the types
    of the addressing mode and of the condition;
  - operations: under [get_ops wf_operation get], the result of
    [combine_op] on an operation that satisfies
    [Asmgencomplete.wf_operation] satisfies it.  The condition of a
    combined select is one for which [SelectOp.select_swap] is false,
    or the negation of one for which it is true, and
    [sel_condition_supported] holds of both;
  - identifiers: under [get_ops (op_globals_ok P) get], the results of
    [combine_op] and of [combine_addr] name identifiers that satisfy
    [P]: those of the addressing mode of an equation.

  [combine_op] returns no result on [Omove]: the rounds of
  [CSE.reduce] stop after a step that returns a move. *)

From Coq Require Import FunInd.
Require Import Coqlib Integers AST.
Require Import Op Registers RTL CSEdomain CombineOp.
Require SelectOp.
Require Import Asmgencomplete.
Require Import CSEcomplete_support.

(** * Typing *)

Lemma type_of_condition_negate:
  forall c, type_of_condition (negate_condition c) = type_of_condition c.
Proof.
  destruct c; reflexivity.
Qed.

Lemma offset_addressing_type_gen:
  forall tyA a n a',
  offset_addressing a n = Some a' ->
  type_of_addressing_gen tyA a' = type_of_addressing_gen tyA a.
Proof.
  unfold offset_addressing; intros.
  destruct (addressing_valid (offset_addressing_total a n)); inv H.
  destruct a; reflexivity.
Qed.

Section COMBINE_TYPED.

Variable get: valnum -> option rhs.
Variable tyv: valnum -> typ.
Hypothesis GT: get_typed get tyv.

Lemma combine_compimm_type:
  forall x cond' args',
  (combine_compimm_ne_0 get x = Some (cond', args')
   \/ combine_compimm_eq_0 get x = Some (cond', args')
   \/ combine_compimm_eq_1 get x = Some (cond', args')
   \/ combine_compimm_ne_1 get x = Some (cond', args')) ->
  map tyv args' = type_of_condition cond'.
Proof.
  intros x cond' args' H.
  destruct H as [H | [H | [H | H]]];
  functional inversion H; subst;
  match goal with [ G: get _ = Some (Op _ _) |- _ ] => destruct (GT _ _ _ G) as [A _] end;
  simpl in A; simpl; try rewrite type_of_condition_negate; exact A.
Qed.

Lemma combine_cond_type:
  forall cond args cond' args',
  combine_cond get cond args = Some (cond', args') ->
  map tyv args' = type_of_condition cond'.
Proof.
  intros. functional inversion H; subst; eapply combine_compimm_type; eauto 6.
Qed.

Lemma combine_addr_32_type:
  forall addr args addr' args',
  combine_addr_32 get addr args = Some (addr', args') ->
  map tyv args' = type_of_addressing32 addr'.
Proof.
  intros. functional inversion H; subst.
  match goal with [ G: get _ = Some (Op _ _) |- _ ] => destruct (GT _ _ _ G) as [A _] end.
  match goal with [ O: offset_addressing _ _ = Some _ |- _ ] =>
    unfold type_of_addressing32; rewrite (offset_addressing_type_gen Tint _ _ _ O) end.
  exact A.
Qed.

Lemma combine_addr_64_type:
  forall addr args addr' args',
  combine_addr_64 get addr args = Some (addr', args') ->
  map tyv args' = type_of_addressing64 addr'.
Proof.
  intros. functional inversion H; subst.
  match goal with [ G: get _ = Some (Op _ _) |- _ ] => destruct (GT _ _ _ G) as [A _] end.
  match goal with [ O: offset_addressing _ _ = Some _ |- _ ] =>
    unfold type_of_addressing64; rewrite (offset_addressing_type_gen Tlong _ _ _ O) end.
  exact A.
Qed.

Lemma combine_addr_type:
  forall addr args addr' args',
  combine_addr get addr args = Some (addr', args') ->
  map tyv args' = type_of_addressing addr'.
Proof.
  intros addr args addr' args' C.
  unfold combine_addr in C. rewrite ptr64_true in C.
  rewrite type_of_addressing_64. eapply combine_addr_64_type; eauto.
Qed.

Ltac imm_case :=
  left; split; [congruence|];
  match goal with [ G: get _ = Some (Op _ _) |- _ ] =>
    let A := fresh "A" in
    destruct (GT _ _ _ G) as [A _]; simpl in A; simpl; split; [exact A | reflexivity]
  end.

Ltac move_case :=
  right; simpl in *;
  match goal with [ TY: _ :: _ :: _ = _ :: _ :: _ |- _ ] =>
    let TX := fresh "TX" in let TYY := fresh "TYY" in let TARGS := fresh "TARGS" in
    injection TY as TX TYY TARGS;
    eexists; split; [reflexivity|]; split; [reflexivity|]; simpl; assumption
  end.

Theorem combine_op_type:
  forall op args op' args',
  combine_op get op args = Some (op', args') ->
  map tyv args = fst (type_of_operation op) ->
  (op' <> Omove
   /\ map tyv args' = fst (type_of_operation op')
   /\ snd (type_of_operation op') = snd (type_of_operation op))
  \/ (exists x, op' = Omove /\ args' = x :: nil /\ tyv x = snd (type_of_operation op)).
Proof.
  intros op args op' args' H TY. functional inversion H; subst.
  (* lea *)
  - left. split; [congruence|].
    match goal with [ C: combine_addr_32 _ _ _ = Some _ |- _ ] =>
      pose proof (combine_addr_32_type _ _ _ _ C) as CT end.
    simpl. rewrite CT. auto.
  (* leal *)
  - left. split; [congruence|].
    match goal with [ C: combine_addr_64 _ _ _ = Some _ |- _ ] =>
      pose proof (combine_addr_64_type _ _ _ _ C) as CT end.
    simpl. rewrite CT. auto.
  (* andimm, orimm, xorimm, andlimm, orlimm, xorlimm *)
  - imm_case.
  - imm_case.
  - imm_case.
  - imm_case.
  - imm_case.
  - imm_case.
  (* cmp folded *)
  - left. split; [congruence|]. simpl. auto.
  - left. split; [congruence|]. simpl. auto.
  (* cmp combined *)
  - left. split; [congruence|].
    match goal with [ C: combine_cond _ _ _ = Some _ |- _ ] =>
      pose proof (combine_cond_type _ _ _ _ C) as CT end.
    simpl. rewrite CT. auto.
  (* sel folded to a move, both arms *)
  - move_case.
  - move_case.
  (* sel with equal arms *)
  - move_case.
  (* sel, the arms exchanged under the negated condition *)
  - left. split; [congruence|]. simpl in TY. injection TY as TX TYY TARGS.
    match goal with [ C: combine_cond _ _ _ = Some _ |- _ ] =>
      pose proof (combine_cond_type _ _ _ _ C) as CT end.
    simpl. rewrite TX, TYY, CT, type_of_condition_negate. auto.
  (* sel, the combined condition *)
  - left. split; [congruence|]. simpl in TY. injection TY as TX TYY TARGS.
    match goal with [ C: combine_cond _ _ _ = Some _ |- _ ] =>
      pose proof (combine_cond_type _ _ _ _ C) as CT end.
    simpl. rewrite TX, TYY, CT. auto.
Qed.

End COMBINE_TYPED.

(** [combine_op] returns no result on a move. *)

Lemma combine_op_move_none:
  forall get args, combine_op get Omove args = None.
Proof.
  reflexivity.
Qed.

(** * Operations *)

(** The test of [combine_op] and the clause of the predicate of RTL on
  the condition of a select. *)

Lemma select_swap_false_supported:
  forall c, SelectOp.select_swap c = false -> sel_condition_supported c.
Proof.
  destruct c; simpl; auto; destruct c; simpl; auto; congruence.
Qed.

Lemma select_swap_true_supported:
  forall c, SelectOp.select_swap c = true -> sel_condition_supported (negate_condition c).
Proof.
  destruct c; simpl; try congruence; destruct c; simpl; auto; congruence.
Qed.

Lemma offset_addressing_wf:
  forall a n a', offset_addressing a n = Some a' -> wf_operation (Olea a) -> wf_operation (Olea a').
Proof.
  unfold offset_addressing; intros.
  destruct (addressing_valid (offset_addressing_total a n)); inv H.
  destruct a; simpl in *; auto.
Qed.

Theorem combine_op_wf:
  forall get, get_ops wf_operation get ->
  forall op args op' args',
  combine_op get op args = Some (op', args') ->
  wf_operation op -> wf_operation op'.
Proof.
  intros get GO op args op' args' H WF. functional inversion H; subst; try exact Logic.I.
  (* lea *)
  - match goal with [ HA: combine_addr_32 _ _ _ = Some _ |- _ ] =>
      functional inversion HA; subst end.
    match goal with [ G: get _ = Some (Op (Olea _) _) |- _ ] =>
      generalize (GO _ _ _ G); intro WF1 end.
    eapply offset_addressing_wf; eauto.
  (* sel, the arms exchanged under the negated condition *)
  - simpl in WF. destruct WF as [TY _]. simpl. split; auto. apply select_swap_true_supported; auto.
  (* sel, the combined condition *)
  - simpl in WF. destruct WF as [TY _]. simpl. split; auto. apply select_swap_false_supported; auto.
Qed.

(** * Identifiers *)

Lemma offset_addressing_globals:
  forall a n a', offset_addressing a n = Some a' -> globals_addressing a' = globals_addressing a.
Proof.
  unfold offset_addressing; intros.
  destruct (addressing_valid (offset_addressing_total a n)); inv H.
  destruct a; reflexivity.
Qed.

Section COMBINE_GLOBALS.

Variable P: ident -> Prop.
Variable get: valnum -> option rhs.
Hypothesis GO: get_ops (op_globals_ok P) get.

Lemma combine_addr_32_globals:
  forall addr args addr' args',
  combine_addr_32 get addr args = Some (addr', args') ->
  forall id, In id (globals_addressing addr') -> P id.
Proof.
  intros addr args addr' args' C id IN.
  functional inversion C; subst.
  match goal with
  | [ G: get _ = Some (Op (Olea ?a) _), O: offset_addressing ?a _ = Some _ |- _ ] =>
      rewrite (offset_addressing_globals _ _ _ O) in IN; exact (GO _ _ _ G id IN)
  end.
Qed.

Lemma combine_addr_64_globals:
  forall addr args addr' args',
  combine_addr_64 get addr args = Some (addr', args') ->
  forall id, In id (globals_addressing addr') -> P id.
Proof.
  intros addr args addr' args' C id IN.
  functional inversion C; subst.
  match goal with
  | [ G: get _ = Some (Op (Oleal ?a) _), O: offset_addressing ?a _ = Some _ |- _ ] =>
      rewrite (offset_addressing_globals _ _ _ O) in IN; exact (GO _ _ _ G id IN)
  end.
Qed.

Theorem combine_addr_globals:
  forall addr args addr' args',
  combine_addr get addr args = Some (addr', args') ->
  forall id, In id (globals_addressing addr') -> P id.
Proof.
  intros addr args addr' args' C id IN.
  unfold combine_addr in C. rewrite ptr64_true in C.
  eapply combine_addr_64_globals; eauto.
Qed.

Theorem combine_op_globals:
  forall op args op' args',
  combine_op get op args = Some (op', args') ->
  op_globals_ok P op'.
Proof.
  intros op args op' args' C id IN.
  functional inversion C; subst; simpl in IN; try contradiction.
  all: first [ solve [ eapply combine_addr_32_globals; eauto ]
             | solve [ eapply combine_addr_64_globals; eauto ] ].
Qed.

End COMBINE_GLOBALS.
