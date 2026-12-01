(** Completeness of the pass [Cshmgen]: the pass succeeds on every
  well-formed program and its output is well formed.

  This file assembles the clauses: the translation and the typing of
  the expressions ([Cshmgencomplete_typing]) and of the statements and
  functions ([Cshmgencomplete_stmts]), the control flow
  ([Cshmgencomplete_control]), the temporaries, the memory chunks and
  the stack ([Cshmgencomplete_locals]), the references to global
  identifiers ([Cshmgencomplete_globals]), and the global definitions
  with the success of the pass on a program
  ([Cshmgencomplete_program]). *)

Require Import Coqlib Errors Maps Integers.
Require Import AST Linking Builtins.
Require Import Ctypes Cop Clight Csharpminor.
Require Import Cshmgen.
Require Import Completeness.
Require Selectioncomplete.
Require Import Cshmgencomplete Cminorgencomplete.
Require Import Cshmgencomplete_support Cshmgencomplete_typing Cshmgencomplete_stmts.
Require Import Cshmgencomplete_control Cshmgencomplete_locals.
Require Import Cshmgencomplete_globals Cshmgencomplete_program.

(** A well-formed function translates to a well-typed function. *)

Lemma transl_function_succeeds:
  forall p f, Cshmgencomplete.wf_function p f ->
  exists tf, transl_function (prog_comp_env p) f = OK tf /\ wt_function tf.
Proof.
  intros p f WF.
  apply transl_function_typed.
  - intros te. apply transl_expr_lvalue_wt.
  - apply (wf_typed _ _ WF).
  - apply (wf_vars_complete _ _ WF).
Qed.

(** The translation of a well-formed function of the program [p] is a
  well-formed function of a program [tp] that keeps the usable
  identifiers and the external functions of [p]. *)

Lemma transl_function_wf:
  forall p tp f tf,
  Cshmgencomplete.wf_function p f ->
  transl_function (prog_comp_env p) f = OK tf ->
  (forall id, Cshmgencomplete.global_usable p id -> Completeness.global_usable tp id) ->
  (forall id ef, (prog_defmap tp)!id = Some (Gfun (AST.External ef)) ->
     exists targs tres cc, (prog_defmap p)!id = Some (Gfun (External ef targs tres cc))) ->
  Cminorgencomplete.wf_function tp tf.
Proof.
  intros p tp f tf WF TF USABLE EXTERNALS.
  destruct (transl_function_succeeds p f WF) as (tf' & TF' & WT).
  rewrite TF in TF'. inv TF'.
  destruct (transl_function_control _ _ _ TF) as (K1 & K2 & K3 & K4).
  destruct (transl_function_locals _ _ _ TF) as (L1 & L2 & L3).
  destruct (transl_function_globals p f tf' tp TF (wf_globals_ok _ _ WF) USABLE EXTERNALS)
    as (G1 & G2).
  constructor.
  - exact WT.
  - apply L1. apply (wf_temps_declared _ _ WF).
  - apply K1. apply (wf_exits_ok _ _ WF).
  - apply K2. apply (wf_typed _ _ WF).
  - apply K3. apply (wf_labels_wf _ _ WF).
  - apply L3. apply (wf_stack_bounded _ _ WF).
  - apply K4. apply (Cshmgencomplete.wf_switch_keys _ _ WF).
  - exact L2.
  - exact G1.
  - exact G2.
Qed.

(** The statement of [Cshmgencomplete]. *)

Theorem transf_program_complete_proved: Cshmgencomplete.transf_program_complete.
Proof.
  unfold Cshmgencomplete.transf_program_complete, complete. intros p WF.
  assert (WFF: forall id f, In (id, Gfun (Internal f)) (prog_defs p) ->
               Cshmgencomplete.wf_function p f).
  { exact (proj1 WF). }
  assert (FUN: forall id f, In (id, Gfun (Internal f)) (prog_defs p) ->
               exists tf, transl_function (prog_comp_env p) f = OK tf).
  { intros id f IN.
    destruct (transl_function_succeeds p f (WFF id f IN)) as (tf & TF & _). eauto. }
  destruct (transl_program_complete p WF FUN)
    as (tp & TP & SRC & USABLE & EXTERNALS & H1 & H2 & H3 & H4).
  exists tp; split; auto.
  split; [ | auto].
  intros id tf IN. destruct (SRC id tf IN) as (f & INF & TF).
  eapply transl_function_wf; eauto.
Qed.
