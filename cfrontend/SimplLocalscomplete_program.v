(** Completeness of the pass [SimplLocals]: the pass succeeds on every
  well-formed program and its output is well formed.

  This file assembles the clauses: the success of the pass
  ([SimplLocalscomplete_success]), the typing of the output
  ([SimplLocalscomplete_typing]), its variables and temporaries
  ([SimplLocalscomplete_locals]), its control flow
  ([SimplLocalscomplete_control]), and its references to global
  definitions with the clauses on the global definitions
  ([SimplLocalscomplete_globals]). *)

Require Import Coqlib Errors Maps Integers AST Linking.
Require Import Ctypes Cop Clight.
Require Import Completeness Cshmgencomplete SimplLocalscomplete.
Require Import SimplLocals SimplLocalsproof.
Require Import SimplLocalscomplete_support SimplLocalscomplete_success.
Require Import SimplLocalscomplete_typing SimplLocalscomplete_locals.
Require Import SimplLocalscomplete_control SimplLocalscomplete_globals.

(** The image of a well-formed function is a well-formed function of
  the image of the program. *)

Lemma transf_function_wf:
  forall p p' f tf,
  transf_program p = OK p' ->
  wf_function p f -> transf_function f = OK tf ->
  Cshmgencomplete.wf_function p' tf.
Proof.
  intros p p' f tf TP WF TF.
  assert (CE: prog_comp_env p' = prog_comp_env p)
    by (eapply transf_program_comp_env; eauto).
  destruct (transf_function_vars_temps (prog_comp_env p) f tf TF
              (wf_params_storable _ _ WF) (wf_vars_complete _ _ WF)
              (wf_temps_declared _ _ WF) (wf_stack_bounded _ _ WF))
    as (V1 & V2 & V3).
  destruct (transf_function_control f tf TF
              (wf_exits_ok _ _ WF) (wf_labels_wf _ _ WF) (wf_switch_keys _ _ WF))
    as (K1 & K2 & K3).
  constructor.
  - rewrite CE. eapply transf_function_typed; eauto.
  - rewrite CE. exact V1.
  - exact V2.
  - rewrite CE. exact V3.
  - exact K1.
  - exact K2.
  - exact K3.
  - eapply transf_function_globals; eauto. apply (wf_globals_ok _ _ WF).
Qed.

(** The image of a well-formed program is well formed. *)

Theorem transf_program_wf:
  forall p p',
  wf_program p -> transf_program p = OK p' -> Cshmgencomplete.wf_program p'.
Proof.
  intros p p' (WFF & EXT & HELP & PUB & INIT & CNT) TP.
  destruct (transf_program_globdefs p p' TP) as (E1 & E2 & E3 & E4 & E5).
  split; [| split; [| split; [| split; [| split]]]]; auto.
  intros id tf IN.
  destruct (transf_program_internal_inv _ _ _ _ TP IN) as (f & INF & TF).
  eapply transf_function_wf; eauto.
Qed.

(** The statement of [SimplLocalscomplete]. *)

Theorem transf_program_complete_proved: transf_program_complete.
Proof.
  unfold transf_program_complete, complete. intros p WF.
  destruct (transf_program_succeeds p WF) as (p' & TP).
  exists p'; split; auto.
  eapply transf_program_wf; eauto.
Qed.
