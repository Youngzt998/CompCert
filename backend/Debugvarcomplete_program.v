(** Completeness of the pass [Debugvar]: the pass succeeds on every
  well-formed Linear program, and its output satisfies the predicate
  of the input of [Stacking].

  The pass transforms a program function by function.  On a
  well-formed function, the analysis ends within the number of steps
  of the bounded iteration, by the clause [wf_debug_budget], and the
  label map that it returns satisfies the invariant of the analysis.
  The image of the code of the function for this label map is
  related to the code by [tcode], from which the four clauses of the
  predicate of the output follow.  The external functions and the
  variables are those of the program. *)

Require Import Coqlib Errors AST.
Require Import Linear.
Require Import Completeness Completeness_transform.
Require Import Debugvar CleanupLabelscomplete.
Require Debugvarcomplete.
Require Import Debugvarcomplete_support Debugvarcomplete_analysis Debugvarcomplete_output.

(** The image of a well-formed function. *)

Theorem transf_function_complete:
  forall f, wf_function f ->
  exists tf, transf_function f = OK tf /\ wf_function_expanded tf.
Proof.
  intros f [GEN BUDGET].
  destruct (ana_function_ok f BUDGET) as (lm & ANA & OK).
  unfold transf_function. rewrite ANA. econstructor; split. reflexivity.
  assert (TC: tcode f.(fn_code) f.(fn_code) (transf_code lm (Some top) f.(fn_code))).
  { apply transf_code_tcode; auto. apply ostate_ok_top. }
  destruct GEN as [TY FR INS SZ].
  constructor.
- apply output_wt; auto. exact (tcode_inv _ _ _ TC).
- rewrite output_frame; auto.
- exact (output_wf_instrs _ _ INS (tcode_inv _ _ _ TC)).
- exact (output_code_size _ _ SZ TC).
Qed.

(** The statement of [Debugvarcomplete]. *)

Theorem transf_program_complete_proved:
  Debugvarcomplete.transf_program_complete.
Proof.
  intros p WF.
  destruct (transform_partial_program_succeeds_pred wf_function transf_function p)
    as [tp TP].
- intros f WFf. destruct (transf_function_complete f WFf) as (tf & A & B). eauto.
- exact WF.
- exists tp; split. exact TP.
  intros id tf IN.
  destruct (program_rel_internal_inv (transform_partial_program_rel _ _ _ TP) id tf IN)
    as (f & IN' & TF).
  destruct (transf_function_complete f (WF id f IN')) as (tf' & A & B).
  congruence.
Qed.
