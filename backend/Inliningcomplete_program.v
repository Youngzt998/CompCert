(** Completeness of the pass [Inlining]: the pass succeeds on every
  well-formed RTL program and its output is well formed.

  [Inlining.transf_program] transforms a program definition by
  definition.  The pass succeeds because the stack block of every
  function of a well-formed program is within the bound of
  [Tailcallcomplete.wf_stacksize] ([Inliningcomplete_support]).  Each
  clause of [Tailcallcomplete.wf_program] holds of the output:
  - the output of the pass on a function is described by
    [output_described] ([Inliningcomplete_described]); a described
    function is well typed ([Inliningcomplete_typing]), its
    instructions are well formed and they name identifiers that are
    usable in the output ([Inliningcomplete_refs]);
  - the stack block of a function of the output is within the bound
    ([Inliningcomplete_support]);
  - the output has the names, the public identifiers, the entry point
    and the variables of the program ([Completeness_transform]). *)

Require Import Coqlib Maps Errors Integers.
Require Import AST Linking.
Require Import Op Registers RTL RTLtyping.
Require Import Completeness Completeness_transform.
Require Import Asmgencomplete Tailcallcomplete.
Require Import Inlining Inliningspec Inliningcomplete.
Require Import Inliningcomplete_support Inliningcomplete_described.
Require Import Inliningcomplete_typing Inliningcomplete_refs.

Theorem transf_program_wf:
  forall p, wf_program p ->
  exists p', transf_program p = OK p' /\ wf_program p'.
Proof.
  intros p (WFF & PUB & INIT & CNT).
  destruct (transf_program_succeeds p) as [p' TP].
  { intros id f IN. destruct (WFF id f IN) as [WF _]. apply (wf_stacksize _ WF). }
  exists p'; split; auto.
  assert (REL: program_rel (fun g g' => transf_function (funenv_program p) g = OK g') p p').
  { apply transform_partial_program_rel. exact TP. }
  assert (TYP: forall id g, In (id, Gfun (Internal g)) p.(prog_defs) ->
               exists env, wt_function g env).
  { intros id g IN. destruct (WFF id g IN) as [WF _]. apply (wf_typing _ WF). }
  split; [ | split; [ | split]].
- intros id f' IN'.
  destruct (program_rel_internal_inv REL id f' IN') as (f & IN & TF).
  destruct (transf_function_described_holds p id f f' TYP IN TF) as [env D].
  destruct (WFF id f IN) as [WF _].
  destruct (described_instrs_refs_holds p p' env f f') as [WI RU]; auto.
  + intros id0 g IN0. destruct (WFF id0 g IN0) as [WF0 RU0].
    split; auto. apply (wf_instrs _ WF0).
  + exact (program_rel_global_usable REL).
  + exact (program_rel_call_usable REL).
  + split; auto. constructor.
    * exists env. apply described_wt_holds with p f; auto.
    * exact WI.
    * destruct (transf_function_total (funenv_program p) f (wf_stacksize _ WF))
        as (f'' & TF' & SZ & _).
      assert (f'' = f') by congruence. subst f''. exact SZ.
- exact (program_rel_public_defined REL PUB).
- exact (program_rel_init_refs_ok REL INIT).
- exact (program_rel_defs_count_bounded REL CNT).
Qed.

(** The statement of [Inliningcomplete]. *)

Theorem transf_program_complete_proved: Inliningcomplete.transf_program_complete.
Proof.
  exact transf_program_wf.
Qed.
