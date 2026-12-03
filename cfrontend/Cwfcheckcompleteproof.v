(** Completeness of the check of the well-formedness of CompCert C
  programs: the final theorem. *)

Require Import Coqlib Errors AST.
Require Import Csyntax.
Require Import SimplExprcomplete Cwfcheck.
Require Import Cwfcheckcomplete_statements.
Require Import Cwfcheckcomplete_typing Cwfcheckcomplete_program.

Local Open Scope error_monad_scope.

(** [Cwfcheck.check_program] returns [OK tt] on every well-formed
  program.  Each check of the sequence succeeds by the lemma on it:
  the check of the typing by [Cwfcheckcomplete_typing], with the
  clauses [wf_names_norepet] and [wf_source_form] of every function,
  and the other checks by [Cwfcheckcomplete_program]. *)

Theorem check_program_complete_holds: check_program_complete.
Proof.
  intros p (WT & WF & EXT & HLP & PUB & INI & CNT).
  unfold check_program. cbv zeta.
  rewrite check_functions_complete by exact WF. cbn [bind].
  rewrite check_wt_program_complete; [ | exact WT | ].
  2: { intros id f IN. split.
       - exact (wf_names_norepet _ _ (WF id f IN)).
       - exact (wf_source_form _ _ (WF id f IN)). }
  cbn [bind].
  rewrite check_externals_well_declared_complete by exact EXT. cbn [bind].
  rewrite check_helpers_declared_complete by exact HLP. cbn [bind].
  rewrite check_public_defined_complete by exact PUB. cbn [bind].
  rewrite check_init_refs_ok_complete by exact INI. cbn [bind].
  apply check_defs_count_bounded_complete. exact CNT.
Qed.
