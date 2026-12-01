(** Completeness of the pass [Stacking]: specification. *)

Require Import Coqlib Errors Completeness.
Require Stacking CleanupLabelscomplete Asmgencomplete.

(** The statement: [Stacking.transf_program] succeeds on every
  well-formed Linear program and produces a well-formed Mach program.

  The input of the pass is the output of [CleanupLabels] or, when the
  flag [Compopts.debug] is set, the output of [Debugvar].  The
  predicate on the input is [CleanupLabelscomplete.wf_program_expanded],
  the predicate of Linear programs after [Debugvar];
  [CleanupLabelscomplete.wf_program], the predicate of the output of
  [CleanupLabels], implies it.

  The pass reads [Archi.win64], which is declared without a
  definition, through [Stacklayout.fe_ofs_arg],
  [Conventions1.is_callee_save] and [Conventions1.loc_arguments].  The
  two tests of [Stacking.transf_function] are clauses of the input
  predicate, stated with the same functions.  For either value of
  [Archi.win64], every register that the pass saves and restores is
  an integer register or an XMM register, and their number is at most
  [CleanupLabelscomplete.callee_save_count].  The statement therefore
  has no hypothesis. *)

Definition transf_program_complete : Prop :=
  complete CleanupLabelscomplete.wf_program_expanded Stacking.transf_program
           Asmgencomplete.wf_program.
