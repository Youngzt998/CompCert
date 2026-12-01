(** Completeness of the pass [Debugvar]: specification. *)

Require Import Coqlib Errors Completeness.
Require Debugvar CleanupLabelscomplete.

(** The statement: [Debugvar.transf_program] succeeds on every
  well-formed Linear program and produces a Linear program that
  satisfies [CleanupLabelscomplete.wf_program_expanded], the predicate
  of the input of [Stacking].  After an instruction, the pass inserts
  at most two builtins, [EF_debug 3] and [EF_debug 4], for each
  variable that an [EF_debug 2] builtin of the function names.  The
  clause [wf_code_size] of a well-formed function bounds the size of
  the code with these insertions, and the same clause of the output
  bounds the size of the code as it is.

  The compiler applies the pass under [partial_if Compopts.debug]:
  when the flag is off, it leaves the program unchanged, and a
  well-formed program satisfies
  [CleanupLabelscomplete.wf_program_expanded].

  The pass has one error: [PrimIter.iterate], which has a definition,
  performs at most [PrimIter.num_iterations] - 1 steps of the analysis
  of a function, and none of them ends the analysis.  A step that does
  not end the analysis records a state at a label that had none, or
  removes a variable from the state recorded at a label.  A state has
  at most one entry for each variable that an [EF_debug 2] builtin of
  the function names.  The clause [wf_debug_budget] of a well-formed
  function therefore keeps the number of steps within this limit.

  The pass reads [Archi.win64], which is declared without a
  definition, through [Conventions1.destroyed_at_call]: at a call, the
  analysis removes from its state the variables held in a register
  that the call destroys.  The bounds above hold for either value of
  [Archi.win64].  The statement therefore has no hypothesis. *)

Definition transf_program_complete : Prop :=
  complete CleanupLabelscomplete.wf_program Debugvar.transf_program
           CleanupLabelscomplete.wf_program_expanded.
