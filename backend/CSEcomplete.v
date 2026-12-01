(** Completeness of the pass [CSE]: specification. *)

Require Import Coqlib Errors Completeness.
Require CSE Tailcallcomplete.

(** * Completeness of the pass *)

(** The statement: [CSE.transf_program] succeeds on every well-formed RTL
  program and produces a well-formed RTL program.

  The pass has one error: [CSE.transf_function] fails if [CSE.analyze],
  which computes the numbering before each instruction of a function,
  returns no result.  [CSE.analyze] applies [CSE.Solver.fixpoint], the
  solver of [Kildall] for dataflow inequations over extended basic
  blocks.  The solver takes one program point from a worklist at each
  step.  It runs for a number of steps that it computes from the code
  of the function, and that exceeds the number of program points it
  can take.  The module type [Kildall.BBLOCK_SOLVER] states that the
  solver returns a result on every input
  ([CSE.Solver.fixpoint_defined]).

  The compiler applies the pass under [partial_if Compopts.optim_CSE]:
  when the flag is off, it leaves the program unchanged.

  The value analysis [CSE.vanalyze] reads [Compopts.va_strict] and
  [Compopts.propagate_float_constants], which are declared without a
  definition.  It calls two other solvers, [Liveness.DS] and
  [ValueAnalysis.DS], and replaces a missing result of either by a
  default one.  [CSE.transfer] uses the result of the value analysis,
  and [Compopts.va_strict] again, to decide which equations involving
  memory loads hold after a store or a block copy.  The pass checks
  none of these answers.  The statement therefore has no hypothesis. *)

Definition transf_program_complete : Prop :=
  complete Tailcallcomplete.wf_program CSE.transf_program
           Tailcallcomplete.wf_program.
