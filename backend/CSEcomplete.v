(** Completeness of the pass [CSE]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import AST RTL.
Require ValueAnalysis CSE Tailcallcomplete.

(** * Completeness of the pass *)

(** ** The solver of the analysis *)

(** The pass fails in one case: [CSE.analyze], which computes the
  numbering before each instruction of a function, returns no result.
  [CSE.analyze] applies [CSE.Solver.fixpoint], the solver of [Kildall]
  for dataflow inequations over extended basic blocks.  The module
  type [Kildall.BBLOCK_SOLVER] declares this function without a
  definition.  The solver that [Kildall] implements takes one program
  point from a worklist at each step, and returns no result if it does
  not end in fewer than [PrimIter.num_iterations] steps. *)

(** The hypothesis on the solver: on every internal function [f] of a
  well-formed RTL program [p], the analysis returns a result.  Its
  other arguments are those that [CSE.transf_program] gives it: the
  map [prog_defmap p] of the definitions of [p] and the result of the
  value analysis of [f].  The solver that [Kildall] implements takes
  every program point that the entry point of [f] reaches at least
  once, and [Tailcallcomplete.wf_program] does not bound the number of
  instructions of a function.  The hypothesis therefore assumes a
  number of steps that suffices for functions of every size. *)

Definition analysis_spec : Prop :=
  forall (p: program) (id: ident) (f: function),
  Tailcallcomplete.wf_program p ->
  In (id, Gfun (Internal f)) p.(prog_defs) ->
  CSE.analyze f (prog_defmap p) (CSE.vanalyze (ValueAnalysis.romem_for p) f)
  <> None.

(** ** The statement *)

(** The statement: under the hypothesis on the solver,
  [CSE.transf_program] succeeds on every well-formed RTL program and
  produces a well-formed RTL program.

  The compiler applies the pass under [partial_if Compopts.optim_CSE]:
  when the flag is off, it leaves the program unchanged.

  The value analysis [CSE.vanalyze] reads [Compopts.va_strict] and
  [Compopts.propagate_float_constants], which are declared without a
  definition.  It calls two other solvers, [Liveness.DS] and
  [ValueAnalysis.DS], and replaces a missing result of either by a
  default one.  [CSE.transfer] uses the result of the value analysis,
  and [Compopts.va_strict] again, to decide which equations involving
  memory loads hold after a store or a block copy.  The pass checks
  none of these answers.  The statement therefore has no hypothesis on
  these functions. *)

Definition transf_program_complete : Prop :=
  analysis_spec ->
  complete Tailcallcomplete.wf_program CSE.transf_program
           Tailcallcomplete.wf_program.
