(** Completeness of the pass [Deadcode]: specification. *)

Require Import Coqlib Errors Completeness.
Require Deadcode Tailcallcomplete.

(** * Completeness of the pass *)

(** The statement: [Deadcode.transf_program] succeeds on every
  well-formed RTL program and produces a well-formed RTL program.

  The pass has no error.  [Deadcode.analyze] applies
  [Deadcode.DS.fixpoint], the solver of [Kildall] for backward dataflow
  inequations, to the code of a function [f] and to the transfer
  function [Deadcode.transfer].  The solver takes one program point
  from a worklist at each step, and returns no result if it does not
  end in fewer than [PrimIter.num_iterations] steps.  In that case the
  analysis gives every program point the result [Deadcode.na_all f],
  in which every register that occurs in an instruction of [f] has the
  need [All] and every memory location is live.
  [Deadcode.transf_function] rewrites the instructions of [f]
  according to the result of the analysis and returns the function.

  The pass replaces an operation or a load whose result has the need
  [I Int.zero] by the operation [Ointconst Int.zero], which is well
  typed only if the result register has the type [Tint].  In a
  well-typed function, that every register with a need of the form
  [I m] has the type [Tint] is a property that holds for [NA.bot] and
  that is preserved by [NA.lub] and by the transfer function.  The
  module type [Kildall.BACKWARD_DATAFLOW_SOLVER] states that such a
  property holds for a result of the solver
  ([Deadcode.DS.fixpoint_invariant]).  In [Deadcode.na_all f], no
  register has a need of the form [I m]
  ([Deadcodeproof.ne_all_no_int]).

  The compiler applies the pass under
  [partial_if Compopts.optim_redundancy]: when the flag is off, it
  leaves the program unchanged.

  The value analysis of the pass reads
  [Compopts.propagate_float_constants] and [Compopts.va_strict], which
  are declared without a definition.  It also reads the result of the
  liveness analysis, whose solver [Liveness.DS.fixpoint] is declared
  by the same module type as [Deadcode.DS.fixpoint].  When the
  liveness analysis returns no result, [Liveness.last_uses] is the
  empty map.  The pass uses the result of the value analysis, and
  [Compopts.va_strict] again, to approximate the addresses of the
  memory accesses.  It checks none of these answers, and its output is
  well formed for every approximation.  The statement therefore has no
  hypothesis. *)

Definition transf_program_complete : Prop :=
  complete Tailcallcomplete.wf_program Deadcode.transf_program
           Tailcallcomplete.wf_program.
