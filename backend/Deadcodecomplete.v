(** Completeness of the pass [Deadcode]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import Maps AST RTL NeedDomain.
Require ValueAnalysis Deadcode Tailcallcomplete.

(** * Completeness of the pass *)

(** ** The solver of the neededness analysis *)

(** [Deadcode.analyze] applies [Deadcode.DS.fixpoint], the solver of
  [Kildall] for backward dataflow inequations, to the code of a
  function and to the transfer function [Deadcode.transfer].  The
  module type [Kildall.BACKWARD_DATAFLOW_SOLVER] declares this function
  without a definition and states one property of it: a result
  satisfies the dataflow inequations.  The pass needs two other
  properties.

  The analysis returns a result.  [Deadcode.transf_function] fails
  when it returns none, and this is the one error of the pass.

  Any property that holds for [NA.bot] and that is preserved by
  [NA.lub] and by the transfer function also holds for the result.
  The pass replaces an operation or a load whose result has the need
  [I Int.zero] by the operation [Ointconst Int.zero], which is well
  typed only if the result register has the type [Tint].  In a
  well-typed function, that every register with a need of the form
  [I m] has the type [Tint] is a property of this kind.  The dataflow
  inequations bound a result from below, and a result above the least
  one can record the need [I Int.zero] for a register of another
  type. *)

(** The hypothesis on [Deadcode.DS.fixpoint].

  The first conjunct: on every internal function [f] of a well-formed
  RTL program [p], the analysis returns a result.  Its other arguments
  are those that [Deadcode.transf_program] gives it: the map
  [prog_defmap p] of the definitions of [p] and the result of the
  value analysis of [f].  The solver that [Kildall] implements takes
  one program point from a worklist at each step, and returns no
  result if it does not end in fewer than [PrimIter.num_iterations]
  steps.  It takes every program point of the function at least once,
  and [Tailcallcomplete.wf_program] does not bound the number of
  instructions of a function.  The first conjunct therefore assumes a
  number of steps that suffices for functions of every size.

  The second conjunct: the preservation of properties, for every code,
  every transfer function [transf] and every property [P].  The solver
  that [Kildall] implements builds its result from [NA.bot] with
  [NA.lub] and [transf], and [Kildall.DATAFLOW_SOLVER] states the
  corresponding property of the forward solver as
  [fixpoint_invariant]. *)

Definition analysis_spec : Prop :=
  (forall (p: RTL.program) (id: ident) (f: RTL.function),
     Tailcallcomplete.wf_program p ->
     In (id, Gfun (Internal f)) p.(prog_defs) ->
     Deadcode.analyze f (prog_defmap p)
                      (ValueAnalysis.analyze (ValueAnalysis.romem_for p) f)
     <> None)
  /\
  (forall (code: PTree.t instruction) (transf: positive -> NA.t -> NA.t)
          (P: NA.t -> Prop) (res: PMap.t NA.t) (pc: positive),
     P NA.bot ->
     (forall x y, P x -> P y -> P (NA.lub x y)) ->
     (forall n x, P x -> P (transf n x)) ->
     Deadcode.DS.fixpoint code successors_instr transf = Some res ->
     P res!!pc).

(** ** The statement *)

(** Under the hypothesis on the solver, [Deadcode.transf_program]
  succeeds on every well-formed RTL program and produces a well-formed
  RTL program.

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
  hypothesis on these functions. *)

Definition transf_program_complete : Prop :=
  analysis_spec ->
  complete Tailcallcomplete.wf_program Deadcode.transf_program
           Tailcallcomplete.wf_program.
