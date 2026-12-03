(** Completeness of the pass [Constprop]: specification. *)

Require Import Coqlib Errors Completeness.

(** * Completeness of the pass *)

Require Constprop Tailcallcomplete.

(** The pass cannot fail: [Constprop.transf_program] has type
  [RTL.program -> RTL.program].  The statement is that it maps a
  well-formed RTL program to a well-formed RTL program.

  The compiler applies the pass under [total_if Compopts.optim_constprop]:
  when the flag is off, it leaves the program unchanged.

  The pass rewrites the instructions of a function according to the
  result of the value analysis [ValueAnalysis.analyze].  The analysis
  and the rewriting read five functions that are declared without a
  definition, and use their answers unchecked.

  [Compopts.va_strict] chooses between the strict and the conservative
  mode of the analysis, [Compopts.propagate_float_constants] says
  whether the analysis records the value of a floating-point constant,
  and [Liveness.DS.fixpoint], the solver of the liveness analysis that
  the module type [Kildall.BACKWARD_DATAFLOW_SOLVER] declares, decides
  which registers the analysis forgets after an instruction.  For
  every answer, a register of a well-formed function to which the
  analysis gives a known number or a known address has the type of
  this number or, for an address, the type [Tptr], and a known address
  of a global symbol comes from an instruction or from an initializer
  that names this symbol.

  [Compopts.generate_float_constants] says whether the pass writes a
  known floating-point number as a constant, which has the type of
  this number.

  [SelectOp.symbol_is_relocatable] chooses the operation that the pass
  writes for a result that is a known address of a global symbol:
  [Oindirectsymbol] if the symbol is relocatable and the offset is
  zero, none if it is relocatable and the offset is not zero, [Oleal]
  with the addressing mode [Aglobal] otherwise.  Both operations have
  the type [Tptr] and name this symbol alone.

  The statement therefore has no hypothesis. *)

Definition transf_program_complete : Prop :=
  preserves Tailcallcomplete.wf_program
            Constprop.transf_program
            Tailcallcomplete.wf_program.
