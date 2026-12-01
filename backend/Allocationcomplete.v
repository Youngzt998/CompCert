(** Completeness of the pass [Allocation]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import RTL RTLtyping.
Require Allocation Tailcallcomplete Tunnelingcomplete.

(** * Completeness of the pass *)

(** The predicate of well-formedness of RTL, the input language of the
  pass, is [Tailcallcomplete.wf_program].  The predicate of
  well-formedness of LTL, its output language, is
  [Tunnelingcomplete.wf_program]. *)

(** ** The register allocator *)

(** [Allocation.regalloc] is declared without a definition.  It maps an
  RTL function to an LTL function or to an error.  For every internal
  function [f], [Allocation.transf_function] infers the types [env] of
  the registers with [RTLtyping.type_function], calls
  [Allocation.regalloc] on [f], and gives the LTL function [tf] that it
  returns to the validator [Allocation.check_function].

  The type inference succeeds on a well-typed function
  ([RTLtyping.type_function_complete]), hence on every function of a
  well-formed RTL program.  The pass then fails in two cases:
  [Allocation.regalloc] returns an error, or the validator refuses
  [tf].  Both depend on the answer of [Allocation.regalloc], so no
  clause on the RTL program excludes them.

  The checks of the validator apply to the entry block of [tf] and to
  the blocks of [tf] at the nodes that the entry point of [f] reaches,
  each up to its first terminator.  The validator matches the block at
  such a node against the instruction of [f] at this node, and it
  checks the equations between the registers of [f] and the locations
  of [tf] by a dataflow analysis.  The solver of the analysis is
  [Allocation.DS.fixpoint_allnodes].  The module type
  [Kildall.BACKWARD_DATAFLOW_SOLVER] hides its definition and says
  nothing on the existence of a solution, and the validator refuses
  [tf] when the solver returns none.

  The validator checks neither the class of a register, nor the
  registers that [Asmgen] expects for the arguments and the result of
  an operation, nor the validity of a stack slot
  ([Lineartyping.slot_valid]), nor the size of the stack frame, nor the
  size of the code.  It asks nothing of the other blocks of [tf], nor
  of the instructions that follow the first terminator of a block.
  [Tunnelingcomplete.wf_function] states what the passes after
  [Allocation] need of [tf].  Its clauses on the instructions range
  over every block, up to the first terminator of the block. *)

(** The hypothesis on [Allocation.regalloc].  Let [f] be a well-formed
  RTL function, and [env] the types that the type inference gives to
  its registers.  Applied to [f], [Allocation.regalloc] returns an LTL
  function, the validator accepts this function, and this function is
  well formed.  The acceptance by the validator includes the existence
  of a solution of its dataflow analysis.

  [Tailcallcomplete.wf_function] bounds neither the number of
  instructions of [f] nor the number of arguments of its calls, and it
  admits a parameter of type [Xany32] that the calling conventions
  pass on the stack.  [Tunnelingcomplete.wf_function] bounds the size
  of the code, the size of the stack frame and the number of labels of
  [tf], and on a 64-bit target it admits no access to a stack slot of
  type [Tany32].  An LTL function that the validator accepts has a
  block for every instruction that the entry point of [f] reaches.  On
  a function [f] with more such instructions than these bounds allow,
  and on a function [f] whose first instruction passes such a
  parameter to a call, no LTL function is both accepted and well
  formed.  The hypothesis assumes one for every well-formed [f]: it
  asks more than an allocator can give on these functions. *)

Definition regalloc_spec : Prop :=
  forall (f: RTL.function) (env: regenv),
  Tailcallcomplete.wf_function f ->
  type_function f = OK env ->
  exists tf,
    Allocation.regalloc f = OK tf
    /\ Allocation.check_function f tf env = OK tt
    /\ Tunnelingcomplete.wf_function tf.

(** ** The statement *)

(** Under the hypothesis on [Allocation.regalloc],
  [Allocation.transf_program] succeeds on every well-formed RTL program
  and produces a well-formed LTL program.

  The pass also reads [Archi.win64], which is declared without a
  definition, through the calling conventions:
  [Conventions.tailcall_is_possible] in the type inference,
  [Conventions1.loc_arguments] and [Conventions1.is_callee_save] in the
  validator.  The type inference succeeds on a well-typed function for
  either value of [Archi.win64], and the hypothesis on
  [Allocation.regalloc] is stated on the validator as it is.  The
  statement therefore has no hypothesis on [Archi.win64]. *)

Definition transf_program_complete : Prop :=
  regalloc_spec ->
  complete Tailcallcomplete.wf_program Allocation.transf_program
           Tunnelingcomplete.wf_program.
