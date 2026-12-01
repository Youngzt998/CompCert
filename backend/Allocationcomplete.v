(** Completeness of the pass [Allocation]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import RTL.
Require Allocation Tailcallcomplete Tunnelingcomplete RTLlimits.

(** * Completeness of the pass *)

(** The predicate of well-formedness of RTL, the input language of the
  pass, is [Tailcallcomplete.wf_program].  The predicate of
  well-formedness of LTL, its output language, is
  [Tunnelingcomplete.wf_program]. *)

(** ** The pass and the register allocator *)

(** [Allocation.regalloc] is declared without a definition.  For every
  internal function [f], [Allocation.transf_function] infers the types
  of the registers with [RTLtyping.type_function] and calls
  [Allocation.regalloc] on [f].  It returns the answer [tf] of
  [Allocation.regalloc] if the validator [Allocation.check_function]
  accepts [tf] and if [tf] passes [LTLwfcheck.check_function], which
  returns [true] only on a well-formed LTL function.  When
  [Allocation.regalloc] returns an error, when the validator refuses
  [tf] and when [tf] does not pass the check, the pass computes an LTL
  function without [Allocation.regalloc]: [Spillalloc.transf_function]
  keeps every register of [f] in a stack slot.  The pass validates
  this LTL function with [Allocation.check_function_invariant], which
  uses no solver of a dataflow analysis, and returns it when this
  validation accepts it.

  The type inference succeeds on a well-typed function
  ([RTLtyping.type_function_complete]).  The success of the pass and
  the well-formedness of its output then depend on no property of the
  answer of [Allocation.regalloc], and the statement has no hypothesis
  on it. *)

(** ** The limits *)

(** [Tailcallcomplete.wf_function] bounds neither the number of
  instructions of a function nor the number of arguments of its
  calls, and it admits a parameter of type [Xany32] that the calling
  conventions pass on the stack.  [Tunnelingcomplete.wf_function]
  bounds the size of the code, the size of the stack frame and the
  number of labels, and on a 64-bit target it admits no access to a
  stack slot of type [Tany32].  An LTL function that the pass returns
  has a block for every instruction that the entry point of the RTL
  function reaches.  The statement is therefore about the RTL programs
  that are well formed and within the limits of the back end,
  [RTLlimits.wf_limits], for the budget [RTLlimits.size_budget]. *)

(** ** The statement *)

(** [Allocation.transf_program] succeeds on every well-formed RTL
  program that is within the limits, and produces a well-formed LTL
  program.

  The pass also reads [Archi.win64], which is declared without a
  definition, through the calling conventions.  The type inference
  succeeds on a well-typed function for either value of
  [Archi.win64], and [Spillalloc.transf_function] follows the calling
  convention that this value selects.  The statement therefore has no
  hypothesis on [Archi.win64]. *)

Definition transf_program_complete : Prop :=
  complete (fun p => Tailcallcomplete.wf_program p
                     /\ RTLlimits.wf_limits RTLlimits.size_budget p)
           Allocation.transf_program
           Tunnelingcomplete.wf_program.
