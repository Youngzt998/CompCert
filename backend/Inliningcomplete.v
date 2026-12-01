(** Completeness of the pass [Inlining]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import Maps AST Integers RTL.
Require Inlining Tailcallcomplete.

(** * The functions without a definition *)

(** [Inlining.inlining_analysis] and [Inlining.should_inline] are the
  two functions that the pass calls and that are declared without a
  definition.  The pass applies the first one to the program, and the
  second one to this result and to each internal function of the
  program, with its name.  The answers decide which functions are in
  the environment of the pass, that is, which calls it may expand.

  The pass expands a call or a tail call to a function of the
  environment only if two tests on the call pass, and keeps the call
  otherwise, as it keeps a call to a function outside the environment.
- The signature of the call agrees with the signature of the function
  as far as the typing of the output needs ([Inlining.call_test] for a
  call, [Inlining.tailcall_test] for a tail call).  The typing rules
  of RTL do not compare the signature of a call with the signature of
  the function that the call names, and the expansion moves the
  arguments of the call into the parameters of the copy of the
  function, and the register that the copy returns into the result
  register of the call.
- The copy of the function fits in the stack block of the function
  built, below [Ptrofs.max_signed] ([Inlining.stack_test_call] for a
  call, [Inlining.stack_test_tail] for a tail call).  The stack block
  of the function built holds the stack blocks of all the functions
  copied, and [Tailcallcomplete.wf_program] bounds the stack block of
  each function taken alone.

  The statement therefore has no hypothesis on the two functions. *)

(** * Completeness of the pass *)

(** The statement: [Inlining.transf_program] succeeds on every
  well-formed RTL program and produces a well-formed RTL program.

  The compiler applies the pass unconditionally: no flag of
  [Compopts] guards it in [Compiler.transf_rtl_program]. *)

Definition transf_program_complete : Prop :=
  complete Tailcallcomplete.wf_program
           Inlining.transf_program
           Tailcallcomplete.wf_program.
