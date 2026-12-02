(** The checker of the well-formedness of CompCert C programs that the
  compiler driver runs when the option [-fcheck-wf] is given.  A
  target without a checker defines [checker] as [None].  x86 in 32-bit
  mode has no checker: the predicate of well-formedness of CompCert C
  and its checker are defined for x86 in 64-bit mode only.

  The file also defines the size checker of CompCert C programs, which
  the compiler driver runs when the option [-fcheck-size] is given.  A
  target without a size checker defines [size_checker] as [None].  x86
  in 32-bit mode has no size checker: the clause of CompCert C on the
  size of a function and its checker are defined for x86 in 64-bit
  mode only. *)

Require Import Errors.
Require Csyntax.

Definition checker : option (Csyntax.program -> res unit) := None.

Definition size_checker : option (Csyntax.program -> res unit) := None.
