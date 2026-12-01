(** The checker of the well-formedness of CompCert C programs that the
  compiler driver runs when the option [-fcheck-wf] is given.  A
  target without a checker defines [checker] as [None].  x86 in 32-bit
  mode has no checker: the predicate of well-formedness of CompCert C
  and its checker are defined for x86 in 64-bit mode only. *)

Require Import Errors.
Require Csyntax.

Definition checker : option (Csyntax.program -> res unit) := None.
