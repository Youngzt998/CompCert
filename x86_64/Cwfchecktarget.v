(** The checker of the well-formedness of CompCert C programs that the
  compiler driver runs when the option [-fcheck-wf] is given.  A
  target without a checker defines [checker] as [None].  For x86 in
  64-bit mode, the checker is [Cwfcheck.check_program]. *)

Require Import Errors.
Require Csyntax Cwfcheck.

Definition checker : option (Csyntax.program -> res unit) :=
  Some Cwfcheck.check_program.
