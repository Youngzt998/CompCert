(** The checker of the well-formedness of CompCert C programs that the
  compiler driver runs when the option [-fcheck-wf] is given.  A
  target without a checker defines [checker] as [None].  For x86 in
  64-bit mode, the checker is
  [Compilercomplete_checker.check_program_limits]: the checker of
  [Cwfcheck], followed by the check that the RTL program that the
  passes from CompCert C to RTL return is within the limits of the
  back end. *)

Require Import Errors.
Require Csyntax Compilercomplete_checker.

Definition checker : option (Csyntax.program -> res unit) :=
  Some Compilercomplete_checker.check_program_limits.
