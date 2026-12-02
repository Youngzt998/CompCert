(** The checker of the well-formedness of CompCert C programs that the
  compiler driver runs when the option [-fcheck-wf] is given.  A
  target without a checker defines [checker] as [None].  For x86 in
  64-bit mode, the checker is
  [Compilercomplete_checker.check_program_limits]: the checker of
  [Cwfcheck], followed by the check that the RTL program that the
  passes from CompCert C to RTL return is within the limits of the
  back end.

  The file also defines the size checker of CompCert C programs, which
  the compiler driver runs when the option [-fcheck-size] is given.  A
  target without a size checker defines [size_checker] as [None].  For
  x86 in 64-bit mode, the size checker is
  [Compilercomplete_csize.check_program_csize]: the checker of
  [Cwfcheck], followed by the function that decides the clause of
  CompCert C on the size of a function. *)

Require Import Errors.
Require Csyntax Compilercomplete_checker Compilercomplete_csize.

Definition checker : option (Csyntax.program -> res unit) :=
  Some Compilercomplete_checker.check_program_limits.

Definition size_checker : option (Csyntax.program -> res unit) :=
  Some Compilercomplete_csize.check_program_csize.
