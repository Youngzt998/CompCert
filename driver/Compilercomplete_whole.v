(** Completeness of the whole compiler: the final theorem. *)

Require Import Errors Completeness.
Require Csyntax Compiler.
Require Import Compilercomplete.
Require Compilercomplete_limits.
Require RTLlimitscompleteproof RTLlimitscomplete_inlining.
Require Allocationcompleteproof.

(** [Compiler.transf_c_program] succeeds on every CompCert C program
  that is well formed and within the limits of the back end
  ([Compilercomplete.wf_program_limits]).  The theorem applies the
  derivation [Compilercomplete_limits.transf_c_program_limits_compose]
  to its three premises: the six passes over RTL other than [Inlining]
  keep the limits, [Inlining] keeps them, and [Allocation] is complete
  on the well-formed RTL programs that are within the limits.  The
  derivation itself uses the completeness theorems of the other
  nineteen passes. *)

Theorem transf_c_program_limits_complete_holds:
  transf_c_program_limits_complete.
Proof.
  exact (Compilercomplete_limits.transf_c_program_limits_compose
           RTLlimitscompleteproof.rtl_passes_keep_limits_holds
           RTLlimitscomplete_inlining.inlining_keeps_limits_holds
           Allocationcompleteproof.transf_program_complete_holds).
Qed.

(** The same statement written out: for every well-formed CompCert C
  program within the limits there is an Asm program that the compiler
  returns. *)

Corollary transf_c_program_succeeds:
  forall p: Csyntax.program,
  wf_program_limits p ->
  exists tp, Compiler.transf_c_program p = OK tp.
Proof.
  exact transf_c_program_limits_complete_holds.
Qed.
