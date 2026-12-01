(** Completeness of the compiler on the predicate of CompCert C joined
  with the limits of the back end: the checker of this predicate and
  its soundness.

  [Compilercomplete.wf_program_limits] is the predicate of CompCert C
  joined with the limits of the back end.  This file defines the
  function [check_program_limits], which takes a CompCert C program
  and returns [OK tt] only if the program satisfies this predicate,
  and it proves that the function is sound. *)

Require Import Coqlib Errors.
Require Import Compiler Compilercomplete.
Require Csyntax.
Require Cwfcheck Cwfchecksoundproof.
Require RTLlimits RTLlimitscomplete_checker.

Local Open Scope error_monad_scope.

(** * The checker *)

(** The check of the clause [wf_rtl_limits].  It applies the passes
  from CompCert C to RTL to the program and runs
  [RTLlimits.check_limits], for the budget [RTLlimits.size_budget],
  on the RTL program that they return.  If this check fails, the
  error message names the clause.  If one of the passes fails, the
  result is the error of this pass. *)

Definition check_rtl_limits (p: Csyntax.program) : res unit :=
  do rp <- transf_c_program_to_rtl p;
  if RTLlimits.check_limits RTLlimits.size_budget rp
  then OK tt
  else Error (msg "wf_rtl_limits: a function is too large for the back end, or a signature has an argument of type any32").

(** [check_program_limits p] succeeds only if the program [p]
  satisfies [wf_program_limits p].  It runs [Cwfcheck.check_program],
  the checker of [SimplExprcomplete.wf_program], and then the check
  of the clause on the limits. *)

Definition check_program_limits (p: Csyntax.program) : res unit :=
  do _ <- Cwfcheck.check_program p;
  check_rtl_limits p.

(** * Soundness *)

(** If the check of the clause succeeds, the passes from CompCert C to
  RTL have returned an RTL program on which [RTLlimits.check_limits]
  is [true], and this program is within the limits by
  [RTLlimitscomplete_checker.check_limits_sound]. *)

Lemma check_rtl_limits_sound:
  forall p, check_rtl_limits p = OK tt -> wf_rtl_limits p.
Proof.
  unfold check_rtl_limits, wf_rtl_limits; intros p CHECK rp TR.
  monadInv CHECK.
  assert (E: x = rp) by congruence. subst x.
  destruct (RTLlimits.check_limits RTLlimits.size_budget rp) eqn:LIM;
    try discriminate.
  exact (RTLlimitscomplete_checker.check_limits_sound _ _ LIM).
Qed.

(** [check_program_limits] is sound: if it returns [OK tt], the program
  is well formed, by [Cwfchecksoundproof.check_program_sound], and it
  is within the limits. *)

Theorem check_program_limits_sound:
  forall p, check_program_limits p = OK tt -> wf_program_limits p.
Proof.
  unfold check_program_limits; intros p CHECK.
  monadInv CHECK. destruct x. split.
- exact (Cwfchecksoundproof.check_program_sound p EQ).
- exact (check_rtl_limits_sound p EQ0).
Qed.
