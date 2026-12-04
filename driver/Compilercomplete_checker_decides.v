(** The checker of the predicate of CompCert C joined with the limits of
  the back end decides this predicate.

  [Compilercomplete.wf_program_limits] is the predicate of CompCert C
  joined with the limits of the back end.  [Compilercomplete_checker]
  defines its checker [check_program_limits], which the compiler
  driver runs on x86 in 64-bit mode when the option [-fcheck-wf] is
  given, and it proves that the checker is sound.  This file proves
  that the checker is complete, and therefore that it returns [OK tt]
  exactly on the programs that satisfy the predicate. *)

Require Import Coqlib Errors.
Require Csyntax.
Require SimplExprcomplete Cwfcheck.
Require Cwfcheckcomplete_statements Cwfcheckcompleteproof.
Require RTLlimits RTLlimitscomplete_decides.
Require Import Compilercomplete.
Require Compilercomplete_front.
Require Import Compilercomplete_checker.

(** The check of the clause [wf_rtl_limits] succeeds on every
  well-formed program that satisfies the clause.  The passes from
  CompCert C to RTL succeed on the program by
  [Compilercomplete_front.transf_c_program_to_rtl_complete_holds].
  The RTL program that they return is within the limits by the
  clause, and [RTLlimits.check_limits] is [true] on it by
  [RTLlimitscomplete_decides.check_limits_complete]. *)

Lemma check_rtl_limits_complete:
  forall p,
  SimplExprcomplete.wf_program p -> wf_rtl_limits p ->
  check_rtl_limits p = OK tt.
Proof.
  unfold check_rtl_limits; intros p WF LIM.
  destruct (Compilercomplete_front.transf_c_program_to_rtl_complete_holds p WF)
    as (rp & TR & _).
  rewrite TR. cbn [bind].
  rewrite (RTLlimitscomplete_decides.check_limits_complete _ _ (LIM rp TR)).
  reflexivity.
Qed.

(** [check_program_limits] returns [OK tt] on every program that
  satisfies [wf_program_limits]: [Cwfcheck.check_program] succeeds by
  [Cwfcheckcompleteproof.check_program_complete_holds], and the check
  of the clause on the limits succeeds by the lemma above. *)

Theorem check_program_limits_complete:
  forall p, wf_program_limits p -> check_program_limits p = OK tt.
Proof.
  unfold check_program_limits; intros p (WF & LIM).
  rewrite (Cwfcheckcompleteproof.check_program_complete_holds p WF).
  cbn [bind].
  apply check_rtl_limits_complete; auto.
Qed.

(** [check_program_limits] decides [wf_program_limits].  The first
  direction is [Compilercomplete_checker.check_program_limits_sound]. *)

Theorem check_program_limits_decides:
  forall p, check_program_limits p = OK tt <-> wf_program_limits p.
Proof.
  intros p; split.
- apply check_program_limits_sound.
- apply check_program_limits_complete.
Qed.
