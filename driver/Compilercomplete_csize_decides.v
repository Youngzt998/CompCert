(** The checker of the predicate of CompCert C joined with the clause on
  the size of a function decides this predicate.

  [Compilercomplete_csize] defines the predicate [wf_program_csize] and
  its checker [check_program_csize], which the compiler driver runs
  when the option [-fcheck-size] is given, and it proves that the
  checker is sound.  This file proves that the checker is complete,
  and therefore that it returns [OK tt] exactly on the programs that
  satisfy the predicate. *)

Require Import Coqlib Errors.
Require Csyntax.
Require SimplExprcomplete Cwfcheck.
Require Cwfcheckcomplete_statements Cwfcheckcompleteproof.
Require Import Csizecomplete_measures.
Require Import Compilercomplete_csize.

Local Open Scope error_monad_scope.

(** [check_program_csize] returns [OK tt] on every program that satisfies
  [wf_program_csize]: [Cwfcheck.check_program] succeeds by
  [Cwfcheckcompleteproof.check_program_complete_holds], and
  [csize_within_dec] is [true] by
  [Csizecomplete_measures.csize_within_dec_correct]. *)

Theorem check_program_csize_complete:
  forall p, wf_program_csize p -> check_program_csize p = OK tt.
Proof.
  unfold check_program_csize; intros p (WF & CS).
  rewrite (Cwfcheckcompleteproof.check_program_complete_holds p WF).
  cbn [bind].
  apply csize_within_dec_correct in CS. rewrite CS. reflexivity.
Qed.

(** [check_program_csize] decides [wf_program_csize].  The first
  direction is [Compilercomplete_csize.check_program_csize_sound]. *)

Theorem check_program_csize_decides:
  forall p, check_program_csize p = OK tt <-> wf_program_csize p.
Proof.
  intros p; split.
- apply check_program_csize_sound.
- apply check_program_csize_complete.
Qed.
