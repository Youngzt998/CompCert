(** Completeness of the check of the well-formedness of CompCert C
  programs: the statement. *)

Require Import Coqlib Errors.
Require Import Csyntax.
Require SimplExprcomplete Cwfcheck.

(** [Cwfcheck.check_program] returns [OK tt] on every program that
  satisfies [SimplExprcomplete.wf_program].  The statement is proved in
  [Cwfcheckcompleteproof].  [Cwfchecksoundproof] proves the converse,
  [Cwfcheck.check_program_sound_statement]. *)

Definition check_program_complete : Prop :=
  forall p: program,
  SimplExprcomplete.wf_program p -> Cwfcheck.check_program p = OK tt.
