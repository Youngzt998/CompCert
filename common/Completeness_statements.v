(** The statements of the composition theorems of [Completeness], as one proposition. *)

Require Import Coqlib Errors.
Require Import Completeness.

Definition composition_statements : Prop :=
  complete_compose_statement
  /\ accepts_compose_statement
  /\ complete_weaken_statement
  /\ preserves_complete_statement.
