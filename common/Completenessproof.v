(** Composition theorems of Completeness: the final theorem, assembled from its pieces. *)

Require compcert.common.Completeness_compose.
Require compcert.common.Completeness_statements.

Theorem composition_statements_proved : compcert.common.Completeness_statements.composition_statements.
Proof.
  exact compcert.common.Completeness_compose.composition_statements_hold.
Qed.
