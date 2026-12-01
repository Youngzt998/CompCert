(** Composition of the completeness theorems along the compiler: the final theorem, assembled from its pieces. *)

Require compcert.driver.Compilercomplete.
Require compcert.driver.Compilercomplete_compose.

Theorem composition_statements_proved : compcert.driver.Compilercomplete.composition_statements.
Proof.
  exact compcert.driver.Compilercomplete_compose.composition_statements_hold.
Qed.
