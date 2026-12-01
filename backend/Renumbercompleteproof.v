(** Completeness of Renumber: the final theorem, assembled from its pieces. *)

Require compcert.backend.Renumbercomplete.
Require compcert.backend.Renumbercomplete_program.

Theorem transf_program_complete_holds : compcert.backend.Renumbercomplete.transf_program_complete.
Proof.
  exact compcert.backend.Renumbercomplete_program.transf_program_complete_proved.
Qed.
