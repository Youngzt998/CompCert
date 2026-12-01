(** Completeness of CleanupLabels: the final theorem, assembled from its pieces. *)

Require compcert.backend.CleanupLabelscomplete.
Require compcert.backend.CleanupLabelscomplete_program.

Theorem transf_program_complete_holds : compcert.backend.CleanupLabelscomplete.transf_program_complete.
Proof.
  exact compcert.backend.CleanupLabelscomplete_program.transf_program_complete_proved.
Qed.
