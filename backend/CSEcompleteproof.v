(** Completeness of CSE: the final theorem, assembled from its pieces. *)

Require compcert.backend.CSEcomplete.
Require compcert.backend.CSEcomplete_program.

Theorem transf_program_complete_holds : compcert.backend.CSEcomplete.transf_program_complete.
Proof.
  exact compcert.backend.CSEcomplete_program.transf_program_complete_proved.
Qed.
