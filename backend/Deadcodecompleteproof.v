(** Completeness of Deadcode: the final theorem, assembled from its pieces. *)

Require compcert.backend.Deadcodecomplete.
Require compcert.backend.Deadcodecomplete_program.

Theorem transf_program_complete_holds : compcert.backend.Deadcodecomplete.transf_program_complete.
Proof.
  exact compcert.backend.Deadcodecomplete_program.transf_program_complete_proved.
Qed.
