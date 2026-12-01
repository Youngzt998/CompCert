(** Completeness of Linearize: the final theorem, assembled from its pieces. *)

Require compcert.backend.Linearizecomplete.
Require compcert.backend.Linearizecomplete_program.

Theorem transf_program_complete_holds : compcert.backend.Linearizecomplete.transf_program_complete.
Proof.
  exact compcert.backend.Linearizecomplete_program.transf_program_complete_proved.
Qed.
