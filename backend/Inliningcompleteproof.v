(** Completeness of Inlining: the final theorem, assembled from its pieces. *)

Require compcert.backend.Inliningcomplete.
Require compcert.backend.Inliningcomplete_program.

Theorem transf_program_complete_holds : compcert.backend.Inliningcomplete.transf_program_complete.
Proof.
  exact compcert.backend.Inliningcomplete_program.transf_program_complete_proved.
Qed.
