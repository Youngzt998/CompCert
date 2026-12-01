(** Completeness of Debugvar: the final theorem, assembled from its pieces. *)

Require compcert.backend.Debugvarcomplete.
Require compcert.backend.Debugvarcomplete_program.

Theorem transf_program_complete_holds : compcert.backend.Debugvarcomplete.transf_program_complete.
Proof.
  exact compcert.backend.Debugvarcomplete_program.transf_program_complete_proved.
Qed.
