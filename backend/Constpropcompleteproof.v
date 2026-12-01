(** Completeness of Constprop: the final theorem, assembled from its pieces. *)

Require compcert.backend.Constpropcomplete.
Require compcert.backend.Constpropcomplete_program.

Theorem transf_program_complete_holds : compcert.backend.Constpropcomplete.transf_program_complete.
Proof.
  exact compcert.backend.Constpropcomplete_program.transf_program_complete_proved.
Qed.
