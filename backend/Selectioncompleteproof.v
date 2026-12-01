(** Completeness of Selection: the final theorem, assembled from its pieces. *)

Require compcert.backend.Selectioncomplete.
Require compcert.backend.Selectioncomplete_root.

Theorem transf_program_complete_holds : compcert.backend.Selectioncomplete.transf_program_complete.
Proof.
  exact compcert.backend.Selectioncomplete_root.transf_program_complete_proved.
Qed.
