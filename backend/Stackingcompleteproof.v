(** Completeness of Stacking: the final theorem, assembled from its pieces. *)

Require compcert.backend.Stackingcomplete.
Require compcert.backend.Stackingcomplete_program.

Theorem transf_program_complete_holds : compcert.backend.Stackingcomplete.transf_program_complete.
Proof.
  exact compcert.backend.Stackingcomplete_program.transf_program_complete_proved.
Qed.
