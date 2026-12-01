(** Completeness of Unusedglob: the final theorem, assembled from its pieces. *)

Require compcert.backend.Unusedglobcomplete.
Require compcert.backend.Unusedglobcomplete_program.

Theorem transf_program_complete_holds : compcert.backend.Unusedglobcomplete.transf_program_complete.
Proof.
  exact compcert.backend.Unusedglobcomplete_program.transf_program_complete_proved.
Qed.
