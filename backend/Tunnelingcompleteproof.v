(** Completeness of Tunneling: the final theorem, assembled from its pieces. *)

Require compcert.backend.Tunnelingcomplete.
Require compcert.backend.Tunnelingcomplete_program.

Theorem transf_program_complete_holds : compcert.backend.Tunnelingcomplete.transf_program_complete.
Proof.
  exact compcert.backend.Tunnelingcomplete_program.transf_program_complete_proved.
Qed.
