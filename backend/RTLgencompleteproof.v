(** Completeness of RTLgen: the final theorem, assembled from its pieces. *)

Require compcert.backend.RTLgencomplete.
Require compcert.backend.RTLgencomplete_root.

Theorem transf_program_complete_holds : compcert.backend.RTLgencomplete.transf_program_complete.
Proof.
  exact compcert.backend.RTLgencomplete_root.transf_program_complete_proved.
Qed.
