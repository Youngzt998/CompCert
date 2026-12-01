(** Completeness of SimplLocals: the final theorem, assembled from its pieces. *)

Require compcert.cfrontend.SimplLocalscomplete.
Require compcert.cfrontend.SimplLocalscomplete_program.

Theorem transf_program_complete_holds : compcert.cfrontend.SimplLocalscomplete.transf_program_complete.
Proof.
  exact compcert.cfrontend.SimplLocalscomplete_program.transf_program_complete_proved.
Qed.
