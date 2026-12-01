(** Completeness of Tailcall: the final theorem, assembled from its pieces. *)

Require compcert.backend.Tailcallcomplete.
Require compcert.backend.Tailcallcomplete_program.

Theorem transf_program_complete_holds : compcert.backend.Tailcallcomplete.transf_program_complete.
Proof.
  exact compcert.backend.Tailcallcomplete_program.transf_program_complete_proved.
Qed.
