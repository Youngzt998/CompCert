(** Completeness of Asmgen: the final theorem, assembled from its pieces. *)

Require compcert.x86.Asmgencomplete.
Require compcert.x86.Asmgencomplete_success.

Theorem transf_program_complete_holds : compcert.x86.Asmgencomplete.transf_program_complete.
Proof.
  exact compcert.x86.Asmgencomplete_success.transf_program_complete_proved.
Qed.
