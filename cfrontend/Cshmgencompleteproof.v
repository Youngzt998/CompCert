(** Completeness of Cshmgen: the final theorem, assembled from its pieces. *)

Require compcert.cfrontend.Cshmgencomplete.
Require compcert.cfrontend.Cshmgencomplete_wf.

Theorem transf_program_complete_holds : compcert.cfrontend.Cshmgencomplete.transf_program_complete.
Proof.
  exact compcert.cfrontend.Cshmgencomplete_wf.transf_program_complete_proved.
Qed.
