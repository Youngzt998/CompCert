(** Completeness of Cminorgen: the final theorem, assembled from its pieces. *)

Require compcert.cfrontend.Cminorgencomplete.
Require compcert.cfrontend.Cminorgencomplete_clauses.

Theorem transf_program_complete_holds : compcert.cfrontend.Cminorgencomplete.transf_program_complete.
Proof.
  exact compcert.cfrontend.Cminorgencomplete_clauses.transl_program_complete.
Qed.
