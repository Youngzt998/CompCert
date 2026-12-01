(** Completeness of SimplExpr: the final theorem, assembled from its pieces. *)

Require compcert.cfrontend.SimplExprcomplete.
Require compcert.cfrontend.SimplExprcomplete_control.
Require compcert.cfrontend.SimplExprcomplete_declared.
Require compcert.cfrontend.SimplExprcomplete_globals.
Require compcert.cfrontend.SimplExprcomplete_split.
Require compcert.cfrontend.SimplExprcomplete_success.
Require compcert.cfrontend.SimplExprcomplete_typing.

Theorem transf_program_complete_holds : compcert.cfrontend.SimplExprcomplete.transf_program_complete.
Proof.
  exact (compcert.cfrontend.SimplExprcomplete_split.derive compcert.cfrontend.SimplExprcomplete_success.success_holds compcert.cfrontend.SimplExprcomplete_typing.typing_statement_holds compcert.cfrontend.SimplExprcomplete_declared.temps_statement_holds compcert.cfrontend.SimplExprcomplete_control.control_statement_holds compcert.cfrontend.SimplExprcomplete_globals.globals_statement_holds).
Qed.
