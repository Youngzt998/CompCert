(** Soundness of the checker of the predicate of CompCert C: the final theorem, assembled from its pieces. *)

Require compcert.cfrontend.Cwfcheck.
Require compcert.cfrontend.Cwfchecksound_program.
Require compcert.cfrontend.Cwfchecksound_typing.

Theorem check_program_sound : compcert.cfrontend.Cwfcheck.check_program_sound_statement.
Proof.
  exact (compcert.cfrontend.Cwfchecksound_program.check_program_sound_derive compcert.cfrontend.Cwfchecksound_typing.check_wt_expr_sound).
Qed.
