(** The passes over RTL other than Inlining keep the limits of the back end: the final theorem, assembled from its pieces. *)

Require compcert.backend.RTLlimitscomplete.
Require compcert.backend.RTLlimitscomplete_passes.

Theorem rtl_passes_keep_limits_holds : compcert.backend.RTLlimitscomplete.rtl_passes_keep_limits.
Proof.
  exact compcert.backend.RTLlimitscomplete_passes.rtl_passes_keep_limits_holds.
Qed.
