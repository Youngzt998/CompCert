(** The size clause of CompCert C gives the limits of the back end: the final theorem. *)

Require compcert.driver.Csizecomplete.
Require compcert.driver.Csizecomplete_cminorgen.
Require compcert.driver.Csizecomplete_cshmgen.
Require compcert.driver.Csizecomplete_passes.
Require compcert.driver.Csizecomplete_rtlgen.
Require compcert.driver.Csizecomplete_selection.
Require compcert.driver.Csizecomplete_simplexpr.
Require compcert.driver.Csizecomplete_simpllocals.

Theorem csize_gives_limits_at_holds : compcert.driver.Csizecomplete.csize_gives_limits_at.
Proof.
  exact (compcert.driver.Csizecomplete_passes.csize_gives_limits_at_of_passes compcert.driver.Csizecomplete_simplexpr.simplexpr_keeps_csize_holds compcert.driver.Csizecomplete_simpllocals.simpllocals_keeps_csize_holds compcert.driver.Csizecomplete_cshmgen.cshmgen_keeps_csize_holds compcert.driver.Csizecomplete_cminorgen.cminorgen_keeps_csize_holds compcert.driver.Csizecomplete_selection.selection_keeps_csize_holds compcert.driver.Csizecomplete_rtlgen.rtlgen_keeps_csize_holds).
Qed.
