(** Limits of the back end on RTL: the passes over RTL other than
  [Inlining] keep the limits.

  [RTLlimitscomplete.rtl_passes_keep_limits] is the conjunction of
  the statements of [Tailcall], [Renumber], [Constprop], [CSE],
  [Deadcode] and [Unusedglob].  The file of each pass proves the
  statement of the pass. *)

Require Import RTLlimitscomplete.
Require RTLlimitscomplete_tailcall RTLlimitscomplete_renumber.
Require RTLlimitscomplete_constprop RTLlimitscomplete_cse.
Require RTLlimitscomplete_deadcode RTLlimitscomplete_unusedglob.

Theorem rtl_passes_keep_limits_holds: rtl_passes_keep_limits.
Proof.
  exact (conj RTLlimitscomplete_tailcall.tailcall_keeps_limits_holds
        (conj RTLlimitscomplete_renumber.renumber_keeps_limits_holds
        (conj RTLlimitscomplete_constprop.constprop_keeps_limits_holds
        (conj RTLlimitscomplete_cse.cse_keeps_limits_holds
        (conj RTLlimitscomplete_deadcode.deadcode_keeps_limits_holds
              RTLlimitscomplete_unusedglob.unusedglob_keeps_limits_holds))))).
Qed.
