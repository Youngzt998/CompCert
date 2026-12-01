(** Limits of the back end on RTL: the pass [Unusedglob] keeps the
  limits.

  The pass removes definitions and leaves the others as they are: a
  definition of the image of a program is a definition of the program
  ([Unusedglobcomplete_support.image_defs]). *)

Require Import Coqlib Errors AST RTL.
Require Import Unusedglob Unusedglobproof Unusedglobcomplete_support.
Require Import RTLlimits RTLlimitscomplete.

Theorem unusedglob_keeps_limits_holds: unusedglob_keeps_limits.
Proof.
  intros B p tp WF LIM TR id f IN.
  destruct (transf_program_match _ _ TR) as (u & USED & MATCH).
  apply LIM with id.
  exact (image_defs p tp u MATCH id (Gfun (Internal f)) IN).
Qed.
