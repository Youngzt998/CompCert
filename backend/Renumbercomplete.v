(** Completeness of the pass [Renumber]: specification. *)

Require Import Coqlib Errors Completeness.
Require Renumber Tailcallcomplete.

(** * Completeness of the pass *)

(** The pass cannot fail: [Renumber.transf_program] has type
  [RTL.program -> RTL.program].  The statement is that it maps a
  well-formed RTL program to a well-formed RTL program.

  The compiler applies the pass twice.  The first application, after
  [Inlining], is unconditional.  The second one, after [Constprop], is
  under [total_if Compopts.optim_constprop]: when the flag is off, it
  leaves the program unchanged.

  Every function that the pass calls has a definition, so the
  statement has no hypothesis. *)

Definition transf_program_complete : Prop :=
  preserves Tailcallcomplete.wf_program Renumber.transf_program
            Tailcallcomplete.wf_program.
