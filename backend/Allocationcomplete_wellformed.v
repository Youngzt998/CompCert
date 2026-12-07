(** Completeness of the pass [Allocation]: the well-formedness of the
  register allocation computed in Coq, by the clause of the predicate
  of LTL. *)

Require Import Coqlib Maps Errors AST Registers RTL RTLtyping LTL.
Require Tailcallcomplete Tunnelingcomplete.
Require Import RTLlimits.
Require Spillalloc.
Require Import Allocationcomplete_obligations.

(** [Allocationcomplete_obligations.spillalloc_well_formed] states
  that the LTL function that [Spillalloc.transf_function] computes
  satisfies [Tunnelingcomplete.wf_function].  This file states five
  propositions, one for each clause of this predicate, and proves
  that [spillalloc_well_formed] follows from them.  The five
  propositions are proved in the files that import this one. *)

(** * The propositions *)

(** [clause_holds C]: the LTL function that
  [Spillalloc.transf_function] computes satisfies the clause [C], for
  every well-formed function that is within the limits and every
  typing of this function. *)

Definition clause_holds (C: LTL.function -> Prop) : Prop :=
  forall f env,
  Tailcallcomplete.wf_function f -> wf_limits_function size_budget f ->
  wt_function f env ->
  C (fst (Spillalloc.transf_function f env)).

(** One proposition for each clause of
  [Tunnelingcomplete.wf_function]. *)

Definition spillalloc_code_well_typed : Prop :=
  clause_holds Tunnelingcomplete.code_well_typed.
Definition spillalloc_frame_bounded : Prop :=
  clause_holds Tunnelingcomplete.frame_bounded.
Definition spillalloc_instrs_well_formed : Prop :=
  clause_holds Tunnelingcomplete.instrs_well_formed.
Definition spillalloc_code_size_bounded : Prop :=
  clause_holds Tunnelingcomplete.code_size_bounded.
Definition spillalloc_debug_analysis_bounded : Prop :=
  clause_holds Tunnelingcomplete.debug_analysis_bounded.

(** * The well-formedness follows from the five propositions *)

Theorem well_formed_of_clauses:
  spillalloc_code_well_typed -> spillalloc_frame_bounded ->
  spillalloc_instrs_well_formed -> spillalloc_code_size_bounded ->
  spillalloc_debug_analysis_bounded ->
  spillalloc_well_formed.
Proof.
  intros C1 C2 C3 C4 C5 f env WFF LIM WT. unfold Tunnelingcomplete.wf_function.
  split. apply C1; auto. split. apply C2; auto. split. apply C3; auto.
  split. apply C4; auto. apply C5; auto.
Qed.
