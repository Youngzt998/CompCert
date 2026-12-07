(** The clause of CompCert C on the size of a function: the statement
  that it gives the limits of the back end.

  [RTLlimits.wf_limits] states the limits of the back end as a
  predicate on RTL programs: the size of every function is within a
  budget, and no signature has an argument of type [Xany32].
  [Compilercomplete.wf_rtl_limits] states these limits of a CompCert C
  program through the RTL program that the passes from CompCert C to
  RTL return for it.

  [Csizecomplete_measures] defines a clause on the syntax of a
  CompCert C program: [csize_program B] for a budget [B], and
  [csize_within] for the budget of the back end.  This file states
  that the clause gives the limits: when the six passes from
  CompCert C to RTL succeed on a well-formed CompCert C program that
  satisfies the clause, the RTL program that they return is within
  the limits.  The statement has no hypothesis on a function that is
  declared without a definition: it is about every answer of the
  functions of this kind that the six passes call.

  The file states this for every budget ([csize_gives_limits_at]) and
  for the budget of the back end ([csize_gives_limits]). *)

Require Import Coqlib Errors.
Require Csyntax RTL.
Require SimplExprcomplete.
Require Import RTLsize RTLlimits.
Require Compilercomplete.
Require Import Csizecomplete_measures.

(** * The clause gives the limits for every budget *)

(** For every budget [B]: on a well-formed CompCert C program whose
  functions satisfy the clause on the size for [B], the RTL program
  that [Compilercomplete.transf_c_program_to_rtl] returns is within
  the limits for [B].  The statement is proved in
  [Csizecompleteproof]. *)

Definition csize_gives_limits_at : Prop :=
  forall (B: Z) (p: Csyntax.program) (rp: RTL.program),
  SimplExprcomplete.wf_program p ->
  csize_program B p ->
  Compilercomplete.transf_c_program_to_rtl p = OK rp ->
  wf_limits B rp.

(** * The clause gives the limits for the budget of the back end *)

(** The same statement for the budget [RTLsize.size_budget], which is
  the budget of [Compilercomplete.wf_rtl_limits]: a well-formed
  CompCert C program that satisfies [csize_within] satisfies
  [Compilercomplete.wf_rtl_limits].  [Csizecomplete_passes] proves
  that the statement for every budget implies this statement. *)

Definition csize_gives_limits : Prop :=
  forall (p: Csyntax.program) (rp: RTL.program),
  SimplExprcomplete.wf_program p ->
  csize_within p ->
  Compilercomplete.transf_c_program_to_rtl p = OK rp ->
  wf_limits size_budget rp.
