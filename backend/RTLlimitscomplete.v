(** Limits of the back end on RTL: specification of their preservation
  by the passes over RTL and of the soundness of their checker. *)

Require Import Coqlib Errors.
Require Import RTL.
Require Tailcall Inlining Renumber Constprop CSE Deadcode Unusedglob.
Require Tailcallcomplete.
Require Import RTLlimits.

(** * Preservation by the passes over RTL *)

(** [RTLlimits.wf_limits] is a predicate on RTL programs, stated
  beside [Tailcallcomplete.wf_program].  The seven passes over RTL run
  between [RTLgen] and [Allocation].  The statements of this section
  say that each of them keeps the predicate, so that, for a budget
  from [RTLlimits.size_budget] on, it holds of the input of
  [Allocation] when it holds of the output of [RTLgen].

  There is one statement per pass, about the function of the pass
  that [Compiler.transf_rtl_program] applies.  For every pass except
  [Inlining], the statement is [RTLlimits.keeps_limits] of this
  function.  [Tailcall.transf_program], [Renumber.transf_program] and
  [Constprop.transf_program] cannot fail.  The operator [@@] of
  [Compiler] applies such a function [f] as [fun p => OK (f p)], and
  the statement is about this function.

  The compiler applies [Renumber] twice, and the statement of
  [Renumber] serves both applications.  It applies [Tailcall] under
  [total_if Compopts.optim_tailcalls], [Constprop] and [Renumber]
  after it under [total_if Compopts.optim_constprop], [CSE] under
  [partial_if Compopts.optim_CSE] and [Deadcode] under
  [partial_if Compopts.optim_redundancy].  When the flag is off, the
  output of the pass is its input. *)

Definition tailcall_keeps_limits : Prop :=
  keeps_limits (fun p => OK (Tailcall.transf_program p)).

(** The statement of [Inlining] differs from the six others.  An
  expansion can multiply the size of a function, so the pass can keep
  the limits only through a test of the size of the function that it
  builds against one budget, [RTLlimits.size_budget].  A function
  that passes this test satisfies the clause on the size for the
  budgets from [size_budget] on, and the statement is about these
  budgets.  The pass does not have this test yet. *)

Definition inlining_keeps_limits : Prop :=
  forall B p p',
  size_budget <= B ->
  Tailcallcomplete.wf_program p -> wf_limits B p ->
  Inlining.transf_program p = OK p' -> wf_limits B p'.

Definition renumber_keeps_limits : Prop :=
  keeps_limits (fun p => OK (Renumber.transf_program p)).

Definition constprop_keeps_limits : Prop :=
  keeps_limits (fun p => OK (Constprop.transf_program p)).

Definition cse_keeps_limits : Prop :=
  keeps_limits CSE.transf_program.

Definition deadcode_keeps_limits : Prop :=
  keeps_limits Deadcode.transf_program.

Definition unusedglob_keeps_limits : Prop :=
  keeps_limits Unusedglob.transform_program.

(** The six statements of the form [keeps_limits], together: every
  pass over RTL other than [Inlining] keeps the limits for every
  budget. *)

Definition rtl_passes_keep_limits : Prop :=
  tailcall_keeps_limits
  /\ renumber_keeps_limits
  /\ constprop_keeps_limits
  /\ cse_keeps_limits
  /\ deadcode_keeps_limits
  /\ unusedglob_keeps_limits.

(** * Soundness of the checker *)

(** [RTLlimits.check_limits] is sound: if it returns [true] on a
  budget and a program, the program is within the limits for this
  budget.  The statement is proved in [RTLlimitscomplete_checker]. *)

Definition check_limits_sound_statement : Prop :=
  forall B p, check_limits B p = true -> wf_limits B p.
