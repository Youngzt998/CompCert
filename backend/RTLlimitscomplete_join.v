(** Limits of the back end on RTL: the statement of a pass on the
  limits joined to its completeness statement.

  The completeness statement of a pass over RTL is about
  [Tailcallcomplete.wf_program], and the statement of the pass on the
  limits says that it keeps [RTLlimits.wf_limits]: for every budget
  ([RTLlimits.keeps_limits]) or, for [Inlining], for the budgets from
  [RTLlimits.size_budget] on.  The three lemmas of this file give,
  from both, the completeness of the pass between the conjunction of
  the two predicates and itself, for the same budgets.  The proof of
  the completeness statement is used as it is. *)

Require Import Coqlib Errors Completeness.
Require Import RTL.
Require Tailcallcomplete.
Require Import RTLlimits.

(** A pass that can fail: [CSE], [Deadcode] and [Unusedglob]. *)

Lemma join_rtl_pass:
  forall B transf,
  complete Tailcallcomplete.wf_program transf Tailcallcomplete.wf_program ->
  keeps_limits transf ->
  complete (fun p => Tailcallcomplete.wf_program p /\ wf_limits B p) transf
           (fun p => Tailcallcomplete.wf_program p /\ wf_limits B p).
Proof.
  intros B transf COMPL KEEPS p (WF & LIM).
  destruct (COMPL p WF) as (p' & EQ & WF').
  exists p'; split; auto. split; auto.
  exact (KEEPS B p p' WF LIM EQ).
Qed.

(** A pass that can fail and whose statement on the limits is for the
  budgets from [size_budget] on: [Inlining].  The lemma holds for
  every such budget, [size_budget] among them. *)

Lemma join_rtl_pass_from_size_budget:
  forall B transf,
  complete Tailcallcomplete.wf_program transf Tailcallcomplete.wf_program ->
  (forall B' p p',
   size_budget <= B' ->
   Tailcallcomplete.wf_program p -> wf_limits B' p ->
   transf p = OK p' -> wf_limits B' p') ->
  size_budget <= B ->
  complete (fun p => Tailcallcomplete.wf_program p /\ wf_limits B p) transf
           (fun p => Tailcallcomplete.wf_program p /\ wf_limits B p).
Proof.
  intros B transf COMPL KEEPS LE p (WF & LIM).
  destruct (COMPL p WF) as (p' & EQ & WF').
  exists p'; split; auto. split; auto.
  exact (KEEPS B p p' LE WF LIM EQ).
Qed.

(** A pass that cannot fail: [Tailcall], [Renumber] and [Constprop].
  The statement of such a pass [transf] on the limits is
  [keeps_limits (fun p => OK (transf p))]. *)

Lemma join_rtl_total_pass:
  forall B (transf: program -> program),
  preserves Tailcallcomplete.wf_program transf Tailcallcomplete.wf_program ->
  keeps_limits (fun p => OK (transf p)) ->
  preserves (fun p => Tailcallcomplete.wf_program p /\ wf_limits B p) transf
            (fun p => Tailcallcomplete.wf_program p /\ wf_limits B p).
Proof.
  intros B transf PRES KEEPS p (WF & LIM). split.
- exact (PRES p WF).
- exact (KEEPS B p (transf p) WF LIM eq_refl).
Qed.
