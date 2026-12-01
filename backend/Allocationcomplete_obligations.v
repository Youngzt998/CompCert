(** Completeness of the pass [Allocation]: the two obligations on the
  register allocation computed in Coq, and the proof that the
  statement of the pass follows from them. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Import Completeness Completeness_transform.
Require Tailcallcomplete Tunnelingcomplete.
Require Import RTLlimits.
Require Allocationtarget LTLwfcheck LTLwfchecksoundproof.
Require Import Spillalloc Allocation.
Require Allocationcomplete.

(** On a function of a well-formed RTL program, the type inference
  succeeds.  [Allocation.transf_function] then returns the answer of
  the external allocator, which passed [LTLwfcheck.check_function]
  and is therefore well formed, or the result of
  [Allocation.transf_function_fallback], which is the LTL function
  that [Spillalloc.transf_function] computes if
  [Allocation.check_function_invariant] accepts it.  The statement of
  the pass therefore follows from two propositions on
  [Spillalloc.transf_function], which are stated here and proved in
  the files that import this one. *)

(** * The two obligations *)

(** The validation against the equations that
  [Spillalloc.transf_function] returns, "every pseudo-register is in
  its slot", accepts the LTL function that it returns, for every
  well-formed function and every typing of this function. *)

Definition spillalloc_validated : Prop :=
  forall f env,
  Tailcallcomplete.wf_function f -> wt_function f env ->
  check_function_invariant f (fst (Spillalloc.transf_function f env)) env
    (eqs_of_locs (snd (Spillalloc.transf_function f env))) = OK tt.

(** The LTL function that [Spillalloc.transf_function] returns is well
  formed, for every well-formed function that is within the limits
  and every typing of this function. *)

Definition spillalloc_well_formed : Prop :=
  forall f env,
  Tailcallcomplete.wf_function f -> wf_limits_function size_budget f ->
  wt_function f env ->
  Tunnelingcomplete.wf_function (fst (Spillalloc.transf_function f env)).

(** * The statement of the pass follows from the two obligations *)

Theorem complete_of_obligations:
  spillalloc_validated -> spillalloc_well_formed ->
  Allocationcomplete.transf_program_complete.
Proof.
  intros VAL WF p (WFP & LIM).
  assert (FUN: forall id f, In (id, Gfun (Internal f)) (prog_defs p) ->
               exists tf, transf_function f = OK tf /\ Tunnelingcomplete.wf_function tf).
  { intros id f IN. destruct (proj1 WFP id f IN) as (WFF & _).
    generalize (LIM id f IN); intros LIMF.
    destruct (Tailcallcomplete.wf_typing f WFF) as (env0 & WT0).
    destruct (type_function_complete f env0 WT0) as (env & TY).
    assert (WT: wt_function f env) by (eapply type_function_correct; eauto).
    assert (FB: forall m, exists tf,
                transf_function_fallback f env m = OK tf /\ Tunnelingcomplete.wf_function tf).
    { intros m. unfold transf_function_fallback.
      change Allocationtarget.regalloc_fallback with (Some Spillalloc.transf_function).
      generalize (VAL f env WFF WT) (WF f env WFF LIMF WT).
      destruct (Spillalloc.transf_function f env) as [tf locs]; simpl. intros V W.
      rewrite V. simpl. eauto. }
    unfold transf_function. rewrite TY.
    destruct (regalloc f) as [tf|m]; auto.
    destruct (check_function f tf env) as [[]|m]; auto.
    destruct (Allocationtarget.check_wf tf) eqn:C; auto.
    exists tf; split; auto. apply LTLwfchecksoundproof.check_function_sound; exact C. }
  destruct (transform_partial_program_succeeds transf_function p) as (tp & TP).
  { intros id x IN. destruct (FUN id x IN) as (tx & A & _). eauto. }
  exists tp; split. exact TP.
  red; intros id tf IN.
  generalize (transform_partial_program_rel _ _ _ TP); intros REL.
  destruct (program_rel_internal_inv REL id tf IN) as (f & INF & TF).
  destruct (FUN id f INF) as (tf' & A & B). congruence.
Qed.
