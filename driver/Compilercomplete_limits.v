(** Completeness of the compiler on the predicate of CompCert C joined
  with the limits of the back end.

  This file proves [transf_c_program_limits_compose_statement]: the
  statements that the passes over RTL keep the limits and the
  completeness of [Allocation] on the well-formed RTL programs that
  are within the limits imply that the compiler succeeds on every
  CompCert C program that is well formed and within the limits.  The
  proof follows the compiler in three parts: the passes from CompCert
  C to RTL, the passes over RTL, and the passes from RTL to Asm.  The
  predicate between the parts is the predicate of RTL joined with the
  limits for the budget [RTLlimits.size_budget].  The proof uses the
  completeness theorems of the seven passes over RTL, the composed
  theorems of [Compilercomplete_front] on the six passes from CompCert
  C to RTL and of [Compilercomplete_back] on the six passes from LTL
  to Asm, and the equations of [Compilercomplete_optim] and
  [Compilercomplete_back] on the functions of the driver. *)

Require Import Coqlib Errors Completeness.
Require Import Compiler Compilercomplete Compilercomplete_combinators.
Require Compilercomplete_front Compilercomplete_optim Compilercomplete_back.
Require Tailcallcompleteproof Inliningcompleteproof Renumbercompleteproof.
Require Constpropcompleteproof CSEcompleteproof Deadcodecompleteproof.
Require Unusedglobcompleteproof.
Require Import RTLlimits RTLlimitscomplete RTLlimitscomplete_join.

(** * The passes from CompCert C to RTL *)

(** On a CompCert C program that is well formed and within the limits,
  the passes from CompCert C to RTL succeed, and the RTL program that
  they return is well formed and within the limits.  The success and
  the well-formedness are the theorem of [Compilercomplete_front];
  the limits are the clause [wf_rtl_limits] of the input. *)

Lemma transf_c_program_to_rtl_limits_complete:
  complete wf_program_limits transf_c_program_to_rtl
           (fun p => Tailcallcomplete.wf_program p /\ wf_limits size_budget p).
Proof.
  intros p (WF & LIM).
  destruct (Compilercomplete_front.transf_c_program_to_rtl_complete_holds p WF)
    as (rp & EQ & WFR).
  exists rp. split. exact EQ. split. exact WFR. exact (LIM rp EQ).
Qed.

(** * The passes over RTL *)

(** If the passes over RTL keep the limits, they succeed on every RTL
  program that is well formed and within the limits for the budget
  [size_budget], and their output is well formed and within these
  limits.  The lemmas of [RTLlimitscomplete_join] join the statement
  of each pass on the limits to its completeness theorem; the chain of
  passes is followed from the last pass to the first one, as in
  [Compilercomplete_compose.transf_rtl_program_optim_compose]. *)

Lemma transf_rtl_program_optim_limits_complete:
  rtl_passes_keep_limits ->
  inlining_keeps_limits ->
  complete (fun p => Tailcallcomplete.wf_program p /\ wf_limits size_budget p)
           transf_rtl_program_optim
           (fun p => Tailcallcomplete.wf_program p /\ wf_limits size_budget p).
Proof.
  intros (HTailcall & HRenumber & HConstprop & HCSE & HDeadcode & HUnusedglob)
         HInlining.
  unfold transf_rtl_program_optim.
  eapply complete_apply_partial;
    [|exact (join_rtl_pass size_budget _
               Unusedglobcompleteproof.transf_program_complete_holds
               HUnusedglob)].
  eapply complete_apply_partial;
    [|apply partial_if_complete;
      [exact (join_rtl_pass size_budget _
                Deadcodecompleteproof.transf_program_complete_holds
                HDeadcode)
      |exact (fun p WF => WF)]].
  eapply complete_apply_partial;
    [|apply partial_if_complete;
      [exact (join_rtl_pass size_budget _
                CSEcompleteproof.transf_program_complete_holds
                HCSE)
      |exact (fun p WF => WF)]].
  eapply complete_apply_total;
    [|apply total_if_preserves;
      exact (join_rtl_total_pass size_budget _
               Renumbercompleteproof.transf_program_complete_holds
               HRenumber)].
  eapply complete_apply_total;
    [|apply total_if_preserves;
      exact (join_rtl_total_pass size_budget _
               Constpropcompleteproof.transf_program_complete_holds
               HConstprop)].
  eapply complete_apply_total;
    [|exact (join_rtl_total_pass size_budget _
               Renumbercompleteproof.transf_program_complete_holds
               HRenumber)].
  eapply complete_apply_partial;
    [|exact (join_rtl_pass_from_size_budget size_budget _
               Inliningcompleteproof.transf_program_complete_holds
               HInlining (Z.le_refl size_budget))].
  eapply complete_apply_total;
    [|apply total_if_preserves;
      exact (join_rtl_total_pass size_budget _
               Tailcallcompleteproof.transf_program_complete_holds
               HTailcall)].
  apply complete_OK.
Qed.

(** * The passes from RTL to Asm *)

(** If [Allocation] is complete on the RTL programs that are well
  formed and within the limits, the passes from RTL to Asm succeed on
  every such program: they are [Allocation] followed by the passes
  from LTL to Asm, which succeed on every well-formed LTL program by
  the theorem of [Compilercomplete_back]. *)

Lemma transf_rtl_program_to_asm_limits_accepts:
  complete (fun p => Tailcallcomplete.wf_program p /\ wf_limits size_budget p)
           Allocation.transf_program
           Tunnelingcomplete.wf_program ->
  accepts (fun p => Tailcallcomplete.wf_program p /\ wf_limits size_budget p)
          transf_rtl_program_to_asm.
Proof.
  intros HAllocation.
  apply accepts_ext
    with (g := fun p =>
                 Allocation.transf_program p @@@ transf_ltl_program_to_asm).
  exact Compilercomplete_back.transf_rtl_program_to_asm_eq.
  eapply accepts_apply_partial. exact HAllocation.
  exact Compilercomplete_back.transf_ltl_program_to_asm_complete_holds.
Qed.

(** * The whole compiler *)

(** By the equation of [Compilercomplete_optim],
  [Compiler.transf_c_program] is the three parts applied one after the
  other. *)

Theorem transf_c_program_limits_compose:
  transf_c_program_limits_compose_statement.
Proof.
  intros HPasses HInlining HAllocation.
  unfold transf_c_program_limits_complete.
  apply accepts_ext
    with (g := fun p =>
                 transf_c_program_to_rtl_optim p @@@ transf_rtl_program_to_asm).
  exact Compilercomplete_optim.transf_c_program_optim_eq.
  eapply accepts_apply_partial.
- unfold transf_c_program_to_rtl_optim.
  eapply complete_apply_partial.
  exact transf_c_program_to_rtl_limits_complete.
  exact (transf_rtl_program_optim_limits_complete HPasses HInlining).
- exact (transf_rtl_program_to_asm_limits_accepts HAllocation).
Qed.
