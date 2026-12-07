(** Proofs of the statements of [Compilercomplete] on the composition
  of the statements of the passes.

  This file proves the four statements on the composition of the
  statements of the passes, and the conjunction
  [composition_statements].  Each proof follows the chain of passes
  of its part from the last pass to the first one, with the
  composition lemmas of [Compilercomplete_combinators]. *)

Require Import Coqlib Errors Completeness.
Require Import Compiler Compilercomplete.
Require Import Compilercomplete_combinators Compilercomplete_driver.

(** * The passes from CompCert C to RTL *)

Theorem transf_c_program_to_rtl_compose:
  transf_c_program_to_rtl_compose_statement.
Proof.
  intros HSimplExpr HSimplLocals HCshmgen HCminorgen HSelection HRTLgen.
  unfold transf_c_program_to_rtl_complete, transf_c_program_to_rtl.
  eapply complete_apply_partial; [|exact HRTLgen].
  eapply complete_apply_partial; [|exact HSelection].
  eapply complete_apply_partial; [|exact HCminorgen].
  eapply complete_apply_partial; [|exact HCshmgen].
  eapply complete_apply_partial; [|exact HSimplLocals].
  eapply complete_apply_partial; [|exact HSimplExpr].
  apply complete_OK.
Qed.

(** * The passes over RTL *)

Theorem transf_rtl_program_optim_compose:
  transf_rtl_program_optim_compose_statement.
Proof.
  intros HTailcall HInlining HRenumber HConstprop HCSE HDeadcode HUnusedglob.
  unfold transf_rtl_program_optim_complete, transf_rtl_program_optim.
  eapply complete_apply_partial; [|exact HUnusedglob].
  eapply complete_apply_partial;
    [|apply partial_if_complete; [exact HDeadcode|exact (fun p WF => WF)]].
  eapply complete_apply_partial;
    [|apply partial_if_complete; [exact HCSE|exact (fun p WF => WF)]].
  eapply complete_apply_total; [|apply total_if_preserves; exact HRenumber].
  eapply complete_apply_total; [|apply total_if_preserves; exact HConstprop].
  eapply complete_apply_total; [|exact HRenumber].
  eapply complete_apply_partial; [|exact HInlining].
  eapply complete_apply_total; [|apply total_if_preserves; exact HTailcall].
  apply complete_OK.
Qed.

(** * The passes from RTL to Asm *)

(** The implication between the two predicates of Linear, which
  [Debugvar] needs under [partial_if], is the theorem
  [wf_program_implies_expanded]. *)

Theorem transf_rtl_program_to_asm_compose:
  transf_rtl_program_to_asm_compose_statement.
Proof.
  intros HAllocation HTunneling HLinearize HCleanupLabels HDebugvar
         HStacking HAsmgen.
  unfold transf_rtl_program_to_asm_complete, transf_rtl_program_to_asm.
  eapply accepts_apply_partial; [|exact HAsmgen].
  eapply complete_apply_partial; [|exact HStacking].
  eapply complete_apply_partial;
    [|apply partial_if_complete;
      [exact HDebugvar|exact wf_program_implies_expanded]].
  eapply complete_apply_total; [|exact HCleanupLabels].
  eapply complete_apply_partial; [|exact HLinearize].
  eapply complete_apply_total; [|exact HTunneling].
  eapply complete_apply_partial; [|exact HAllocation].
  apply complete_OK.
Qed.

(** * The whole compiler *)

(** The completeness of the three parts implies the completeness of
  the compiler: by the two equations of [Compilercomplete_driver],
  [Compiler.transf_c_program] is the three parts applied one after the
  other. *)

Lemma transf_c_program_complete_of_parts:
  transf_c_program_to_rtl_complete ->
  transf_rtl_program_optim_complete ->
  transf_rtl_program_to_asm_complete ->
  transf_c_program_complete.
Proof.
  intros C_TO_RTL OPTIM TO_ASM.
  apply accepts_ext
    with (g := fun p => transf_c_program_to_rtl p @@@ transf_rtl_program).
  exact transf_c_program_eq.
  eapply accepts_apply_partial. exact C_TO_RTL.
  apply accepts_ext
    with (g := fun p =>
                 transf_rtl_program_optim p @@@ transf_rtl_program_to_asm).
  exact transf_rtl_program_eq.
  eapply accepts_apply_partial. exact OPTIM. exact TO_ASM.
Qed.

Theorem transf_c_program_compose: transf_c_program_compose_statement.
Proof.
  intros HSimplExpr HSimplLocals HCshmgen HCminorgen HSelection HRTLgen
         HTailcall HInlining HRenumber HConstprop HCSE HDeadcode HUnusedglob
         HAllocation HTunneling HLinearize HCleanupLabels HDebugvar
         HStacking HAsmgen.
  apply transf_c_program_complete_of_parts.
- apply transf_c_program_to_rtl_compose; assumption.
- apply transf_rtl_program_optim_compose; assumption.
- apply transf_rtl_program_to_asm_compose; assumption.
Qed.

(** * The statements of [Compilercomplete], together *)

Theorem composition_statements_hold: composition_statements.
Proof.
  exact (conj transf_rtl_program_eq
        (conj transf_c_program_eq
        (conj total_if_preserves
        (conj partial_if_complete
        (conj wf_program_implies_expanded
        (conj transf_c_program_to_rtl_compose
        (conj transf_rtl_program_optim_compose
        (conj transf_rtl_program_to_asm_compose
              transf_c_program_compose)))))))).
Qed.
