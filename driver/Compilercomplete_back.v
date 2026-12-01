(** Completeness of the compiler: the passes from LTL to Asm. *)

Require Import Compilercomplete Compilercomplete_combinators.
Require Tunnelingcompleteproof Linearizecompleteproof.
Require CleanupLabelscompleteproof Debugvarcompleteproof.
Require Stackingcompleteproof Asmgencompleteproof.

(** [transf_rtl_program_to_asm] applies [Allocation] to its input and
  the six other passes to the result.  The two sides of the equation
  differ in the grouping of these applications alone, and they agree
  on each of the two cases of the result of [Allocation]. *)

Theorem transf_rtl_program_to_asm_eq: transf_rtl_program_to_asm_eq_statement.
Proof.
  intros p. unfold transf_rtl_program_to_asm. simpl.
  destruct (Allocation.transf_program p) as [tp|e]; reflexivity.
Qed.

(** The passes from LTL to Asm succeed on every well-formed LTL
  program: the composition of the completeness theorems of the six
  passes.  The proof follows the chain of passes from the last pass to
  the first one, with the lemmas of [Compilercomplete_combinators]. *)

Theorem transf_ltl_program_to_asm_complete_holds:
  Compilercomplete.transf_ltl_program_to_asm_complete.
Proof.
  unfold transf_ltl_program_to_asm_complete, transf_ltl_program_to_asm.
  eapply accepts_apply_partial;
    [|exact Asmgencompleteproof.transf_program_complete_holds].
  eapply complete_apply_partial;
    [|exact Stackingcompleteproof.transf_program_complete_holds].
  eapply complete_apply_partial;
    [|apply partial_if_complete;
      [exact Debugvarcompleteproof.transf_program_complete_holds
      |exact wf_program_implies_expanded]].
  eapply complete_apply_total;
    [|exact CleanupLabelscompleteproof.transf_program_complete_holds].
  eapply complete_apply_partial;
    [|exact Linearizecompleteproof.transf_program_complete_holds].
  eapply complete_apply_total;
    [|exact Tunnelingcompleteproof.transf_program_complete_holds].
  apply complete_OK.
Qed.
