(** Completeness of the compiler: the passes over RTL, and the passes
  from CompCert C to the RTL that enters register allocation. *)

Require Import Compilercomplete Compilercomplete_combinators.
Require Compilercomplete_driver Compilercomplete_compose.
Require Compilercomplete_front.
Require Tailcallcompleteproof Inliningcompleteproof Renumbercompleteproof.
Require Constpropcompleteproof CSEcompleteproof Deadcodecompleteproof.
Require Unusedglobcompleteproof.

(** The passes over RTL succeed on every well-formed RTL program and
  produce a well-formed RTL program: the composition of the
  completeness theorems of the seven passes. *)

Theorem transf_rtl_program_optim_complete_holds:
  Compilercomplete.transf_rtl_program_optim_complete.
Proof.
  exact (Compilercomplete_compose.transf_rtl_program_optim_compose
           Tailcallcompleteproof.transf_program_complete_holds
           Inliningcompleteproof.transf_program_complete_holds
           Renumbercompleteproof.transf_program_complete_holds
           Constpropcompleteproof.transf_program_complete_holds
           CSEcompleteproof.transf_program_complete_holds
           Deadcodecompleteproof.transf_program_complete_holds
           Unusedglobcompleteproof.transf_program_complete_holds).
Qed.

(** The thirteen passes from CompCert C to the RTL that enters
  register allocation succeed on every well-formed CompCert C program
  and produce a well-formed RTL program: the composition of the
  theorem on the passes from CompCert C to RTL with the theorem on the
  passes over RTL. *)

Theorem transf_c_program_to_rtl_optim_complete_holds:
  Compilercomplete.transf_c_program_to_rtl_optim_complete.
Proof.
  unfold transf_c_program_to_rtl_optim_complete,
         transf_c_program_to_rtl_optim.
  eapply complete_apply_partial.
  exact Compilercomplete_front.transf_c_program_to_rtl_complete_holds.
  exact transf_rtl_program_optim_complete_holds.
Qed.

(** [Compiler.transf_c_program] applies the passes from CompCert C to
  RTL and then [Compiler.transf_rtl_program], which applies the passes
  over RTL and then the passes from RTL to Asm: these are the two
  equations of [Compilercomplete_driver].  The two sides of the
  equation below differ in the grouping of these applications alone,
  and they agree on each of the two cases of the result of the passes
  from CompCert C to RTL. *)

Theorem transf_c_program_optim_eq:
  Compilercomplete.transf_c_program_optim_eq_statement.
Proof.
  intros p. rewrite Compilercomplete_driver.transf_c_program_eq.
  unfold transf_c_program_to_rtl_optim.
  destruct (transf_c_program_to_rtl p) as [p1|e]; simpl.
- apply Compilercomplete_driver.transf_rtl_program_eq.
- reflexivity.
Qed.
