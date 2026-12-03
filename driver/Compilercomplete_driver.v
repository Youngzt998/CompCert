(** Proofs of the statements of [Compilercomplete] on the functions of
  the driver.

  This file proves the two statements that relate the functions of
  [Compiler] to the three parts of the compiler.  The printers
  disappear by [Compiler.compose_print_identity], and [time] by
  unfolding. *)

Require Import Coqlib Errors.
Require Import Compiler Compilercomplete.

(** In [Compiler.transf_rtl_program], the passes from [Allocation] on
  are applied to the result of the passes over RTL.  Once the printers
  and [time] are gone, the two sides differ in the grouping of these
  applications alone, and they agree on each of the two cases of the
  result of the passes over RTL. *)

Theorem transf_rtl_program_eq: transf_rtl_program_eq_statement.
Proof.
  intros p.
  unfold transf_rtl_program, transf_rtl_program_optim,
         transf_rtl_program_to_asm, time.
  rewrite ! compose_print_identity.
  match goal with
  | |- _ = ?x @@@ _ => destruct x; reflexivity
  end.
Qed.

(** [Compiler.transf_c_program] applies [SimplExpr], then
  [Compiler.transf_clight_program], which applies three passes, then
  [Compiler.transf_cminor_program], which applies two passes and
  [Compiler.transf_rtl_program].  The proof follows this nesting: it
  examines the result of each of the first four passes, and the two
  sides are convertible once [Cminorgen] has succeeded. *)

Theorem transf_c_program_eq: transf_c_program_eq_statement.
Proof.
  intros p.
  unfold transf_c_program, transf_c_program_to_rtl, time. simpl.
  destruct (SimplExpr.transl_program p) as [p1|e]; [simpl|reflexivity].
  unfold transf_clight_program, time.
  rewrite ! compose_print_identity. simpl.
  destruct (SimplLocals.transf_program p1) as [p2|e]; [simpl|reflexivity].
  destruct (Cshmgen.transl_program p2) as [p3|e]; [simpl|reflexivity].
  destruct (Cminorgen.transl_program p3) as [p4|e]; [simpl|reflexivity].
  unfold transf_cminor_program, time.
  rewrite ! compose_print_identity.
  reflexivity.
Qed.
