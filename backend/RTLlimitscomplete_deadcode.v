(** Limits of the back end on RTL: the pass [Deadcode] keeps the
  limits.

  The pass writes the image of an instruction at the node of this
  instruction, and the image of a function has its signature and its
  parameters.  The image of an instruction has one of four forms
  ([Deadcodecomplete_support.transf_instr_rel]): the instruction
  itself, an [Inop], the operation [Ointconst Int.zero], which reads
  no register, and a move, which reads one register. *)

Require Import Coqlib Maps Errors Integers AST Op RTL.
Require Import ValueAnalysis Deadcode Deadcodecomplete_support.
Require Import Completeness_transform.
Require Import RTLlimits RTLlimitscomplete RTLlimitscomplete_support.

(** * The image of an instruction *)

Lemma transf_instr_rel_limits_kept:
  forall ne i i', transf_instr_rel ne i i' -> instr_limits_kept i i'.
Proof.
  intros ne i i' REL.
  inv REL; try (apply instr_limits_kept_refl);
  apply instr_limits_kept_least; simpl; auto;
  rewrite list_length_z_nat; simpl; lia.
Qed.

(** * The image of a function *)

Lemma transf_function_keeps_limits:
  forall B dm rm f tf,
  transf_function dm rm f = OK tf ->
  wf_limits_function B f -> wf_limits_function B tf.
Proof.
  intros B dm rm f tf TF LIM.
  destruct (transf_function_fields _ _ _ _ TF) as (SIG & PAR & _).
  apply wf_limits_function_kept_same_node with f; auto.
  intros pc i' CODE.
  destruct (transf_function_code _ _ _ _ _ _ TF CODE) as (i & A & E). subst i'.
  exists i; split; auto.
  eapply transf_instr_rel_limits_kept. apply transf_instr_shape.
Qed.

(** * The statement of [RTLlimitscomplete] *)

Theorem deadcode_keeps_limits_holds: deadcode_keeps_limits.
Proof.
  intros B p tp WF LIM TR.
  apply wf_limits_program_rel
    with (R := fun f tf => transf_function (prog_defmap p) (romem_for p) f = OK tf)
         (p := p); auto.
- exact (transf_program_rel p tp TR).
- intros id f tf IN TIN TF LIMF.
  apply transf_function_keeps_limits with (prog_defmap p) (romem_for p) f; auto.
Qed.
