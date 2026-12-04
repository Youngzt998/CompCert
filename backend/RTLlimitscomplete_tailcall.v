(** Limits of the back end on RTL: the pass [Tailcall] keeps the
  limits.

  An instruction of the image of a function is the instruction of
  the function at the same node, or the tail call that replaces a
  call at this node ([Tailcallcomplete_support.transf_function_code]).
  The tail call has the signature of the call and reads the registers
  that the call reads.  The image of a function has its signature and
  its parameters. *)

Require Import Coqlib Maps Errors AST RTL.
Require Import Tailcall Tailcallcomplete_support.
Require Import RTLlimits RTLlimitscomplete RTLlimitscomplete_support.

(** * The image of an instruction *)

Lemma transf_instr_rel_limits_kept:
  forall f i i', transf_instr_rel f i i' -> instr_limits_kept i i'.
Proof.
  intros f i i' REL. inv REL.
- unfold instr_limits_kept, instr_weight. simpl.
  split; [destruct ros; lia | split; [apply incl_refl | auto]].
- apply instr_limits_kept_refl.
Qed.

(** * The image of a function *)

Lemma transf_function_keeps_limits:
  forall B f, wf_limits_function B f -> wf_limits_function B (transf_function f).
Proof.
  intros B f LIM.
  apply wf_limits_function_kept_same_node with f; auto.
- apply transf_function_sig.
- apply transf_function_params.
- intros pc i' G.
  destruct (transf_function_code f pc i' G) as (i & A & REL).
  exists i. split; auto. exact (transf_instr_rel_limits_kept f i i' REL).
Qed.

(** * The statement of [RTLlimitscomplete] *)

Theorem tailcall_keeps_limits_holds: tailcall_keeps_limits.
Proof.
  exact (keeps_limits_transform_program transf_function transf_function_keeps_limits).
Qed.
