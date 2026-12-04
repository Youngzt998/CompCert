(** Limits of the back end on RTL: the pass [Renumber] keeps the
  limits.

  Every instruction of the image of a function is the instruction of
  a node of the function that the pass numbers, with new successors
  alone, and the node of the image is the number of this node
  ([Renumbercomplete_support.transf_function_code_inv]).  The weights
  of the image are therefore a part of the weights of the function.
  The image of a function has its signature and its parameters. *)

Require Import Coqlib Maps Errors AST RTL.
Require Import Renumber Renumberproof Renumbercomplete_support.
Require Import RTLlimits RTLlimitscomplete RTLlimitscomplete_support.

(** * The image of an instruction *)

Lemma renum_instr_limits_kept:
  forall pnum i, instr_limits_kept i (renum_instr pnum i).
Proof.
  intros pnum i. unfold instr_limits_kept, instr_weight.
  destruct i as [s | op args res s | chunk addr args dst s | chunk addr args src s
                | sig ros args res s | sig ros args | ef args res s
                | cond args s1 s2 | arg tbl | optarg];
  simpl; (split; [lia | split; [apply incl_refl | auto]]).
Qed.

(** * The image of a function *)

Lemma transf_function_keeps_limits:
  forall B f, wf_limits_function B f -> wf_limits_function B (transf_function f).
Proof.
  intros B f LIM.
  apply wf_limits_function_kept with (h := fun pc => (pnum f)!pc) (f := f); auto.
  intros pc' i' G.
  destruct (transf_function_code_inv f pc' i' G) as (pc & i & A & N & E). subst i'.
  exists pc, i. split; auto. split; auto. apply renum_instr_limits_kept.
Qed.

(** * The statement of [RTLlimitscomplete] *)

Theorem renumber_keeps_limits_holds: renumber_keeps_limits.
Proof.
  exact (keeps_limits_transform_program transf_function transf_function_keeps_limits).
Qed.
