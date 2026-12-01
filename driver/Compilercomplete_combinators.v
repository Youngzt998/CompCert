(** Proofs of the statements of [Compilercomplete] on the combinators
  of the driver.

  This file proves the statements on [total_if], on [partial_if] and
  on the two predicates of Linear.  It also states the composition
  theorems of [Completeness_compose] with the operators [@@@] and [@@]
  of [Compiler], for the proofs of [Compilercomplete_compose]. *)

Require Import Coqlib Errors Completeness Completeness_compose.
Require Import Compiler Compilercomplete.
Require Linear CleanupLabelscomplete.

(** * Passes applied under a flag *)

Theorem total_if_preserves: total_if_preserves_statement.
Proof.
  intros A wf flag f PF a WA. unfold total_if. destruct (flag tt).
- exact (PF a WA).
- exact WA.
Qed.

(** When the flag is off, [partial_if flag f] is the function
  [fun a => OK a], which is complete from [wf] to [wf'] by
  [preserves_complete] applied to the identity. *)

Theorem partial_if_complete: partial_if_complete_statement.
Proof.
  intros A wf wf' flag f CF IMP. unfold partial_if. destruct (flag tt).
- exact CF.
- exact (preserves_complete A A wf wf' (fun a => a) IMP).
Qed.

(** * The two predicates of Linear *)

(** The bound on the size of the code holds for every factor below a
  factor for which it holds. *)

Lemma code_size_fits_le:
  forall k1 k2 n,
  0 <= k1 <= k2 -> 0 <= n ->
  CleanupLabelscomplete.code_size_fits k2 n ->
  CleanupLabelscomplete.code_size_fits k1 n.
Proof.
  unfold CleanupLabelscomplete.code_size_fits; intros k1 k2 n K N FITS.
  assert (C: CleanupLabelscomplete.callee_save_count >= 0)
    by (apply list_length_z_pos).
  assert (KN: k1 * n <= k2 * n)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (CKN: (1 + CleanupLabelscomplete.callee_save_count) * (k1 * n)
               <= (1 + CleanupLabelscomplete.callee_save_count) * (k2 * n))
    by (apply Z.mul_le_mono_nonneg_l; lia).
  lia.
Qed.

(** The factor occurs in the clause on the size of the code alone. *)

Lemma wf_function_gen_le:
  forall k1 k2 (f: Linear.function),
  0 <= k1 <= k2 ->
  CleanupLabelscomplete.wf_function_gen k2 f ->
  CleanupLabelscomplete.wf_function_gen k1 f.
Proof.
  intros k1 k2 f K WF. destruct WF. constructor; try assumption.
  apply code_size_fits_le with k2; auto.
  generalize (list_length_z_pos (Linear.fn_code f)); lia.
Qed.

(** Before [Debugvar] the factor is [1 + 2 * debug_var_count f], which
  is at least 1, the factor after [Debugvar]. *)

Lemma wf_function_implies_expanded:
  forall f: Linear.function,
  CleanupLabelscomplete.wf_function f ->
  CleanupLabelscomplete.wf_function_expanded f.
Proof.
  intros f WF.
  assert (D: CleanupLabelscomplete.debug_var_count f >= 0)
    by (apply list_length_z_pos).
  apply wf_function_gen_le
    with (k2 := 1 + 2 * CleanupLabelscomplete.debug_var_count f).
  lia.
  exact (CleanupLabelscomplete.wf_gen f WF).
Qed.

Theorem wf_program_implies_expanded: wf_program_implies_expanded_statement.
Proof.
  intros p WF id f IN. apply wf_function_implies_expanded. exact (WF id f IN).
Qed.

(** * Composition with the operators of the driver *)

(** [Completeness_compose] proves the composition of two passes for
  [bind].  The lemmas below are these theorems for the operators
  [@@@] and [@@] of the driver: [f a @@@ g] is convertible with
  [bind (f a) g], and [f a @@ g] with [bind (f a) (fun b => OK (g b))]. *)

(** The start of a chain of passes: [fun a => OK a]. *)

Lemma complete_OK:
  forall (A: Type) (wf: A -> Prop), complete wf (fun a => OK a) wf.
Proof.
  intros A wf.
  exact (preserves_complete A A wf wf (fun a => a) (fun a WA => WA)).
Qed.

(** A chain of passes followed by a pass that can fail. *)

Lemma complete_apply_partial:
  forall (A B C: Type) (wfA: A -> Prop) (wfB: B -> Prop) (wfC: C -> Prop)
         (f: A -> res B) (g: B -> res C),
  complete wfA f wfB ->
  complete wfB g wfC ->
  complete wfA (fun a => f a @@@ g) wfC.
Proof.
  exact complete_compose.
Qed.

(** A chain of passes followed by a pass that cannot fail. *)

Lemma complete_apply_total:
  forall (A B C: Type) (wfA: A -> Prop) (wfB: B -> Prop) (wfC: C -> Prop)
         (f: A -> res B) (g: B -> C),
  complete wfA f wfB ->
  preserves wfB g wfC ->
  complete wfA (fun a => f a @@ g) wfC.
Proof.
  intros A B C wfA wfB wfC f g CF PG.
  exact (complete_compose A B C wfA wfB wfC f (fun b => OK (g b)) CF
           (preserves_complete B C wfB wfC g PG)).
Qed.

(** A chain of passes followed by the last pass. *)

Lemma accepts_apply_partial:
  forall (A B C: Type) (wfA: A -> Prop) (wfB: B -> Prop)
         (f: A -> res B) (g: B -> res C),
  complete wfA f wfB ->
  accepts wfB g ->
  accepts wfA (fun a => f a @@@ g).
Proof.
  exact accepts_compose.
Qed.

(** [accepts] is stable under the replacement of a function by a
  function that is equal to it on every input. *)

Lemma accepts_ext:
  forall (A B: Type) (wf: A -> Prop) (f g: A -> res B),
  (forall a, f a = g a) ->
  accepts wf g ->
  accepts wf f.
Proof.
  intros A B wf f g EQ AG a WA. rewrite EQ. exact (AG a WA).
Qed.
