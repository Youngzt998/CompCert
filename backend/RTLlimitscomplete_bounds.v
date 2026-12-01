(** Limits of the back end on RTL: from the clause on the size to the
  bounds of the predicate of LTL.

  [Tunnelingcomplete.wf_function] has three bounds: [frame_bounded],
  which [Stacking] needs, [code_size_bounded], which [Asmgen] needs,
  and [debug_analysis_bounded], which [Debugvar] needs.  This file
  proves the arithmetic that takes [RTLlimits.wf_size], at the budget
  [RTLlimits.size_budget], to these bounds.  Let [f] be an RTL
  function.  The lemmas are for an LTL function that has
- at most [5 * (function_size f + 1)] instructions, as
  [Tunnelingcomplete.ltl_size] counts them;
- at most [function_size f + 1] labels ([Tunnelingcomplete.ltl_labels]);
- at most [debug_var_count f] debug variables;
- a stack frame of at most [16 * function_size f + 48] bytes in
  addition to the stack block of [f]. *)

Require Import Coqlib Maps AST Integers Iteration RTL.
Require Import Machregs Conventions1.
Require CleanupLabelscomplete.
Require Import RTLlimits.

(** * The sizes are nonnegative *)

Lemma code_weight_pos:
  forall c, 0 <= code_weight c.
Proof.
  intros. unfold code_weight. rewrite PTree.fold_spec.
  assert (REC: forall l n, 0 <= n ->
            0 <= fold_left (fun n (pi: positive * instruction) => n + instr_weight (snd pi)) l n).
  { induction l as [|a l IHl]; simpl; intros n POS. auto.
    apply IHl. unfold instr_weight. lia. }
  apply REC. lia.
Qed.

Lemma function_size_pos:
  forall f, 0 <= function_size f.
Proof.
  intros. unfold function_size.
  generalize (list_length_z_pos (fn_params f)) (code_weight_pos (fn_code f)). lia.
Qed.

Lemma debug_var_count_pos:
  forall f, 0 <= debug_var_count f.
Proof.
  intros. unfold debug_var_count.
  generalize (list_length_z_pos (PTree.elements (debug_vars (fn_code f)))). lia.
Qed.

(** * The size of the code *)

Lemma ptrofs_max_unsigned_value: Ptrofs.max_unsigned = 18446744073709551615.
Proof. reflexivity. Qed.

Lemma list_length_z_filter:
  forall (A: Type) (p: A -> bool) (l: list A),
  list_length_z (filter p l) <= list_length_z l.
Proof.
  induction l as [|a l IHl]; simpl. lia.
  destruct (p a); rewrite !list_length_z_cons; lia.
Qed.

(** The target has 32 machine registers. *)

Lemma callee_save_count_bound:
  0 <= CleanupLabelscomplete.callee_save_count <= 32.
Proof.
  unfold CleanupLabelscomplete.callee_save_count. split.
- generalize (list_length_z_pos (filter is_callee_save all_mregs)); lia.
- assert (ALL: list_length_z all_mregs = 32) by reflexivity.
  rewrite <- ALL. apply list_length_z_filter.
Qed.

(** [CleanupLabelscomplete.code_size_fits], the bound of
  [Tunnelingcomplete.code_size_bounded], for [5 * (fs + 1)]
  instructions and [V] debug variables. *)

Lemma size_gives_code_size:
  forall fs V,
  0 <= fs -> 0 <= V ->
  (fs + 1) * (V + 1) <= 9007199254740992 ->
  CleanupLabelscomplete.code_size_fits (1 + 2 * V) (5 * (fs + 1)).
Proof.
  intros fs V FS0 V0 PROD. unfold CleanupLabelscomplete.code_size_fits.
  rewrite ptrofs_max_unsigned_value.
  generalize callee_save_count_bound; intros (CS0 & CS1).
  set (X := (fs + 1) * (V + 1)) in *.
  assert (X0: 0 <= X) by (unfold X; nia).
  assert (K: (1 + 2 * V) * (5 * (fs + 1)) <= 10 * X) by (unfold X; nia).
  assert (K0: 0 <= (1 + 2 * V) * (5 * (fs + 1))) by nia.
  assert (M: (1 + CleanupLabelscomplete.callee_save_count) * ((1 + 2 * V) * (5 * (fs + 1)))
             <= 33 * (10 * X)).
  { apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

Lemma wf_size_gives_code_size:
  forall f,
  wf_size size_budget f ->
  CleanupLabelscomplete.code_size_fits (1 + 2 * debug_var_count f)
                                       (5 * (function_size f + 1)).
Proof.
  intros f SIZE. unfold wf_size, size_budget, PrimIter.num_iterations in SIZE.
  generalize (function_size_pos f) (debug_var_count_pos f); intros FS0 V0.
  apply size_gives_code_size; auto. lia.
Qed.

(** * The steps of the analysis of [Debugvar] *)

(** The bound of [Tunnelingcomplete.debug_analysis_bounded], for [L]
  labels and the debug variables of [f]. *)

Lemma size_gives_debug_budget:
  forall f L,
  L <= function_size f + 1 ->
  wf_size size_budget f ->
  L * (debug_var_count f + 1) + 2 <= size_budget.
Proof.
  intros f L LE SIZE. unfold wf_size in SIZE.
  generalize (debug_var_count_pos f); intros V0.
  assert (M: L * (debug_var_count f + 1)
             <= (function_size f + 1) * (debug_var_count f + 1))
    by (apply Z.mul_le_mono_nonneg_r; lia).
  lia.
Qed.

(** * The size of the stack frame *)

Lemma ptrofs_max_signed_value: Ptrofs.max_signed = 9223372036854775807.
Proof. reflexivity. Qed.

(** The bound of [Tunnelingcomplete.frame_bounded], for a stack frame
  of [16 * fs + 48] bytes in addition to a stack block of [stk]
  bytes. *)

Lemma size_gives_frame:
  forall fs stk,
  0 <= fs -> stk <= Ptrofs.max_signed ->
  fs <= 2 ^ 58 ->
  16 * fs + 48 + stk <= Ptrofs.max_unsigned.
Proof.
  intros fs stk FS0 STK FS. rewrite ptrofs_max_unsigned_value.
  rewrite ptrofs_max_signed_value in STK.
  change (2 ^ 58) with 288230376151711744 in FS. lia.
Qed.

(** The hypothesis on the stack block of [f] is the clause
  [wf_stacksize] of [Tailcallcomplete.wf_function]. *)

Lemma wf_size_gives_frame:
  forall f,
  wf_size size_budget f -> f.(fn_stacksize) <= Ptrofs.max_signed ->
  16 * function_size f + 48 + f.(fn_stacksize) <= Ptrofs.max_unsigned.
Proof.
  intros f SIZE STK.
  generalize (function_size_pos f) (debug_var_count_pos f); intros FS0 V0.
  apply size_gives_frame; auto.
  unfold wf_size, size_budget, PrimIter.num_iterations in SIZE.
  assert (LE: function_size f + 1 <= (function_size f + 1) * (debug_var_count f + 1)) by nia.
  change (2 ^ 58) with 288230376151711744. lia.
Qed.
