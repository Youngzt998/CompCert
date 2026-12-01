(** Completeness of the pass [Allocation]: the debug analysis of the
  register allocation computed in Coq is within its budget.

  [Tunnelingcomplete.debug_analysis_bounded] bounds the number of
  labels of an LTL function times the number of its debug variables
  plus one.  Let [f] be a well-typed RTL function.  The labels of the
  LTL function that [Spillalloc.transf_function] computes from [f]
  are the node of its entry block and nodes of [f], and [f] has at
  least as many debug variables as this LTL function
  ([Allocationcomplete_blockinstrs.spillalloc_debug_vars]).  The
  bound follows from [RTLlimits.wf_size]. *)

Require Import Coqlib Maps AST Registers RTL RTLtyping LTL.
Require Import Completeness_transform.
Require CleanupLabelscomplete Tunnelingcomplete Tunnelingcomplete_support.
Require Import RTLlimits.
Require RTLlimitscomplete_support.
Require Import Spillalloc.
Require Import Allocationcomplete_obligations Allocationcomplete_wellformed.
Require Allocationcomplete_validation.
Require Import Allocationcomplete_blockinstrs.

(** * The labels *)

(** A code has at most as many instructions as its weight. *)

Lemma code_length_weight:
  forall c, list_length_z (PTree.elements c) <= code_weight c.
Proof.
  intros c. rewrite RTLlimitscomplete_support.code_weight_sumw.
  induction (PTree.elements c) as [ | pi l IH].
- simpl. reflexivity.
- rewrite list_length_z_cons. cbn [RTLlimitscomplete_support.sumw].
  generalize (RTLlimitscomplete_support.instr_weight_least (snd pi)). lia.
Qed.

(** The labels of the LTL function are the node of its entry block
  and nodes of [f].  Their number is at most the size of [f] plus
  one. *)

Theorem spillalloc_labels:
  forall f env,
  wt_function f env ->
  list_length_z (nodup peq (Tunnelingcomplete.ltl_labels
                              (fst (Spillalloc.transf_function f env))))
  <= function_size f + 1.
Proof.
  intros f env WT.
  set (tf := fst (Spillalloc.transf_function f env)).
  set (entry := Pos.succ (max_pc_function f)).
  set (nodes := entry :: map fst (PTree.elements (RTL.fn_code f))).
  assert (NODE: forall s, valid_successor f s -> In s nodes).
  { intros s (i & GET). right. change s with (fst (s, i)). apply in_map.
    apply PTree.elements_correct. exact GET. }
  assert (INCL: incl (nodup peq (Tunnelingcomplete.ltl_labels tf)) nodes).
  { intros l IN. apply nodup_In in IN.
    apply Tunnelingcomplete_support.in_ltl_labels in IN.
    destruct IN as [E | [(b & CODE) | (pc & b & CODE & INS)]].
    - left. subst l. reflexivity.
    - destruct (transf_function_code_inv f env l b CODE) as [(E1 & E2) | (ri & GET & E2)].
      + left. auto.
      + apply NODE. exists ri. exact GET.
    - rewrite Tunnelingcomplete_support.successors_block_targets in INS.
      apply in_flat_map in INS. destruct INS as (i & INI & INT).
      apply block_body_incl in INI. apply NODE.
      destruct (transf_function_code_inv f env pc b CODE) as [(E1 & E2) | (ri & GET & E2)];
      subst b.
      + apply entry_block_instrs in INI. destruct INI as [M | E].
        * destruct i; simpl in M; try contradiction; simpl in INT; contradiction.
        * subst i. simpl in INT. destruct INT as [E | []]. subst l.
          apply wt_entrypoint with env. exact WT.
      + apply Allocationcomplete_validation.wt_instr_successors with env ri.
        apply wt_instrs with pc; auto.
        apply block_instr_targets with i; auto.
        apply transf_instr_instrs with env (number_regs (regs_of_function f)) (RTL.fn_sig f).
        exact INI. }
  assert (LEN: (length (nodup peq (Tunnelingcomplete.ltl_labels tf)) <= length nodes)%nat).
  { apply NoDup_incl_length. apply NoDup_nodup. exact INCL. }
  unfold nodes in LEN. cbn [length] in LEN. rewrite map_length in LEN.
  generalize (code_length_weight (RTL.fn_code f)) (list_length_z_pos (RTL.fn_params f)).
  unfold function_size. rewrite !list_length_z_nat. lia.
Qed.

(** * The budget *)

Theorem spillalloc_debug_analysis_bounded_holds:
  spillalloc_debug_analysis_bounded.
Proof.
  intros f env WF LIM WT. unfold Tunnelingcomplete.debug_analysis_bounded.
  generalize (spillalloc_labels f env WT) (spillalloc_debug_vars f env).
  set (tf := fst (Spillalloc.transf_function f env)).
  set (L := list_length_z (nodup peq (Tunnelingcomplete.ltl_labels tf))).
  set (V := CleanupLabelscomplete.debug_var_count (Tunnelingcomplete.ltl_as_linear tf)).
  intros LE1 LE2.
  assert (L0: 0 <= L).
  { unfold L. generalize (list_length_z_pos (nodup peq (Tunnelingcomplete.ltl_labels tf))). lia. }
  assert (V0: 0 <= V).
  { unfold V, CleanupLabelscomplete.debug_var_count.
    match goal with |- 0 <= list_length_z ?l => generalize (list_length_z_pos l) end. lia. }
  generalize (wfl_size _ _ LIM). unfold wf_size, size_budget. intros SIZE.
  assert (M: L * (V + 1) <= (function_size f + 1) * (RTLlimits.debug_var_count f + 1)).
  { apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.
