(** Completeness of the pass [Linearize]: the pass succeeds on every
  well-formed LTL program and produces a well-formed Linear program.

  The pass succeeds on every function: [enumerate] returns an
  enumeration whatever [enumerate_aux] answers.  The function that it
  builds from a function [f] has the signature and the stack size of
  [f], and every instruction of its code has one of the four forms of
  [Linearizecomplete_support.output_instr f].  Each clause of the
  predicate of Linear holds of this function because a clause of the
  predicate of LTL holds of [f]:
  - an instruction of the code is an instruction of [ltl_as_linear f]
    or a control instruction, so the function is well typed and its
    stack frame is at most as large as that of [ltl_as_linear f]
    ([Linearizecomplete_frame]);
  - the conditions on an instruction hold of the image of an
    instruction of a block, and they hold of a negated condition when
    they hold of the condition;
  - the enumeration has no repetition, so the code has at most
    [ltl_size f] instructions ([Linearizecomplete_output]); its debug
    variables are among those of [ltl_as_linear f], and the bound on
    the size of the code holds of smaller numbers;
  - the labels of the code are among the labels of [f], and the bound
    on the analysis of [Debugvar] holds of smaller numbers.

  The clauses [reachable_nodes_have_blocks] and
  [reachable_blocks_terminated] of the predicate of LTL are not used.
  [Completeness_transform] gives the success of the pass on a program
  from its success on every internal function, and gives the LTL
  function that an internal function of the result comes from. *)

Require Import Coqlib Errors.
Require Import Bounds Stacklayout.
Require Import Linear LTL.
Require Import Completeness_transform.
Require Import CleanupLabelscomplete Tunnelingcomplete.
Require Import Tunnelingcomplete_support CleanupLabelscomplete_support.
Require Import Linearize Linearizeproof.
Require Linearizecomplete.
Require Import Linearizecomplete_support Linearizecomplete_frame.
Require Import Linearizecomplete_output.

(** * Success of the pass on a function *)

(** [enumerate] returns the answer of [enumerate_aux] or the
  enumeration computed in Coq; it has no other result. *)

Lemma enumerate_total:
  forall f, exists enum, enumerate f = OK enum.
Proof.
  intros f. unfold enumerate.
  set (reach := Linearize.reachable f).
  destruct (nodeset_of_list (enumerate_aux f reach) Nodeset.empty) as [s | e].
- destruct (check_reachable f reach s); eauto.
- eauto.
Qed.

(** * The clause on the instructions *)

Lemma output_instrs_wf:
  forall f c,
  instrs_well_formed f -> Forall (output_instr f) c ->
  Forall CleanupLabelscomplete.wf_instr c.
Proof.
  intros f c WF ALL. apply Forall_impl with (2 := ALL).
  intros j OUT.
  destruct OUT
    as [pc b CODE | s IN | pc b i CODE IN | pc b cond args s1 s2 CODE IN].
- exact I.
- exact I.
- exact (WF pc b i CODE IN).
- apply wf_condition_negate. exact (WF pc b _ CODE IN).
Qed.

(** * Debug variables and labels *)

(** The debug variables that an instruction of the output sets are
  set by an instruction of the image in Linear of the function, and
  its labels are labels of the function. *)

Lemma output_debug_vars_incl:
  forall f j,
  output_instr f j ->
  incl (debug_setvar_ident j)
       (flat_map debug_setvar_ident (Linear.fn_code (ltl_as_linear f))).
Proof.
  intros f j OUT v IN. destruct (output_instr_cases f j OUT) as [INF | CTL].
- apply in_flat_map. exists j; auto.
- rewrite (debug_setvar_ident_control j CTL) in IN. contradiction.
Qed.

Lemma output_labels_incl:
  forall f j, output_instr f j -> incl (labels_of_instr j) (ltl_labels f).
Proof.
  intros f j OUT l IN.
  destruct OUT
    as [pc b CODE | s LBL | pc b i CODE INI | pc b cond args s1 s2 CODE INI].
- destruct IN as [E | []]. subst l. apply node_label with b; exact CODE.
- destruct IN as [E | []]. subst l. exact LBL.
- apply target_label with pc b i; auto.
  destruct i; simpl in IN; try contradiction; simpl; tauto.
- destruct IN as [E | []]. subst l.
  apply target_label with pc b (LTL.Lcond cond args s1 s2); simpl; auto.
Qed.

(** A function whose instructions have the four forms sets at most
  as many debug variables as [ltl_as_linear f] and has at most as
  many labels as [f]. *)

Lemma output_debug_var_count:
  forall f tf,
  Forall (output_instr f) (Linear.fn_code tf) ->
  debug_var_count tf <= debug_var_count (ltl_as_linear f).
Proof.
  intros f tf ALL. rewrite Forall_forall in ALL.
  unfold debug_var_count. apply nodup_incl_length_z.
  intros v IN. apply in_flat_map in IN. destruct IN as (j & INJ & INV).
  exact (output_debug_vars_incl f j (ALL j INJ) v INV).
Qed.

Lemma output_label_count:
  forall f tf,
  Forall (output_instr f) (Linear.fn_code tf) ->
  label_count tf <= list_length_z (nodup peq (ltl_labels f)).
Proof.
  intros f tf ALL. rewrite Forall_forall in ALL.
  unfold label_count. apply nodup_incl_length_z.
  intros l IN. apply in_flat_map in IN. destruct IN as (j & INJ & INL).
  exact (output_labels_incl f j (ALL j INJ) l INL).
Qed.

(** * The image of a well-formed function *)

(** The function that the pass builds from a well-formed function
  and an enumeration without repetition is well formed. *)

Lemma linearize_function_wf:
  forall f enum,
  Tunnelingcomplete.wf_function f -> list_norepet enum ->
  CleanupLabelscomplete.wf_function
    (Linear.mkfunction (LTL.fn_sig f) (LTL.fn_stacksize f)
       (add_branch (LTL.fn_entrypoint f) (linearize_body f enum))).
Proof.
  intros f enum (HB & HT & WT & FB & IW & SZ & DB) NOREPET.
  set (tf := Linear.mkfunction (LTL.fn_sig f) (LTL.fn_stacksize f)
               (add_branch (LTL.fn_entrypoint f) (linearize_body f enum))).
  assert (SHAPE: Forall (output_instr f) (Linear.fn_code tf))
    by (apply output_shape).
  assert (CODE: forall j, In j (Linear.fn_code tf) ->
                In j (Linear.fn_code (ltl_as_linear f)) \/ control_instr j).
  { intros j IN. apply output_instr_cases.
    rewrite Forall_forall in SHAPE. auto. }
  assert (VARS: 0 <= debug_var_count tf <= debug_var_count (ltl_as_linear f)).
  { split. apply debug_var_count_pos. apply output_debug_var_count; auto. }
  assert (LABELS: 0 <= label_count tf
                  <= list_length_z (nodup peq (ltl_labels f))).
  { split. apply label_count_pos. apply output_label_count; auto. }
  assert (LENGTH: 0 <= list_length_z (Linear.fn_code tf) <= ltl_size f).
  { split. apply Z.ge_le. apply list_length_z_pos. apply output_length; auto. }
  constructor.
- constructor.
  + apply (wt_function_control_added (ltl_as_linear f) tf CODE).
    reflexivity. exact WT.
  + apply Z.le_trans
      with (fe_size (make_env (function_bounds (ltl_as_linear f)))).
    apply (frame_size_control_added (ltl_as_linear f) tf CODE). reflexivity.
    exact FB.
  + exact (output_instrs_wf f (Linear.fn_code tf) IW SHAPE).
  + apply code_size_fits_mono
      with (1 + 2 * debug_var_count (ltl_as_linear f)) (ltl_size f).
    lia. exact LENGTH. exact SZ.
- apply debug_budget_mono
    with (list_length_z (nodup peq (ltl_labels f)))
         (debug_var_count (ltl_as_linear f)).
  exact LABELS. exact VARS. exact DB.
Qed.

(** The pass succeeds on a well-formed function, and its result is
  well formed. *)

Theorem transf_function_wf:
  forall f,
  Tunnelingcomplete.wf_function f ->
  exists tf, transf_function f = OK tf /\ CleanupLabelscomplete.wf_function tf.
Proof.
  intros f WF. destruct (enumerate_total f) as (enum & EN).
  econstructor; split.
- unfold transf_function. rewrite EN. simpl. reflexivity.
- apply linearize_function_wf. exact WF.
  apply enumerate_norepet with f. exact EN.
Qed.

(** * The image of a well-formed program *)

(** The statement of [Linearizecomplete]. *)

Theorem transf_program_complete_proved:
  Linearizecomplete.transf_program_complete.
Proof.
  intros p WF.
  destruct (transform_partial_program_succeeds_pred
              Tunnelingcomplete.wf_function transf_function p) as [tp TP].
  { intros f WFF. destruct (transf_function_wf f WFF) as (tf & TF & _).
    exists tf; exact TF. }
  { exact WF. }
  exists tp; split. exact TP.
  intros id tf IN.
  assert (REL := transform_partial_program_rel transf_function p tp TP).
  destruct (program_rel_internal_inv REL id tf IN) as (f & INF & TF).
  destruct (transf_function_wf f (WF id f INF)) as (tf' & TF' & WFT).
  cbv beta in TF. replace tf with tf' by congruence. exact WFT.
Qed.
