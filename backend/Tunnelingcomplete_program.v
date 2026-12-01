(** Completeness of the pass [Tunneling]: the image of a well-formed
  program is well formed.

  The pass cannot fail.  In every block of a function, it replaces
  each successor of a branch, of a conditional branch and of a jump
  table by its representative in a union-find structure, and turns a
  conditional branch whose two new successors are equal into a
  branch.  The entry point of the image is the representative of the
  entry point.  Each clause of the predicate of LTL holds of the image
  of a function because it holds of the function:
  - a node that the entry point of the image reaches is reached by
    the entry point of the function; the image has a block at the
    nodes where the function has one, and the image of a terminator
    is a terminator;
  - an instruction of the image in Linear of the image is an
    instruction of the image in Linear of the function, or that
    instruction with other labels, or a branch in the place of a
    conditional branch; the type-checker of Linear, the bounds of the
    stack frame and the variables of the debug builtins are the same
    for the two instructions, and the conditions on the instructions
    hold of the second when they hold of the first;
  - the image of a block has as many instructions up to its first
    terminator as the block;
  - a label of the image is a label of the function. *)

Require Import Coqlib Maps.
Require Import Bounds Stacklayout.
Require Lineartyping.
Require Import Linear LTL.
Require Import Completeness_transform.
Require Import CleanupLabelscomplete Tunnelingcomplete.
Require Import Tunneling.
Require Import Tunnelingcomplete_support.

(** * Control flow *)

(** A node that the entry point of the image reaches is reached by
  the entry point of the function. *)

Lemma tunnel_function_reachable:
  forall f pc, reachable (tunnel_function f) pc -> reachable f pc.
Proof.
  intros f pc REACH. induction REACH as [ | pc tb s REACH IH CODE SUCC].
- rewrite tunnel_function_entrypoint. apply repr_reachable. apply reachable_entry.
- apply tunnel_function_code_inv in CODE. destruct CODE as (b & CODE & E). subst tb.
  apply successors_block_tunnel in SUCC. destruct SUCC as (s0 & SUCC & E). subst s.
  apply repr_reachable. apply reachable_succ with pc b; auto.
Qed.

Lemma tunnel_function_reachable_nodes_have_blocks:
  forall f,
  reachable_nodes_have_blocks f -> reachable_nodes_have_blocks (tunnel_function f).
Proof.
  intros f HB pc REACH.
  destruct (HB pc (tunnel_function_reachable f pc REACH)) as (b & CODE).
  exists (tunnel_block (record_gotos f) b). apply tunnel_function_code_at; auto.
Qed.

Lemma tunnel_function_reachable_blocks_terminated:
  forall f,
  reachable_blocks_terminated f -> reachable_blocks_terminated (tunnel_function f).
Proof.
  intros f HT pc tb REACH CODE.
  apply tunnel_function_code_inv in CODE. destruct CODE as (b & CODE & E). subst tb.
  destruct (HT pc b (tunnel_function_reachable f pc REACH) CODE) as (i & IN & TERM).
  exists (tunnel_instr (record_gotos f) i). split.
- unfold tunnel_block. apply in_map; auto.
- rewrite is_terminator_tunnel; auto.
Qed.

(** * Typing *)

(** The type-checker of Linear reads a function through its signature
  alone, and the image of a function has its signature.  It accepts
  every branch, conditional branch and jump table. *)

Lemma wt_instr_tunnel:
  forall f j j',
  retarget j j' ->
  Lineartyping.wt_instr (ltl_as_linear (tunnel_function f)) j'
  = Lineartyping.wt_instr (ltl_as_linear f) j.
Proof.
  intros f j j' RT.
  transitivity (Lineartyping.wt_instr (ltl_as_linear f) j').
- destruct j'; reflexivity.
- destruct RT; reflexivity.
Qed.

Lemma wt_function_tunnel:
  forall f,
  Lineartyping.wt_function (ltl_as_linear (tunnel_function f))
  = Lineartyping.wt_function (ltl_as_linear f).
Proof.
  intros f. unfold Lineartyping.wt_function, Lineartyping.wt_code.
  apply list_forall2_forallb with (R := retarget).
- intros j j' RT. apply wt_instr_tunnel; auto.
- apply ltl_as_linear_tunnel.
Qed.

Lemma tunnel_function_code_well_typed:
  forall f, code_well_typed f -> code_well_typed (tunnel_function f).
Proof.
  unfold code_well_typed; intros f WT. rewrite wt_function_tunnel. exact WT.
Qed.

(** * Stack frame *)

(** A branch, a conditional branch and a jump table use no
  callee-save register, no stack slot and no space for outgoing
  arguments. *)

Remark record_regs_of_instr_retarget:
  forall u j j',
  retarget j j' -> record_regs_of_instr u j' = record_regs_of_instr u j.
Proof.
  intros u j j' RT. destruct RT; reflexivity.
Qed.

Remark slots_of_instr_retarget:
  forall j j', retarget j j' -> slots_of_instr j' = slots_of_instr j.
Proof.
  intros j j' RT. destruct RT; reflexivity.
Qed.

Remark outgoing_space_retarget:
  forall j j', retarget j j' -> outgoing_space j' = outgoing_space j.
Proof.
  intros j j' RT. destruct RT; reflexivity.
Qed.

(** The layout of the stack frame reads four fields of the bounds of
  a function. *)

Remark make_env_ext:
  forall b1 b2,
  used_callee_save b1 = used_callee_save b2 ->
  bound_local b1 = bound_local b2 ->
  bound_outgoing b1 = bound_outgoing b2 ->
  bound_stack_data b1 = bound_stack_data b2 ->
  make_env b1 = make_env b2.
Proof.
  intros b1 b2 E1 E2 E3 E4. unfold make_env, size_callee_save_area.
  rewrite E1, E2, E3, E4. reflexivity.
Qed.

(** Two Linear functions that have the same stack size and whose
  codes are related instruction by instruction have the same stack
  frame. *)

Section FRAME.

Variables F F': Linear.function.

Hypothesis STACKSIZE: Linear.fn_stacksize F' = Linear.fn_stacksize F.

Hypothesis CODE: list_forall2 retarget (Linear.fn_code F) (Linear.fn_code F').

Lemma record_regs_of_function_retarget:
  record_regs_of_function F' = record_regs_of_function F.
Proof.
  unfold record_regs_of_function.
  apply list_forall2_fold_left with (R := retarget); auto.
  intros u j j' RT. apply record_regs_of_instr_retarget; auto.
Qed.

Lemma max_over_instrs_retarget:
  forall valu,
  (forall j j', retarget j j' -> valu j' = valu j) ->
  max_over_instrs F' valu = max_over_instrs F valu.
Proof.
  intros valu EQ. unfold max_over_instrs, max_over_list.
  apply list_forall2_fold_left with (R := retarget); auto.
  intros m j j' RT. rewrite (EQ j j' RT). auto.
Qed.

Lemma max_over_slots_of_funct_retarget:
  forall valu,
  max_over_slots_of_funct F' valu = max_over_slots_of_funct F valu.
Proof.
  intros valu. unfold max_over_slots_of_funct. apply max_over_instrs_retarget.
  intros j j' RT. unfold max_over_slots_of_instr.
  rewrite (slots_of_instr_retarget j j' RT). auto.
Qed.

Lemma make_env_retarget:
  make_env (function_bounds F') = make_env (function_bounds F).
Proof.
  apply make_env_ext.
- change (RegSet.elements (record_regs_of_function F')
          = RegSet.elements (record_regs_of_function F)).
  rewrite record_regs_of_function_retarget. auto.
- change (max_over_slots_of_funct F' local_slot
          = max_over_slots_of_funct F local_slot).
  apply max_over_slots_of_funct_retarget.
- change (Z.max (max_over_instrs F' outgoing_space)
                (max_over_slots_of_funct F' outgoing_slot)
          = Z.max (max_over_instrs F outgoing_space)
                  (max_over_slots_of_funct F outgoing_slot)).
  rewrite max_over_slots_of_funct_retarget.
  rewrite (max_over_instrs_retarget outgoing_space outgoing_space_retarget).
  auto.
- change (Z.max (Linear.fn_stacksize F') 0 = Z.max (Linear.fn_stacksize F) 0).
  rewrite STACKSIZE. auto.
Qed.

End FRAME.

Lemma tunnel_function_frame_bounded:
  forall f, frame_bounded f -> frame_bounded (tunnel_function f).
Proof.
  unfold frame_bounded; intros f FB.
  rewrite (make_env_retarget (ltl_as_linear f) (ltl_as_linear (tunnel_function f))).
- exact FB.
- reflexivity.
- apply ltl_as_linear_tunnel.
Qed.

(** * Instructions *)

(** The conditions on a Linear instruction read no label, and every
  branch satisfies them. *)

Lemma wf_instr_retarget:
  forall j j',
  retarget j j' ->
  CleanupLabelscomplete.wf_instr j -> CleanupLabelscomplete.wf_instr j'.
Proof.
  intros j j' RT WF. destruct RT; simpl in *; auto.
Qed.

Lemma tunnel_function_instrs_well_formed:
  forall f, instrs_well_formed f -> instrs_well_formed (tunnel_function f).
Proof.
  intros f WF pc tb ti CODE IN.
  apply tunnel_function_code_inv in CODE. destruct CODE as (b & CODE & E). subst tb.
  rewrite block_body_tunnel in IN.
  apply list_in_map_inv in IN. destruct IN as (i & E & IN). subst ti.
  apply wf_instr_retarget with (linear_of_ltl_instr i).
- apply retarget_linear_of_tunnel.
- apply WF with pc b; auto.
Qed.

(** * Code size *)

(** The debug builtins of the image in Linear of the image of a
  function name the variables that those of the image in Linear of
  the function name. *)

Lemma debug_var_count_tunnel:
  forall f,
  debug_var_count (ltl_as_linear (tunnel_function f))
  = debug_var_count (ltl_as_linear f).
Proof.
  intros f. unfold debug_var_count. do 2 f_equal.
  apply list_forall2_flat_map with (R := retarget).
- intros j j' RT. destruct RT; reflexivity.
- apply ltl_as_linear_tunnel.
Qed.

(** The image of a block has as many instructions up to its first
  terminator as the block. *)

Lemma ltl_size_tunnel:
  forall f, ltl_size (tunnel_function f) = ltl_size f.
Proof.
  intros f. unfold ltl_size. rewrite tunnel_function_code, elements_map1. f_equal.
  induction (PTree.elements (fn_code f)) as [ | [pc b] l IH];
  cbn [map fold_right fst snd].
- auto.
- rewrite block_body_tunnel, list_length_z_map, IH. auto.
Qed.

Lemma tunnel_function_code_size_bounded:
  forall f, code_size_bounded f -> code_size_bounded (tunnel_function f).
Proof.
  unfold code_size_bounded; intros f SZ.
  rewrite ltl_size_tunnel, debug_var_count_tunnel. exact SZ.
Qed.

(** * Labels *)

(** A label of the image of a function is a label of the function. *)

Lemma ltl_labels_tunnel:
  forall f, incl (ltl_labels (tunnel_function f)) (ltl_labels f).
Proof.
  intros f t IN. apply in_ltl_labels in IN.
  destruct IN as [E | [(tb & CODE) | (pc & tb & CODE & SUCC)]].
- subst t. rewrite tunnel_function_entrypoint.
  apply repr_label. apply in_ltl_labels. auto.
- apply tunnel_function_code_inv in CODE. destruct CODE as (b & CODE & E).
  apply in_ltl_labels. right; left. exists b; auto.
- apply tunnel_function_code_inv in CODE. destruct CODE as (b & CODE & E). subst tb.
  apply successors_block_tunnel in SUCC. destruct SUCC as (s & SUCC & E). subst t.
  apply repr_label. apply in_ltl_labels. right; right. exists pc, b; auto.
Qed.

(** The clause that bounds the number of labels holds of a smaller
  number of labels. *)

Remark debug_bound_mono:
  forall n n' k bound,
  0 <= k -> n' <= n ->
  n * (k + 1) + 2 <= bound -> n' * (k + 1) + 2 <= bound.
Proof.
  intros n n' k bound POS LE BND.
  assert (n' * (k + 1) <= n * (k + 1)) by (apply Z.mul_le_mono_nonneg_r; lia).
  lia.
Qed.

Lemma tunnel_function_debug_analysis_bounded:
  forall f, debug_analysis_bounded f -> debug_analysis_bounded (tunnel_function f).
Proof.
  unfold debug_analysis_bounded; intros f BND.
  rewrite debug_var_count_tunnel.
  apply debug_bound_mono with (n := list_length_z (nodup peq (ltl_labels f))).
- unfold debug_var_count. apply Z.ge_le. apply list_length_z_pos.
- apply nodup_incl_length_z. apply ltl_labels_tunnel.
- exact BND.
Qed.

(** * The image of a well-formed function and of a well-formed program *)

Lemma tunnel_function_wf:
  forall f,
  Tunnelingcomplete.wf_function f ->
  Tunnelingcomplete.wf_function (tunnel_function f).
Proof.
  intros f (HB & HT & WT & FB & IW & SZ & DB).
  split. apply tunnel_function_reachable_nodes_have_blocks; auto.
  split. apply tunnel_function_reachable_blocks_terminated; auto.
  split. apply tunnel_function_code_well_typed; auto.
  split. apply tunnel_function_frame_bounded; auto.
  split. apply tunnel_function_instrs_well_formed; auto.
  split. apply tunnel_function_code_size_bounded; auto.
  apply tunnel_function_debug_analysis_bounded; auto.
Qed.

(** The pass maps the definitions of a program one by one, and an
  internal function [f] to the internal function [tunnel_function f]. *)

Lemma tunnel_program_rel:
  forall p,
  program_rel (fun f tf => tf = tunnel_function f) p (tunnel_program p).
Proof.
  intros p. exact (transform_program_rel tunnel_function p).
Qed.

Theorem tunnel_program_wf:
  forall p,
  Tunnelingcomplete.wf_program p ->
  Tunnelingcomplete.wf_program (tunnel_program p).
Proof.
  intros p WF id tf IN.
  destruct (program_rel_internal_inv (tunnel_program_rel p) id tf IN)
    as (f & INF & EQ).
  subst tf. apply tunnel_function_wf. apply WF with id; auto.
Qed.

(** The statement of [Tunnelingcomplete]. *)

Theorem transf_program_complete_proved:
  Tunnelingcomplete.transf_program_complete.
Proof.
  exact tunnel_program_wf.
Qed.
