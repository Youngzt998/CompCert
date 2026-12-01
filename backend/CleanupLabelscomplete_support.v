(** Completeness of the pass [CleanupLabels]: Linear code without some
  of its labels.

  The pass removes [Llabel] instructions from the code of a function;
  the signature, the stack size and the other instructions stay.
  This file defines the relation [label_sublist c tc] between a code
  [c] and a code [tc] obtained from [c] in this way, and shows that
  the predicate of Linear, [CleanupLabelscomplete.wf_function],
  carries over from a function [f] to every function [tf] that has
  the signature and the stack size of [f] and whose code is so
  obtained from the code of [f]:
  - the typing of an instruction reads the signature of its function
    alone, and every instruction of [tf] is an instruction of [f];
  - an [Llabel] instruction writes no register, uses no stack slot
    and calls no function, so that [tf] has the frame of [f];
  - [tf] has at most as many instructions as [f], and its numbers
    [label_count] and [debug_var_count] are at most those of [f]; the
    two bounds of the predicate hold of smaller numbers when they
    hold of larger ones.

  No statement of this file names a function of the pass. *)

Require Import Coqlib.
Require Import Bounds Stacklayout Lineartyping Linear.
Require Import Completeness_transform.
Require Import CleanupLabelscomplete.

(** * Code without some of its labels *)

(** [label_sublist c tc]: the code [tc] is the code [c] without some
  of its [Llabel] instructions; the other instructions are those of
  [c], in the same order. *)

Inductive label_sublist: code -> code -> Prop :=
  | label_sublist_nil:
      label_sublist nil nil
  | label_sublist_keep: forall i c tc,
      label_sublist c tc ->
      label_sublist (i :: c) (i :: tc)
  | label_sublist_drop: forall lbl c tc,
      label_sublist c tc ->
      label_sublist (Llabel lbl :: c) tc.

(** Every instruction of [tc] is an instruction of [c], and [tc] is
  at most as long as [c]. *)

Lemma label_sublist_incl:
  forall c tc, label_sublist c tc -> incl tc c.
Proof.
  induction 1 as [ | i c tc LS IH | lbl c tc LS IH].
- apply incl_refl.
- apply incl_cons. apply in_eq. apply incl_tl. exact IH.
- apply incl_tl. exact IH.
Qed.

Lemma label_sublist_length_z:
  forall c tc, label_sublist c tc -> list_length_z tc <= list_length_z c.
Proof.
  induction 1 as [ | i c tc LS IH | lbl c tc LS IH].
- apply Z.le_refl.
- rewrite ! list_length_z_cons. lia.
- rewrite list_length_z_cons. lia.
Qed.

(** A fold over the instructions gives the same result on [tc] and on
  [c] when an [Llabel] instruction leaves the accumulator unchanged.
  [P] is an invariant of the accumulator under which this is the
  case. *)

Lemma label_sublist_fold_left:
  forall (A: Type) (P: A -> Prop) (g: A -> instruction -> A),
  (forall a i, P a -> P (g a i)) ->
  (forall a lbl, P a -> g a (Llabel lbl) = a) ->
  forall c tc, label_sublist c tc ->
  forall a, P a -> fold_left g tc a = fold_left g c a.
Proof.
  intros A P g PRES LBL.
  induction 1 as [ | i c tc LS IH | lbl c tc LS IH]; intros a PA; simpl.
- reflexivity.
- apply IH. apply PRES. exact PA.
- rewrite (LBL a lbl PA). apply IH. exact PA.
Qed.

(** * Typing *)

(** Of the function that contains an instruction, the typing of the
  instruction reads the signature alone.  The signature is read by
  [slot_valid], for the slots of kind [Incoming]; the arguments of a
  builtin are checked by [loc_valid], which calls [slot_valid] on
  slots of kind [Local] alone, so that the two sides of the equation
  are convertible for a builtin. *)

Lemma wt_instr_sig:
  forall f1 f2 i, fn_sig f1 = fn_sig f2 -> wt_instr f1 i = wt_instr f2 i.
Proof.
  intros f1 f2 i SIG.
  assert (SV: forall sl ofs ty,
              slot_valid f1 sl ofs ty = slot_valid f2 sl ofs ty).
  { intros. unfold slot_valid. rewrite SIG. reflexivity. }
  destruct i; simpl; rewrite ? SV; reflexivity.
Qed.

(** A function that has the signature of [f] and whose instructions
  are instructions of [f] is well typed when [f] is. *)

Lemma wt_function_incl:
  forall f tf,
  fn_sig tf = fn_sig f -> incl (fn_code tf) (fn_code f) ->
  wt_function f = true -> wt_function tf = true.
Proof.
  unfold wt_function, wt_code; intros f tf SIG INCL WT.
  rewrite forallb_forall in *. intros i IN.
  rewrite (wt_instr_sig tf f i SIG). apply WT. apply INCL. exact IN.
Qed.

(** * The frame *)

(** A maximum over the instructions is the same on [tc] and on [c]
  when the value of an [Llabel] instruction is 0: the maximum starts
  from 0. *)

Lemma max_over_list_label_sublist:
  forall (valu: instruction -> Z),
  (forall lbl, valu (Llabel lbl) = 0) ->
  forall c tc, label_sublist c tc ->
  max_over_list valu tc = max_over_list valu c.
Proof.
  intros valu ZERO c tc LS. unfold max_over_list.
  apply label_sublist_fold_left with (P := fun m => 0 <= m).
- intros m i POS. apply Z.le_trans with m. exact POS. apply Z.le_max_l.
- intros m lbl POS. rewrite ZERO. apply Z.max_l. exact POS.
- exact LS.
- apply Z.le_refl.
Qed.

(** The layout of the frame reads four fields of the bounds of a
  function: the callee-save registers that the function uses, the
  sizes of its local and outgoing areas, and the size of its stack
  data. *)

Lemma make_env_ext:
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

(** An [Llabel] instruction records no register, has no stack slot
  and needs no space for outgoing arguments.  A function that has the
  stack size of [f] and the code of [f] without some of its labels
  therefore has the frame of [f]. *)

Lemma make_env_label_sublist:
  forall f tf,
  fn_stacksize tf = fn_stacksize f ->
  label_sublist (fn_code f) (fn_code tf) ->
  make_env (function_bounds tf) = make_env (function_bounds f).
Proof.
  intros f tf STK LS. apply make_env_ext.
- change (RegSet.elements (record_regs_of_function tf)
          = RegSet.elements (record_regs_of_function f)).
  unfold record_regs_of_function. f_equal.
  apply label_sublist_fold_left with (P := fun _ => True); auto.
- change (max_over_slots_of_funct tf local_slot
          = max_over_slots_of_funct f local_slot).
  unfold max_over_slots_of_funct, max_over_instrs.
  apply max_over_list_label_sublist; auto.
- change (Z.max (max_over_instrs tf outgoing_space)
                (max_over_slots_of_funct tf outgoing_slot)
          = Z.max (max_over_instrs f outgoing_space)
                  (max_over_slots_of_funct f outgoing_slot)).
  unfold max_over_slots_of_funct, max_over_instrs.
  f_equal; apply max_over_list_label_sublist; auto.
- change (Z.max (fn_stacksize tf) 0 = Z.max (fn_stacksize f) 0).
  rewrite STK. reflexivity.
Qed.

(** * The numbers of labels and of variables *)

(** [label_count] and [debug_var_count] are numbers of distinct
  elements among those that a function [g] gives on the instructions
  of the code.  Such a number on a list [l1] is at most this number
  on a list [l2] that contains the elements of [l1]. *)

Lemma nodup_flat_map_incl_length_z:
  forall (A B: Type) (dec: forall x y: B, {x = y} + {x <> y})
         (g: A -> list B) (l1 l2: list A),
  incl l1 l2 ->
  list_length_z (nodup dec (flat_map g l1))
  <= list_length_z (nodup dec (flat_map g l2)).
Proof.
  intros A B dec g l1 l2 INCL.
  rewrite ! list_length_z_nat. apply Nat2Z.inj_le.
  apply NoDup_incl_length.
- apply NoDup_nodup.
- intros x IN. rewrite nodup_In in *. rewrite in_flat_map in *.
  destruct IN as (a & INA & INX). exists a; split; auto.
Qed.

Lemma label_count_incl:
  forall f tf,
  incl (fn_code tf) (fn_code f) -> label_count tf <= label_count f.
Proof.
  intros f tf INCL. unfold label_count.
  apply nodup_flat_map_incl_length_z. exact INCL.
Qed.

Lemma debug_var_count_incl:
  forall f tf,
  incl (fn_code tf) (fn_code f) -> debug_var_count tf <= debug_var_count f.
Proof.
  intros f tf INCL. unfold debug_var_count.
  apply nodup_flat_map_incl_length_z. exact INCL.
Qed.

Lemma label_count_pos:
  forall f, 0 <= label_count f.
Proof.
  intros f. unfold label_count. apply Z.ge_le. apply list_length_z_pos.
Qed.

Lemma debug_var_count_pos:
  forall f, 0 <= debug_var_count f.
Proof.
  intros f. unfold debug_var_count. apply Z.ge_le. apply list_length_z_pos.
Qed.

(** * The two bounds *)

(** The bound on the size of the code, [code_size_fits k n], holds of
  a smaller [k] and of a smaller [n].  [callee_save_count] stays
  folded: the proof is about an arbitrary nonnegative number of
  registers. *)

Lemma callee_save_count_pos:
  0 <= callee_save_count.
Proof.
  unfold callee_save_count. apply Z.ge_le. apply list_length_z_pos.
Qed.

Remark size_bound_mono:
  forall c m k k' n n',
  0 <= c -> 0 <= k' <= k -> 0 <= n' <= n ->
  4 * (c + (1 + c) * (k * n)) + 1 <= m ->
  4 * (c + (1 + c) * (k' * n')) + 1 <= m.
Proof.
  intros c m k k' n n' C K N LE.
  assert (A: k' * n' <= k * n) by (apply Z.mul_le_mono_nonneg; lia).
  assert (B: (1 + c) * (k' * n') <= (1 + c) * (k * n))
    by (apply Z.mul_le_mono_nonneg_l; lia).
  lia.
Qed.

Lemma code_size_fits_mono:
  forall k k' n n',
  0 <= k' <= k -> 0 <= n' <= n ->
  code_size_fits k n -> code_size_fits k' n'.
Proof.
  unfold code_size_fits; intros k k' n n' K N FITS.
  apply size_bound_mono with k n.
- exact callee_save_count_pos.
- exact K.
- exact N.
- exact FITS.
Qed.

(** The bound on the iterations of the analysis of [Debugvar] holds of
  a smaller number of labels and of a smaller number of variables. *)

Lemma debug_budget_mono:
  forall l l' v v' n,
  0 <= l' <= l -> 0 <= v' <= v ->
  l * (v + 1) + 2 <= n -> l' * (v' + 1) + 2 <= n.
Proof.
  intros l l' v v' n L V LE.
  assert (A: l' * (v' + 1) <= l * (v + 1))
    by (apply Z.mul_le_mono_nonneg; lia).
  lia.
Qed.

(** * Well-formed functions *)

(** A function that has the signature and the stack size of a
  well-formed function [f], and the code of [f] without some of its
  labels, is well formed. *)

Theorem wf_function_label_sublist:
  forall f tf,
  fn_sig tf = fn_sig f ->
  fn_stacksize tf = fn_stacksize f ->
  label_sublist (fn_code f) (fn_code tf) ->
  wf_function f -> wf_function tf.
Proof.
  intros f tf SIG STK LS WF.
  assert (INCL: incl (fn_code tf) (fn_code f))
    by (apply label_sublist_incl; exact LS).
  assert (LEN: 0 <= list_length_z (fn_code tf) <= list_length_z (fn_code f)).
  { split. apply Z.ge_le. apply list_length_z_pos.
    apply label_sublist_length_z. exact LS. }
  assert (VARS: 0 <= debug_var_count tf <= debug_var_count f).
  { split. apply debug_var_count_pos. apply debug_var_count_incl. exact INCL. }
  assert (LBLS: 0 <= label_count tf <= label_count f).
  { split. apply label_count_pos. apply label_count_incl. exact INCL. }
  assert (GROWTH: 0 <= 1 + 2 * debug_var_count tf <= 1 + 2 * debug_var_count f)
    by lia.
  destruct WF as [[TYPING FRAME INSTRS SIZE] BUDGET].
  constructor.
- constructor.
  + apply wt_function_incl with f; auto.
  + rewrite (make_env_label_sublist f tf STK LS). exact FRAME.
  + rewrite Forall_forall in *. intros i IN. apply INSTRS. apply INCL. exact IN.
  + apply code_size_fits_mono
      with (1 + 2 * debug_var_count f) (list_length_z (fn_code f)); auto.
- apply debug_budget_mono with (label_count f) (debug_var_count f); auto.
Qed.
