(** Completeness of the pass [Debugvar]: the image of a well-formed
  function satisfies the predicate of the input of [Stacking].

  The image of a code consists of its instructions, in their order,
  and of builtins [EF_debug 3] and [EF_debug 4] inserted after them.
  The states from which the pass computes the inserted builtins
  satisfy the invariant of the analysis, so that:
  - at most two builtins per variable follow each instruction;
  - the argument of an inserted builtin [EF_debug 3] is an argument
    of a builtin [EF_debug 2] of the code.
  The four clauses of the predicate follow: the type check, the
  conditions on the instructions and the bound on the size of the
  code hold of the image, and the image has the activation record of
  the function. *)

Require Import Coqlib Maps.
Require Import AST Machregs Locations Linear.
Require Import Lineartyping Bounds Stacklayout.
Require Import Completeness_transform.
Require Import Debugvar Debugvarproof CleanupLabelscomplete.
Require Import Debugvarcomplete_support Debugvarcomplete_analysis.

(** * The image of a code *)

(** The state after the builtins [EF_debug 2] that follow an
  instruction satisfies the invariant. *)

Lemma skip_debug_setvar_ok:
  forall c0 lm, lm_ok c0 lm ->
  forall c before,
  (forall i, In i c -> In i c0) -> ostate_ok c0 before ->
  ostate_ok c0 (skip_debug_setvar lm before c).
Proof.
  intros c0 lm OK. induction c as [ | i c IH]; simpl; intros before INCL BOK. auto.
  destruct (is_builtin_debug_setvar i); auto.
  apply IH; auto. apply transfer_ok; auto.
Qed.

(** The image of a code [c] by [transf_code], for a label map and a
  state that satisfy the invariant of the analysis of a code [c0]
  that contains the instructions of [c]. *)

Theorem transf_code_tcode:
  forall c0 lm, lm_ok c0 lm ->
  forall c before,
  (forall i, In i c -> In i c0) -> ostate_ok c0 before ->
  tcode c0 c (transf_code lm before c).
Proof.
  intros c0 lm OK. fix REC 1. intros c before INCL BOK. destruct c as [ | i c].
- constructor.
- assert (INCL': forall i', In i' c -> In i' c0).
  { clear REC. intros; apply INCL; simpl; tauto. }
  assert (SKIP: ostate_ok c0 (skip_debug_setvar lm (snd (transfer lm before i)) c)).
  { clear REC. apply skip_debug_setvar_ok; auto.
    apply transfer_ok; auto. apply INCL; simpl; auto. }
  assert (DEFAULT: forall after, ostate_ok c0 after ->
            tcode c0 (i :: c)
                     (i :: add_delta_ranges before after (transf_code lm after c))).
  { intros after AOK.
    constructor; [exact BOK | exact AOK | exact (REC c after INCL' AOK)]. }
  destruct i as [ | | | | | | | | | lbl1 | | | ]; try (exact (DEFAULT _ SKIP)).
  destruct c as [ | i' c']; try (exact (DEFAULT _ SKIP)).
  destruct i' as [ | | | | | | | | lbl2 | | | | ]; try (exact (DEFAULT _ SKIP)).
  (* A jump followed by a label *)
  simpl.
  set (after := get_label lbl2 lm).
  assert (AOK: ostate_ok c0 after).
  { clear REC. unfold after, get_label.
    destruct ((fst lm)!lbl2) as [s | ] eqn:G; simpl; auto. eapply OK; eauto. }
  assert (INCL'': forall i', In i' c' -> In i' c0).
  { clear REC. intros; apply INCL'; simpl; tauto. }
  set (c1 := Llabel lbl2 :: add_delta_ranges before after (transf_code lm after c')).
  replace c1 with (add_delta_ranges before before c1).
  + constructor; [exact BOK | exact BOK | ].
    constructor; [exact BOK | exact AOK | exact (REC c' after INCL'' AOK)].
  + unfold add_delta_ranges. rewrite delta_state_same. reflexivity.
Qed.

(** The instructions of the image are those of the code and inserted
  builtins. *)

Lemma tcode_incl:
  forall c0 c tc, tcode c0 c tc -> forall i, In i c -> In i tc.
Proof.
  induction 1; simpl; intros j IN. contradiction.
  destruct IN as [E | IN]; auto. right. apply add_delta_ranges_incl. auto.
Qed.

Lemma tcode_inv:
  forall c0 c tc, tcode c0 c tc ->
  forall i, In i tc -> In i c \/ inserted_from c0 i.
Proof.
  induction 1; simpl; intros j IN. contradiction.
  destruct IN as [E | IN]; auto.
  apply in_add_delta_ranges in IN.
  destruct IN as [IN | [(v & a & IN & E) | (v & E)]].
- destruct (IHtcode j IN); auto.
- right. left. exists v, a. split; auto. eapply delta_state_born_from; eauto.
- right. right. exists v; auto.
Qed.

(** The image has at most [1 + 2 * V] instructions per instruction of
  the code, where [V] is the number of variables of [c0]. *)

Lemma tcode_length:
  forall c0 c tc, tcode c0 c tc ->
  (length tc <= (1 + 2 * length (debug_vars c0)) * length c)%nat.
Proof.
  induction 1; simpl length. lia.
  rewrite length_add_delta_ranges.
  destruct (delta_state_length c0 before after) as [A B]; auto.
  rewrite Nat.mul_succ_r. lia.
Qed.

(** * The type check, the instructions and the size of the code *)

Remark params_of_builtin_args_incl:
  forall (A: Type) (a: builtin_arg A) (args: list (builtin_arg A)) (x: A),
  In a args -> In x (params_of_builtin_arg a) -> In x (params_of_builtin_args args).
Proof.
  unfold params_of_builtin_args. induction args as [ | a' args IH]; simpl; intros x IN INX.
  contradiction.
  apply in_or_app. destruct IN as [E | IN]. subst a'; auto. right; auto.
Qed.

(** An inserted builtin passes the type check of a function whose
  code passes it: the locations of its argument are locations of a
  builtin of this code. *)

Lemma inserted_wt:
  forall f tf i,
  wt_function f = true -> inserted_from f.(fn_code) i -> wt_instr tf i = true.
Proof.
  intros f tf i WT INS. unfold wt_function, wt_code in WT. rewrite forallb_forall in WT.
  destruct INS as [(v & a & (targs & args & res & IN & INA) & E) | (v & E)]; subst i.
- generalize (WT _ IN). unfold wt_instr. intros W.
  apply andb_true_iff in W. destruct W as [_ W]. rewrite forallb_forall in W.
  apply andb_true_iff. split. reflexivity.
  apply forallb_forall. intros l INL. rewrite (loc_valid_fun tf f). apply W.
  simpl in INL. rewrite app_nil_r in INL.
  eapply params_of_builtin_args_incl; eauto.
- reflexivity.
Qed.

Theorem output_wt:
  forall f tc,
  wt_function f = true ->
  (forall i, In i tc -> In i f.(fn_code) \/ inserted_from f.(fn_code) i) ->
  wt_function (mkfunction f.(fn_sig) f.(fn_stacksize) tc) = true.
Proof.
  intros f tc WT INV. unfold wt_function, wt_code. simpl fn_code.
  apply forallb_forall. intros i IN. destruct (INV i IN) as [IN' | INS].
- rewrite (wt_instr_sig _ f) by reflexivity.
  unfold wt_function, wt_code in WT. rewrite forallb_forall in WT. auto.
- eapply inserted_wt; eauto.
Qed.

Theorem output_wf_instrs:
  forall c tc,
  Forall wf_instr c ->
  (forall i, In i tc -> In i c \/ inserted_from c i) ->
  Forall wf_instr tc.
Proof.
  intros c tc WF INV. rewrite Forall_forall in *. intros i IN.
  destruct (INV i IN) as [IN' | [(v & a & _ & E) | (v & E)]]; auto; subst i; exact I.
Qed.

Theorem output_code_size:
  forall f tc,
  code_size_fits (1 + 2 * debug_var_count f) (list_length_z f.(fn_code)) ->
  tcode f.(fn_code) f.(fn_code) tc ->
  code_size_fits 1 (list_length_z tc).
Proof.
  intros f tc FITS TC. eapply code_size_fits_mono; eauto.
- generalize (list_length_z_pos tc); lia.
- rewrite debug_var_count_eq, ! list_length_z_nat.
  generalize (tcode_length _ _ _ TC). lia.
Qed.

(** * The activation record *)

(** The registers that the function saves: an inserted builtin has no
  result and destroys no register. *)

Remark record_regs_add_delta_ranges:
  forall u before after c,
  fold_left record_regs_of_instr (add_delta_ranges before after c) u
  = fold_left record_regs_of_instr c u.
Proof.
  intros. unfold add_delta_ranges. destruct (delta_state before after) as [killed born].
  induction killed as [ | [v a] killed IH]; simpl; auto.
  induction born as [ | [v a] born IH]; simpl; auto.
Qed.

Lemma tcode_record_regs:
  forall c0 c tc, tcode c0 c tc ->
  forall u, fold_left record_regs_of_instr tc u = fold_left record_regs_of_instr c u.
Proof.
  induction 1; simpl; intros u. auto.
  rewrite record_regs_add_delta_ranges. apply IHtcode.
Qed.

(** The maximum of a function over a list. *)

Remark max_over_list_le:
  forall (A: Type) (valu: A -> Z) (l: list A) (m: Z),
  0 <= m -> (forall x, In x l -> valu x <= m) -> max_over_list valu l <= m.
Proof.
  intros A valu l m POS. unfold max_over_list.
  assert (G: forall l' z, z <= m -> (forall x, In x l' -> valu x <= m) ->
             fold_left (fun y x => Z.max y (valu x)) l' z <= m).
  { induction l' as [ | a l' IH]; simpl; intros z LE ALL. auto.
    apply IH. generalize (ALL a (or_introl eq_refl)). lia. intros; apply ALL; auto. }
  intros. apply G; auto.
Qed.

Remark max_over_list_eq:
  forall (A: Type) (valu: A -> Z) (l1 l2: list A),
  (forall x, In x l1 -> valu x <= max_over_list valu l2) ->
  (forall x, In x l2 -> valu x <= max_over_list valu l1) ->
  max_over_list valu l1 = max_over_list valu l2.
Proof.
  intros. generalize (max_over_list_pos _ valu l1) (max_over_list_pos _ valu l2); intros.
  apply Z.le_antisymm; apply max_over_list_le; auto; lia.
Qed.

(** A function [w] of the instructions whose maximum over the code
  the pass keeps: [w] is zero on a builtin without argument and
  without result, and on a builtin with one of the arguments of
  another builtin and without result, it is at most its value on this
  other builtin. *)

Definition debug_monotone (w: instruction -> Z) : Prop :=
  (forall ef, w (Lbuiltin ef nil BR_none) = 0)
  /\ (forall ef ef' x args res,
      In x args -> w (Lbuiltin ef' (x :: nil) BR_none) <= w (Lbuiltin ef args res)).

Lemma max_over_tcode:
  forall w c tc,
  debug_monotone w ->
  (forall i, In i c -> In i tc) ->
  (forall i, In i tc -> In i c \/ inserted_from c i) ->
  max_over_list w tc = max_over_list w c.
Proof.
  intros w c tc [ZERO MONO] INCL INV. apply max_over_list_eq.
- intros i IN.
  destruct (INV i IN) as [IN' | [(v & a & (targs & args & res & INB & INA) & E) | (v & E)]].
  + apply max_over_list_bound; auto.
  + subst i. eapply Z.le_trans. eapply MONO; eauto.
    apply max_over_list_bound; eauto.
  + subst i. rewrite ZERO. apply Z.ge_le. apply max_over_list_pos.
- intros i IN. apply max_over_list_bound; auto.
Qed.

Lemma outgoing_space_monotone:
  debug_monotone outgoing_space.
Proof.
  split; intros; simpl; lia.
Qed.

Lemma max_over_slots_monotone:
  forall valu, debug_monotone (max_over_slots_of_instr valu).
Proof.
  intros valu; split.
- intros. reflexivity.
- intros ef ef' x args res IN. unfold max_over_slots_of_instr, slots_of_instr.
  apply max_over_list_le. apply Z.ge_le. apply max_over_list_pos.
  intros [[sl ofs] ty] INS. apply max_over_list_bound.
  apply slots_of_locs_charact in INS. apply slots_of_locs_charact.
  simpl in INS. rewrite app_nil_r in INS.
  eapply params_of_builtin_args_incl; eauto.
Qed.

(** The image of a function has its activation record. *)

Theorem output_frame:
  forall f tc,
  tcode f.(fn_code) f.(fn_code) tc ->
  make_env (function_bounds (mkfunction f.(fn_sig) f.(fn_stacksize) tc))
  = make_env (function_bounds f).
Proof.
  intros f tc TC.
  assert (INCL := tcode_incl _ _ _ TC). assert (INV := tcode_inv _ _ _ TC).
  set (tf := mkfunction f.(fn_sig) f.(fn_stacksize) tc).
  apply make_env_ext.
- change (RegSet.elements (record_regs_of_function tf)
          = RegSet.elements (record_regs_of_function f)).
  unfold record_regs_of_function. change (fn_code tf) with tc.
  rewrite (tcode_record_regs _ _ _ TC). reflexivity.
- change (max_over_list (max_over_slots_of_instr local_slot) tc
          = max_over_list (max_over_slots_of_instr local_slot) f.(fn_code)).
  apply max_over_tcode; auto. apply max_over_slots_monotone.
- change (Z.max (max_over_list outgoing_space tc)
                (max_over_list (max_over_slots_of_instr outgoing_slot) tc)
          = Z.max (max_over_list outgoing_space f.(fn_code))
                  (max_over_list (max_over_slots_of_instr outgoing_slot) f.(fn_code))).
  f_equal; apply max_over_tcode; auto.
  apply outgoing_space_monotone. apply max_over_slots_monotone.
- reflexivity.
Qed.
