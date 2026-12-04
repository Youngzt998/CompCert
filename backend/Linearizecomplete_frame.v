(** Completeness of the pass [Linearize]: typing and stack frame of
  Linear code with added control instructions.

  [F] and [F'] are two Linear functions such that every instruction of
  [F'] is an instruction of [F] or a control instruction
  ([Linearizecomplete_support.control_instr]).  This file shows that
  - [F'] passes the type-checker of Linear when [F] does and the two
    functions have the same signature;
  - the stack frame of [F'] is at most as large as the stack frame of
    [F] when the two functions have the same stack size.

  The size of the frame grows with the four bounds that the layout
  reads: the callee-save registers that the function uses, the sizes
  of its local and outgoing areas, and the size of its stack data.
  [F'] uses callee-save registers that [F] uses: the registers that
  the bounds of a function count are those that its instructions
  record, and a control instruction records none.  The list of the
  registers of a set is strictly sorted, and such a list needs at most
  the area of a strictly sorted list that contains its registers.

  No statement of this file names LTL or a function of the pass. *)

From Coq Require Import FSets.
Require Import Coqlib.
Require Import AST Machregs Conventions.
Require Import Linear Bounds Stacklayout Lineartyping.
Require Import CleanupLabelscomplete_support.
Require Import Linearizecomplete_support.

(** * The size of the frame grows with the bounds *)

Remark align_mono:
  forall x z y, y > 0 -> x <= z -> align x y <= align z y.
Proof.
  intros x z y POS LE. unfold align.
  apply Z.mul_le_mono_nonneg_r. lia.
  apply Z.div_le_mono; lia.
Qed.

(** The area of the callee-save registers ends at a larger offset
  when it starts at a larger offset. *)

Lemma size_callee_save_area_rec_mono:
  forall l ofs ofs',
  ofs <= ofs' ->
  size_callee_save_area_rec l ofs <= size_callee_save_area_rec l ofs'.
Proof.
  induction l as [ | r l IH]; intros ofs ofs' LE;
  cbn [size_callee_save_area_rec].
- exact LE.
- apply IH.
  generalize (AST.typesize_pos (mreg_type r)); intros POS.
  generalize (align_mono ofs ofs' (AST.typesize (mreg_type r)) POS LE). lia.
Qed.

(** A strictly sorted list of registers needs at most the area of a
  strictly sorted list that contains its registers. *)

Lemma size_callee_save_area_rec_incl:
  forall l' l,
  StronglySorted RegOrd.lt l -> StronglySorted RegOrd.lt l' -> incl l l' ->
  forall ofs,
  size_callee_save_area_rec l ofs <= size_callee_save_area_rec l' ofs.
Proof.
  induction l' as [ | y l' IH]; intros l SL SL' INCL ofs.
- destruct l as [ | x l].
  + apply Z.le_refl.
  + elim (INCL x). apply in_eq.
- inversion SL' as [ | y0 l0 SL2 ABOVE2]; subst y0 l0.
  destruct l as [ | x l].
  + apply (size_callee_save_area_rec_incr (y :: l') ofs).
  + inversion SL as [ | x0 l0 SL1 ABOVE1]; subst x0 l0.
    rewrite Forall_forall in ABOVE1, ABOVE2.
    destruct (mreg_eq x y) as [E | NE].
    * (* The two lists start with the same register. *)
      subst y. cbn [size_callee_save_area_rec]. apply IH; auto.
      intros z IN. destruct (INCL z (in_cons x z l IN)) as [E | IN']; auto.
      subst z. elim (RegOrd.lt_not_eq (ABOVE1 x IN)). reflexivity.
    * (* The first register of the second list is not in the first list. *)
      assert (INCL': incl (x :: l) l').
      { intros z IN. destruct (INCL z IN) as [E | IN']; auto.
        subst z.
        assert (INX: In x l').
        { destruct (INCL x (in_eq x l)) as [E | IN']; auto. congruence. }
        assert (INY: In y l).
        { destruct IN as [E | IN']; auto. congruence. }
        assert (LT: RegOrd.lt x x) by (apply RegOrd.lt_trans with y; auto).
        elim (RegOrd.lt_not_eq LT). reflexivity. }
      set (sz := AST.typesize (mreg_type y)).
      assert (POS: sz > 0) by (apply AST.typesize_pos).
      apply Z.le_trans
        with (size_callee_save_area_rec (x :: l) (align ofs sz + sz)).
      -- apply size_callee_save_area_rec_mono.
         generalize (align_le ofs sz POS). lia.
      -- apply (IH (x :: l)); auto.
Qed.

(** The registers of a set need at most the area of the registers of
  a set that contains it. *)

Lemma size_callee_save_area_rec_subset:
  forall s s',
  RegSet.Subset s s' ->
  forall ofs,
  size_callee_save_area_rec (RegSet.elements s) ofs
  <= size_callee_save_area_rec (RegSet.elements s') ofs.
Proof.
  intros s s' SUB.
  assert (SORTED: forall u, StronglySorted RegOrd.lt (RegSet.elements u)).
  { intros u. apply Sorted_StronglySorted. exact RegOrd.lt_trans.
    apply RegSet.elements_3. }
  apply size_callee_save_area_rec_incl; auto.
  intros r IN.
  assert (INS: RegSet.In r s).
  { apply RegSet.elements_2. apply InA_alt. exists r; split; auto. }
  generalize (RegSet.elements_1 (SUB r INS)). intros INA.
  apply InA_alt in INA. destruct INA as (r' & E & IN'). subst r'. exact IN'.
Qed.

(** The size of the frame grows with the area of the callee-save
  registers and with the three numeric bounds. *)

Lemma fe_size_make_env_mono:
  forall b b',
  (forall ofs, size_callee_save_area b ofs <= size_callee_save_area b' ofs) ->
  bound_local b <= bound_local b' ->
  bound_outgoing b <= bound_outgoing b' ->
  bound_stack_data b <= bound_stack_data b' ->
  fe_size (make_env b) <= fe_size (make_env b').
Proof.
  intros b b' CS LOCAL OUTGOING DATA.
  unfold make_env. cbv zeta beta iota delta [fe_size].
  set (w := if Archi.ptr64 then 8 else 4).
  assert (WPOS: w > 0) by (unfold w; destruct Archi.ptr64; lia).
  set (olink := align (fe_ofs_arg + 4 * bound_outgoing b) w).
  set (olink' := align (fe_ofs_arg + 4 * bound_outgoing b') w).
  assert (LINK: olink <= olink') by (apply align_mono; lia).
  set (ol := align (size_callee_save_area b (olink + w)) 8).
  set (ol' := align (size_callee_save_area b' (olink' + w)) 8).
  assert (LOCALS: ol <= ol').
  { apply align_mono. lia.
    apply Z.le_trans with (size_callee_save_area b (olink' + w)).
    - apply size_callee_save_area_rec_mono. lia.
    - apply CS. }
  set (ostkdata := align (ol + 4 * bound_local b) 8).
  set (ostkdata' := align (ol' + 4 * bound_local b') 8).
  assert (STKDATA: ostkdata <= ostkdata') by (apply align_mono; lia).
  assert (RETADDR: align (ostkdata + bound_stack_data b) w
                   <= align (ostkdata' + bound_stack_data b') w)
    by (apply align_mono; lia).
  lia.
Qed.

(** * The callee-save registers that a function uses *)

(** The registers that [record_regs_of_instr] reads in an instruction:
  those that [Bounds.defined_by_instr] lists, and the register that an
  [Lsetstack] stores.  It reads none in a control instruction. *)

Definition recorded_by_instr (r': mreg) (i: instruction) : Prop :=
  match i with
  | Lgetstack sl ofs ty r => r' = r
  | Lsetstack r sl ofs ty => r' = r
  | Lop op args res => r' = res
  | Lload chunk addr args dst => r' = dst
  | Lbuiltin ef args res =>
      In r' (params_of_builtin_res res) \/ In r' (destroyed_by_builtin ef)
  | _ => False
  end.

Lemma recorded_by_instr_control:
  forall r' j, control_instr j -> ~ recorded_by_instr r' j.
Proof.
  intros r' j CTL. destruct j; simpl in CTL; try contradiction; simpl; auto.
Qed.

(** The set that [record_reg], [record_regs] and
  [record_regs_of_instr] return holds the registers of the set that
  they receive and the callee-save registers among those that they
  read. *)

Lemma record_reg_charact:
  forall u r r',
  RegSet.In r' (record_reg u r) <->
  RegSet.In r' u \/ (r' = r /\ is_callee_save r' = true).
Proof.
  unfold record_reg; intros u r r'. destruct (is_callee_save r) eqn:CS.
- split.
  + intros IN. destruct (mreg_eq r r') as [E | NE].
    * subst r'. auto.
    * left. apply RegSet.add_3 with r; auto.
  + intros [IN | [E CS']].
    * apply RegSet.add_2; auto.
    * subst r'. apply RegSet.add_1. reflexivity.
- split; auto.
  intros [IN | [E CS']]; auto. subst r'. congruence.
Qed.

Lemma record_regs_charact:
  forall rl u r',
  RegSet.In r' (record_regs u rl) <->
  RegSet.In r' u \/ (In r' rl /\ is_callee_save r' = true).
Proof.
  unfold record_regs. induction rl as [ | r rl IH]; simpl; intros u r'.
- tauto.
- rewrite IH, record_reg_charact. intuition congruence.
Qed.

Lemma record_regs_of_instr_charact:
  forall u i r',
  RegSet.In r' (record_regs_of_instr u i) <->
  RegSet.In r' u \/ (recorded_by_instr r' i /\ is_callee_save r' = true).
Proof.
  intros u i r'.
  destruct i; simpl;
  try (apply record_reg_charact);
  try (rewrite ! record_regs_charact);
  tauto.
Qed.

(** The callee-save registers that a function uses are those that its
  instructions record. *)

Lemma record_regs_of_function_charact:
  forall F r',
  RegSet.In r' (record_regs_of_function F) <->
  exists i,
    In i (fn_code F) /\ recorded_by_instr r' i /\ is_callee_save r' = true.
Proof.
  intros F r'. unfold record_regs_of_function.
  assert (REC: forall c u,
            RegSet.In r' (fold_left record_regs_of_instr c u) <->
            RegSet.In r' u
            \/ exists i,
                 In i c /\ recorded_by_instr r' i /\ is_callee_save r' = true).
  { induction c as [ | j c IH]; simpl; intros u.
    - split; auto. intros [IN | (i & [] & _)]; auto.
    - rewrite IH, record_regs_of_instr_charact. split.
      + intros [[IN | REC] | (i & IN & REC)]; eauto.
      + intros [IN | (i & [E | IN] & REC)]; eauto. subst i; auto. }
  rewrite REC. split.
- intros [IN | EX]; auto. elim (RegSet.empty_1 IN).
- auto.
Qed.

(** * Maxima over the instructions *)

(** A maximum over a list is at most a nonnegative number that bounds
  the value of every element: the maximum starts from 0. *)

Remark max_over_list_le:
  forall (A: Type) (valu: A -> Z) (l: list A) (m: Z),
  0 <= m -> (forall x, In x l -> valu x <= m) -> max_over_list valu l <= m.
Proof.
  intros A valu l m POS BOUND. unfold max_over_list.
  assert (REC: forall l' z,
            z <= m -> (forall x, In x l' -> valu x <= m) ->
            fold_left (fun x y => Z.max x (valu y)) l' z <= m).
  { induction l' as [ | a l' IH]; simpl; intros z LE B.
    - exact LE.
    - apply IH.
      + apply Z.max_lub; auto.
      + intros; apply B; auto. }
  apply REC; auto.
Qed.

(** * Functions with added control instructions *)

Section CONTROL_ADDED.

Variables F F': function.

(** Every instruction of [F'] is an instruction of [F] or a control
  instruction. *)

Hypothesis CODE:
  forall j, In j (fn_code F') -> In j (fn_code F) \/ control_instr j.

(** The type-checker reads a function through its signature alone,
  and it accepts every control instruction. *)

Lemma wt_function_control_added:
  fn_sig F' = fn_sig F -> wt_function F = true -> wt_function F' = true.
Proof.
  unfold wt_function, wt_code; intros SIG WT.
  rewrite forallb_forall in *. intros j IN.
  destruct (CODE j IN) as [INF | CTL].
- rewrite (wt_instr_sig F' F j SIG). apply WT; auto.
- apply wt_instr_control; auto.
Qed.

(** [F'] uses callee-save registers that [F] uses. *)

Lemma record_regs_of_function_control_added:
  RegSet.Subset (record_regs_of_function F') (record_regs_of_function F).
Proof.
  intros r IN. rewrite record_regs_of_function_charact in *.
  destruct IN as (j & INJ & REC & CS). exists j; split; auto.
  destruct (CODE j INJ) as [INF | CTL]; auto.
  elim (recorded_by_instr_control r j CTL REC).
Qed.

(** A maximum over the instructions of [F'] is at most this maximum
  over the instructions of [F] when the value of a control
  instruction is 0. *)

Lemma max_over_instrs_control_added:
  forall valu,
  (forall j, control_instr j -> valu j = 0) ->
  max_over_instrs F' valu <= max_over_instrs F valu.
Proof.
  intros valu ZERO.
  assert (POS: 0 <= max_over_instrs F valu).
  { unfold max_over_instrs. apply Z.ge_le. apply max_over_list_pos. }
  unfold max_over_instrs at 1. apply max_over_list_le; auto.
  intros j IN. destruct (CODE j IN) as [INF | CTL].
- apply max_over_instrs_bound; auto.
- rewrite (ZERO j CTL). exact POS.
Qed.

Lemma max_over_slots_of_funct_control_added:
  forall valu,
  max_over_slots_of_funct F' valu <= max_over_slots_of_funct F valu.
Proof.
  intros valu. unfold max_over_slots_of_funct.
  apply max_over_instrs_control_added.
  intros j CTL. unfold max_over_slots_of_instr.
  rewrite (slots_of_instr_control j CTL). reflexivity.
Qed.

(** The stack frame of [F'] is at most as large as the stack frame of
  [F] when the two functions have the same stack size. *)

Theorem frame_size_control_added:
  fn_stacksize F' = fn_stacksize F ->
  fe_size (make_env (function_bounds F'))
  <= fe_size (make_env (function_bounds F)).
Proof.
  intros STK. apply fe_size_make_env_mono.
- intros ofs.
  change (size_callee_save_area_rec
            (RegSet.elements (record_regs_of_function F')) ofs
          <= size_callee_save_area_rec
               (RegSet.elements (record_regs_of_function F)) ofs).
  apply size_callee_save_area_rec_subset.
  exact record_regs_of_function_control_added.
- change (max_over_slots_of_funct F' local_slot
          <= max_over_slots_of_funct F local_slot).
  apply max_over_slots_of_funct_control_added.
- change (Z.max (max_over_instrs F' outgoing_space)
                (max_over_slots_of_funct F' outgoing_slot)
          <= Z.max (max_over_instrs F outgoing_space)
                   (max_over_slots_of_funct F outgoing_slot)).
  apply Z.max_le_compat.
  + apply max_over_instrs_control_added. exact outgoing_space_control.
  + apply max_over_slots_of_funct_control_added.
- change (Z.max (fn_stacksize F') 0 <= Z.max (fn_stacksize F) 0).
  rewrite STK. apply Z.le_refl.
Qed.

End CONTROL_ADDED.
