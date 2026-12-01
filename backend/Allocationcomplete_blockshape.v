(** Completeness of the pass [Allocation]: the machine registers and
  the stack slots of the instructions of the blocks of the register
  allocation computed in Coq.

  [Spillalloc.transf_function] builds a block for every instruction
  of an RTL function, and an entry block.
  [Allocationcomplete_blockinstrs] gives the kind of the instructions
  of these blocks.  This file adds the machine registers and the
  stack slots that these instructions name:
  - [in_assign], [in_scratch_regs], [in_regs_of] and the lemmas
    [..._not_FP0]: a machine register of a block is fixed by the
    operation or by the builtin, is a register of the calling
    convention or is a register of the lists of [Spillalloc], and no
    such register is [FP0];
  - [in_reloads], [in_arg_moves], [in_param_moves], [in_callee_of]
    and [subst_leaves_list_params]: the instructions of the lists of
    moves of a block, and the locations of the arguments of a builtin;
  - [transf_instr_op_regs]: the block of an operation, with
    [op_arg_regs] and [op_res_reg], the machine registers of its
    arguments and of its result;
  - [block_instr_shape] and [transf_instr_shape]: every instruction
    of the block of an RTL instruction has one of the forms that
    [block_instr_shape] lists, with their registers and slots;
  - [entry_instr_shape] and [entry_block_shape]: the same for the
    entry block;
  - [transf_function_shape]: every instruction of the LTL function
    has one of these forms.
  The offset of the slot of a pseudo-register is described in
  [Allocationcomplete_spillcode] ([slot_ofs_range], [slot_ofs_even]). *)

Require Import Coqlib Maps AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Import Spillalloc.
Require Import Allocationcomplete_blockinstrs.

(** * The machine registers of a block *)

(** ** The registers of [assign] *)

Remark in_hd_error:
  forall (A: Type) (l: list A) x, hd_error l = Some x -> In x l.
Proof.
  destruct l; simpl; intros x E; inv E; auto.
Qed.

Remark in_tl:
  forall (A: Type) (l: list A) x, In x (tl l) -> In x l.
Proof.
  destruct l; simpl; auto.
Qed.

(** A register of [assign tys cs ints floats] is fixed by [cs] or is
  a register of [ints] or of [floats]. *)

Lemma in_assign:
  forall tys cs ints floats m,
  In (Some m) (assign tys cs ints floats) ->
  In (Some m) cs \/ In m ints \/ In m floats.
Proof.
  induction tys as [ | ty tys IH]; simpl; intros cs ints floats m IN.
- contradiction.
- assert (FREE: In (Some m) (if is_float_type ty
                             then hd_error floats :: assign tys (tl cs) ints (tl floats)
                             else hd_error ints :: assign tys (tl cs) (tl ints) floats) ->
                In (Some m) (tl cs) \/ In m ints \/ In m floats).
  { intros IN'. destruct (is_float_type ty); destruct IN' as [E | IN'].
    - right; right. apply in_hd_error; auto.
    - destruct (IH _ _ _ _ IN') as [A | [A | A]]; auto using in_tl.
    - right; left. apply in_hd_error; auto.
    - destruct (IH _ _ _ _ IN') as [A | [A | A]]; auto using in_tl. }
  destruct cs as [ | [c|] cs].
  + destruct (FREE IN) as [A | A]; auto.
  + destruct IN as [E | IN]. left; left; auto.
    destruct (IH _ _ _ _ IN) as [A | A]; auto. left; right; auto.
  + destruct (FREE IN) as [A | A]; auto. left; right; auto.
Qed.

Lemma in_remove_regs:
  forall excl l m, In m (remove_regs excl l) -> In m l.
Proof.
  unfold remove_regs; intros excl l m IN. apply filter_In in IN. tauto.
Qed.

Lemma in_scratch_regs:
  forall tys cs excl m,
  In (Some m) (scratch_regs tys cs excl) ->
  In (Some m) cs \/ In m int_scratch \/ In m float_scratch.
Proof.
  unfold scratch_regs; intros tys cs excl m IN.
  destruct (in_assign _ _ _ _ _ IN) as [A | [A | A]]; eauto using in_remove_regs.
Qed.

Lemma in_regs_of:
  forall ml m, In m (regs_of ml) -> In (Some m) ml \/ m = AX.
Proof.
  unfold regs_of; intros ml m IN. apply list_in_map_inv in IN.
  destruct IN as ([m'|] & E & IN); subst m; auto.
Qed.

Lemma in_somes:
  forall ml m, In m (somes ml) -> In (Some m) ml.
Proof.
  induction ml as [ | [m'|] ml IH]; simpl; intros m IN.
- contradiction.
- destruct IN as [E | IN]; [left; congruence | right; auto].
- right; auto.
Qed.

(** ** No register of a block is [FP0] *)

Lemma scratch_not_FP0:
  forall m, In m int_scratch \/ In m float_scratch -> m <> FP0.
Proof.
  unfold int_scratch, float_scratch; simpl; intros m H E; subst m. intuition discriminate.
Qed.

Lemma hd_not_FP0:
  forall d l, d <> FP0 -> (forall m, In m l -> m <> FP0) -> hd d l <> FP0.
Proof.
  intros d l D L. destruct l; simpl; auto with coqlib.
Qed.

Lemma first_of_class_not_FP0:
  forall ty ints floats,
  (forall m, In m ints -> m <> FP0) -> (forall m, In m floats -> m <> FP0) ->
  first_of_class ty ints floats <> FP0.
Proof.
  unfold first_of_class; intros ty ints floats I F.
  destruct (is_float_type ty); apply hd_not_FP0; auto; discriminate.
Qed.

Lemma first_of_scratch_not_FP0:
  forall ty excl,
  first_of_class ty (remove_regs excl int_scratch) (remove_regs excl float_scratch) <> FP0.
Proof.
  intros ty excl. apply first_of_class_not_FP0; intros m IN;
  apply scratch_not_FP0; eauto using in_remove_regs.
Qed.

Lemma regs_of_not_FP0:
  forall ml, (forall m, In (Some m) ml -> m <> FP0) ->
  forall m, In m (regs_of ml) -> m <> FP0.
Proof.
  intros ml ML m IN. destruct (in_regs_of _ _ IN) as [A | A]; auto. subst m; discriminate.
Qed.

Lemma scratch_regs_not_FP0:
  forall tys cs excl,
  (forall m, In (Some m) cs -> m <> FP0) ->
  forall m, In (Some m) (scratch_regs tys cs excl) -> m <> FP0.
Proof.
  intros tys cs excl CS m IN. destruct (in_scratch_regs _ _ _ _ IN) as [A | A]; auto.
  apply scratch_not_FP0; auto.
Qed.

Lemma tmp_of_not_FP0: forall ty, tmp_of ty <> FP0.
Proof.
  intros ty. unfold tmp_of. destruct (is_float_type ty); discriminate.
Qed.

Lemma param_tmp_not_FP0: forall ty, param_tmp ty <> FP0.
Proof.
  intros ty. unfold param_tmp. destruct (is_float_type ty); discriminate.
Qed.

Lemma result_reg_not_FP0: forall sg, result_reg sg <> FP0.
Proof.
  intros sg. unfold result_reg, loc_result. change Archi.ptr64 with true. cbv iota.
  unfold loc_result_64. destruct (proj_sig_res sg); discriminate.
Qed.

(** The registers that an operation or a builtin fixes. *)

Local Transparent mregs_for_operation mregs_for_builtin.

Lemma mregs_for_operation_not_FP0:
  forall op m,
  In (Some m) (fst (mregs_for_operation op)) \/ snd (mregs_for_operation op) = Some m ->
  m <> FP0.
Proof.
  intros op m H E; subst m. destruct op; simpl in H; intuition discriminate.
Qed.

Lemma mregs_for_builtin_not_FP0:
  forall ef m,
  In (Some m) (fst (mregs_for_builtin ef)) \/ In (Some m) (snd (mregs_for_builtin ef)) ->
  m <> FP0.
Proof.
  intros ef m H E; subst m. unfold mregs_for_builtin in H.
  destruct ef;
  repeat match type of H with context [if ?c then _ else _] => destruct c end;
  simpl in H; intuition discriminate.
Qed.

Local Opaque mregs_for_operation mregs_for_builtin.

(** The registers of the calling convention. *)

Lemma loc_arguments_not_FP0:
  forall sg m, In (One (R m)) (loc_arguments sg) -> m <> FP0.
Proof.
  intros sg m IN E; subst m. unfold loc_arguments in IN.
  change Archi.ptr64 with true in IN. cbv iota in IN.
  destruct Archi.win64.
- exploit loc_arguments_win64_charact; eauto using Z.divide_0_r.
  unfold forall_rpair, loc_argument_win64_charact, int_param_regs_win64, float_param_regs_win64.
  simpl. intuition discriminate.
- exploit loc_arguments_elf64_charact; eauto using Z.divide_0_r.
  unfold forall_rpair, loc_argument_elf64_charact, int_param_regs_elf64, float_param_regs_elf64.
  simpl. intuition discriminate.
Qed.

Lemma loc_parameters_inv:
  forall sg l,
  In (One l) (loc_parameters sg) ->
  exists l', In (One l') (loc_arguments sg) /\ l = parameter_of_argument l'.
Proof.
  unfold loc_parameters; intros sg l IN. apply list_in_map_inv in IN.
  destruct IN as (p & E & IN). destruct p as [l' | hi lo]; simpl in E; inv E. eauto.
Qed.

Lemma loc_parameters_not_FP0:
  forall sg m, In (One (R m)) (loc_parameters sg) -> m <> FP0.
Proof.
  intros sg m IN. apply loc_parameters_inv in IN. destruct IN as (l' & IN & E).
  destruct l' as [m' | sl ofs ty]; simpl in E.
- inv E. eapply loc_arguments_not_FP0; eauto.
- destruct sl; discriminate.
Qed.

(** * The lists of moves of a block *)

Section MOVES.

Variable nb: PTree.t Z.

(** The instructions of [reloads rl ml]. *)

Lemma in_reloads:
  forall rl ml i,
  In i (reloads nb rl ml) ->
  exists r m, In r rl /\ In (Some m) ml /\ i = reload nb r m.
Proof.
  induction rl as [ | r rl IHrl]; simpl; intros ml i IN.
- contradiction.
- destruct ml as [ | [m|] ml]; simpl in IN.
  + contradiction.
  + destruct IN as [E | IN].
    * exists r, m; simpl; auto.
    * destruct (IHrl _ _ IN) as (r' & m' & A & B & C). exists r', m'; simpl; auto.
  + destruct (IHrl _ _ IN) as (r' & m' & A & B & C). exists r', m'; simpl; auto.
Qed.

(** The instructions of [arg_moves args locs]. *)

Lemma in_arg_moves:
  forall args locs i,
  In i (arg_moves nb args locs) ->
  exists a, In a args
  /\ ((exists m, In (One (R m)) locs /\ i = reload nb a m)
      \/ (exists sl ofs ty, In (One (S sl ofs ty)) locs
          /\ (i = reload nb a (tmp_of ty) \/ i = Lsetstack (tmp_of ty) sl ofs ty))).
Proof.
  induction args as [ | a args IHargs]; simpl; intros locs i IN.
- contradiction.
- destruct locs as [ | [[m | sl ofs ty] | hi lo] locs]; simpl in IN; try contradiction.
  + destruct IN as [E | IN].
    * exists a; split; auto. left; exists m; simpl; auto.
    * destruct (IHargs _ _ IN) as (a' & A & B). exists a'; split; auto.
      destruct B as [(m' & B & C) | (sl & ofs & ty & B & C)].
      left; exists m'; simpl; auto.
      right; exists sl, ofs, ty; simpl; auto.
  + destruct IN as [E | [E | IN]].
    * exists a; split; auto. right; exists sl, ofs, ty; simpl; auto.
    * exists a; split; auto. right; exists sl, ofs, ty; simpl; auto.
    * destruct (IHargs _ _ IN) as (a' & A & B). exists a'; split; auto.
      destruct B as [(m' & B & C) | (sl' & ofs' & ty' & B & C)].
      left; exists m'; simpl; auto.
      right; exists sl', ofs', ty'; simpl; auto.
Qed.

(** The instructions of [param_moves params locs]. *)

Lemma in_param_moves:
  forall params locs i,
  In i (param_moves nb params locs) ->
  exists p, In p params
  /\ ((exists m, In (One (R m)) locs /\ i = spill nb m p)
      \/ (exists sl ofs ty, In (One (S sl ofs ty)) locs
          /\ (i = Lgetstack sl ofs ty (param_tmp ty) \/ i = spill nb (param_tmp ty) p))).
Proof.
  induction params as [ | p params IHparams]; simpl; intros locs i IN.
- contradiction.
- destruct locs as [ | [[m | sl ofs ty] | hi lo] locs]; simpl in IN; try contradiction.
  + destruct IN as [E | IN].
    * exists p; split; auto. left; exists m; simpl; auto.
    * destruct (IHparams _ _ IN) as (p' & A & B). exists p'; split; auto.
      destruct B as [(m' & B & C) | (sl & ofs & ty & B & C)].
      left; exists m'; simpl; auto.
      right; exists sl, ofs, ty; simpl; auto.
  + destruct IN as [E | [E | IN]].
    * exists p; split; auto. right; exists sl, ofs, ty; simpl; auto.
    * exists p; split; auto. right; exists sl, ofs, ty; simpl; auto.
    * destruct (IHparams _ _ IN) as (p' & A & B). exists p'; split; auto.
      destruct B as [(m' & B & C) | (sl' & ofs' & ty' & B & C)].
      left; exists m'; simpl; auto.
      right; exists sl', ofs', ty'; simpl; auto.
Qed.

(** The instructions of [fst (callee_of ros)]. *)

Lemma in_callee_of:
  forall ros i,
  In i (fst (callee_of nb ros)) ->
  exists r, ros = inl r /\ i = reload nb r callee_tmp.
Proof.
  intros ros i IN. destruct ros as [r | id]; simpl in IN.
- destruct IN as [E | []]. exists r; auto.
- contradiction.
Qed.

(** The locations of the arguments of a builtin after
  [subst_leaves_list]: a register of the list, or the slot of a
  pseudo-register of the arguments. *)

Lemma subst_leaves_charact:
  forall a ml,
  (forall o, In o (snd (subst_leaves nb a ml)) -> In o ml)
  /\ (forall l, In l (params_of_builtin_arg (fst (subst_leaves nb a ml))) ->
      (exists m, In (Some m) ml /\ l = R m)
      \/ (exists r, In r (params_of_builtin_arg a) /\ l = slot_of nb r)).
Proof.
  induction a; intros ml; simpl; try (split; [auto | contradiction]).
- destruct ml as [ | [m|] ml]; simpl; (split; [auto | ]); intros l [E | []]; subst l; eauto.
- destruct (IHa1 ml) as (A1 & B1). destruct (subst_leaves nb a1 ml) as [hi' ml1]; simpl in A1, B1.
  destruct (IHa2 ml1) as (A2 & B2). destruct (subst_leaves nb a2 ml1) as [lo' ml2]; simpl in A2, B2.
  simpl. split. auto. intros l IN. apply in_app_or in IN. destruct IN as [IN | IN].
  + destruct (B1 _ IN) as [(m & P & Q) | (r & P & Q)];
    [left; eauto | right; exists r; split; auto; apply in_or_app; auto].
  + destruct (B2 _ IN) as [(m & P & Q) | (r & P & Q)];
    [left; eauto | right; exists r; split; auto; apply in_or_app; auto].
- destruct (IHa1 ml) as (A1 & B1). destruct (subst_leaves nb a1 ml) as [hi' ml1]; simpl in A1, B1.
  destruct (IHa2 ml1) as (A2 & B2). destruct (subst_leaves nb a2 ml1) as [lo' ml2]; simpl in A2, B2.
  simpl. split. auto. intros l IN. apply in_app_or in IN. destruct IN as [IN | IN].
  + destruct (B1 _ IN) as [(m & P & Q) | (r & P & Q)];
    [left; eauto | right; exists r; split; auto; apply in_or_app; auto].
  + destruct (B2 _ IN) as [(m & P & Q) | (r & P & Q)];
    [left; eauto | right; exists r; split; auto; apply in_or_app; auto].
Qed.

Lemma subst_leaves_list_params:
  forall al ml l,
  In l (params_of_builtin_args (subst_leaves_list nb al ml)) ->
  (exists m, In (Some m) ml /\ l = R m)
  \/ (exists r, In r (params_of_builtin_args al) /\ l = slot_of nb r).
Proof.
  induction al as [ | a al IH]; simpl; intros ml l IN.
- contradiction.
- destruct (subst_leaves_charact a ml) as (A & B).
  destruct (subst_leaves nb a ml) as [a' ml']; simpl in A, B, IN.
  apply in_app_or in IN. destruct IN as [IN | IN].
  + destruct (B _ IN) as [(m & P & Q) | (r & P & Q)];
    [left; eauto | right; exists r; split; auto; apply in_or_app; auto].
  + destruct (IH _ _ IN) as [(m & P & Q) | (r & P & Q)];
    [left; eauto | right; exists r; split; auto; apply in_or_app; auto].
Qed.

End MOVES.

(** * The block of an operation *)

(** [op_arg_regs op tys] are the machine registers of the arguments
  of the operation [op] whose arguments have the types [tys], and
  [op_res_reg op tys tres] is the machine register of its result of
  type [tres], in the block of [Spillalloc.transf_instr]. *)

Definition op_excl (op: operation) : list mreg :=
  somes (fst (mregs_for_operation op)) ++ somes (snd (mregs_for_operation op) :: nil).

Definition op_arg_regs (op: operation) (tys: list typ) : list (option mreg) :=
  scratch_regs tys (fst (mregs_for_operation op)) (op_excl op).

Definition op_res_reg (op: operation) (tys: list typ) (tres: typ) : mreg :=
  match snd (mregs_for_operation op) with
  | Some m => m
  | None =>
      if two_address_op op then hd AX (regs_of (op_arg_regs op tys))
      else first_of_class tres (remove_regs (op_excl op) int_scratch)
                               (remove_regs (op_excl op) float_scratch)
  end.

Lemma transf_instr_op_regs:
  forall env nb fsig op args res s,
  transf_instr env nb fsig (Iop op args res s) =
  match is_move_operation op args with
  | Some a =>
      reload nb a (first_of_class (env a) int_scratch float_scratch)
      :: spill nb (first_of_class (env a) int_scratch float_scratch) res
      :: Lbranch s :: nil
  | None =>
      reloads nb args (op_arg_regs op (map env args))
      ++ Lop op (regs_of (op_arg_regs op (map env args)))
                (op_res_reg op (map env args) (env res))
      :: spill nb (op_res_reg op (map env args) (env res)) res
      :: Lbranch s :: nil
  end.
Proof.
  intros env nb fsig op args res s.
  unfold op_res_reg, op_arg_regs, op_excl.
  destruct op; try (cbv beta iota zeta delta [transf_instr is_move_operation];
                    destruct (mregs_for_operation _) as [cargs cres]; reflexivity).
  destruct args as [ | a [ | b args]];
  cbv beta iota zeta delta [transf_instr is_move_operation];
  try reflexivity; destruct (mregs_for_operation _) as [cargs cres]; reflexivity.
Qed.

Lemma op_arg_regs_not_FP0:
  forall op tys m, In (Some m) (op_arg_regs op tys) -> m <> FP0.
Proof.
  intros op tys m IN. eapply scratch_regs_not_FP0; eauto.
  intros m' IN'. eapply mregs_for_operation_not_FP0; eauto.
Qed.

Lemma op_res_reg_not_FP0:
  forall op tys tres, op_res_reg op tys tres <> FP0.
Proof.
  intros op tys tres. unfold op_res_reg.
  destruct (snd (mregs_for_operation op)) as [m|] eqn:RES.
- eapply mregs_for_operation_not_FP0; eauto.
- destruct (two_address_op op).
  + apply hd_not_FP0. discriminate.
    apply regs_of_not_FP0. intros m IN. eapply op_arg_regs_not_FP0; eauto.
  + apply first_of_scratch_not_FP0.
Qed.

(** * The instructions of the blocks *)

Section BLOCKS.

Variable env: regenv.
Variable nb: PTree.t Z.

(** [block_instr_shape ri i]: the forms of an instruction [i] of the
  block of the RTL instruction [ri].
  - A load of a pseudo-register that [ri] reads from its slot into a
    machine register, and a store of a machine register into the slot
    of the pseudo-register that [ri] defines.
  - A store into a stack slot of the arguments of a call or of a
    tail call.
  - The instruction of [ri] on machine registers.  The locations of
    the arguments of a builtin are machine registers and slots of the
    pseudo-registers of its arguments; its result is a machine
    register or is absent.
  - A branch to a successor of [ri].
  No machine register of a load, of a store or of the result of a
  builtin is [FP0]. *)

Inductive block_instr_shape: RTL.instruction -> LTL.instruction -> Prop :=
  | shape_reload: forall ri r m,
      In r (instr_uses ri) -> m <> FP0 ->
      block_instr_shape ri (Lgetstack Local (slot_ofs nb r) Tany64 m)
  | shape_spill: forall ri r m,
      instr_defs ri = Some r -> m <> FP0 ->
      block_instr_shape ri (Lsetstack m Local (slot_ofs nb r) Tany64)
  | shape_outgoing_call: forall sg ros args res s sl ofs ty,
      In (One (S sl ofs ty)) (loc_arguments sg) ->
      block_instr_shape (Icall sg ros args res s) (Lsetstack (tmp_of ty) sl ofs ty)
  | shape_outgoing_tailcall: forall sg ros args sl ofs ty,
      In (One (S sl ofs ty)) (loc_arguments sg) ->
      block_instr_shape (Itailcall sg ros args) (Lsetstack (tmp_of ty) sl ofs ty)
  | shape_op: forall op args res s,
      is_move_operation op args = None ->
      block_instr_shape
        (Iop op args res s)
        (Lop op (regs_of (op_arg_regs op (map env args)))
                (op_res_reg op (map env args) (env res)))
  | shape_load: forall chunk addr args dst s,
      block_instr_shape
        (Iload chunk addr args dst s)
        (Lload chunk addr (regs_of (scratch_regs (map env args) nil nil))
               (first_of_class (env dst) int_scratch float_scratch))
  | shape_store: forall chunk addr args src s,
      block_instr_shape
        (Istore chunk addr args src s)
        (Lstore chunk addr
                (regs_of (tl (scratch_regs (map env (src :: args)) nil nil)))
                (hd AX (regs_of (scratch_regs (map env (src :: args)) nil nil))))
  | shape_call: forall sg ros args res s,
      block_instr_shape (Icall sg ros args res s) (Lcall sg (snd (callee_of nb ros)))
  | shape_tailcall: forall sg ros args,
      block_instr_shape (Itailcall sg ros args) (Ltailcall sg (snd (callee_of nb ros)))
  | shape_builtin: forall ef args res s args' res',
      (forall l, In l (params_of_builtin_args args') ->
         (exists m, l = R m /\ m <> FP0)
         \/ (exists r, In r (params_of_builtin_args args)
                       /\ l = S Local (slot_ofs nb r) Tany64)) ->
      match res' with
      | BR m => m <> FP0 /\ exists r, res = BR r
      | BR_none => True
      | BR_splitlong _ _ => False
      end ->
      block_instr_shape (Ibuiltin ef args res s) (Lbuiltin ef args' res')
  | shape_branch: forall ri s,
      In s (successors_instr ri) ->
      block_instr_shape ri (Lbranch s)
  | shape_cond: forall cond args s1 s2,
      block_instr_shape
        (Icond cond args s1 s2)
        (Lcond cond (regs_of (scratch_regs (map env args) nil nil)) s1 s2)
  | shape_jumptable: forall arg tbl,
      block_instr_shape (Ijumptable arg tbl) (Ljumptable (tmp_of Tint) tbl)
  | shape_return: forall optarg,
      block_instr_shape (Ireturn optarg) Lreturn.

Remark free_regs_not_FP0:
  forall tys m, In (Some m) (scratch_regs tys nil nil) -> m <> FP0.
Proof.
  intros tys m IN. eapply scratch_regs_not_FP0; eauto. simpl; contradiction.
Qed.

Remark first_of_all_not_FP0:
  forall ty, first_of_class ty int_scratch float_scratch <> FP0.
Proof.
  intros ty. apply first_of_class_not_FP0; intros m IN; apply scratch_not_FP0; auto.
Qed.

(** The instructions of the moves of the arguments of a call. *)

Remark arg_moves_shape:
  forall ri sg args i,
  (forall a, In a args -> In a (instr_uses ri)) ->
  (forall sl ofs ty, In (One (S sl ofs ty)) (loc_arguments sg) ->
     block_instr_shape ri (Lsetstack (tmp_of ty) sl ofs ty)) ->
  In i (arg_moves nb args (loc_arguments sg)) ->
  block_instr_shape ri i.
Proof.
  intros ri sg args i USES OUT IN. apply in_arg_moves in IN.
  destruct IN as (a & A & [(m & B & C) | (sl & ofs & ty & B & [C | C])]); subst i.
- apply shape_reload; auto. eapply loc_arguments_not_FP0; eauto.
- apply shape_reload; auto. apply tmp_of_not_FP0.
- apply OUT; auto.
Qed.

Remark callee_shape:
  forall ri ros i,
  (forall r, ros = inl r -> In r (instr_uses ri)) ->
  In i (fst (callee_of nb ros)) ->
  block_instr_shape ri i.
Proof.
  intros ri ros i USES IN. apply in_callee_of in IN. destruct IN as (r & A & B); subst i.
  apply shape_reload; auto. discriminate.
Qed.

(** The block of a builtin. *)

Lemma transf_builtin_shape:
  forall ef args res s i,
  In i (transf_builtin env nb ef args res s) ->
  block_instr_shape (Ibuiltin ef args res s) i.
Proof.
  intros ef args res s i IN. unfold transf_builtin in IN.
  destruct (mregs_for_builtin ef) as [cargs cres] eqn:MB.
  set (excl := somes cargs ++ somes cres ++ destroyed_by_builtin ef) in *.
  set (ml := if keeps_slots ef then nil
             else scratch_regs (map env (params_of_builtin_args args)) cargs excl) in *.
  assert (ML: forall m, In (Some m) ml -> m <> FP0).
  { intros m M. unfold ml in M. destruct (keeps_slots ef). contradiction.
    eapply scratch_regs_not_FP0; eauto.
    intros m' M'. apply mregs_for_builtin_not_FP0 with ef. rewrite MB; auto. }
  assert (RELOADS: forall i, In i (reloads nb (params_of_builtin_args args) ml) ->
                   block_instr_shape (Ibuiltin ef args res s) i).
  { intros i' IN'. apply in_reloads in IN'. destruct IN' as (r & m & A & B & C); subst i'.
    apply shape_reload; auto. }
  assert (ARGS: forall l, In l (params_of_builtin_args (subst_leaves_list nb args ml)) ->
                (exists m, l = R m /\ m <> FP0)
                \/ (exists r, In r (params_of_builtin_args args)
                              /\ l = S Local (slot_ofs nb r) Tany64)).
  { intros l L. destruct (subst_leaves_list_params nb _ _ _ L) as [(m & P & Q) | (r & P & Q)].
    left; exists m; auto. right; exists r; auto. }
  destruct res as [r | | hi lo].
- apply in_app_or in IN. destruct IN as [IN | [E | [E | [E | []]]]]; try subst i; auto.
  + apply shape_builtin; auto. split; eauto.
    destruct cres as [ | [m|] cres']; try apply first_of_scratch_not_FP0.
    apply mregs_for_builtin_not_FP0 with ef. rewrite MB; simpl; auto.
  + apply shape_spill; auto.
    destruct cres as [ | [m|] cres']; try apply first_of_scratch_not_FP0.
    apply mregs_for_builtin_not_FP0 with ef. rewrite MB; simpl; auto.
  + apply shape_branch; simpl; auto.
- apply in_app_or in IN. destruct IN as [IN | [E | [E | []]]]; try subst i; auto.
  + apply shape_builtin; auto.
  + apply shape_branch; simpl; auto.
- apply in_app_or in IN. destruct IN as [IN | [E | [E | []]]]; try subst i; auto.
  + apply shape_builtin; auto.
  + apply shape_branch; simpl; auto.
Qed.

(** Every instruction of the block of an RTL instruction has one of
  the forms of [block_instr_shape]. *)

Theorem transf_instr_shape:
  forall fsig ri i,
  In i (transf_instr env nb fsig ri) -> block_instr_shape ri i.
Proof.
  intros fsig ri i IN. destruct ri as [s | op args res s | chunk addr args dst s
    | chunk addr args src s | sg ros args res s | sg ros args | ef args res s
    | cond args s1 s2 | arg tbl | optarg].
- (* Inop *)
  destruct IN as [E | []]; subst i. apply shape_branch; simpl; auto.
- (* Iop *)
  rewrite transf_instr_op_regs in IN. destruct (is_move_operation op args) as [a|] eqn:MOVE.
  + apply is_move_operation_correct in MOVE. destruct MOVE; subst op args.
    destruct IN as [E | [E | [E | []]]]; subst i.
    * apply shape_reload. simpl; auto. apply first_of_all_not_FP0.
    * apply shape_spill. auto. apply first_of_all_not_FP0.
    * apply shape_branch; simpl; auto.
  + apply in_app_or in IN. destruct IN as [IN | [E | [E | [E | []]]]]; try subst i.
    * apply in_reloads in IN. destruct IN as (r & m & A & B & C); subst i.
      apply shape_reload; auto. eapply op_arg_regs_not_FP0; eauto.
    * apply shape_op; auto.
    * apply shape_spill. auto. apply op_res_reg_not_FP0.
    * apply shape_branch; simpl; auto.
- (* Iload *)
  cbv beta iota zeta delta [transf_instr] in IN.
  apply in_app_or in IN. destruct IN as [IN | [E | [E | [E | []]]]]; try subst i.
  + apply in_reloads in IN. destruct IN as (r & m & A & B & C); subst i.
    apply shape_reload; auto. eapply free_regs_not_FP0; eauto.
  + apply shape_load.
  + apply shape_spill. auto. apply first_of_all_not_FP0.
  + apply shape_branch; simpl; auto.
- (* Istore *)
  cbv beta iota zeta delta [transf_instr] in IN.
  apply in_app_or in IN. destruct IN as [IN | [E | [E | []]]]; try subst i.
  + apply in_reloads in IN. destruct IN as (r & m & A & B & C); subst i.
    apply shape_reload; auto. eapply free_regs_not_FP0; eauto.
  + apply shape_store.
  + apply shape_branch; simpl; auto.
- (* Icall *)
  cbv beta iota zeta delta [transf_instr] in IN.
  assert (CALLEE: forall i, In i (fst (callee_of nb ros)) ->
                  block_instr_shape (Icall sg ros args res s) i).
  { intros i' IN'. apply callee_shape with ros; auto. intros r E; subst ros; simpl; auto. }
  destruct (callee_of nb ros) as [c ros'] eqn:C. simpl in CALLEE.
  apply in_app_or in IN. destruct IN as [IN | IN].
  { apply arg_moves_shape with sg args; auto.
    intros a A. destruct ros; simpl; auto.
    intros sl ofs ty O. apply shape_outgoing_call; auto. }
  apply in_app_or in IN. destruct IN as [IN | [E | [E | [E | []]]]]; try subst i; auto.
  + replace ros' with (snd (callee_of nb ros)) by (rewrite C; auto). apply shape_call.
  + apply shape_spill. auto. apply result_reg_not_FP0.
  + apply shape_branch; simpl; auto.
- (* Itailcall *)
  cbv beta iota zeta delta [transf_instr] in IN.
  assert (CALLEE: forall i, In i (fst (callee_of nb ros)) ->
                  block_instr_shape (Itailcall sg ros args) i).
  { intros i' IN'. apply callee_shape with ros; auto. intros r E; subst ros; simpl; auto. }
  destruct (callee_of nb ros) as [c ros'] eqn:C. simpl in CALLEE.
  apply in_app_or in IN. destruct IN as [IN | IN].
  { apply arg_moves_shape with sg args; auto.
    intros a A. destruct ros; simpl; auto.
    intros sl ofs ty O. apply shape_outgoing_tailcall; auto. }
  apply in_app_or in IN. destruct IN as [IN | [E | []]]; try subst i; auto.
  replace ros' with (snd (callee_of nb ros)) by (rewrite C; auto). apply shape_tailcall.
- (* Ibuiltin *)
  apply transf_builtin_shape; auto.
- (* Icond *)
  cbv beta iota zeta delta [transf_instr] in IN.
  apply in_app_or in IN. destruct IN as [IN | [E | []]]; try subst i.
  + apply in_reloads in IN. destruct IN as (r & m & A & B & C); subst i.
    apply shape_reload; auto. eapply free_regs_not_FP0; eauto.
  + apply shape_cond.
- (* Ijumptable *)
  destruct IN as [E | [E | []]]; subst i.
  + apply shape_reload. simpl; auto. apply tmp_of_not_FP0.
  + apply shape_jumptable.
- (* Ireturn *)
  destruct optarg as [r|].
  + destruct IN as [E | [E | []]]; subst i.
    * apply shape_reload. simpl; auto. apply result_reg_not_FP0.
    * apply shape_return.
  + destruct IN as [E | []]; subst i. apply shape_return.
Qed.

(** [entry_instr_shape params sg s i]: the forms of an instruction [i]
  of the entry block of a function of parameters [params], of
  signature [sg] and of entry point [s].
  - A store of a machine register into the slot of a parameter.
  - A load of a stack slot of the parameters into a machine register.
  - The branch to [s]. *)

Inductive entry_instr_shape (params: list reg) (sg: signature) (s: node)
                           : LTL.instruction -> Prop :=
  | entry_spill: forall p m,
      In p params -> m <> FP0 ->
      entry_instr_shape params sg s (Lsetstack m Local (slot_ofs nb p) Tany64)
  | entry_incoming: forall sl ofs ty,
      In (One (S sl ofs ty)) (loc_parameters sg) ->
      entry_instr_shape params sg s (Lgetstack sl ofs ty (param_tmp ty))
  | entry_branch:
      entry_instr_shape params sg s (Lbranch s).

Theorem entry_block_shape:
  forall params sg s i,
  In i (param_moves nb params (loc_parameters sg) ++ Lbranch s :: nil) ->
  entry_instr_shape params sg s i.
Proof.
  intros params sg s i IN. apply in_app_or in IN. destruct IN as [IN | [E | []]].
- apply in_param_moves in IN.
  destruct IN as (p & A & [(m & B & C) | (sl & ofs & ty & B & [C | C])]); subst i.
  + apply entry_spill; auto. eapply loc_parameters_not_FP0; eauto.
  + apply entry_incoming; auto.
  + apply entry_spill; auto. apply param_tmp_not_FP0.
- subst i. apply entry_branch.
Qed.

End BLOCKS.

(** * The instructions of the function *)

(** Every instruction of the LTL function is an instruction of the
  entry block or of the block of an instruction of the RTL
  function. *)

Theorem transf_function_shape:
  forall f env pc b i,
  (LTL.fn_code (fst (transf_function f env)))!pc = Some b -> In i b ->
  entry_instr_shape (number_regs (regs_of_function f))
                    (RTL.fn_params f) (RTL.fn_sig f) (RTL.fn_entrypoint f) i
  \/ (exists ri, (RTL.fn_code f)!pc = Some ri
      /\ block_instr_shape env (number_regs (regs_of_function f)) ri i).
Proof.
  intros f env pc b i GET IN.
  destruct (transf_function_code_inv _ _ _ _ GET) as [(A & B) | (ri & A & B)]; subst b.
- left. apply entry_block_shape; auto.
- right. exists ri; split; auto. eapply transf_instr_shape; eauto.
Qed.
