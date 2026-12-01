(** Completeness of the pass [Allocation]: the instructions of the
  register allocation computed in Coq are well formed. *)

Require Import Coqlib Maps Errors AST Integers Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Linear.
Require Import Asmgencomplete CleanupLabelscomplete Tunnelingcomplete.
Require Tailcallcomplete.
Require Import RTLlimits.
Require Import LTLwfcheck LTLwfchecksoundproof.
Require Import Spillalloc.
Require Import Allocationcomplete_obligations Allocationcomplete_wellformed.
Require Import Allocationcomplete_blockinstrs Allocationcomplete_blockshape.

(** This file proves
  [Allocationcomplete_wellformed.spillalloc_instrs_well_formed]:
  every instruction of the LTL function that
  [Spillalloc.transf_function] computes satisfies
  [CleanupLabelscomplete.wf_instr].  The description of the
  instructions is [Allocationcomplete_blockshape.transf_function_shape].
  The conditions on the machine registers of an operation, of an
  addressing mode, of a memory access and of a condition are checked
  by computation with the functions of [LTLwfcheck]. *)

(** * The accesses to the stack slots *)

(** A slot of type [Tany64] is accessed with every register but
  [FP0]. *)

Lemma slot_access_any64:
  forall m, m <> FP0 -> wf_slot_access Tany64 m.
Proof.
  intros m NFP. apply wf_slot_access_dec_correct. destruct m; try reflexivity. congruence.
Qed.

(** A slot of a type other than [Tany32] is accessed with the
  register of [tmp_of] and of [param_tmp] for its type. *)

Lemma slot_access_tmp:
  forall ty, ty <> Tany32 -> wf_slot_access ty (tmp_of ty).
Proof.
  intros ty NA. apply wf_slot_access_dec_correct. destruct ty; try reflexivity. congruence.
Qed.

Lemma slot_access_param_tmp:
  forall ty, ty <> Tany32 -> wf_slot_access ty (param_tmp ty).
Proof.
  intros ty NA. apply wf_slot_access_dec_correct. destruct ty; try reflexivity. congruence.
Qed.

(** The type of a stack slot of the arguments of a signature is the
  type of one of these arguments. *)

Remark loc_arguments_elf64_slot_type:
  forall tyl ir fr ofs sl ofs' ty,
  In (One (S sl ofs' ty)) (loc_arguments_elf64 tyl ir fr ofs) -> In ty tyl.
Proof.
  induction tyl as [ | t tyl IH]; intros ir fr ofs sl ofs' ty IN.
- contradiction.
- cbn [loc_arguments_elf64] in IN. destruct t;
  (match type of IN with context [list_nth_z ?l ?n] => destruct (list_nth_z l n) end);
  (destruct IN as [E | IN]; [inv E; simpl; auto | right; eapply IH; eauto]).
Qed.

Remark loc_arguments_win64_slot_type:
  forall tyl r ofs sl ofs' ty,
  In (One (S sl ofs' ty)) (loc_arguments_win64 tyl r ofs) -> In ty tyl.
Proof.
  induction tyl as [ | t tyl IH]; intros r ofs sl ofs' ty IN.
- contradiction.
- cbn [loc_arguments_win64] in IN. destruct t;
  (match type of IN with context [list_nth_z ?l ?n] => destruct (list_nth_z l n) end);
  (destruct IN as [E | IN]; [inv E; simpl; auto | right; eapply IH; eauto]).
Qed.

Lemma loc_arguments_slot_type:
  forall sg sl ofs ty,
  In (One (S sl ofs ty)) (loc_arguments sg) -> In ty (proj_sig_args sg).
Proof.
  intros sg sl ofs ty IN. unfold loc_arguments in IN.
  change Archi.ptr64 with true in IN. cbv iota in IN.
  destruct Archi.win64;
  eauto using loc_arguments_elf64_slot_type, loc_arguments_win64_slot_type.
Qed.

Lemma loc_parameters_slot_type:
  forall sg sl ofs ty,
  In (One (S sl ofs ty)) (loc_parameters sg) -> In ty (proj_sig_args sg).
Proof.
  intros sg sl ofs ty IN. apply loc_parameters_inv in IN. destruct IN as (l' & IN & E).
  destruct l' as [m' | sl' ofs' ty']; simpl in E. discriminate.
  apply loc_arguments_slot_type with sl' ofs'.
  destruct sl'; inv E; auto.
Qed.

(** A signature without an argument of type [Xany32] has no argument
  of type [Tany32]. *)

Lemma sig_no_any32_typ:
  forall sg ty, sig_no_any32 sg -> In ty (proj_sig_args sg) -> ty <> Tany32.
Proof.
  intros sg ty NA IN E; subst ty. apply NA.
  unfold proj_sig_args in IN. apply list_in_map_inv in IN. destruct IN as (x & E & IN).
  destruct x; try discriminate E; auto.
Qed.

(** * The registers of the instructions *)

(** The registers of an operation: the condition of [Asmgencomplete]
  holds of the registers that [Spillalloc.transf_instr] takes for an
  operation other than a move whose arguments and result have the
  types of the operation. *)

Lemma op_regs_well_formed:
  forall op, wf_operation op -> op <> Omove ->
  wf_op_dec op (regs_of (op_arg_regs op (fst (type_of_operation op))))
               (op_res_reg op (fst (type_of_operation op)) (snd (type_of_operation op)))
  = true.
Proof.
  intros op WF NM.
  destruct op; try (vm_compute; reflexivity); try congruence;
  try contradiction.
- (* Olea *)
  destruct a; vm_compute; reflexivity.
- (* Oleal *)
  destruct a; vm_compute; reflexivity.
- (* Ocmp *)
  destruct cond; vm_compute; reflexivity.
- (* Osel *)
  simpl in WF. destruct WF as (TY & SUP).
  destruct TY; subst t;
  destruct c as [c | c | c n | c n | c | c | c n | c n | c | c | c | c | n | n];
  try (vm_compute; reflexivity);
  destruct c; try (vm_compute; reflexivity); contradiction.
Qed.

(** The registers of a load. *)

Lemma load_regs_well_formed:
  forall chunk addr, wf_chunk chunk ->
  wf_addressing_dec addr (regs_of (scratch_regs (type_of_addressing addr) nil nil)) = true
  /\ wf_data_reg_dec chunk (first_of_class (type_of_chunk chunk) int_scratch float_scratch)
     = true.
Proof.
  intros chunk addr (A & B). split.
- destruct addr; vm_compute; reflexivity.
- destruct chunk; try (vm_compute; reflexivity); congruence.
Qed.

(** The registers of a store. *)

Lemma store_regs_well_formed:
  forall chunk addr, wf_chunk chunk ->
  wf_addressing_dec addr
    (regs_of (tl (scratch_regs (type_of_chunk chunk :: type_of_addressing addr) nil nil)))
  = true
  /\ wf_data_reg_dec chunk
       (hd AX (regs_of (scratch_regs (type_of_chunk chunk :: type_of_addressing addr) nil nil)))
     = true.
Proof.
  intros chunk addr (A & B).
  destruct chunk; try congruence; destruct addr; split; vm_compute; reflexivity.
Qed.

(** The registers of a condition. *)

Lemma cond_regs_well_formed:
  forall cond,
  wf_condition_dec cond (regs_of (scratch_regs (type_of_condition cond) nil nil)) = true.
Proof.
  destruct cond; vm_compute; reflexivity.
Qed.

(** * The instructions of the function *)

(** The types of the registers of a well-typed instruction. *)

Remark wt_Iop_inv:
  forall f env op args res s,
  wt_instr f env (Iop op args res s) -> is_move_operation op args = None ->
  op <> Omove
  /\ map env args = fst (type_of_operation op)
  /\ env res = snd (type_of_operation op).
Proof.
  intros f env op args res s WTI NM. inv WTI. simpl in NM; discriminate. auto.
Qed.

Remark wt_Iload_inv:
  forall f env chunk addr args dst s,
  wt_instr f env (Iload chunk addr args dst s) ->
  map env args = type_of_addressing addr /\ env dst = type_of_chunk chunk.
Proof.
  intros f env chunk addr args dst s WTI. inv WTI. auto.
Qed.

Remark wt_Istore_inv:
  forall f env chunk addr args src s,
  wt_instr f env (Istore chunk addr args src s) ->
  map env args = type_of_addressing addr /\ env src = type_of_chunk chunk.
Proof.
  intros f env chunk addr args src s WTI. inv WTI. auto.
Qed.

Remark wt_Icond_inv:
  forall f env cond args s1 s2,
  wt_instr f env (Icond cond args s1 s2) -> map env args = type_of_condition cond.
Proof.
  intros f env cond args s1 s2 WTI. inv WTI. auto.
Qed.

Theorem spillalloc_instrs_well_formed_holds: spillalloc_instrs_well_formed.
Proof.
  intros f env WFF LIM WT pc b i GET IN. apply block_body_incl in IN.
  destruct LIM as [SIZE (SIGF & SIGS)].
  destruct (transf_function_shape _ _ _ _ _ GET IN) as [ENTRY | (ri & RI & BI)].
- (* the entry block *)
  inv ENTRY; simpl.
  + apply slot_access_any64; auto.
  + apply slot_access_param_tmp. apply sig_no_any32_typ with (RTL.fn_sig f); auto.
    eapply loc_parameters_slot_type; eauto.
  + exact I.
- (* the block of an instruction *)
  generalize (wt_instrs _ _ WT pc ri RI); intros WTI.
  generalize (Tailcallcomplete.wf_instrs f WFF pc ri RI); intros WFI.
  generalize (SIGS pc ri RI); intros SIG.
  inv BI; simpl.
  + (* a load from a slot *)
    apply slot_access_any64; auto.
  + (* a store to a slot *)
    apply slot_access_any64; auto.
  + (* a store of an argument of a call *)
    apply slot_access_tmp. apply sig_no_any32_typ with sg; auto.
    eapply loc_arguments_slot_type; eauto.
  + (* a store of an argument of a tail call *)
    apply slot_access_tmp. apply sig_no_any32_typ with sg; auto.
    eapply loc_arguments_slot_type; eauto.
  + (* an operation *)
    match goal with
    | [ M: is_move_operation _ _ = None |- _ ] =>
        destruct (wt_Iop_inv _ _ _ _ _ _ WTI M) as (NM & TA & TR)
    end.
    rewrite TA, TR. apply wf_op_dec_correct. apply op_regs_well_formed; auto.
  + (* a load *)
    destruct (wt_Iload_inv _ _ _ _ _ _ _ WTI) as (TA & TD). rewrite TA, TD.
    destruct (load_regs_well_formed chunk addr WFI) as (A & B).
    split. apply wf_addressing_dec_correct; auto. apply wf_data_reg_dec_correct; auto.
  + (* a store *)
    destruct (wt_Istore_inv _ _ _ _ _ _ _ WTI) as (TA & TS). simpl map. rewrite TA, TS.
    destruct (store_regs_well_formed chunk addr WFI) as (A & B).
    split. apply wf_addressing_dec_correct; auto. apply wf_data_reg_dec_correct; auto.
  + (* a call *)
    destruct ros; simpl; auto. apply int_register_dec_correct; reflexivity.
  + (* a tail call *)
    destruct ros; simpl; auto. apply int_register_dec_correct; reflexivity.
  + (* a builtin *)
    exact I.
  + (* a branch *)
    exact I.
  + (* a conditional branch *)
    rewrite (wt_Icond_inv _ _ _ _ _ _ WTI).
    apply wf_condition_dec_correct. apply cond_regs_well_formed.
  + (* a jump table *)
    apply int_register_dec_correct; reflexivity.
  + (* a return *)
    exact I.
Qed.
