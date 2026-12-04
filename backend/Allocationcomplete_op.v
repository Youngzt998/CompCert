(** Completeness of the pass [Allocation]: the block of an operation
  is validated. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Tailcallcomplete.
Require Import Spillalloc Allocation Allocproof.
Require Import Allocationcomplete_validation.
Require Import Allocationcomplete_blockshape.
Require Import Allocationcomplete_equations Allocationcomplete_slots.
Require Import Allocationcomplete_scratchregs.

(** The block of an operation [Iop op args r s] other than a move
  reloads the arguments from their slots into machine registers,
  executes the operation on these registers, stores the register of
  its result into the slot of [r], and branches to [s].  The
  validator pairs it with the shape [BSop].  The transfer function of
  this shape first follows the equations [e_slots f] through the
  store, which turns the equation of [r] into the equation between
  [r] and the register of the result.  It removes this equation and
  checks that no other equation is on [r], on the register of the
  result or on a register that the operation destroys: the other
  equations are between pseudo-registers other than [r] and their
  slots.  It adds the equations between the arguments and their
  registers.  The reloads turn these equations into the equations
  between the arguments and their slots, which are equations of
  [e_slots f].  [Allocationcomplete_slots.e_slots_use_def] proves
  these steps for a block that gives a machine register to every
  argument, with registers that are pairwise different.  This file
  proves these two facts on the registers that
  [Spillalloc.transf_instr] gives to the arguments of an operation,
  then the block shape, then the proposition. *)

(** * The machine registers of the arguments of an operation *)

(** The registers that an operation fixes for its arguments are
  pairwise different.  Among the registers of [int_scratch], and
  among those of [float_scratch], at least four are fixed by the
  operation neither for an argument nor for its result:
  [Spillalloc.transf_instr] gives them to the arguments for which the
  operation fixes no register. *)

Lemma op_fixed_regs:
  forall op,
     list_norepet (somes (fst (mregs_for_operation op)))
  /\ (4 <= length (remove_regs (op_excl op) int_scratch))%nat
  /\ (4 <= length (remove_regs (op_excl op) float_scratch))%nat.
Proof.
  destruct op; vm_compute;
  (split; [repeat constructor; simpl; intuition congruence | split; lia]).
Qed.

(** An operation has at most four arguments. *)

Lemma op_arity:
  forall op, (length (fst (type_of_operation op)) <= 4)%nat.
Proof.
  destruct op; simpl; try lia;
  match goal with
  | [ a: addressing |- _ ] => destruct a; simpl; lia
  | [ c: condition |- _ ] => destruct c; simpl; lia
  end.
Qed.

(** Every argument of an operation therefore has a machine register,
  and these registers are pairwise different. *)

Lemma op_arg_regs_some:
  forall op o, In o (op_arg_regs op (fst (type_of_operation op))) -> o <> None.
Proof.
  intros op. destruct (op_fixed_regs op) as (A & B & C).
  generalize (op_arity op); intros D.
  unfold op_arg_regs, scratch_regs. apply assign_some; lia.
Qed.

Lemma op_arg_regs_norepet:
  forall op, list_norepet (regs_of (op_arg_regs op (fst (type_of_operation op)))).
Proof.
  intros op. destruct (op_fixed_regs op) as (A & B & C).
  unfold op_arg_regs. apply scratch_regs_regs_of_norepet.
  - exact A.
  - intros m IN. unfold op_excl. apply in_or_app; left; exact IN.
  - exact (op_arg_regs_some op).
Qed.

(** * The block shape *)

(** An operation other than [Omove] is not a move operation. *)

Remark not_move_operation:
  forall (A: Type) op (l: list A), op <> Omove -> is_move_operation op l = None.
Proof.
  intros. destruct op; try reflexivity. congruence.
Qed.

(** The validator pairs an operation other than [Omove] with its
  block by [pair_Iop_block]: on this target, it pairs an operation on
  the halves of a 64-bit integer as it pairs any other operation. *)

Remark pair_instr_block_op:
  forall op args res s b,
  op <> Omove ->
  pair_instr_block (Iop op args res s) b = pair_Iop_block op args res s b.
Proof.
  intros op args res s b. unfold pair_instr_block.
  destruct (classify_operation op args); intros NM; try reflexivity.
  congruence.
Qed.

(** The block shape of the block of an operation: the reloads of the
  arguments, the operation on the machine registers, and the store of
  the register of the result. *)

Lemma pair_op_block:
  forall env nb fsig op args res s,
  op <> Omove ->
  pair_instr_block (Iop op args res s) (transf_instr env nb fsig (Iop op args res s)) =
  Some (BSop op args res
             (reload_moves nb args (op_arg_regs op (map env args)))
             (regs_of (op_arg_regs op (map env args)))
             (op_res_reg op (map env args) (env res))
             (MV (R (op_res_reg op (map env args) (env res))) (slot_of nb res) :: nil)
             s).
Proof.
  intros env nb fsig op args res s NM.
  set (ml := op_arg_regs op (map env args)).
  set (mres := op_res_reg op (map env args) (env res)).
  rewrite transf_instr_op_regs, (not_move_operation _ op args NM). fold ml mres.
  rewrite pair_instr_block_op by exact NM. unfold pair_Iop_block.
  rewrite extract_moves_reloads_stop.
  - change (extract_moves nil (spill nb mres res :: Lbranch s :: nil))
      with (MV (R mres) (slot_of nb res) :: nil, Lbranch s :: nil).
    destruct (eq_operation op op); [ | congruence].
    rewrite check_succ_branch. reflexivity.
  - intros accu. simpl. rewrite (not_move_operation _ op (regs_of ml) NM). reflexivity.
Qed.

(** * The proposition *)

Theorem op_validated_holds:
  op_validated.
Proof.
  intros f env pc i WFF WT GET (op & args & r & s & EQ & NM). subst i.
  set (nb := number_regs (regs_of_function f)).
  set (ml := op_arg_regs op (map env args)).
  set (mres := op_res_reg op (map env args) (env r)).
  assert (TY: map env args = fst (type_of_operation op)).
  { generalize (wt_instrs _ _ WT pc _ GET); intros WTI. inv WTI; congruence. }
  assert (SOME: forall o, In o ml -> o <> None).
  { unfold ml. rewrite TY. apply op_arg_regs_some. }
  assert (NOREP: list_norepet (regs_of ml)).
  { unfold ml. rewrite TY. apply op_arg_regs_norepet. }
  destruct (e_slots_use_def env f args r ml mres (destroyed_by_op op))
    as (e1 & e2 & e3 & T1 & T2 & T3 & SUB).
  { eapply instr_defs_numbered; eauto. }
  { intros a IN. eapply instr_uses_numbered; eauto. }
  { unfold ml, op_arg_regs. rewrite scratch_regs_length. apply map_length. }
  { exact SOME. }
  { exact NOREP. }
  fold nb in T1, T3.
  exists (BSop op args r (reload_moves nb args ml) (regs_of ml) mres
               (MV (R mres) (slot_of nb r) :: nil) s), e3.
  split; [ | split; [ | split]].
  - apply pair_op_block; exact NM.
  - reflexivity.
  - unfold transfer_aux. rewrite T1, T2. exact T3.
  - exact SUB.
Qed.
