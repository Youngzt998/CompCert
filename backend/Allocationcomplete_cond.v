(** Completeness of the pass [Allocation]: the block of a conditional
  branch is validated. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Tailcallcomplete.
Require Import Spillalloc Allocation Allocproof.
Require Import Allocationcomplete_validation.
Require Import Allocationcomplete_equations Allocationcomplete_slots.
Require Import Allocationcomplete_scratchregs.

(** The block of a conditional branch [Icond cond args s1 s2] reloads
  the arguments [args] from their slots into the machine registers
  [regs_of ml], where [ml] is [scratch_regs (map env args) nil nil],
  and ends with the conditional branch [Lcond cond (regs_of ml) s1 s2].
  The validator pairs it with the shape [BScond], whose moves are the
  reloads.  The transfer function of this shape tests that [e_slots f]
  has no equation on a register that the condition destroys, adds the
  equations between the arguments and their registers, and tracks the
  reloads, which turn these equations into the equations between the
  arguments and their slots.  The lemma
  [Allocationcomplete_slots.e_slots_use] gives the result when every
  argument has a register and when the registers are pairwise
  different.  Every argument has a register because a condition has at
  most two arguments, and the registers are pairwise different because
  the block fixes no register for an argument. *)

(** The arguments of a well-typed conditional branch have the types
  of the arguments of its condition. *)

Remark wt_cond_args:
  forall f env cond args s1 s2,
  wt_instr f env (Icond cond args s1 s2) -> map env args = type_of_condition cond.
Proof.
  intros f env cond args s1 s2 WTI. inv WTI. assumption.
Qed.

(** A condition has at most two arguments. *)

Remark type_of_condition_length:
  forall cond, (length (type_of_condition cond) <= 2)%nat.
Proof.
  destruct cond; simpl; lia.
Qed.

Theorem cond_validated_holds:
  cond_validated.
Proof.
  intros f env pc i WFF WT GET (cond & args & s1 & s2 & EQ). subst i.
  set (nb := number_regs (regs_of_function f)).
  set (ml := scratch_regs (map env args) nil nil).
  (* Every argument has a register. *)
  assert (LEN: (length (map env args) <= 7)%nat).
  { rewrite (wt_cond_args f env cond args s1 s2 (wt_instrs _ _ WT pc _ GET)).
    generalize (type_of_condition_length cond). lia. }
  assert (SOME: forall o, In o ml -> o <> None).
  { apply scratch_regs_some. exact LEN. }
  (* The registers are pairwise different. *)
  assert (NOREP: list_norepet (regs_of ml)).
  { apply scratch_regs_regs_of_norepet.
    - constructor.
    - intros m IN; elim IN.
    - exact SOME. }
  (* The equations of the arguments, and the reloads. *)
  destruct (e_slots_use env f args ml) as (e1 & e2 & T1 & T2 & SUB).
  { intros a IN. eapply instr_uses_numbered; eauto. }
  { unfold ml. rewrite scratch_regs_length, map_length. reflexivity. }
  { exact SOME. }
  { exact NOREP. }
  fold nb in T2.
  exists (BScond cond args (reload_moves nb args ml) (regs_of ml) s1 s2), e2.
  split; [ | split; [ | split]].
  - change (transf_instr env nb (RTL.fn_sig f) (Icond cond args s1 s2))
      with (reloads nb args ml ++ Lcond cond (regs_of ml) s1 s2 :: nil).
    unfold pair_instr_block.
    rewrite extract_moves_reloads_stop by (intros; reflexivity).
    destruct (eq_condition cond cond) as [E | NE]; [ | elim NE; reflexivity].
    rewrite ! peq_true. reflexivity.
  - reflexivity.
  - change (transfer_aux f env
              (BScond cond args (reload_moves nb args ml) (regs_of ml) s1 s2) (e_slots f))
      with (if can_undef (destroyed_by_cond cond) (e_slots f)
            then match add_equations args (regs_of ml) (e_slots f) with
                 | Some e1 => track_moves env (reload_moves nb args ml) e1
                 | None => None
                 end
            else None).
    rewrite can_undef_e_slots, T1. exact T2.
  - exact SUB.
Qed.
