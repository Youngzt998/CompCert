(** Completeness of the pass [Allocation]: the block of a move is
  validated. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Tailcallcomplete.
Require Import Spillalloc Allocation Allocproof.
Require Import Allocationcomplete_validation.
Require Import Allocationcomplete_equations Allocationcomplete_slots.

(** The block of a move [Iop Omove (a :: nil) r s] reloads [a] from
  its slot into a machine register [m], stores [m] into the slot of
  [r], and branches to [s].  The validator pairs it with the shape
  [BSmove].  The transfer function of this shape first renames [r]
  into [a] in the equations [e_slots f], which gives the equation
  between [a] and the slot of [r] in the place of the equation of
  [r].  The store then turns this equation into the equation between
  [a] and [m], and the reload turns it into the equation between [a]
  and its slot, which is an equation of [e_slots f]. *)

Theorem move_validated_holds:
  move_validated.
Proof.
  intros f env pc i WFF WT GET (a & r & s & EQ). subst i.
  set (nb := number_regs (regs_of_function f)).
  set (m := first_of_class (env a) int_scratch float_scratch).
  assert (NA: numbered nb a).
  { eapply instr_uses_numbered; eauto. simpl; auto. }
  assert (NR: numbered nb r).
  { eapply instr_defs_numbered; eauto. }
  (* The equations after the renaming of [r] into [a]. *)
  set (e0 := subst_reg r a (e_slots f)).
  assert (IN0: forall q, EqSet.In q e0 ->
             (slot_equation nb q /\ ereg q <> r) \/ q = Eq Full a (slot_of nb r)).
  { intros q IN. apply in_subst_reg_iff in IN.
    destruct IN as [[IN NE] | (q0 & IN & E1 & E2)].
    - left; split; auto. apply in_e_slots; auto.
    - right. apply in_e_slots in IN.
      destruct (slot_equation_inv _ _ IN) as (A & B & C).
      rewrite B, C, E1 in E2. exact E2. }
  (* The store into the slot of [r]. *)
  destruct (track_spill env nb m r e0) as (e1 & T1 & IN1).
  { intros q IN. destruct (IN0 q IN) as [[A B] | A].
    - eapply slot_equation_like; eauto.
    - subst q. apply slot_of_like. }
  assert (IN1': forall q, EqSet.In q e1 ->
             (slot_equation nb q /\ ereg q <> r) \/ q = Eq Full a (R m)).
  { intros q IN. apply IN1 in IN.
    destruct IN as [[IN NE] | (q0 & IN & LOC & EQ)].
    - destruct (IN0 q IN) as [A | A]; auto. subst q. elim NE; reflexivity.
    - destruct (IN0 q0 IN) as [[A B] | A].
      + elim B. destruct (slot_equation_inv _ _ A) as (C & D & E).
        apply (slot_of_inj (regs_of_function f)); auto.
        fold nb. rewrite <- E. exact LOC.
      + subst q0. right. exact EQ. }
  (* The reload of [a]. *)
  destruct (track_reload env nb a m e1) as (e2 & T2 & IN2).
  exists (BSmove a r (MV (slot_of nb a) (R m) :: MV (R m) (slot_of nb r) :: nil) s), e2.
  split; [ | split; [ | split]].
  - change (transf_instr env nb (RTL.fn_sig f) (Iop Omove (a :: nil) r s))
      with (reload nb a m :: spill nb m r :: Lbranch s :: nil).
    change (pair_instr_block (Iop Omove (a :: nil) r s)
              (reload nb a m :: spill nb m r :: Lbranch s :: nil))
      with (if check_succ s (Lbranch s :: nil)
            then Some (BSmove a r (MV (slot_of nb a) (R m) :: MV (R m) (slot_of nb r) :: nil) s)
            else None).
    rewrite check_succ_branch. reflexivity.
  - reflexivity.
  - change (track_moves env (MV (slot_of nb a) (R m) :: MV (R m) (slot_of nb r) :: nil) e0
            = Some e2).
    rewrite track_moves_cons, T1. exact T2.
  - intros q IN. apply IN2 in IN. apply in_e_slots. fold nb.
    destruct IN as [[IN NE] | (q0 & IN & LOC & EQ)].
    + destruct (IN1' q IN) as [[A B] | A]. exact A. subst q. elim NE; reflexivity.
    + destruct (IN1' q0 IN) as [[A B] | A].
      * elim (slot_equation_not_reg _ _ _ A LOC).
      * subst q0. subst q. apply slot_equation_intro; auto.
Qed.
