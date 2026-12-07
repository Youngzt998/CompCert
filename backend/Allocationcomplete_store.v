(** Completeness of the pass [Allocation]: the block of a store is
  validated. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Tailcallcomplete.
Require Completeness_transform RTLlimitscomplete_support.
Require Import Spillalloc Allocation Allocproof.
Require Import Allocationcomplete_validation.
Require Import Allocationcomplete_equations Allocationcomplete_slots.
Require Import Allocationcomplete_scratchregs.

(** The block of a store [Istore chunk addr args src s] reloads the
  pseudo-registers [src :: args] from their slots into the machine
  registers [regs_of ml], where [ml] is
  [scratch_regs (map env (src :: args)) nil nil], executes the store
  [Lstore chunk addr (regs_of (tl ml)) (hd AX (regs_of ml))], and
  branches to [s].  The validator pairs it with the shape [BSstore],
  whose moves are the reloads.  The transfer function of this shape
  tests that [e_slots f] has no equation on a register that the store
  destroys, adds the equations between the pseudo-registers
  [src :: args] and their registers, and tracks the reloads, which
  turn these equations into the equations between the
  pseudo-registers and their slots.  The lemma
  [Allocationcomplete_slots.e_slots_use] gives the result when every
  pseudo-register of [src :: args] has a register and when the
  registers are pairwise different.  Every one has a register because
  a well-typed store reads four pseudo-registers at most, and the
  registers are pairwise different because the block fixes no
  register. *)

(** The machine registers of a list of positions that is not empty
  are the register of the first position and the registers of the
  other positions. *)

Remark regs_of_hd_tl:
  forall ml, ml <> nil -> hd AX (regs_of ml) :: regs_of (tl ml) = regs_of ml.
Proof.
  intros ml NE. destruct ml as [ | o ml].
  - elim NE; reflexivity.
  - reflexivity.
Qed.

Theorem store_validated_holds:
  store_validated.
Proof.
  intros f env pc i WFF WT GET (chunk & addr & args & src & s & EQ). subst i.
  set (nb := number_regs (regs_of_function f)).
  set (ml := scratch_regs (map env (src :: args)) nil nil).
  (* Every pseudo-register of [src :: args] has a register. *)
  assert (LEN: (length (map env (src :: args)) <= 7)%nat).
  { generalize (RTLlimitscomplete_support.wt_instr_uses f env _ (wt_instrs _ _ WT pc _ GET)).
    change (instr_uses (Istore chunk addr args src s)) with (src :: args).
    rewrite Completeness_transform.list_length_z_nat, map_length. lia. }
  assert (SOME: forall o, In o ml -> o <> None).
  { apply scratch_regs_some. exact LEN. }
  (* The registers are pairwise different. *)
  assert (NOREP: list_norepet (regs_of ml)).
  { apply scratch_regs_regs_of_norepet.
    - constructor.
    - intros m IN; elim IN.
    - exact SOME. }
  (* The register of [src] and the registers of [args]. *)
  assert (LENML: length ml = length (src :: args)).
  { unfold ml. rewrite scratch_regs_length, map_length. reflexivity. }
  assert (REGS: hd AX (regs_of ml) :: regs_of (tl ml) = regs_of ml).
  { apply regs_of_hd_tl. intro E. rewrite E in LENML. discriminate. }
  (* The equations of [src :: args], and the reloads. *)
  destruct (e_slots_use env f (src :: args) ml) as (e1 & e2 & T1 & T2 & SUB).
  { intros a IN. eapply instr_uses_numbered; eauto. }
  { exact LENML. }
  { exact SOME. }
  { exact NOREP. }
  fold nb in T2.
  exists (BSstore chunk addr args src (reload_moves nb (src :: args) ml)
                  (regs_of (tl ml)) (hd AX (regs_of ml)) s), e2.
  split; [ | split; [ | split]].
  - change (transf_instr env nb (RTL.fn_sig f) (Istore chunk addr args src s))
      with (reloads nb (src :: args) ml
            ++ Lstore chunk addr (regs_of (tl ml)) (hd AX (regs_of ml)) :: Lbranch s :: nil).
    unfold pair_instr_block.
    rewrite extract_moves_reloads_stop by (intros; reflexivity).
    change Archi.splitlong with false. rewrite andb_false_r.
    destruct (chunk_eq chunk chunk) as [E1 | NE1]; [ | elim NE1; reflexivity].
    destruct (eq_addressing addr addr) as [E2 | NE2]; [ | elim NE2; reflexivity].
    rewrite check_succ_branch. reflexivity.
  - reflexivity.
  - change (transfer_aux f env
              (BSstore chunk addr args src (reload_moves nb (src :: args) ml)
                       (regs_of (tl ml)) (hd AX (regs_of ml)) s) (e_slots f))
      with (if can_undef (destroyed_by_store chunk addr) (e_slots f)
            then match add_equations (src :: args)
                         (hd AX (regs_of ml) :: regs_of (tl ml)) (e_slots f) with
                 | Some e1 => track_moves env (reload_moves nb (src :: args) ml) e1
                 | None => None
                 end
            else None).
    rewrite can_undef_e_slots, REGS, T1. exact T2.
  - exact SUB.
Qed.
