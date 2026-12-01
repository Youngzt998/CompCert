(** Completeness of the pass [Allocation]: the block of a load is
  validated. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Tailcallcomplete.
Require Import Spillalloc Allocation Allocproof.
Require Import Allocationcomplete_validation.
Require Import Allocationcomplete_equations Allocationcomplete_slots.
Require Import Allocationcomplete_scratchregs Allocationcomplete_addressing.

(** The block of a load [Iload chunk addr args dst s] reloads the
  arguments [args] from their slots into the machine registers
  [regs_of ml], where [ml] is [scratch_regs (map env args) nil nil],
  executes the load [Lload chunk addr (regs_of ml) mdst] into a
  machine register [mdst], stores [mdst] into the slot of [dst], and
  branches to [s].  The validator pairs it with the shape [BSload].
  The transfer function of this shape follows the block from its end.
  The store turns the equation of [dst] in [e_slots f] into the
  equation between [dst] and [mdst].  [transfer_use_def] removes this
  equation and adds the equations between the arguments and their
  registers.  The reloads turn these equations into the equations
  between the arguments and their slots, which are equations of
  [e_slots f].  The lemma [Allocationcomplete_slots.e_slots_use_def]
  gives the result when every argument has a register and when the
  registers are pairwise different. *)

(** * The registers of the arguments *)

(** The arguments of a well-typed load have the types of the
  arguments of its addressing mode.  The list of their registers then
  has the length of [args], every argument has a register, and the
  registers are pairwise different: an addressing mode has at most
  two arguments, and the block fixes no register for an argument. *)

Lemma load_args_regs:
  forall (env: regenv) addr args,
  map env args = type_of_addressing addr ->
     length (scratch_regs (map env args) nil nil) = length args
  /\ (forall o, In o (scratch_regs (map env args) nil nil) -> o <> None)
  /\ list_norepet (regs_of (scratch_regs (map env args) nil nil)).
Proof.
  intros env addr args TY.
  assert (SOME: forall o, In o (scratch_regs (map env args) nil nil) -> o <> None).
  { apply scratch_regs_some. rewrite map_length.
    generalize (addressing_args_length env addr args TY). lia. }
  split; [ | split].
  - rewrite scratch_regs_length. apply map_length.
  - exact SOME.
  - apply scratch_regs_regs_of_norepet.
    + constructor.
    + intros m IN; elim IN.
    + exact SOME.
Qed.

(** * The shape of the block *)

(** The validator pairs a load with the block that
  [Spillalloc.transf_instr] builds for it, whatever the types and the
  numbers of the pseudo-registers are.  The moves before the load are
  the reloads of the arguments, and the move after the load is the
  store of the result. *)

Lemma load_block_paired:
  forall env nb fsig chunk addr args dst s,
  pair_instr_block (Iload chunk addr args dst s)
                   (transf_instr env nb fsig (Iload chunk addr args dst s))
  = Some (BSload chunk addr args dst
            (reload_moves nb args (scratch_regs (map env args) nil nil))
            (regs_of (scratch_regs (map env args) nil nil))
            (first_of_class (env dst) int_scratch float_scratch)
            (MV (R (first_of_class (env dst) int_scratch float_scratch)) (slot_of nb dst) :: nil)
            s).
Proof.
  intros.
  set (ml := scratch_regs (map env args) nil nil).
  set (mdst := first_of_class (env dst) int_scratch float_scratch).
  change (transf_instr env nb fsig (Iload chunk addr args dst s))
    with (reloads nb args ml
          ++ Lload chunk addr (regs_of ml) mdst :: spill nb mdst dst :: Lbranch s :: nil).
  unfold pair_instr_block.
  rewrite extract_moves_reloads_stop by (intros; reflexivity).
  (* On a 64-bit target, the validator expects one load instruction
     for every chunk. *)
  assert (SL: chunk_eq chunk Mint64 && Archi.splitlong = false).
  { change Archi.splitlong with false. apply andb_false_r. }
  rewrite SL.
  change (extract_moves nil (spill nb mdst dst :: Lbranch s :: nil))
    with (MV (R mdst) (slot_of nb dst) :: nil, Lbranch s :: nil).
  destruct (chunk_eq chunk chunk) as [E1 | NE1]; [ | elim NE1; reflexivity].
  destruct (eq_addressing addr addr) as [E2 | NE2]; [ | elim NE2; reflexivity].
  rewrite check_succ_branch. reflexivity.
Qed.

(** * The validation *)

Theorem load_validated_holds:
  load_validated.
Proof.
  intros f env pc i WFF WT GET (chunk & addr & args & dst & s & EQ). subst i.
  set (nb := number_regs (regs_of_function f)).
  set (ml := scratch_regs (map env args) nil nil).
  set (mdst := first_of_class (env dst) int_scratch float_scratch).
  (* Every argument has a register, and the registers are pairwise
     different. *)
  assert (TY: map env args = type_of_addressing addr).
  { generalize (wt_instrs _ _ WT pc _ GET); intros WTI. inv WTI. assumption. }
  destruct (load_args_regs env addr args TY) as (LEN & SOME & NOREP).
  fold ml in LEN, SOME, NOREP.
  (* The store of the result, the load, and the reloads of the
     arguments. *)
  destruct (e_slots_use_def env f args dst ml mdst (destroyed_by_load chunk addr))
    as (e1 & e2 & e3 & T1 & T2 & T3 & SUB).
  { eapply instr_defs_numbered; eauto. }
  { intros a IN. eapply instr_uses_numbered; eauto. }
  { exact LEN. }
  { exact SOME. }
  { exact NOREP. }
  fold nb in T1, T3.
  exists (BSload chunk addr args dst (reload_moves nb args ml) (regs_of ml) mdst
                 (MV (R mdst) (slot_of nb dst) :: nil) s), e3.
  split; [ | split; [ | split]].
  - apply load_block_paired.
  - reflexivity.
  - change (transfer_aux f env
              (BSload chunk addr args dst (reload_moves nb args ml) (regs_of ml) mdst
                      (MV (R mdst) (slot_of nb dst) :: nil) s) (e_slots f))
      with (match track_moves env (MV (R mdst) (slot_of nb dst) :: nil) (e_slots f) with
            | Some e1 =>
                match transfer_use_def args dst (regs_of ml) mdst
                                       (destroyed_by_load chunk addr) e1 with
                | Some e2 => track_moves env (reload_moves nb args ml) e2
                | None => None
                end
            | None => None
            end).
    rewrite T1, T2. exact T3.
  - exact SUB.
Qed.
