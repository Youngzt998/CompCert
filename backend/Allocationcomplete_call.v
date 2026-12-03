(** Completeness of the pass [Allocation]: the block of a call is
  validated. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Tailcallcomplete.
Require Import Spillalloc Allocation Allocproof.
Require Import Allocationcomplete_validation.
Require Import Allocationcomplete_equations Allocationcomplete_slots.
Require Import Allocationcomplete_resultreg.
Require Import Allocationcomplete_argmoves Allocationcomplete_arglocs.

(** The block of a call [Icall sg ros args res s] moves every argument
  from its slot into its location of the calling convention, reloads
  the pseudo-register of an indirect call into [callee_tmp], calls
  the function, stores the register of the result into the slot of
  [res], and branches to [s].  The validator pairs it with the shape
  [BScall].

  The transfer function of this shape starts from the equations
  [e_slots f].  The store turns the equation of [res] into the
  equation between [res] and the register of the result, which the
  transfer function removes.  The equations that are left are between
  pseudo-registers other than [res] and their slots: none is on [res],
  on the register of the result or on a location that the call
  destroys.  [Allocationcomplete_arglocs.e_slots_call_args_sig] gives
  the rest: the equations of the address of the function and of the
  arguments, and the moves before the call, give back a subset of
  [e_slots f]. *)

(** The shape of the block. *)

Lemma pair_call_block:
  forall env nb fsig sg ros args res s,
  pair_instr_block (Icall sg ros args res s)
                   (transf_instr env nb fsig (Icall sg ros args res s))
  = Some (BScall sg ros args res
            (arg_move_list nb args (loc_arguments sg) ++ callee_moves nb ros)
            (snd (callee_of nb ros))
            (MV (R (result_reg sg)) (slot_of nb res) :: nil) s).
Proof.
  intros.
  assert (BLOCK: transf_instr env nb fsig (Icall sg ros args res s) =
                 arg_moves nb args (loc_arguments sg) ++ fst (callee_of nb ros)
                 ++ Lcall sg (snd (callee_of nb ros))
                    :: spill nb (result_reg sg) res :: Lbranch s :: nil).
  { cbn [transf_instr]. destruct (callee_of nb ros) as [c ros']. reflexivity. }
  rewrite BLOCK. cbn [pair_instr_block].
  rewrite extract_moves_ext_call_args by (intros; reflexivity).
  change (extract_moves_ext nil (spill nb (result_reg sg) res :: Lbranch s :: nil))
    with (MV (R (result_reg sg)) (slot_of nb res) :: nil, Lbranch s :: nil).
  destruct (signature_eq sg sg) as [E | NE]; [ | elim NE; reflexivity].
  rewrite check_succ_branch. reflexivity.
Qed.

Theorem call_validated_holds:
  call_validated.
Proof.
  intros f env pc i WFF WT GET (sg & ros & args & res & s & EQ). subst i.
  set (nb := number_regs (regs_of_function f)).
  set (mres := result_reg sg).
  assert (TYARGS: map env args = proj_sig_args sg).
  { generalize (wt_instrs _ _ WT pc _ GET); intros WTI. inv WTI. assumption. }
  assert (NRES: numbered nb res).
  { eapply instr_defs_numbered; [eexact GET | reflexivity]. }
  assert (NARGS: forall a, In a args -> numbered nb a).
  { intros a IN. eapply instr_uses_numbered; [eexact GET | ].
    destruct ros; simpl; auto. }
  assert (NROS: match ros with inl r => numbered nb r | inr id => True end).
  { destruct ros as [r | id]; auto.
    eapply instr_uses_numbered; [eexact GET | ]. simpl; auto. }
  (* The store of the result into the slot of [res]. *)
  destruct (track_spill_slots env (regs_of_function f) mres res (e_slots f))
    as (e1 & T1 & IN1).
  { intros q IN. apply in_e_slots; auto. }
  { exact NRES. }
  fold nb in T1.
  (* The equation of the result is removed. *)
  set (e2 := remove_equation (Eq Full res (R mres)) e1).
  assert (IN2: forall q, EqSet.In q e2 -> slot_equation nb q /\ ereg q <> res).
  { intros q IN. apply in_remove_equation in IN. destruct IN as [IN NE].
    destruct (IN1 q IN) as [[A B] | A].
    - split; auto. apply in_e_slots; auto.
    - contradiction. }
  assert (UNC: reg_loc_unconstrained res (R mres) e2 = true).
  { apply reg_loc_unconstrained_charact. intros q IN. destruct (IN2 q IN) as [A B].
    split; auto. apply diff_reg_charact. eapply slot_equation_not_reg; eauto. }
  assert (NCS: no_caller_saves e2 = true).
  { apply no_caller_saves_intro. intros q IN. destruct (IN2 q IN) as [A B].
    destruct (slot_equation_inv _ _ A) as (C & D & E). rewrite E. exact I. }
  (* The address of the function and the arguments. *)
  destruct (e_slots_call_args_sig env f ros args sg e2) as (e3 & e4 & e5 & T3 & T4 & T5 & SUB).
  { intros q IN. apply (IN2 q IN). }
  { exact NARGS. }
  { exact NROS. }
  { exact TYARGS. }
  fold nb in T3, T5.
  exists (BScall sg ros args res
            (arg_move_list nb args (loc_arguments sg) ++ callee_moves nb ros)
            (snd (callee_of nb ros))
            (MV (R mres) (slot_of nb res) :: nil) s), e5.
  split; [ | split; [ | split]].
  - apply pair_call_block.
  - reflexivity.
  - cbn [transfer_aux]. rewrite T1. rewrite (loc_result_one sg). fold mres.
    change (remove_equations_res res (One mres) e1) with (Some e2).
    cbv beta iota.
    change (forallb (fun l => reg_loc_unconstrained res l e2)
                    (map R (regs_of_rpair (One mres))))
      with (reg_loc_unconstrained res (R mres) e2 && true).
    rewrite UNC, NCS. cbn [andb]. rewrite T3, T4. exact T5.
  - exact SUB.
Qed.
