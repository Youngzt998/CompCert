(** Completeness of the pass [Allocation]: the block of a return is
  validated. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Tailcallcomplete.
Require Import Spillalloc Allocation Allocproof.
Require Import Allocationcomplete_validation.
Require Import Allocationcomplete_equations Allocationcomplete_slots.
Require Import Allocationcomplete_resultreg.

(** The block of [Ireturn None] is [Lreturn :: nil].  The validator
  pairs it with the shape [BSreturn None nil], which has no successor
  and no move: its transfer function returns the empty set of
  equations.

  The block of [Ireturn (Some r)] reloads [r] from its slot into the
  register [m] of the result of the function and returns.  The
  validator pairs it with the shape [BSreturn (Some r)] and the move
  of the reload.  The transfer function of this shape starts from the
  equation between [r] and [m] alone, and the reload turns it into the
  equation between [r] and its slot, which is an equation of
  [e_slots f]. *)

Theorem return_validated_holds:
  return_validated.
Proof.
  intros f env pc i WFF WT GET (optarg & EQ). subst i.
  set (nb := number_regs (regs_of_function f)).
  destruct optarg as [r | ].
  - set (m := result_reg (RTL.fn_sig f)).
    assert (NR: numbered nb r).
    { eapply instr_uses_numbered; eauto. simpl; auto. }
    destruct (e_slots_use_one env f r m empty_eqs NR) as (e' & T & SUB).
    { intros q IN. elim (in_empty_eqs _ IN). }
    exists (BSreturn (Some r) (MV (slot_of nb r) (R m) :: nil)), e'.
    split; [ | split; [ | split]].
    + reflexivity.
    + reflexivity.
    + change (transfer_aux f env (BSreturn (Some r) (MV (slot_of nb r) (R m) :: nil)) (e_slots f))
        with (match add_equations_res r (proj_sig_res (RTL.fn_sig f))
                                      (loc_result (RTL.fn_sig f)) empty_eqs with
              | Some e1 => track_moves env (MV (slot_of nb r) (R m) :: nil) e1
              | None => None
              end).
      rewrite loc_result_one. exact T.
    + exact SUB.
  - exists (BSreturn None nil), empty_eqs.
    split; [ | split; [ | split]].
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + intros q IN. elim (in_empty_eqs _ IN).
Qed.
