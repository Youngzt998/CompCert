(** Completeness of the pass [Allocation]: the block of a jump table is
  validated. *)

Require Import Coqlib AST RTL Locations Machregs LTL.
Require Import Spillalloc Allocation.
Require Import Allocationcomplete_validation Allocationcomplete_slots.

(** The block of a jump table [Ijumptable arg tbl] reloads [arg] from
  its slot into a machine register [m] and jumps through the table
  [tbl] on [m].  The validator pairs it with the shape [BSjumptable],
  whose successors are the nodes of [tbl].  The transfer function of
  this shape first tests that [e_slots f] has no equation on a
  machine register that the jump table destroys: every equation of
  [e_slots f] is on a slot.  It then adds the equation between [arg]
  and [m], and the reload turns this equation into the equation
  between [arg] and its slot, which is an equation of [e_slots f]. *)

Theorem jumptable_validated_holds:
  jumptable_validated.
Proof.
  intros f env pc i WFF WT GET (arg & tbl & EQ). subst i.
  set (nb := number_regs (regs_of_function f)).
  set (m := tmp_of Tint).
  assert (NA: numbered nb arg).
  { eapply instr_uses_numbered; eauto. simpl; auto. }
  (* The reload of [arg], from [e_slots f] with the equation between
     [arg] and [m]. *)
  destruct (e_slots_use_one env f arg m (e_slots f) NA) as (e' & T & SUB).
  { intros q IN. apply in_e_slots; exact IN. }
  fold nb in T.
  exists (BSjumptable arg (MV (slot_of nb arg) (R m) :: nil) m tbl), e'.
  split; [ | split; [ | split]].
  - change (transf_instr env nb (RTL.fn_sig f) (Ijumptable arg tbl))
      with (reload nb arg m :: Ljumptable m tbl :: nil).
    change (pair_instr_block (Ijumptable arg tbl)
              (reload nb arg m :: Ljumptable m tbl :: nil))
      with (if list_eq_dec peq tbl tbl
            then Some (BSjumptable arg (MV (slot_of nb arg) (R m) :: nil) m tbl)
            else None).
    destruct (list_eq_dec peq tbl tbl) as [E | NE].
    + reflexivity.
    + elim NE; reflexivity.
  - reflexivity.
  - change (transfer_aux f env (BSjumptable arg (MV (slot_of nb arg) (R m) :: nil) m tbl)
              (e_slots f))
      with (if can_undef destroyed_by_jumptable (e_slots f)
            then track_moves env (MV (slot_of nb arg) (R m) :: nil)
                             (add_equation (Eq Full arg (R m)) (e_slots f))
            else None).
    rewrite can_undef_e_slots. exact T.
  - exact SUB.
Qed.
