(** Completeness of the pass [Allocation]: the block of a tail call is
  validated. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Tailcallcomplete.
Require Import Spillalloc Allocation Allocproof.
Require Import Allocationcomplete_validation.
Require Import Allocationcomplete_equations Allocationcomplete_slots.
Require Import Allocationcomplete_argmoves Allocationcomplete_arglocs.

(** The block of a tail call [Itailcall sg ros args] moves every
  argument from its slot into its location of the calling convention,
  reloads the pseudo-register of an indirect call into [callee_tmp],
  and executes the tail call.  The validator pairs it with the shape
  [BStailcall].

  The transfer function of this shape makes three tests: every
  argument of [sg] is passed in a register, [sg] has the result type
  of the function, and the register of an indirect call is a
  caller-save register.  The typing of the tail call gives the first
  two tests, and [callee_tmp] is a caller-save register.  The transfer
  function then starts from the empty set of equations, since no
  equation has to hold after a tail call.
  [Allocationcomplete_arglocs.e_slots_call_args_sig] gives the rest:
  the equations of the address of the function and of the arguments,
  and the moves before the tail call, give back a subset of
  [e_slots f]. *)

(** The shape of the block. *)

Lemma pair_tailcall_block:
  forall env nb fsig sg ros args,
  pair_instr_block (Itailcall sg ros args)
                   (transf_instr env nb fsig (Itailcall sg ros args))
  = Some (BStailcall sg ros args
            (arg_move_list nb args (loc_arguments sg) ++ callee_moves nb ros)
            (snd (callee_of nb ros))).
Proof.
  intros.
  assert (BLOCK: transf_instr env nb fsig (Itailcall sg ros args) =
                 arg_moves nb args (loc_arguments sg) ++ fst (callee_of nb ros)
                 ++ Ltailcall sg (snd (callee_of nb ros)) :: nil).
  { destruct ros; reflexivity. }
  rewrite BLOCK. unfold pair_instr_block.
  rewrite extract_moves_ext_call_args by (intros; reflexivity).
  apply dec_eq_true.
Qed.

(** The register of an indirect call is a caller-save register. *)

Lemma callee_compatible_tailcall:
  forall nb ros, ros_compatible_tailcall (snd (callee_of nb ros)) = true.
Proof.
  intros. destruct ros; reflexivity.
Qed.

(** The typing of a tail call. *)

Remark wt_Itailcall_inv:
  forall f env sg ros args,
  wt_instr f env (Itailcall sg ros args) ->
     map env args = proj_sig_args sg
  /\ sig_res sg = sig_res (RTL.fn_sig f)
  /\ tailcall_possible sg.
Proof.
  intros f env sg ros args WTI. inv WTI. auto.
Qed.

Theorem tailcall_validated_holds:
  tailcall_validated.
Proof.
  intros f env pc i WFF WT GET (sg & ros & args & EQ). subst i.
  set (nb := number_regs (regs_of_function f)).
  destruct (wt_Itailcall_inv _ _ _ _ _ (wt_instrs _ _ WT pc _ GET))
    as (TYARGS & TYRES & POSSIBLE).
  assert (NARGS: forall a, In a args -> numbered nb a).
  { intros a IN. eapply instr_uses_numbered; [eexact GET | ].
    destruct ros; simpl; auto. }
  assert (NROS: match ros with inl r => numbered nb r | inr id => True end).
  { destruct ros as [r | id]; auto.
    eapply instr_uses_numbered; [eexact GET | ]. simpl; auto. }
  (* The address of the function and the arguments. *)
  destruct (e_slots_call_args_sig env f ros args sg empty_eqs)
    as (e1 & e2 & e3 & T1 & T2 & T3 & SUB).
  { intros q IN. elim (in_empty_eqs _ IN). }
  { exact NARGS. }
  { exact NROS. }
  { exact TYARGS. }
  fold nb in T1, T3.
  exists (BStailcall sg ros args
            (arg_move_list nb args (loc_arguments sg) ++ callee_moves nb ros)
            (snd (callee_of nb ros))), e3.
  split; [ | split; [ | split]].
  - apply pair_tailcall_block.
  - reflexivity.
  - unfold transfer_aux. cbv zeta.
    rewrite (tailcall_is_possible_complete sg POSSIBLE).
    rewrite TYRES, dec_eq_true.
    rewrite (callee_compatible_tailcall nb ros).
    rewrite T1, T2. exact T3.
  - exact SUB.
Qed.
