(** Completeness of the pass [Allocation]: the validation of the
  register allocation computed in Coq, by the kind of the
  instruction. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Tailcallcomplete.
Require Import Spillalloc Allocation.
Require Import Allocationcomplete_obligations.

(** [Allocationcomplete_obligations.spillalloc_validated] states that
  [Allocation.check_function_invariant] accepts the LTL function that
  [Spillalloc.transf_function] computes.  This file states twelve
  propositions, one for each kind of instruction and one for the
  entry block, and proves that [spillalloc_validated] follows from
  them.  The twelve propositions are proved in the files that import
  this one. *)

(** * The propositions *)

(** The equations "every pseudo-register of [f] is in its slot". *)

Definition e_slots (f: RTL.function) : eqs :=
  eqs_of_locs (slots (number_regs (regs_of_function f))).

(** [block_validated K]: for every instruction [i] of the kind [K] in
  a well-formed function [f], the validator pairs [i] with the block
  that [Spillalloc.transf_instr] builds for it, the block shape has
  the successors of [i], and the transfer function of this block
  shape maps [e_slots f] to a subset of [e_slots f]. *)

Definition block_validated (K: RTL.instruction -> Prop) : Prop :=
  forall f env pc i,
  Tailcallcomplete.wf_function f -> wt_function f env ->
  f.(RTL.fn_code)!pc = Some i -> K i ->
  exists shape e',
     pair_instr_block i
       (transf_instr env (number_regs (regs_of_function f)) f.(RTL.fn_sig) i) = Some shape
  /\ successors_block_shape shape = successors_instr i
  /\ transfer_aux f env shape (e_slots f) = Some e'
  /\ EqSet.Subset e' (e_slots f).

(** The kinds of instructions.  A move is an operation [Omove] with
  one argument; the kind [is_op] holds the other operations. *)

Definition is_nop (i: RTL.instruction) : Prop := exists s, i = Inop s.
Definition is_move (i: RTL.instruction) : Prop := exists a r s, i = Iop Omove (a :: nil) r s.
Definition is_op (i: RTL.instruction) : Prop :=
  exists op args r s, i = Iop op args r s /\ op <> Omove.
Definition is_load (i: RTL.instruction) : Prop :=
  exists chunk addr args dst s, i = Iload chunk addr args dst s.
Definition is_store (i: RTL.instruction) : Prop :=
  exists chunk addr args src s, i = Istore chunk addr args src s.
Definition is_call (i: RTL.instruction) : Prop :=
  exists sg ros args res s, i = Icall sg ros args res s.
Definition is_tailcall (i: RTL.instruction) : Prop :=
  exists sg ros args, i = Itailcall sg ros args.
Definition is_builtin (i: RTL.instruction) : Prop :=
  exists ef args res s, i = Ibuiltin ef args res s.
Definition is_cond (i: RTL.instruction) : Prop :=
  exists cond args s1 s2, i = Icond cond args s1 s2.
Definition is_jumptable (i: RTL.instruction) : Prop :=
  exists arg tbl, i = Ijumptable arg tbl.
Definition is_return (i: RTL.instruction) : Prop := exists optarg, i = Ireturn optarg.

(** One proposition for each kind. *)

Definition nop_validated : Prop := block_validated is_nop.
Definition move_validated : Prop := block_validated is_move.
Definition op_validated : Prop := block_validated is_op.
Definition load_validated : Prop := block_validated is_load.
Definition store_validated : Prop := block_validated is_store.
Definition call_validated : Prop := block_validated is_call.
Definition tailcall_validated : Prop := block_validated is_tailcall.
Definition builtin_validated : Prop := block_validated is_builtin.
Definition cond_validated : Prop := block_validated is_cond.
Definition jumptable_validated : Prop := block_validated is_jumptable.
Definition return_validated : Prop := block_validated is_return.

(** The entry block: the check at the entry point succeeds for every
  set [e1] of equations among those of [e_slots f]. *)

Definition entry_validated : Prop :=
  forall f env (e1: eqs),
  Tailcallcomplete.wf_function f -> wt_function f env ->
  EqSet.Subset e1 (e_slots f) ->
  check_entrypoints_aux f (fst (Spillalloc.transf_function f env)) env e1 = Some tt.

(** * The validation follows from the twelve propositions *)

Remark fold_andb_intro:
  forall (A: Type) (g: positive -> A -> bool) (m: PTree.t A),
  (forall pc x, m!pc = Some x -> g pc x = true) ->
  PTree.fold (fun ok pc x => ok && g pc x) m true = true.
Proof.
  intros A g m ALL. rewrite PTree.fold_spec.
  assert (REC: forall l,
            (forall px, In px l -> g (fst px) (snd px) = true) ->
            fold_left (fun ok (px: positive * A) => ok && g (fst px) (snd px)) l true = true).
  { induction l as [ | a l IHl]; simpl; intros H.
    - auto.
    - rewrite (H a) by auto. apply IHl. intros; apply H; auto. }
  apply REC. intros [pc x] IN. simpl. apply ALL. apply PTree.elements_complete; auto.
Qed.

(** A well-typed instruction is of one of the eleven kinds. *)

Remark wt_instr_kind:
  forall f env i, wt_instr f env i ->
  is_nop i \/ is_move i \/ is_op i \/ is_load i \/ is_store i \/ is_call i
  \/ is_tailcall i \/ is_builtin i \/ is_cond i \/ is_jumptable i \/ is_return i.
Proof.
  intros f env i WT. inv WT.
  - left; red; eauto.
  - right; left; red; eauto.
  - right; right; left; red; eauto 10.
  - right; right; right; left; red; eauto 10.
  - right; right; right; right; left; red; eauto 10.
  - right; right; right; right; right; left; red; eauto 10.
  - right; right; right; right; right; right; left; red; eauto 10.
  - right; right; right; right; right; right; right; left; red; eauto 10.
  - right; right; right; right; right; right; right; right; left; red; eauto 10.
  - right; right; right; right; right; right; right; right; right; left; red; eauto 10.
  - right; right; right; right; right; right; right; right; right; right; red; eauto.
  - right; right; right; right; right; right; right; right; right; right; red; eauto.
Qed.

(** The successors of a well-typed instruction are nodes of the
  function. *)

Remark wt_instr_successors:
  forall f env i s, wt_instr f env i -> In s (successors_instr i) -> valid_successor f s.
Proof.
  intros f env i s WT IN. inv WT; simpl in IN;
  try contradiction;
  try (destruct IN as [E | IN]; [subst; assumption | idtac]);
  try contradiction;
  try (destruct IN as [E | IN]; [subst; assumption | contradiction]).
  auto.
Qed.

Theorem validated_of_blocks:
  nop_validated -> move_validated -> op_validated -> load_validated ->
  store_validated -> call_validated -> tailcall_validated -> builtin_validated ->
  cond_validated -> jumptable_validated -> return_validated ->
  entry_validated ->
  spillalloc_validated.
Proof.
  intros Knop Kmove Kop Kload Kstore Kcall Ktailcall Kbuiltin Kcond Kjumptable Kreturn Kentry.
  intros f env WFF WT.
  set (nb := number_regs (regs_of_function f)).
  set (tf := fst (Spillalloc.transf_function f env)).
  assert (LOCS: snd (Spillalloc.transf_function f env) = slots nb) by reflexivity.
  rewrite LOCS. change (eqs_of_locs (slots nb)) with (e_slots f).
  assert (BLOCK: forall pc i, f.(RTL.fn_code)!pc = Some i ->
            exists shape e',
               pair_instr_block i (transf_instr env nb f.(RTL.fn_sig) i) = Some shape
            /\ successors_block_shape shape = successors_instr i
            /\ transfer_aux f env shape (e_slots f) = Some e'
            /\ EqSet.Subset e' (e_slots f)).
  { intros pc i GET. generalize (wt_instrs _ _ WT pc i GET); intros WTI.
    destruct (wt_instr_kind _ _ _ WTI)
      as [K|[K|[K|[K|[K|[K|[K|[K|[K|[K|K]]]]]]]]]].
    - eapply Knop; eauto.
    - eapply Kmove; eauto.
    - eapply Kop; eauto.
    - eapply Kload; eauto.
    - eapply Kstore; eauto.
    - eapply Kcall; eauto.
    - eapply Ktailcall; eauto.
    - eapply Kbuiltin; eauto.
    - eapply Kcond; eauto.
    - eapply Kjumptable; eauto.
    - eapply Kreturn; eauto. }
  assert (CODE: forall pc i, f.(RTL.fn_code)!pc = Some i ->
            (LTL.fn_code tf)!pc = Some (transf_instr env nb f.(RTL.fn_sig) i)).
  { intros pc i GET. unfold tf, Spillalloc.transf_function; simpl.
    rewrite PTree.gso. rewrite PTree.gmap1. rewrite GET. reflexivity.
    generalize (max_pc_function_sound f pc i GET). unfold Ple; intros LE.
    intro E. rewrite E in LE. rewrite Pos.le_succ_l in LE. eelim Pos.lt_irrefl; eauto. }
  assert (BSH: forall pc i, f.(RTL.fn_code)!pc = Some i ->
            exists shape e',
               (pair_codes f tf)!pc = Some shape
            /\ successors_block_shape shape = successors_instr i
            /\ transfer_aux f env shape (e_slots f) = Some e'
            /\ EqSet.Subset e' (e_slots f)).
  { intros pc i GET. destruct (BLOCK pc i GET) as (shape & e' & A & B & C & D).
    exists shape, e'; split; auto.
    unfold pair_codes. rewrite PTree.gcombine by auto. rewrite GET, (CODE pc i GET). exact A. }
  assert (BSH_INV: forall pc shape, (pair_codes f tf)!pc = Some shape ->
            exists i, f.(RTL.fn_code)!pc = Some i).
  { intros pc shape GET. unfold pair_codes in GET. rewrite PTree.gcombine in GET by auto.
    destruct (RTL.fn_code f)!pc as [i|]; try discriminate. eauto. }
  unfold check_function_invariant.
  assert (INV: check_invariant f env (pair_codes f tf) (e_slots f) = true).
  { unfold check_invariant. apply fold_andb_intro. intros pc shape GET.
    destruct (BSH_INV pc shape GET) as (i & GETI).
    destruct (BSH pc i GETI) as (shape' & e' & A & B & C & D).
    assert (shape' = shape) by congruence. subst shape'.
    unfold check_shape_invariant. rewrite C. apply andb_true_intro; split.
    - apply EqSet.subset_1; auto.
    - apply forallb_forall. intros s IN. rewrite B in IN.
      destruct (wt_instr_successors f env i s (wt_instrs _ _ WT pc i GETI) IN) as (i' & GET').
      destruct (BSH s i' GET') as (shape' & e'' & A' & _). rewrite A'. auto. }
  rewrite INV.
  destruct (wt_entrypoint _ _ WT) as (i0 & GET0).
  destruct (BSH _ i0 GET0) as (shape0 & e0 & A0 & B0 & C0 & D0).
  unfold check_entrypoints. rewrite PMap.gi. unfold transfer. rewrite A0, C0. simpl.
  generalize (Kentry f env e0 WFF WT D0). fold tf. intros E. rewrite E. reflexivity.
Qed.
