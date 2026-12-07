(** Completeness of the pass [Allocation]: the code of the register
  allocation computed in Coq is well typed as Linear code.

  This file proves
  [Allocationcomplete_wellformed.spillalloc_code_well_typed]: the
  image in Linear of the LTL function that
  [Spillalloc.transf_function] computes passes the type-checker
  [Lineartyping.wt_function].  The description of the instructions is
  [Allocationcomplete_blockshape.transf_function_shape]. *)

Require Import Coqlib AST Op RTLtyping.
Require Import Locations Conventions Machregs.
Require Linear Lineartyping.
Require Import Tunnelingcomplete.
Require Import Spillalloc.
Require Import Allocationcomplete_wellformed.
Require Import Allocationcomplete_blockinstrs Allocationcomplete_spillcode.
Require Import Allocationcomplete_blockshape.

(** * The types of the machine registers *)

(** Every machine register of the target has the type [Tany64], and
  every type is a subtype of [Tany64]. *)

Lemma mreg_type_any64:
  forall m, mreg_type m = Tany64.
Proof.
  destruct m; reflexivity.
Qed.

Lemma subtype_mreg_type:
  forall ty m, subtype ty (mreg_type m) = true.
Proof.
  intros ty m. rewrite mreg_type_any64. destruct ty; reflexivity.
Qed.

(** * The stack slots *)

(** A local or outgoing slot is valid when its offset is nonnegative
  and is a multiple of the alignment of its type. *)

Remark slot_valid_local:
  forall F ofs ty, 0 <= ofs -> (typealign ty | ofs) ->
  Lineartyping.slot_valid F Local ofs ty = true.
Proof.
  intros F ofs ty POS DIV. unfold Lineartyping.slot_valid.
  destruct (zle 0 ofs) as [LE | GT]; [ | lia].
  destruct (Zdivide_dec (typealign ty) ofs) as [D | ND]; [ | contradiction].
  reflexivity.
Qed.

Remark slot_valid_outgoing:
  forall F ofs ty, 0 <= ofs -> (typealign ty | ofs) ->
  Lineartyping.slot_valid F Outgoing ofs ty = true.
Proof.
  intros F ofs ty POS DIV. unfold Lineartyping.slot_valid.
  destruct (zle 0 ofs) as [LE | GT]; [ | lia].
  destruct (Zdivide_dec (typealign ty) ofs) as [D | ND]; [ | contradiction].
  reflexivity.
Qed.

(** An incoming slot of the parameters of the function is valid when
  its offset is a multiple of the alignment of its type. *)

Remark slot_valid_incoming:
  forall F ofs ty,
  In (S Incoming ofs ty) (regs_of_rpairs (loc_parameters (Linear.fn_sig F))) ->
  (typealign ty | ofs) ->
  Lineartyping.slot_valid F Incoming ofs ty = true.
Proof.
  intros F ofs ty IN DIV. unfold Lineartyping.slot_valid.
  destruct (In_dec Loc.eq (S Incoming ofs ty)
                   (regs_of_rpairs (loc_parameters (Linear.fn_sig F)))) as [I | NI];
  [ | contradiction].
  destruct (Zdivide_dec (typealign ty) ofs) as [D | ND]; [ | contradiction].
  reflexivity.
Qed.

(** The slot of a pseudo-register is valid. *)

Lemma local_slot_valid:
  forall F l r,
  Lineartyping.slot_valid F Local (slot_ofs (number_regs l) r) Tany64 = true.
Proof.
  intros F l r. destruct (slot_ofs_range l r) as (POS & _).
  apply slot_valid_local. exact POS. exact (slot_ofs_even (number_regs l) r).
Qed.

(** A stack slot of the arguments of a signature is valid, and an
  instruction can write it. *)

Lemma argument_slot_writable:
  forall F sg sl ofs ty,
  In (One (S sl ofs ty)) (loc_arguments sg) ->
  Lineartyping.slot_valid F sl ofs ty && Lineartyping.slot_writable sl = true.
Proof.
  intros F sg sl ofs ty IN.
  generalize (loc_arguments_acceptable sg _ IN). simpl.
  destruct sl; try contradiction. intros (POS & DIV).
  rewrite slot_valid_outgoing by (auto; lia). reflexivity.
Qed.

(** A stack slot of the parameters of the function is valid. *)

Lemma parameter_slot_valid:
  forall F sl ofs ty,
  In (One (S sl ofs ty)) (loc_parameters (Linear.fn_sig F)) ->
  Lineartyping.slot_valid F sl ofs ty = true.
Proof.
  intros F sl ofs ty IN.
  assert (INR: In (S sl ofs ty) (regs_of_rpairs (loc_parameters (Linear.fn_sig F)))).
  { apply in_regs_of_rpairs with (One (S sl ofs ty)); simpl; auto. }
  destruct (loc_parameters_inv _ _ IN) as (l' & IN' & E).
  generalize (loc_arguments_acceptable _ _ IN'). simpl.
  destruct l' as [m | sl' ofs' ty'].
- simpl in E. discriminate.
- destruct sl'; simpl; try contradiction. intros (POS & DIV).
  simpl in E. inv E. apply slot_valid_incoming; auto.
Qed.

(** * The arguments of a tail call *)

(** The arguments of a signature take no stack space when they are
  all passed in machine registers. *)

Remark fold_max_outgoing_regs:
  forall l n,
  (forall x, In x (regs_of_rpairs l) ->
     match x with R _ => True | S _ _ _ => False end) ->
  fold_left max_outgoing_2 l n = n.
Proof.
  assert (A: forall n x, match x with R _ => True | S _ _ _ => False end ->
             max_outgoing_1 n x = n).
  { intros n x X. destruct x as [r | sl ofs ty]. reflexivity. contradiction. }
  induction l as [ | p l IH]; simpl; intros n REGS.
- reflexivity.
- rewrite IH.
  + destruct p as [l1 | l1 l2]; simpl.
    * apply A. apply REGS; simpl; auto.
    * rewrite A. apply A. apply REGS; simpl; auto. apply REGS; simpl; auto.
  + intros x IN. apply REGS. apply in_or_app; auto.
Qed.

Lemma tailcall_possible_size_arguments:
  forall sg, tailcall_possible sg -> size_arguments sg = 0.
Proof.
  intros sg TP. unfold size_arguments. apply fold_max_outgoing_regs. exact TP.
Qed.

(** * The code of the function *)

Theorem spillalloc_code_well_typed_holds: spillalloc_code_well_typed.
Proof.
  intros f env WFF LIM WT.
  unfold code_well_typed, Lineartyping.wt_function, Lineartyping.wt_code.
  apply forallb_forall. intros j INJ.
  apply in_ltl_as_linear_code in INJ. destruct INJ as (pc & b & i & GET & IN & E). subst j.
  apply block_body_incl in IN.
  destruct (transf_function_shape _ _ _ _ _ GET IN) as [ENTRY | (ri & RI & BI)].
- (* the entry block *)
  inv ENTRY; cbn [linear_of_ltl_instr Lineartyping.wt_instr].
  + (* a store into the slot of a parameter *)
    rewrite local_slot_valid. reflexivity.
  + (* a load of a parameter that is passed on the stack *)
    rewrite subtype_mreg_type. cbn [andb]. apply parameter_slot_valid.
    match goal with
    | [ P: In (One (S _ _ _)) (loc_parameters _) |- _ ] => exact P
    end.
  + (* the branch to the entry point *)
    reflexivity.
- (* the block of an instruction *)
  generalize (wt_instrs _ _ WT pc ri RI); intros WTI.
  inv BI; cbn [linear_of_ltl_instr Lineartyping.wt_instr].
  + (* a load from the slot of a pseudo-register *)
    rewrite subtype_mreg_type, local_slot_valid. reflexivity.
  + (* a store into the slot of a pseudo-register *)
    rewrite local_slot_valid. reflexivity.
  + (* a store of an argument of a call *)
    eapply argument_slot_writable; eauto.
  + (* a store of an argument of a tail call *)
    eapply argument_slot_writable; eauto.
  + (* an operation *)
    match goal with
    | [ |- match ?x with Some _ => _ | None => _ end = true ] => destruct x
    end.
    apply subtype_mreg_type.
    destruct (type_of_operation op). apply subtype_mreg_type.
  + (* a load *)
    apply subtype_mreg_type.
  + (* a store *)
    reflexivity.
  + (* a call *)
    reflexivity.
  + (* a tail call *)
    assert (SZ: size_arguments sg = 0).
    { inv WTI. apply tailcall_possible_size_arguments; auto. }
    destruct (zeq (size_arguments sg) 0); [reflexivity | contradiction].
  + (* a builtin *)
    apply andb_true_intro; split.
    * destruct res' as [m | | hi lo]; cbn [Lineartyping.wt_builtin_res].
      apply subtype_mreg_type. reflexivity. contradiction.
    * apply forallb_forall. intros l L.
      match goal with
      | [ ARGS: forall l, In l (params_of_builtin_args _) -> _ |- _ ] =>
          destruct (ARGS l L) as [(m & A & B) | (r & A & B)]; subst l
      end.
      reflexivity.
      unfold Lineartyping.loc_valid. apply local_slot_valid.
  + (* a branch *)
    reflexivity.
  + (* a conditional branch *)
    reflexivity.
  + (* a jump table *)
    reflexivity.
  + (* a return *)
    reflexivity.
Qed.
