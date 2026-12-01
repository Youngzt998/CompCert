(** Completeness of the pass [Allocation]: the instructions of the
  blocks of the register allocation computed in Coq, and its debug
  variables.

  This file proves, for the LTL function that
  [Spillalloc.transf_function] computes from an RTL function [f]:
  - [transf_function_code_inv]: a block of the LTL function is the
    entry block or the block of an instruction of [f];
  - [transf_instr_instrs]: an instruction of the block of an
    instruction [ri] of [f] is a move between a machine register and
    a stack slot, a branch to a successor of [ri], or an instruction
    of the same kind as [ri] that has the operation, the addressing
    mode, the signature, the external function, the condition or the
    table of [ri];
  - [entry_block_instrs]: an instruction of the entry block is such
    a move or the branch to the entry point of [f];
  - [block_instr_targets] and [block_instr_debug_var]: the nodes that
    an instruction of the block of [ri] branches to are successors of
    [ri], and a debug variable that it names is one that [ri] names;
  - [spillalloc_debug_vars]: the LTL function has at most as many
    debug variables as [f]. *)

Require Import Coqlib Maps AST Op Registers RTL.
Require Import Locations Conventions Machregs LTL.
Require Import Completeness_transform.
Require Linear CleanupLabelscomplete Tunnelingcomplete.
Require RTLlimits RTLlimitscomplete_support.
Require Import Spillalloc.

(** * The blocks of the function *)

(** A block of the LTL function is the entry block, at the node above
  the nodes of [f], or the block of an instruction of [f], at the
  node of this instruction. *)

Lemma transf_function_code_inv:
  forall f env pc b,
  (LTL.fn_code (fst (Spillalloc.transf_function f env)))!pc = Some b ->
  (pc = Pos.succ (max_pc_function f)
   /\ b = param_moves (number_regs (regs_of_function f)) (RTL.fn_params f)
                      (loc_parameters (RTL.fn_sig f))
          ++ Lbranch (RTL.fn_entrypoint f) :: nil)
  \/ (exists i, (RTL.fn_code f)!pc = Some i
      /\ b = transf_instr env (number_regs (regs_of_function f)) (RTL.fn_sig f) i).
Proof.
  intros f env pc b GET. unfold Spillalloc.transf_function in GET.
  cbn [fst LTL.fn_code] in GET. rewrite PTree.gsspec in GET.
  destruct (peq pc (Pos.succ (max_pc_function f))) as [E | NE].
- left. split. exact E. congruence.
- right. rewrite PTree.gmap1 in GET.
  destruct ((RTL.fn_code f)!pc) as [i | ]; simpl in GET; inv GET.
  exists i; auto.
Qed.

(** * The moves of a block *)

(** A move between a machine register and a stack slot. *)

Definition slot_move (i: LTL.instruction) : Prop :=
  match i with
  | Lgetstack _ _ _ _ | Lsetstack _ _ _ _ => True
  | _ => False
  end.

(** The instructions that load the pseudo-registers that an
  instruction reads, the instructions that move the arguments of a
  call and the instructions that move the parameters of the function
  are such moves. *)

Lemma reloads_moves:
  forall nb rl ml, Forall slot_move (reloads nb rl ml).
Proof.
  induction rl as [ | r rl IH]; intros ml; simpl.
- constructor.
- destruct ml as [ | [m | ] ml].
  + constructor.
  + constructor. exact I. apply IH.
  + apply IH.
Qed.

Lemma arg_moves_moves:
  forall nb args locs, Forall slot_move (arg_moves nb args locs).
Proof.
  induction args as [ | a args IH]; intros locs; simpl.
- constructor.
- destruct locs as [ | [[m | sl ofs ty] | hi lo] locs].
  + constructor.
  + constructor. exact I. apply IH.
  + constructor. exact I. constructor. exact I. apply IH.
  + constructor.
Qed.

Lemma param_moves_moves:
  forall nb params locs, Forall slot_move (param_moves nb params locs).
Proof.
  induction params as [ | p params IH]; intros locs; simpl.
- constructor.
- destruct locs as [ | [[m | sl ofs ty] | hi lo] locs].
  + constructor.
  + constructor. exact I. apply IH.
  + constructor. exact I. constructor. exact I. apply IH.
  + constructor.
Qed.

(** * The instructions of the block of an instruction *)

(** [block_instr ri i]: the LTL instruction [i] is a move between a
  machine register and a stack slot, a branch to a successor of the
  RTL instruction [ri], or an instruction of the same kind as [ri]
  that has the operation, the addressing mode, the signature, the
  external function, the condition or the table of [ri]. *)

Inductive block_instr: RTL.instruction -> LTL.instruction -> Prop :=
  | block_move: forall ri i,
      slot_move i -> block_instr ri i
  | block_branch: forall ri s,
      In s (successors_instr ri) -> block_instr ri (Lbranch s)
  | block_op: forall op args res s ml m,
      block_instr (Iop op args res s) (Lop op ml m)
  | block_load: forall chunk addr args dst s ml m,
      block_instr (Iload chunk addr args dst s) (Lload chunk addr ml m)
  | block_store: forall chunk addr args src s ml m,
      block_instr (Istore chunk addr args src s) (Lstore chunk addr ml m)
  | block_call: forall sg ros args res s ros',
      block_instr (Icall sg ros args res s) (Lcall sg ros')
  | block_tailcall: forall sg ros args ros',
      block_instr (Itailcall sg ros args) (Ltailcall sg ros')
  | block_builtin: forall ef args res s args' res',
      block_instr (Ibuiltin ef args res s) (Lbuiltin ef args' res')
  | block_cond: forall cond args s1 s2 ml,
      block_instr (Icond cond args s1 s2) (Lcond cond ml s1 s2)
  | block_jumptable: forall arg tbl m,
      block_instr (Ijumptable arg tbl) (Ljumptable m tbl)
  | block_return: forall optarg,
      block_instr (Ireturn optarg) Lreturn.

(** A block that is a list of moves followed by a list [l2]. *)

Lemma moves_then:
  forall ri l1 l2,
  Forall slot_move l1 ->
  (forall i, In i l2 -> block_instr ri i) ->
  forall i, In i (l1 ++ l2) -> block_instr ri i.
Proof.
  intros ri l1 l2 MOVES REST i IN. apply in_app_or in IN. destruct IN as [IN | IN].
- apply block_move. rewrite Forall_forall in MOVES. apply MOVES; auto.
- apply REST; auto.
Qed.

(** [block_cases] proves [forall i, In i l -> block_instr ri i] for a
  list [l] that is given by its elements. *)

Ltac block_cases :=
  let i := fresh "i" in
  let IN := fresh "IN" in
  intros i IN; simpl in IN;
  repeat (destruct IN as [IN | IN]; [subst i | idtac]);
  try contradiction;
  first [ apply block_move; exact I
        | apply block_branch; simpl; tauto
        | apply block_op
        | apply block_load
        | apply block_store
        | apply block_call
        | apply block_tailcall
        | apply block_builtin
        | apply block_cond
        | apply block_jumptable
        | apply block_return ].

(** The block of an operation.  [Spillalloc.transf_instr] has one
  case for a move and one case for the other operations. *)

Lemma transf_instr_op_instrs:
  forall env nb sig op args res s i,
  In i (transf_instr env nb sig (Iop op args res s)) ->
  block_instr (Iop op args res s) i.
Proof.
  intros env nb sig op args res s.
  assert (G: forall i,
             In i (let (cargs, cres) := mregs_for_operation op in
                   let excl := somes cargs ++ somes (cres :: nil) in
                   let ml := scratch_regs (map env args) cargs excl in
                   let mres :=
                     match cres with
                     | Some m => m
                     | None =>
                         if two_address_op op then hd AX (regs_of ml)
                         else first_of_class (env res) (remove_regs excl int_scratch)
                                                       (remove_regs excl float_scratch)
                     end in
                   reloads nb args ml
                   ++ Lop op (regs_of ml) mres :: spill nb mres res :: Lbranch s :: nil) ->
             block_instr (Iop op args res s) i).
  { destruct (mregs_for_operation op) as [cargs cres]. cbv zeta.
    apply moves_then. apply reloads_moves. block_cases. }
  destruct op; try exact G.
  destruct args as [ | a [ | b args]]; try exact G.
  block_cases.
Qed.

(** The block of an instruction. *)

Lemma transf_instr_instrs:
  forall env nb sig ri i,
  In i (transf_instr env nb sig ri) -> block_instr ri i.
Proof.
  intros env nb sig ri.
  destruct ri as [s | op args res s | chunk addr args dst s | chunk addr args src s
                 | sg ros args res s | sg ros args | ef args res s
                 | cond args s1 s2 | arg tbl | optarg].
- (* Inop *)
  block_cases.
- (* Iop *)
  apply transf_instr_op_instrs.
- (* Iload *)
  unfold transf_instr. apply moves_then. apply reloads_moves. block_cases.
- (* Istore *)
  unfold transf_instr. apply moves_then. apply reloads_moves. block_cases.
- (* Icall *)
  unfold transf_instr. destruct ros as [r | id]; unfold callee_of;
  (apply moves_then; [apply arg_moves_moves | block_cases]).
- (* Itailcall *)
  unfold transf_instr. destruct ros as [r | id]; unfold callee_of;
  (apply moves_then; [apply arg_moves_moves | block_cases]).
- (* Ibuiltin *)
  unfold transf_instr, transf_builtin.
  destruct (mregs_for_builtin ef) as [cargs cres].
  destruct res; (apply moves_then; [apply reloads_moves | block_cases]).
- (* Icond *)
  unfold transf_instr. apply moves_then. apply reloads_moves. block_cases.
- (* Ijumptable *)
  block_cases.
- (* Ireturn *)
  destruct optarg; block_cases.
Qed.

(** The entry block: the moves of the parameters, then a branch to the
  entry point of [f]. *)

Lemma entry_block_instrs:
  forall nb params locs s i,
  In i (param_moves nb params locs ++ Lbranch s :: nil) ->
  slot_move i \/ i = Lbranch s.
Proof.
  intros nb params locs s i IN. apply in_app_or in IN. destruct IN as [IN | IN].
- left. generalize (param_moves_moves nb params locs). rewrite Forall_forall.
  intros MOVES. apply MOVES; auto.
- right. destruct IN as [E | []]. auto.
Qed.

(** * What an instruction of a block branches to and names *)

(** The nodes that an instruction of the block of [ri] branches to
  are successors of [ri]. *)

Lemma block_instr_targets:
  forall ri i s,
  block_instr ri i -> In s (Tunnelingcomplete.instr_targets i) ->
  In s (successors_instr ri).
Proof.
  intros ri i s B IN. inv B; simpl in IN; try contradiction.
- destruct i; simpl in H; try contradiction; simpl in IN; contradiction.
- destruct IN as [E | []]. subst s0. auto.
- exact IN.
- exact IN.
Qed.

(** A debug variable that the image in Linear of an instruction of
  the block of [ri] names is one that [ri] names. *)

Lemma block_instr_debug_var:
  forall ri i v,
  block_instr ri i ->
  In v (CleanupLabelscomplete.debug_setvar_ident (Tunnelingcomplete.linear_of_ltl_instr i)) ->
  In v (RTLlimits.debug_setvar_ident ri).
Proof.
  intros ri i v B IN. inv B; simpl in IN; try contradiction.
- destruct i; simpl in H; try contradiction; simpl in IN; contradiction.
- exact IN.
Qed.

(** The instructions of a block up to its first terminator are
  instructions of the block. *)

Lemma block_body_incl:
  forall b i, In i (Tunnelingcomplete.block_body b) -> In i b.
Proof.
  induction b as [ | a b IH]; simpl; intros i IN.
- auto.
- destruct (Tunnelingcomplete.is_terminator a); simpl in IN.
  + destruct IN as [E | []]. auto.
  + destruct IN as [E | IN]; auto.
Qed.

(** * The debug variables of the function *)

(** The image in Linear of the LTL function has at most as many debug
  variables as [f]. *)

Theorem spillalloc_debug_vars:
  forall f env,
  CleanupLabelscomplete.debug_var_count
    (Tunnelingcomplete.ltl_as_linear (fst (Spillalloc.transf_function f env)))
  <= RTLlimits.debug_var_count f.
Proof.
  intros f env.
  unfold CleanupLabelscomplete.debug_var_count, RTLlimits.debug_var_count.
  set (tf := fst (Spillalloc.transf_function f env)).
  set (l := flat_map CleanupLabelscomplete.debug_setvar_ident
                     (Linear.fn_code (Tunnelingcomplete.ltl_as_linear tf))).
  set (s := RTLlimits.debug_vars (RTL.fn_code f)).
  assert (INCL: incl (nodup peq l) (map fst (PTree.elements s))).
  { intros v IN. apply nodup_In in IN. unfold l in IN.
    apply in_flat_map in IN. destruct IN as (li & INL & INV).
    cbn [Linear.fn_code Tunnelingcomplete.ltl_as_linear] in INL.
    apply in_flat_map in INL. destruct INL as ([pc b] & INB & INL).
    cbn [snd] in INL. apply in_map_iff in INL. destruct INL as (i & E & INI). subst li.
    apply PTree.elements_complete in INB. apply block_body_incl in INI.
    assert (SET: s!v = Some tt).
    { destruct (transf_function_code_inv f env pc b INB) as [(E1 & E2) | (ri & GET & E2)];
      subst b.
      - apply entry_block_instrs in INI. destruct INI as [M | E].
        + destruct i; simpl in M; try contradiction; simpl in INV; contradiction.
        + subst i. simpl in INV. contradiction.
      - apply RTLlimitscomplete_support.debug_vars_charact. exists pc, ri. split. exact GET.
        apply block_instr_debug_var with i; auto.
        apply transf_instr_instrs with env (number_regs (regs_of_function f)) (RTL.fn_sig f).
        exact INI. }
    change v with (fst (v, tt)). apply in_map. apply PTree.elements_correct. exact SET. }
  assert (LEN: (length (nodup peq l) <= length (map fst (PTree.elements s)))%nat).
  { apply NoDup_incl_length. apply NoDup_nodup. exact INCL. }
  rewrite map_length in LEN. rewrite !list_length_z_nat. lia.
Qed.
