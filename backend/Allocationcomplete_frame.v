(** Completeness of the pass [Allocation]: the stack frame of the
  register allocation computed in Coq.

  This file proves [Allocationcomplete_wellformed.spillalloc_frame_bounded]:
  the stack frame of the LTL function that [Spillalloc.transf_function]
  computes from a well-formed RTL function [f] that is within the
  limits has at most [Ptrofs.max_unsigned] bytes.

  The layout of the frame reads four bounds of the function.
  - The callee-save registers that the function uses.  The target has
    32 machine registers, so their area takes at most 512 bytes,
    whatever the registers and the calling convention.
  - The size of the local area.  A local slot of the function is the
    slot of a pseudo-register.  It ends at most two words after twice
    the length of [Spillalloc.regs_of_function f], which is at most
    the size of [f].
  - The size of the outgoing area.  An outgoing slot of the function
    receives an argument of a call or of a tail call, and the area
    holds the arguments of every call.  The arguments of a signature
    take at most two words each, and a well-typed call has as many
    arguments as its signature, at most the size of [f].
  - The size of the stack data, which is that of [f].

  The frame therefore has at most [16 * function_size f + 600] bytes
  in addition to the stack data of [f], for either value of
  [Archi.win64].  The clause [RTLlimits.wf_size] bounds the size of
  [f], and the clause [wf_stacksize] of the predicate of RTL bounds
  its stack data. *)

Require Import Coqlib Maps AST Integers Iteration Op Registers RTL RTLtyping.
Require Import Machregs Locations Conventions LTL.
Require Linear.
Require Import Bounds Stacklayout.
Require Import Completeness_transform.
Require Tailcallcomplete.
Require Import Tunnelingcomplete.
Require Import RTLlimits RTLlimitscomplete_bounds.
Require Import Linearizecomplete_frame.
Require Import Spillalloc.
Require Import Allocationcomplete_wellformed.
Require Import Allocationcomplete_blockinstrs Allocationcomplete_spillcode.

(** * The size of a frame, from the bounds of the function *)

(** The area of the callee-save registers of a list takes at most 16
  bytes for each register: a register takes 8 bytes, at an offset
  that is aligned to 8 bytes. *)

Lemma size_callee_save_area_rec_le:
  forall l ofs, size_callee_save_area_rec l ofs <= ofs + 16 * list_length_z l.
Proof.
  induction l as [ | r l IH]; intros ofs; cbn [size_callee_save_area_rec].
- generalize (list_length_z_pos (@nil mreg)). lia.
- rewrite list_length_z_cons.
  assert (SZ: AST.typesize (mreg_type r) = 8) by (destruct r; reflexivity).
  rewrite SZ.
  assert (POS: 8 > 0) by lia.
  generalize (IH (align ofs 8 + 8)) (align_lt ofs 8 POS). lia.
Qed.

(** A function uses at most 32 callee-save registers: the target has
  32 machine registers, and the list has no repetition. *)

Lemma used_callee_save_count:
  forall b, list_length_z (used_callee_save b) <= 32.
Proof.
  intros b.
  assert (ALL: list_length_z all_mregs = 32) by reflexivity.
  rewrite <- ALL. rewrite ! list_length_z_nat. apply Nat2Z.inj_le.
  apply NoDup_incl_length.
- apply list_norepet_nodup. apply used_callee_save_norepet.
- intros r IN. apply all_mregs_complete.
Qed.

(** The size of the frame of the bounds [b]: the outgoing area, the
  local area and the stack data, and at most 592 bytes for the area
  that Win64 reserves, the back link, the callee-save registers, the
  return address and the alignments. *)

Lemma fe_size_make_env_le:
  forall b,
  fe_size (make_env b)
  <= 4 * bound_outgoing b + 4 * bound_local b + bound_stack_data b + 592.
Proof.
  intros b. unfold make_env. cbv zeta beta iota delta [fe_size].
  change (if Archi.ptr64 then 8 else 4) with 8.
  set (olink := align (fe_ofs_arg + 4 * bound_outgoing b) 8).
  set (ocs := size_callee_save_area b (olink + 8)).
  set (ol := align ocs 8).
  set (ostkdata := align (ol + 4 * bound_local b) 8).
  assert (POS: 8 > 0) by lia.
  assert (ARG: fe_ofs_arg <= 32) by (unfold fe_ofs_arg; destruct Archi.win64; lia).
  assert (A1: olink < fe_ofs_arg + 4 * bound_outgoing b + 8) by (apply align_lt; auto).
  assert (A2: ocs <= olink + 8 + 16 * 32).
  { unfold ocs, size_callee_save_area.
    generalize (size_callee_save_area_rec_le (used_callee_save b) (olink + 8))
               (used_callee_save_count b).
    lia. }
  assert (A3: ol < ocs + 8) by (apply align_lt; auto).
  assert (A4: ostkdata < ol + 4 * bound_local b + 8) by (apply align_lt; auto).
  assert (A5: align (ostkdata + bound_stack_data b) 8 < ostkdata + bound_stack_data b + 8)
    by (apply align_lt; auto).
  lia.
Qed.

(** The sizes of the local and outgoing areas of a Linear function
  are at most [L] and [O] when its instructions name no local slot
  that ends after [L], no outgoing slot that ends after [O], and no
  signature of a call whose arguments take more than [O] words. *)

Lemma function_bounds_le:
  forall F L O,
  0 <= L -> 0 <= O ->
  (forall j, In j (Linear.fn_code F) ->
     max_over_slots_of_instr local_slot j <= L
     /\ max_over_slots_of_instr outgoing_slot j <= O
     /\ outgoing_space j <= O) ->
  bound_local (function_bounds F) <= L /\ bound_outgoing (function_bounds F) <= O.
Proof.
  intros F L O LPOS OPOS INSTRS. split.
- change (max_over_slots_of_funct F local_slot <= L).
  unfold max_over_slots_of_funct, max_over_instrs. apply max_over_list_le; auto.
  intros j IN. destruct (INSTRS j IN) as (A & B & C); auto.
- change (Z.max (max_over_instrs F outgoing_space)
                (max_over_slots_of_funct F outgoing_slot) <= O).
  apply Z.max_lub.
  + unfold max_over_instrs. apply max_over_list_le; auto.
    intros j IN. destruct (INSTRS j IN) as (A & B & C); auto.
  + unfold max_over_slots_of_funct, max_over_instrs. apply max_over_list_le; auto.
    intros j IN. destruct (INSTRS j IN) as (A & B & C); auto.
Qed.

(** * The size of the arguments of a signature *)

(** [size_arguments] is a maximum over the outgoing slots of the
  locations of the arguments. *)

Remark fold_max_outgoing_below:
  forall M l n,
  n <= M ->
  (forall p ofs ty, In p l -> In (S Outgoing ofs ty) (regs_of_rpair p) ->
   ofs + typesize ty <= M) ->
  fold_left max_outgoing_2 l n <= M.
Proof.
  intros M.
  assert (A: forall n l, n <= M ->
             (forall ofs ty, l = S Outgoing ofs ty -> ofs + typesize ty <= M) ->
             max_outgoing_1 n l <= M).
  { intros n l LE B. unfold max_outgoing_1. destruct l as [r | [] ofs ty]; auto.
    apply Z.max_lub; auto. }
  induction l as [ | p l IH]; simpl; intros n LE B.
- exact LE.
- apply IH.
  + destruct p as [l1 | l1 l2]; simpl.
    * apply A; auto. intros ofs ty E. apply B with (One l1); simpl; auto.
    * apply A. apply A; auto.
      intros ofs ty E. apply B with (Twolong l1 l2); simpl; auto.
      intros ofs ty E. apply B with (Twolong l1 l2); simpl; auto.
  + intros p0 ofs ty IN. apply B; auto.
Qed.

(** A slot takes at most two words. *)

Remark typesize_le_2:
  forall ty, typesize ty <= 2.
Proof.
  destruct ty; simpl; lia.
Qed.

(** In the two calling conventions of the target in 64-bit mode, an
  argument that is passed on the stack takes two words after the
  arguments that precede it. *)

Local Opaque list_nth_z.

Remark loc_arguments_elf64_below:
  forall tyl ir fr ofs p o ty,
  In p (loc_arguments_elf64 tyl ir fr ofs) ->
  In (S Outgoing o ty) (regs_of_rpair p) ->
  o + typesize ty <= ofs + 2 * list_length_z tyl.
Proof.
  induction tyl as [ | t tyl IH]; simpl loc_arguments_elf64; intros ir fr ofs p o ty IN INP.
- contradiction.
- rewrite list_length_z_cons. generalize (list_length_z_pos tyl); intros POS.
  destruct t;
  match goal with
  | [ IN: In _ (match ?x with _ => _ end) |- _ ] => destruct x
  end;
  (destruct IN as [E | IN];
   [ subst p; simpl in INP; destruct INP as [E | []]; inv E;
     match goal with
     | [ |- _ + typesize ?t <= _ ] => generalize (typesize_le_2 t); lia
     end
   | generalize (IH _ _ _ _ _ _ IN INP); lia ]).
Qed.

Remark loc_arguments_win64_below:
  forall tyl r ofs p o ty,
  In p (loc_arguments_win64 tyl r ofs) ->
  In (S Outgoing o ty) (regs_of_rpair p) ->
  o + typesize ty <= ofs + 2 * list_length_z tyl.
Proof.
  induction tyl as [ | t tyl IH]; simpl loc_arguments_win64; intros r ofs p o ty IN INP.
- contradiction.
- rewrite list_length_z_cons. generalize (list_length_z_pos tyl); intros POS.
  destruct t;
  match goal with
  | [ IN: In _ (match ?x with _ => _ end) |- _ ] => destruct x
  end;
  (destruct IN as [E | IN];
   [ subst p; simpl in INP; destruct INP as [E | []]; inv E;
     match goal with
     | [ |- _ + typesize ?t <= _ ] => generalize (typesize_le_2 t); lia
     end
   | generalize (IH _ _ _ _ _ IN INP); lia ]).
Qed.

(** The arguments of a signature take at most two words each. *)

Lemma size_arguments_le:
  forall sg, size_arguments sg <= 2 * list_length_z (sig_args sg).
Proof.
  intros sg. unfold size_arguments.
  assert (LEN: list_length_z (proj_sig_args sg) = list_length_z (sig_args sg))
    by (unfold proj_sig_args; apply list_length_z_map).
  apply fold_max_outgoing_below.
- generalize (list_length_z_pos (sig_args sg)). lia.
- intros p ofs ty IN INP. unfold loc_arguments in IN.
  change Archi.ptr64 with true in IN. cbv iota in IN.
  destruct Archi.win64.
  + generalize (loc_arguments_win64_below _ _ _ _ _ _ IN INP). lia.
  + generalize (loc_arguments_elf64_below _ _ _ _ _ _ _ IN INP). lia.
Qed.

(** A location of an argument that is a slot is an outgoing slot,
  within the size of the arguments.  The corresponding location of
  the parameter is an incoming slot. *)

Remark loc_arguments_outgoing:
  forall sg sl ofs ty,
  In (One (S sl ofs ty)) (loc_arguments sg) ->
  sl = Outgoing /\ ofs + typesize ty <= size_arguments sg.
Proof.
  intros sg sl ofs ty IN.
  generalize (loc_arguments_acceptable sg _ IN). simpl.
  destruct sl; try contradiction. intros ACC. split; auto.
  apply loc_arguments_bounded.
  apply in_regs_of_rpairs with (One (S Outgoing ofs ty)); simpl; auto.
Qed.

Remark loc_parameters_incoming:
  forall sg sl ofs ty,
  In (One (S sl ofs ty)) (loc_parameters sg) -> sl = Incoming.
Proof.
  unfold loc_parameters; intros sg sl ofs ty IN.
  apply list_in_map_inv in IN. destruct IN as (p & E & IN).
  generalize (loc_arguments_acceptable sg p IN).
  destruct p as [l | l1 l2]; simpl in E; try discriminate.
  assert (E': parameter_of_argument l = S sl ofs ty) by congruence.
  destruct l as [r | sl' ofs' ty']; simpl in E'. discriminate.
  simpl. intros ACC. destruct sl'; try contradiction. inv E'. auto.
Qed.

(** * The slots of the blocks *)

(** A predicate holds of the elements of two lists joined when it
  holds of the elements of each. *)

Remark Forall_app_intro:
  forall (A: Type) (P: A -> Prop) (l1 l2: list A),
  Forall P l1 -> Forall P l2 -> Forall P (l1 ++ l2).
Proof.
  intros A P l1 l2 F1 F2. apply (proj2 (Forall_app P l1 l2)). split; auto.
Qed.

Section SLOTS.

Variable nb: PTree.t Z.            (**r the numbers of the pseudo-registers *)
Variable L: Z.                     (**r a bound on the local slots *)
Variable O: Z.                     (**r a bound on the outgoing slots *)

(** The slot ends at most at [L] if it is a local slot, and at most at
  [O] if it is an outgoing slot. *)

Definition slot_within (sl: slot) (ofs: Z) (ty: typ) : Prop :=
  match sl with
  | Local => ofs + typesize ty <= L
  | Outgoing => ofs + typesize ty <= O
  | Incoming => True
  end.

(** The slots that the instruction names are within [L] and [O], and
  if it is a call, the arguments of its signature take at most [O]
  words. *)

Definition instr_within (i: instruction) : Prop :=
  match i with
  | Lgetstack sl ofs ty _ => slot_within sl ofs ty
  | Lsetstack _ sl ofs ty => slot_within sl ofs ty
  | Lcall sg _ => size_arguments sg <= O
  | Lbuiltin _ args _ =>
      forall sl ofs ty,
      In (S sl ofs ty) (params_of_builtin_args args) -> slot_within sl ofs ty
  | _ => True
  end.

(** The image in Linear of such an instruction counts at most [L] for
  the local area and at most [O] for the outgoing area. *)

Lemma instr_within_slots:
  forall i sl ofs ty,
  instr_within i ->
  In (sl, ofs, ty) (slots_of_instr (linear_of_ltl_instr i)) ->
  slot_within sl ofs ty.
Proof.
  intros i sl ofs ty OK IN. destruct i; simpl in *; try contradiction.
- destruct IN as [E | []]. inv E. auto.
- destruct IN as [E | []]. inv E. auto.
- apply OK. apply slots_of_locs_charact. auto.
Qed.

Lemma instr_within_linear:
  0 <= L -> 0 <= O ->
  forall i, instr_within i ->
  max_over_slots_of_instr local_slot (linear_of_ltl_instr i) <= L
  /\ max_over_slots_of_instr outgoing_slot (linear_of_ltl_instr i) <= O
  /\ outgoing_space (linear_of_ltl_instr i) <= O.
Proof.
  intros LPOS OPOS i OK.
  assert (SLOT: forall sl ofs ty,
            In (sl, ofs, ty) (slots_of_instr (linear_of_ltl_instr i)) ->
            local_slot (sl, ofs, ty) <= L /\ outgoing_slot (sl, ofs, ty) <= O).
  { intros sl ofs ty IN. generalize (instr_within_slots i sl ofs ty OK IN).
    destruct sl; simpl; lia. }
  split; [ | split].
- unfold max_over_slots_of_instr. apply max_over_list_le; auto.
  intros [[sl ofs] ty] IN. apply SLOT; auto.
- unfold max_over_slots_of_instr. apply max_over_list_le; auto.
  intros [[sl ofs] ty] IN. apply SLOT; auto.
- destruct i; simpl in *; auto.
Qed.

(** The slot of every pseudo-register ends at most at [L]. *)

Hypothesis LOCAL: forall r, slot_ofs nb r + 2 <= L.

Lemma reload_within:
  forall r m, instr_within (reload nb r m).
Proof.
  intros. exact (LOCAL r).
Qed.

Lemma spill_within:
  forall m r, instr_within (spill nb m r).
Proof.
  intros. exact (LOCAL r).
Qed.

Lemma reloads_within:
  forall rl ml, Forall instr_within (reloads nb rl ml).
Proof.
  induction rl as [ | r rl IH]; intros ml; simpl.
- constructor.
- destruct ml as [ | [m | ] ml].
  + constructor.
  + constructor. apply reload_within. apply IH.
  + apply IH.
Qed.

(** The moves of the arguments of a call, for locations whose slots
  are outgoing slots that end at most at [O]. *)

Lemma arg_moves_within:
  forall locs,
  (forall sl ofs ty, In (One (S sl ofs ty)) locs ->
   sl = Outgoing /\ ofs + typesize ty <= O) ->
  forall args, Forall instr_within (arg_moves nb args locs).
Proof.
  intros locs SL args. revert locs SL.
  induction args as [ | a args IH]; intros locs SL; simpl.
- constructor.
- destruct locs as [ | [[m | sl ofs ty] | l1 l2] locs]; try (constructor; fail).
  + constructor. apply reload_within.
    apply IH. intros; apply SL; simpl; auto.
  + destruct (SL sl ofs ty) as (E & B). simpl; auto. subst sl.
    constructor. apply reload_within.
    constructor. exact B.
    apply IH. intros; apply SL; simpl; auto.
Qed.

(** The moves of the parameters, for locations whose slots are
  incoming slots. *)

Lemma param_moves_within:
  forall locs,
  (forall sl ofs ty, In (One (S sl ofs ty)) locs -> sl = Incoming) ->
  forall params, Forall instr_within (param_moves nb params locs).
Proof.
  intros locs SL params. revert locs SL.
  induction params as [ | p params IH]; intros locs SL; simpl.
- constructor.
- destruct locs as [ | [[m | sl ofs ty] | l1 l2] locs]; try (constructor; fail).
  + constructor. apply spill_within.
    apply IH. intros; eapply SL; simpl; eauto.
  + assert (E: sl = Incoming) by (apply SL with ofs ty; simpl; auto). subst sl.
    constructor. exact I.
    constructor. apply spill_within.
    apply IH. intros; eapply SL; simpl; eauto.
Qed.

(** A slot among the arguments of the builtin of a block is the slot
  of a pseudo-register. *)

Lemma subst_leaves_within:
  forall a ml sl ofs ty,
  In (S sl ofs ty) (params_of_builtin_arg (fst (subst_leaves nb a ml))) ->
  slot_within sl ofs ty.
Proof.
  induction a; intros ml sl o ty; simpl; try contradiction.
- (* BA *)
  unfold slot_of. destruct ml as [ | [m | ] ml]; simpl; intros [E | []]; inv E;
  exact (LOCAL x).
- (* BA_splitlong *)
  destruct (subst_leaves nb a1 ml) as [hi' ml1] eqn:E1.
  destruct (subst_leaves nb a2 ml1) as [lo' ml2] eqn:E2.
  simpl. intros IN. apply in_app_or in IN. destruct IN as [IN | IN].
  + apply (IHa1 ml). rewrite E1; auto.
  + apply (IHa2 ml1). rewrite E2; auto.
- (* BA_addptr *)
  destruct (subst_leaves nb a1 ml) as [a1' ml1] eqn:E1.
  destruct (subst_leaves nb a2 ml1) as [a2' ml2] eqn:E2.
  simpl. intros IN. apply in_app_or in IN. destruct IN as [IN | IN].
  + apply (IHa1 ml). rewrite E1; auto.
  + apply (IHa2 ml1). rewrite E2; auto.
Qed.

Lemma subst_leaves_list_within:
  forall al ml sl ofs ty,
  In (S sl ofs ty) (params_of_builtin_args (subst_leaves_list nb al ml)) ->
  slot_within sl ofs ty.
Proof.
  induction al as [ | a al IH]; simpl; intros ml sl ofs ty IN.
- contradiction.
- destruct (subst_leaves nb a ml) as [a' ml'] eqn:E. simpl in IN.
  apply in_app_or in IN. destruct IN as [IN | IN].
  + apply (subst_leaves_within a ml). rewrite E; auto.
  + apply (IH ml'); auto.
Qed.

(** The instructions of a block: [block_within] leaves the
  instructions that are neither a move between a pseudo-register and
  its slot nor an instruction without a slot. *)

Ltac block_within :=
  repeat first
    [ apply Forall_nil
    | apply Forall_app_intro
    | apply Forall_cons
    | apply reloads_within
    | match goal with
      | [ |- instr_within (reload _ _ _) ] => apply reload_within
      | [ |- instr_within (spill _ _ _) ] => apply spill_within
      end
    | exact I ].

Lemma transf_builtin_within:
  forall env ef args res s,
  Forall instr_within (transf_builtin env nb ef args res s).
Proof.
  intros. unfold transf_builtin.
  destruct (mregs_for_builtin ef) as [cargs cres]. cbv zeta.
  destruct res; block_within;
  intros sl ofs ty IN; eapply subst_leaves_list_within; eauto.
Qed.

(** The block of an instruction, when the arguments of the signature
  of a call or of a tail call take at most [O] words. *)

Lemma transf_instr_within:
  forall env fsig i,
  match i with
  | Icall sg _ _ _ _ | Itailcall sg _ _ => size_arguments sg <= O
  | _ => True
  end ->
  Forall instr_within (transf_instr env nb fsig i).
Proof.
  intros env fsig i SG.
  assert (ARGS: forall sg args, size_arguments sg <= O ->
                Forall instr_within (arg_moves nb args (loc_arguments sg))).
  { intros sg args LE. apply arg_moves_within. intros sl ofs ty IN.
    destruct (loc_arguments_outgoing sg sl ofs ty IN) as (A & B). split; auto. lia. }
  destruct i as [s | op args res s | chunk addr args dst s | chunk addr args src s
                 | sg ros args res s | sg ros args | ef args res s
                 | cond args s1 s2 | arg tbl | optarg].
- (* Inop *)
  unfold transf_instr. block_within.
- (* Iop *)
  assert (GEN: forall op' args',
               Forall instr_within
                 (let (cargs, cres) := mregs_for_operation op' in
                  let excl := somes cargs ++ somes (cres :: nil) in
                  let ml := scratch_regs (map env args') cargs excl in
                  let mres :=
                    match cres with
                    | Some m => m
                    | None =>
                        if two_address_op op' then hd AX (regs_of ml)
                        else first_of_class (env res) (remove_regs excl int_scratch)
                                                      (remove_regs excl float_scratch)
                    end in
                  reloads nb args' ml
                  ++ Lop op' (regs_of ml) mres :: spill nb mres res :: Lbranch s :: nil)).
  { intros op' args'. destruct (mregs_for_operation op') as [cargs cres].
    cbv zeta. block_within. }
  destruct op;
  try (match goal with
       | [ |- Forall _ (transf_instr _ _ _ (Iop ?op' ?args' _ _)) ] => exact (GEN op' args')
       end).
  destruct args as [ | a [ | b args]];
  try (match goal with
       | [ |- Forall _ (transf_instr _ _ _ (Iop ?op' ?args' _ _)) ] => exact (GEN op' args')
       end).
  unfold transf_instr; cbv zeta. block_within.
- (* Iload *)
  unfold transf_instr; cbv zeta. block_within.
- (* Istore *)
  unfold transf_instr; cbv zeta. block_within.
- (* Icall *)
  destruct ros as [r | id]; unfold transf_instr, callee_of; cbv beta iota zeta;
  block_within; auto.
- (* Itailcall *)
  destruct ros as [r | id]; unfold transf_instr, callee_of; cbv beta iota zeta;
  block_within; auto.
- (* Ibuiltin *)
  apply transf_builtin_within.
- (* Icond *)
  unfold transf_instr; cbv zeta. block_within.
- (* Ijumptable *)
  unfold transf_instr. block_within.
- (* Ireturn *)
  destruct optarg; unfold transf_instr; block_within.
Qed.

(** The entry block. *)

Lemma entry_block_within:
  forall params sg s,
  Forall instr_within (param_moves nb params (loc_parameters sg) ++ Lbranch s :: nil).
Proof.
  intros. apply Forall_app_intro.
- apply param_moves_within. apply loc_parameters_incoming.
- constructor. exact I. constructor.
Qed.

End SLOTS.

(** * The calls of a well-typed function *)

(** The arguments of the signature of a call or of a tail call of a
  well-typed function take at most twice as many words as the size
  of the function. *)

Lemma call_size_arguments:
  forall f env pc i,
  wt_function f env -> (RTL.fn_code f)!pc = Some i ->
  match i with
  | Icall sg _ _ _ _ | Itailcall sg _ _ => size_arguments sg <= 2 * function_size f
  | _ => True
  end.
Proof.
  intros f env pc i WT CODE.
  generalize (wt_instrs _ _ WT pc i CODE) (instr_uses_function_size f pc i CODE);
  intros WTI USES.
  assert (ARGS: forall sg (args: list reg),
            map env args = proj_sig_args sg ->
            size_arguments sg <= 2 * list_length_z args).
  { intros sg args E. generalize (size_arguments_le sg).
    rewrite <- (list_length_z_map env args), E.
    unfold proj_sig_args. rewrite list_length_z_map. auto. }
  destruct i as [s | op args res s | chunk addr args dst s | chunk addr args src s
                 | sg ros args res s | sg ros args | ef args res s
                 | cond args s1 s2 | arg tbl | optarg]; auto;
  inv WTI;
  match goal with
  | [ H: map env args = proj_sig_args sg |- _ ] => generalize (ARGS sg args H); intros LE
  end;
  destruct ros; simpl in USES; try rewrite list_length_z_cons in USES; lia.
Qed.

(** * The frame of the allocation computed in Coq *)

Theorem spillalloc_frame_bounded_holds:
  spillalloc_frame_bounded.
Proof.
  intros f env WFF LIM WT. unfold frame_bounded.
  set (tf := fst (transf_function f env)).
  set (nb := number_regs (regs_of_function f)).
  set (fs := function_size f).
  assert (FS0: 0 <= fs) by (apply function_size_pos).
  assert (LOCAL: forall r, slot_ofs nb r + 2 <= 2 * fs + 2).
  { intros r. apply (slot_ofs_function_size f r). }
  (* The blocks *)
  assert (BLOCKS: forall pc b, (fn_code tf)!pc = Some b ->
                  Forall (instr_within (2 * fs + 2) (2 * fs)) b).
  { intros pc b CODE.
    destruct (transf_function_code_inv f env pc b CODE) as [(E1 & E2) | (i & CODEI & E)];
    subst b.
    - apply entry_block_within with (nb := nb); auto.
    - apply transf_instr_within with (nb := nb); auto.
      apply (call_size_arguments f env pc i WT CODEI). }
  (* The local and outgoing areas *)
  assert (AREAS: bound_local (function_bounds (ltl_as_linear tf)) <= 2 * fs + 2
              /\ bound_outgoing (function_bounds (ltl_as_linear tf)) <= 2 * fs).
  { apply function_bounds_le; try lia. intros j IN.
    apply in_ltl_as_linear_code in IN. destruct IN as (pc & b & i & CODE & INI & E).
    subst j. apply instr_within_linear; try lia.
    generalize (BLOCKS pc b CODE); intros ALL. rewrite Forall_forall in ALL.
    apply ALL. apply block_body_incl; auto. }
  destruct AREAS as (LOC & OUT).
  (* The frame *)
  generalize (fe_size_make_env_le (function_bounds (ltl_as_linear tf))).
  change (bound_stack_data (function_bounds (ltl_as_linear tf)))
    with (Z.max (RTL.fn_stacksize f) 0).
  generalize (Tailcallcomplete.wf_stacksize f WFF).
  rewrite ptrofs_max_signed_value, ptrofs_max_unsigned_value.
  destruct LIM as [SIZE SIGS].
  unfold wf_size, size_budget, PrimIter.num_iterations in SIZE. fold fs in SIZE.
  generalize (debug_var_count_pos f); intros DV0.
  assert (LE: fs + 1 <= (fs + 1) * (debug_var_count f + 1)) by nia.
  lia.
Qed.
