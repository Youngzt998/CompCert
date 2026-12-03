(** Limits of the back end on RTL: the pass [Constprop] keeps the
  limits.

  The pass writes the image of an instruction at the node of this
  instruction ([Constprop.transf_instr]), and the image of a function
  has its signature and its parameters.  The image of an instruction
  is of one of four kinds.
  - The instruction itself.
  - An [Inop], an operation, a load, a store or a conditional branch.
    The image of a well-formed program is well formed
    ([Constpropcomplete.transf_program_complete]), so such an
    instruction is well typed: it reads four registers at most and
    has the least weight.
  - A call or a tail call with the signature and the arguments of the
    instruction.  Where the instruction calls through a register that
    holds the address of a function, the image can name this function,
    and then reads one register less.
  - A builtin with the external function of the instruction, hence
    with its debug variable.  The pass replaces arguments that are
    registers by constants, and it adds constants to the arguments of
    a builtin [EF_debug]: the image reads at most as many registers
    as the instruction. *)

Require Import Coqlib Maps Errors Integers AST Builtins Op Registers RTL RTLtyping.
Require Import ValueDomain ValueAOp ValueAnalysis ConstpropOp Constprop.
Require Import Completeness_transform.
Require Constpropcompleteproof.
Require Import RTLlimits RTLlimitscomplete RTLlimitscomplete_support.

(** * The registers that the arguments of a builtin read *)

Lemma list_length_z_app:
  forall (A: Type) (l1 l2: list A),
  list_length_z (l1 ++ l2) = list_length_z l1 + list_length_z l2.
Proof.
  induction l1 as [ | a l1 IH]; simpl; intros l2.
- reflexivity.
- rewrite !list_length_z_cons, IH. lia.
Qed.

(** The reduction of an argument reads at most as many registers as
  the argument. *)

Lemma builtin_arg_reduction_params:
  forall ae a,
  list_length_z (params_of_builtin_arg (builtin_arg_reduction ae a))
  <= list_length_z (params_of_builtin_arg a).
Proof.
  intros ae. induction a; simpl; try lia.
- (* a register *)
  generalize (list_length_z_pos (x :: nil)); intros P.
  destruct (areg ae x); try lia;
  try (destruct (Compopts.generate_float_constants tt); try lia);
  cbn [params_of_builtin_arg]; change (list_length_z (@nil reg)) with 0; lia.
- (* the two halves of a 64-bit integer *)
  generalize (list_length_z_pos (params_of_builtin_arg a1))
             (list_length_z_pos (params_of_builtin_arg a2)); intros P1 P2.
  rewrite list_length_z_app.
  destruct (builtin_arg_reduction ae a1);
  try (cbn [params_of_builtin_arg] in *; rewrite ?list_length_z_app in *; lia).
  destruct (builtin_arg_reduction ae a2);
  cbn [params_of_builtin_arg] in *; rewrite ?list_length_z_app in *; lia.
- (* the sum of two pointers *)
  rewrite !list_length_z_app. lia.
Qed.

Lemma builtin_args_strength_reduction_params:
  forall ae al cl,
  list_length_z (params_of_builtin_args (builtin_args_strength_reduction ae al cl))
  <= list_length_z (params_of_builtin_args al).
Proof.
  intros ae. induction al as [ | a al IH]; simpl; intros cl.
- lia.
- rewrite !list_length_z_app. generalize (IH (tl cl)).
  unfold builtin_arg_strength_reduction.
  generalize (builtin_arg_reduction_params ae a).
  destruct (builtin_arg_ok (builtin_arg_reduction ae a) (hd OK_default cl)); lia.
Qed.

(** The arguments that the pass writes for a builtin [EF_debug] are
  the arguments of the builtin and constants: they read the same
  registers. *)

Lemma debug_strength_reduction_params:
  forall ae al,
  params_of_builtin_args (debug_strength_reduction ae al) = params_of_builtin_args al.
Proof.
  intros ae. induction al as [ | a al IH]; simpl.
- auto.
- destruct a; simpl; try (rewrite IH; reflexivity).
  destruct (areg ae x); simpl; try (rewrite IH; reflexivity);
  destruct (Compopts.generate_float_constants tt); simpl; rewrite IH; reflexivity.
Qed.

Lemma builtin_strength_reduction_params:
  forall ae ef al,
  list_length_z (params_of_builtin_args (builtin_strength_reduction ae ef al))
  <= list_length_z (params_of_builtin_args al).
Proof.
  intros ae ef al. unfold builtin_strength_reduction.
  destruct ef; try (apply builtin_args_strength_reduction_params).
  rewrite debug_strength_reduction_params. lia.
Qed.

(** * The registers that a call reads *)

(** The pass turns a call through a register that holds the address
  of a function into a call that names this function. *)

Lemma transf_ros_uses:
  forall ae ros (args: list reg),
  list_length_z (match transf_ros ae ros with inl r => r :: args | inr id => args end)
  <= list_length_z (match ros with inl r => r :: args | inr id => args end).
Proof.
  intros ae ros args. unfold transf_ros.
  destruct ros as [r | id]; try lia.
  destruct (areg ae r); try lia.
  destruct p; try lia.
  destruct (Ptrofs.eq ofs Ptrofs.zero); try lia.
  rewrite list_length_z_cons. lia.
Qed.

(** * The image of an instruction *)

(** [f'] is the image of the function, in which the image of the
  instruction is well typed. *)

Lemma transf_instr_limits_kept:
  forall f' env f an rm pc i,
  wt_instr f' env (transf_instr f an rm pc i) ->
  instr_limits_kept i (transf_instr f an rm pc i).
Proof.
  intros f' env f an rm pc i. unfold transf_instr.
  destruct (an!!pc) as [ | ae am].
  { intros; apply instr_limits_kept_refl. }
  destruct i as [s | op args res s | chunk addr args dst s | chunk addr args src s
                | sg ros args res s | sg ros args | ef args res s
                | cond args s1 s2 | arg tbl | optarg];
  cbv zeta.
- (* Inop *)
  intros; apply instr_limits_kept_refl.
- (* Iop *)
  destruct (const_for_result _); [ | destruct (op_strength_reduction _ _ _)];
  intros WT; apply instr_limits_kept_wt with f' env; auto.
- (* Iload *)
  destruct (const_for_result _); [ | destruct (addr_strength_reduction _ _ _)];
  intros WT; apply instr_limits_kept_wt with f' env; auto.
- (* Istore *)
  destruct (addr_strength_reduction _ _ _);
  intros WT; apply instr_limits_kept_wt with f' env; auto.
- (* Icall *)
  intros WT. split; [ | split].
  + generalize (transf_ros_uses ae ros args). unfold instr_weight.
    destruct (transf_ros ae ros); destruct ros; cbn [instr_uses]; lia.
  + apply incl_refl.
  + auto.
- (* Itailcall *)
  intros WT. split; [ | split].
  + generalize (transf_ros_uses ae ros args). unfold instr_weight.
    destruct (transf_ros ae ros); destruct ros; cbn [instr_uses]; lia.
  + apply incl_refl.
  + auto.
- (* Ibuiltin *)
  assert (DFL: instr_limits_kept (Ibuiltin ef args res s)
                 (Ibuiltin ef (builtin_strength_reduction ae ef args) res s)).
  { split; [ | split].
    + generalize (builtin_strength_reduction_params ae ef args).
      unfold instr_weight; cbn [instr_uses]. lia.
    + apply incl_refl.
    + auto. }
  destruct ef; auto. destruct res; auto.
  destruct (lookup_builtin_function _ _); auto.
  destruct (eval_static_builtin_function _ _ _ _ _); auto.
  destruct (const_for_result _); auto.
  intros WT; apply instr_limits_kept_wt with f' env; auto.
- (* Icond *)
  destruct (resolve_branch _) as [b | ];
  [destruct b | destruct (cond_strength_reduction _ _ _)];
  intros WT; apply instr_limits_kept_wt with f' env; auto.
- (* Ijumptable *)
  destruct (areg ae arg); try (intros; apply instr_limits_kept_refl).
  destruct (list_nth_z _ _); intros WT.
  + apply instr_limits_kept_wt with f' env; auto.
  + apply instr_limits_kept_refl.
- (* Ireturn *)
  intros; apply instr_limits_kept_refl.
Qed.

(** * The image of a function *)

Lemma transf_function_keeps_limits:
  forall B rm f env,
  wt_function (transf_function rm f) env ->
  wf_limits_function B f -> wf_limits_function B (transf_function rm f).
Proof.
  intros B rm f env WT LIM.
  apply wf_limits_function_kept_same_node with f; auto.
  intros pc i' CODE.
  generalize (wt_instrs _ _ WT pc i' CODE); intros WTI.
  simpl in CODE. rewrite PTree.gmap in CODE.
  destruct ((fn_code f)!pc) as [i | ]; inv CODE.
  exists i; split; auto.
  apply transf_instr_limits_kept with (transf_function rm f) env; auto.
Qed.

(** * The statement of [RTLlimitscomplete] *)

Theorem constprop_keeps_limits_holds: constprop_keeps_limits.
Proof.
  intros B p tp WF LIM EQ. inv EQ.
  generalize (Constpropcompleteproof.transf_program_complete_holds p WF); intros (WFT & _).
  apply wf_limits_program_rel
    with (R := fun f tf => tf = transf_function (romem_for p) f) (p := p); auto.
- exact (transform_program_rel (transf_function (romem_for p)) p).
- intros id f tf IN TIN E LIMF. subst tf.
  destruct (WFT id _ TIN) as [[[env WT] _ _] _].
  apply transf_function_keeps_limits with env; auto.
Qed.
