(** Limits of the back end on RTL: the pass [CSE] keeps the limits.

  The pass writes the image of an instruction at the node of this
  instruction ([CSE.transf_instr]), and the image of a function has
  its signature and its parameters.  The image of an instruction is
  the instruction itself, or an [Inop], an operation, a load, a store
  or a conditional branch.  The image of a well-formed program is
  well formed ([CSEcomplete.transf_program_complete]), so an
  instruction of the second kind is well typed: it reads four
  registers at most and has the least weight.  This covers the
  operation, the addressing mode or the condition that the pass
  builds with the arguments of an earlier operation, and the move
  that replaces an operation, a load, a builtin or a call to a known
  runtime function. *)

Require Import Coqlib Maps Errors Integers AST Builtins Op Registers RTL RTLtyping.
Require Import ValueDomain ValueAnalysis CSEdomain CombineOp CSE.
Require Import Completeness_transform.
Require CSEcompleteproof.
Require Import RTLlimits RTLlimitscomplete RTLlimitscomplete_support.

(** * The image of an instruction *)

(** [f'] is the image of the function, in which the image of the
  instruction is well typed. *)

Lemma transf_instr_limits_kept:
  forall f' env dm n i,
  wt_instr f' env (transf_instr dm n i) ->
  instr_limits_kept i (transf_instr dm n i).
Proof.
  intros f' env dm n i. unfold transf_instr.
  destruct i as [s | op args res s | chunk addr args dst s | chunk addr args src s
                | sg ros args res s | sg ros args | ef args res s
                | cond args s1 s2 | arg tbl | optarg];
  try (intros; apply instr_limits_kept_refl).
- (* Iop *)
  destruct (is_trivial_op op).
  { intros; apply instr_limits_kept_refl. }
  destruct (valnum_regs n args) as [n1 vl].
  destruct (find_rhs _ _); [ | destruct (reduce _ _ _ _ _ _)];
  intros WT; apply instr_limits_kept_wt with f' env; auto.
- (* Iload *)
  destruct (valnum_regs n args) as [n1 vl].
  destruct (find_rhs _ _); [ | destruct (reduce _ _ _ _ _ _)];
  intros WT; apply instr_limits_kept_wt with f' env; auto.
- (* Istore *)
  destruct (valnum_regs n args) as [n1 vl].
  destruct (reduce _ _ _ _ _ _);
  intros WT; apply instr_limits_kept_wt with f' env; auto.
- (* Icall *)
  destruct (is_known_runtime_function dm ros);
  try (intros; apply instr_limits_kept_refl).
  destruct (valnum_builtin_args _ _) as [n1 args'].
  destruct (find_rhs _ _); intros WT.
  + apply instr_limits_kept_wt with f' env; auto.
  + apply instr_limits_kept_refl.
- (* Ibuiltin *)
  destruct ef; try (intros; apply instr_limits_kept_refl).
  destruct res; try (intros; apply instr_limits_kept_refl).
  destruct (lookup_builtin_function _ _);
  try (intros; apply instr_limits_kept_refl).
  destruct (valnum_builtin_args _ _) as [n1 args'].
  destruct (find_rhs _ _); intros WT.
  + apply instr_limits_kept_wt with f' env; auto.
  + apply instr_limits_kept_refl.
- (* Icond *)
  destruct (valnum_regs n args) as [n1 vl].
  destruct (combine_cond' cond vl); [ | destruct (reduce _ _ _ _ _ _)];
  intros WT; apply instr_limits_kept_wt with f' env; auto.
Qed.

(** * The image of a function *)

Lemma transf_function_keeps_limits:
  forall B dm rm f tf env,
  transf_function dm rm f = OK tf ->
  wt_function tf env ->
  wf_limits_function B f -> wf_limits_function B tf.
Proof.
  unfold transf_function; intros B dm rm f tf env TF WT LIM.
  destruct (analyze f dm (vanalyze rm f)) as [approxs | ]; inv TF.
  apply wf_limits_function_kept_same_node with f; auto.
  intros pc i' CODE.
  generalize (wt_instrs _ _ WT pc i' CODE); intros WTI.
  simpl in CODE. unfold transf_code in CODE. rewrite PTree.gmap in CODE.
  destruct ((fn_code f)!pc) as [i | ]; inv CODE.
  exists i; split; auto.
  eapply transf_instr_limits_kept; eauto.
Qed.

(** * The statement of [RTLlimitscomplete] *)

Theorem cse_keeps_limits_holds: cse_keeps_limits.
Proof.
  intros B p tp WF LIM TR.
  destruct (CSEcompleteproof.transf_program_complete_holds p WF) as (tp' & TR' & (WFT & _)).
  assert (tp' = tp) by congruence. subst tp'.
  apply wf_limits_program_rel
    with (R := fun f tf => transf_function (prog_defmap p) (romem_for p) f = OK tf)
         (p := p); auto.
- exact (transform_partial_program_rel _ p tp TR).
- intros id f tf IN TIN TF LIMF.
  destruct (WFT id _ TIN) as [[[env WT] _ _] _].
  apply transf_function_keeps_limits with (prog_defmap p) (romem_for p) f env; auto.
Qed.
