(** Completeness of the pass [Deadcode]: the pass succeeds on every
  well-formed program, and the image of a well-formed program is well
  formed.

  The pass succeeds on every program ([transf_program_succeeds]).  It
  rewrites the instruction of a node according to the needs that the
  analysis gives for this node, and the image of the instruction is
  related to it by [transf_instr_rel] ([transf_instr_shape]).  Each
  clause of the predicate of RTL holds of the image of a program
  because it holds of the program:
  - the typing environment of a function types its image: under the
    typing invariant of the analysis ([Deadcodecomplete_typing]), it
    types the image of every instruction ([transf_instr_rel_wt]);
  - the image of a well-formed instruction is well formed
    ([transf_instr_rel_wf]), and the size of the stack block is
    unchanged;
  - the identifiers that the image of an instruction names are named
    by the instruction, and an image that is a call or a tail call is
    the instruction itself ([transf_instr_rel_globals],
    [transf_instr_rel_calls_usable]); every identifier that is usable
    in the program is usable in its image;
  - the image has the names, the public identifiers, the entry point
    and the variables of the program, by the lemmas of
    [Completeness_transform]. *)

Require Import Coqlib Maps Errors Integers AST Linking.
Require Import Op Registers RTL RTLtyping.
Require Import ValueDomain ValueAnalysis NeedDomain NeedOp Deadcode.
Require Import Completeness Completeness_transform.
Require Import Tailcallcomplete.
Require Tailcallcomplete_program Deadcodecomplete.
Require Import Deadcodecomplete_support Deadcodecomplete_typing.

(** * The image of an instruction *)

(** ** Typing *)

(** The result of an operation that the pass replaces by a move has
  the type of the first argument of the operation. *)

Lemma operation_is_redundant_wt:
  forall f env op arg args res s nv,
  operation_is_redundant op nv = true ->
  wt_instr f env (Iop op (arg :: args) res s) ->
  env res = env arg.
Proof.
  intros f env op arg args res s nv RED WT.
  destruct (operation_is_redundant_type _ _ RED) as [ty TY].
  inv WT.
- (* a move, of which [operation_is_redundant] does not hold *)
  simpl in RED. discriminate.
- (* another operation *)
  match goal with
  | [ ARGS: map env (arg :: args) = fst (type_of_operation op),
      RES: env res = snd (type_of_operation op) |- _ ] =>
      rewrite TY in ARGS, RES; simpl in ARGS, RES; inv ARGS; congruence
  end.
Qed.

(** The typing environment [env] of a function [f] types the image of
  an instruction of [f] in a function [tf] that has the signature and
  the nodes of [f], when the needs after the instruction respect the
  types of [env]. *)

Lemma transf_instr_rel_wt:
  forall f tf env ne i i',
  fn_sig tf = fn_sig f ->
  (forall s, valid_successor f s -> valid_successor tf s) ->
  need_respects_type env ne ->
  transf_instr_rel ne i i' ->
  wt_instr f env i ->
  wt_instr tf env i'.
Proof.
  intros f tf env ne i i' SIG VS NRT REL WT.
  assert (SUCC: forall s, In s (successors_instr i) -> valid_successor tf s).
  { intros s IN. apply VS. apply wt_instr_successors with env i; auto. }
  destruct REL as [i | i s IN | op args res s m N | chunk addr args dst s m N
                  | op arg args res s RED].
- (* the instruction itself *)
  apply Tailcallcomplete_program.wt_instr_transfer with f; auto.
- (* [Inop] *)
  apply wt_Inop. apply SUCC; exact IN.
- (* [Ointconst Int.zero] in place of an operation *)
  apply wt_Iop.
  + discriminate.
  + reflexivity.
  + simpl. apply NRT with m; exact N.
  + apply SUCC. simpl; auto.
- (* [Ointconst Int.zero] in place of a load *)
  apply wt_Iop.
  + discriminate.
  + reflexivity.
  + simpl. apply NRT with m; exact N.
  + apply SUCC. simpl; auto.
- (* a move *)
  apply wt_Iopmove.
  + apply operation_is_redundant_wt with f op args s (nreg ne res); auto.
  + apply SUCC. simpl; auto.
Qed.

(** ** The clause on instructions *)

(** The image of a well-formed instruction is well formed. *)

Lemma transf_instr_rel_wf:
  forall ne i i', transf_instr_rel ne i i' -> wf_instr i -> wf_instr i'.
Proof.
  intros ne i i' REL. destruct REL; simpl; auto.
Qed.

(** ** References to global definitions *)

(** The identifiers that the image of an instruction names are named
  by the instruction.  An image that is a call or a tail call is the
  instruction itself, so the function that the image calls is usable
  when the function that the instruction calls is usable. *)

Lemma transf_instr_rel_globals:
  forall ne i i' id,
  transf_instr_rel ne i i' -> In id (instr_globals i') -> In id (instr_globals i).
Proof.
  intros ne i i' id REL. destruct REL; simpl; intros IN; auto; contradiction.
Qed.

Lemma transf_instr_rel_calls_usable:
  forall (p: program) ne i i',
  transf_instr_rel ne i i' -> instr_calls_usable p i -> instr_calls_usable p i'.
Proof.
  intros p ne i i' REL. destruct REL; simpl; auto.
Qed.

(** * The image of a function *)

Section FUNCTION.

Variable p: program.
Variable f tf: function.

Hypothesis TF: transf_function (prog_defmap p) (romem_for p) f = OK tf.

(** The instruction of a node of [tf] is related to the instruction of
  this node in [f], for the needs that the analysis of [f] gives at
  this node. *)

Lemma transf_function_code_rel:
  forall pc i',
  (fn_code tf)!pc = Some i' ->
  exists i,
     (fn_code f)!pc = Some i
  /\ transf_instr_rel
       (fst (analyze f (prog_defmap p) (ValueAnalysis.analyze (romem_for p) f))!!pc) i i'.
Proof.
  intros pc i' CODE'.
  destruct (transf_function_code _ _ _ _ _ _ TF CODE') as (i & CODE & EI). subst i'.
  exists i; split. exact CODE. apply transf_instr_shape.
Qed.

(** The typing environment of [f] types [tf]. *)

Lemma transf_function_wt:
  forall env, wt_function f env -> wt_function tf env.
Proof.
  intros env WT.
  destruct (transf_function_fields _ _ _ _ TF) as (SIG & PARAMS & STK & ENTRY).
  assert (VS: forall s, valid_successor f s -> valid_successor tf s).
  { intros s. apply transf_function_valid_successor with (prog_defmap p) (romem_for p).
    exact TF. }
  constructor.
- rewrite PARAMS, SIG. exact (wt_params _ _ WT).
- rewrite PARAMS. exact (wt_norepet _ _ WT).
- intros pc i' CODE'.
  destruct (transf_function_code_rel pc i' CODE') as (i & CODE & REL).
  apply transf_instr_rel_wt with (2 := VS) (4 := REL).
  + exact SIG.
  + apply analyze_respects_type. exact WT.
  + exact (wt_instrs _ _ WT pc i CODE).
- rewrite ENTRY. apply VS. exact (wt_entrypoint _ _ WT).
Qed.

(** The image of a well-formed function is well formed. *)

Lemma transf_function_wf:
  wf_function f -> wf_function tf.
Proof.
  intros WF.
  destruct (transf_function_fields _ _ _ _ TF) as (SIG & PARAMS & STK & ENTRY).
  constructor.
- (* typing *)
  destruct (wf_typing _ WF) as [env WT]. exists env. apply transf_function_wt; exact WT.
- (* instructions *)
  intros pc i' CODE'.
  destruct (transf_function_code_rel pc i' CODE') as (i & CODE & REL).
  apply transf_instr_rel_wf with (1 := REL). exact (wf_instrs _ WF pc i CODE).
- (* stack size *)
  rewrite STK. exact (wf_stacksize _ WF).
Qed.

(** The image of a function names identifiers that are usable in the
  program, and calls functions that are usable in the program. *)

Lemma transf_function_references:
  references_usable p f -> references_usable p tf.
Proof.
  intros RU pc i' CODE'.
  destruct (transf_function_code_rel pc i' CODE') as (i & CODE & REL).
  destruct (RU pc i CODE) as [G C].
  split.
- intros id IN. apply G. apply transf_instr_rel_globals with (1 := REL). exact IN.
- apply transf_instr_rel_calls_usable with (1 := REL). exact C.
Qed.

End FUNCTION.

(** * The image of a program *)

(** The image of a well-formed program is well formed. *)

Theorem transf_program_wf:
  forall p tp,
  transf_program p = OK tp ->
  wf_program p -> wf_program tp.
Proof.
  intros p tp TR (WFF & PUB & INIT & CNT).
  assert (REL := transf_program_rel p tp TR).
  split; [ | split; [ | split]].
- intros id tf IN.
  destruct (program_rel_internal_inv REL _ _ IN) as (f & INF & TF).
  destruct (WFF _ _ INF) as [WF RU]. split.
  + exact (transf_function_wf p f tf TF WF).
  + intros pc i CODE.
    destruct (transf_function_references p f tf TF RU pc i CODE) as [G C]. split.
    * intros id' IN'. apply (program_rel_global_usable REL). apply G; exact IN'.
    * apply Tailcallcomplete_program.instr_calls_usable_transfer with p.
      intros id' sg. apply (program_rel_call_usable REL).
      exact C.
- exact (program_rel_public_defined REL PUB).
- exact (program_rel_init_refs_ok REL INIT).
- exact (program_rel_defs_count_bounded REL CNT).
Qed.

(** The statement of [Deadcodecomplete]. *)

Theorem transf_program_complete_proved: Deadcodecomplete.transf_program_complete.
Proof.
  intros p WF. destruct (transf_program_succeeds p) as [tp TR].
  exists tp. split. exact TR. exact (transf_program_wf p tp TR WF).
Qed.
