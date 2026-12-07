(** Completeness of the pass [Constprop]: the image of a well-formed
  program is well formed.

  The pass cannot fail.  It rewrites the instruction of a node
  according to the abstract state that the value analysis gives for
  this node.  Every abstract state of the analysis satisfies the two
  invariants of [Constpropcomplete_support], on kinds and on
  identifiers ([Constpropcomplete_transfer]).  Each clause of the
  predicate of RTL holds of the image of a program because it holds of
  the program:
  - the typing environment of a function types its image: under the
    kind invariant, it types the image of every instruction
    ([Constpropcomplete_typing]);
  - the image of a well-formed instruction is well formed
    ([transf_instr_wf]), and the size of the stack block is unchanged;
  - under the identifier invariant, the image of an instruction names
    identifiers that are usable in the program and calls a function
    that is usable in the program ([Constpropcomplete_ids]), and every
    identifier that is usable in the program is usable in its image;
  - the image has the names, the public identifiers, the entry point
    and the variables of the program, by the lemmas of
    [Completeness_transform]. *)

Require Import Coqlib Maps Integers Lattice Kildall.
Require Import AST Linking.
Require Import Op Registers RTL RTLtyping.
Require Import ValueDomain ValueAOp ValueAnalysis.
Require Import ConstpropOp Constprop.
Require Import Completeness Completeness_transform.
Require Import Asmgencomplete Tailcallcomplete.
Require Tailcallcomplete_program Constpropcomplete.
Require Import Constpropcomplete_support Constpropcomplete_transfer.
Require Import Constpropcomplete_typing Constpropcomplete_ids.

(** * The image of a function *)

(** The typing environment of a function types its image. *)

Lemma transf_function_wt:
  forall rm f env,
  wt_function f env ->
  (forall pc i, (fn_code f)!pc = Some i -> Tailcallcomplete.wf_instr i) ->
  romem_typed rm ->
  wt_function (transf_function rm f) env.
Proof.
  intros rm f env WT WFI RT. constructor.
- exact (wt_params _ _ WT).
- exact (wt_norepet _ _ WT).
- intros pc i' CODE'.
  destruct (transf_function_code _ _ _ _ CODE') as (i & CODE & E). subst i'.
  apply Tailcallcomplete_program.wt_instr_transfer with f.
  + reflexivity.
  + apply transf_function_valid_successor.
  + apply transf_instr_wt; auto.
    * exact (WFI pc i CODE).
    * apply analysis_typed; auto.
- apply transf_function_valid_successor. exact (wt_entrypoint _ _ WT).
Qed.

(** The image of a well-formed function is well formed. *)

Lemma transf_function_wf:
  forall rm f,
  romem_typed rm ->
  Tailcallcomplete.wf_function f ->
  Tailcallcomplete.wf_function (transf_function rm f).
Proof.
  intros rm f RT WF.
  destruct (Tailcallcomplete.wf_typing _ WF) as [env WT]. constructor.
- exists env. apply transf_function_wt; auto. exact (Tailcallcomplete.wf_instrs _ WF).
- intros pc i' CODE'.
  destruct (transf_function_code _ _ _ _ CODE') as (i & CODE & E). subst i'.
  apply transf_instr_wf. exact (Tailcallcomplete.wf_instrs _ WF pc i CODE).
- exact (Tailcallcomplete.wf_stacksize _ WF).
Qed.

(** * The image of a program *)

(** The image of an internal function [f] of a program [p] is
  [transf_function (romem_for p) f]. *)

Lemma transf_program_rel:
  forall p,
  program_rel (fun f tf => tf = transf_function (romem_for p) f) p (transf_program p).
Proof.
  intros p. exact (transform_program_rel (transf_function (romem_for p)) p).
Qed.

(** The image of a function names identifiers that are usable in the
  image of the program. *)

Lemma transf_function_references_usable:
  forall (p: program) f,
  init_refs_ok p ->
  references_usable p f ->
  references_usable (transf_program p) (transf_function (romem_for p) f).
Proof.
  intros p f INIT RU pc i' CODE'.
  destruct (transf_function_code _ _ _ _ CODE') as (i & CODE & E). subst i'.
  destruct (RU pc i CODE) as [G C].
  assert (RI: romem_ids (global_usable p) (romem_for p)).
  { apply romem_for_ids. exact INIT. }
  assert (AN: va_ids (global_usable p) (analyze (romem_for p) f)!!pc).
  { apply analysis_ids; auto.
    intros pc0 i0 CODE0 id IN. exact (proj1 (RU pc0 i0 CODE0) id IN). }
  destruct (transf_instr_ids p f (analyze (romem_for p) f) (romem_for p) pc i AN RI G C)
    as [G' C'].
  assert (REL := transf_program_rel p).
  split.
- intros id IN. apply (program_rel_global_usable REL). apply G'; auto.
- apply Tailcallcomplete_program.instr_calls_usable_transfer with p; auto.
  intros id sg. apply (program_rel_call_usable REL).
Qed.

(** The image of a well-formed program is well formed. *)

Theorem transf_program_wf:
  forall p,
  Tailcallcomplete.wf_program p -> Tailcallcomplete.wf_program (transf_program p).
Proof.
  intros p (WFF & PUB & INIT & CNT).
  assert (REL := transf_program_rel p).
  split; [ | split; [ | split]].
- intros id tf IN.
  destruct (program_rel_internal_inv REL _ _ IN) as (f & INF & E). subst tf.
  destruct (WFF _ _ INF) as [WF RU]. split.
  + apply transf_function_wf; auto. apply romem_for_typed.
  + apply transf_function_references_usable; auto.
- exact (program_rel_public_defined REL PUB).
- exact (program_rel_init_refs_ok REL INIT).
- exact (program_rel_defs_count_bounded REL CNT).
Qed.

(** The statement of [Constpropcomplete]. *)

Theorem transf_program_complete_proved: Constpropcomplete.transf_program_complete.
Proof.
  exact transf_program_wf.
Qed.
