(** Completeness of the pass [Renumber]: the image of a well-formed
  program is well formed.

  The pass cannot fail.  It numbers the nodes of a function by a
  traversal from the entry point, moves each numbered node to its
  number, and drops the other nodes.  Each clause of the predicate of
  RTL holds of the image of a program because it holds of the program:
  - the typing environment of a function types its image: an
    instruction and its image differ in their successors alone, and
    the code of the image has a node at its entry point and at every
    successor of its instructions;
  - the clause on the instructions reads no successor, and the size of
    the stack block is unchanged;
  - an instruction and its image name the same identifiers and call
    the same function with the same signature, and every identifier
    that is usable in the program is usable in its image;
  - the image has the names, the public identifiers, the entry point
    and the variables of the program. *)

Require Import Coqlib Maps AST.
Require Import RTL RTLtyping.
Require Import Completeness Tailcallcomplete Renumbercomplete.
Require Import Renumber Renumberproof.
Require Import Renumbercomplete_support.

(** * Typing *)

(** The typing of an instruction reads two things of the function that
  contains it: its signature and the nodes of its code.  The image of
  an instruction of [f] by a numbering [pn] is therefore well typed in
  a function [tf] that has the signature of [f] and a node at the
  image of every successor of the instruction. *)

Lemma wt_instr_renum:
  forall f tf env pn i,
  fn_sig tf = fn_sig f ->
  (forall s, In s (successors_instr i) ->
             valid_successor f s -> valid_successor tf (renum_pc pn s)) ->
  wt_instr f env i -> wt_instr tf env (renum_instr pn i).
Proof.
  intros f tf env pn i SIG VS WT.
  inv WT; simpl in *; try (econstructor; eauto; congruence).
  (* The remaining case is the jump table. *)
  constructor; auto.
- intros s' IN. apply list_in_map_inv in IN. destruct IN as (s & EQ & IN).
  subst s'. auto.
- rewrite list_length_z_map. auto.
Qed.

(** The typing environment of a function types its image. *)

Lemma transf_function_wt:
  forall f env, wt_function f env -> wt_function (transf_function f) env.
Proof.
  intros f env WT. constructor.
- exact (wt_params _ _ WT).
- exact (wt_norepet _ _ WT).
- intros pc' i' A.
  destruct (transf_function_code_inv _ _ _ A) as (pc & i & B & N & EQ).
  subst i'.
  apply wt_instr_renum with f.
  + reflexivity.
  + intros s IN [i1 C]. exists (renum_instr (pnum f) i1).
    apply transf_function_code_successor with pc pc' i; auto.
  + apply (wt_instrs _ _ WT pc i B).
- destruct (wt_entrypoint _ _ WT) as [i A].
  exists (renum_instr (pnum f) i). apply transf_function_code_entrypoint; auto.
Qed.

(** * Instructions *)

(** The clause on the instructions reads no successor. *)

Lemma renum_instr_wf:
  forall pn i, wf_instr i -> wf_instr (renum_instr pn i).
Proof.
  intros pn i. destruct i; simpl; auto.
Qed.

(** Every instruction of the image of a function is well formed when
  every instruction of the function is. *)

Lemma transf_function_wf_instrs:
  forall f,
  (forall pc i, (fn_code f)!pc = Some i -> wf_instr i) ->
  forall pc i, (fn_code (transf_function f))!pc = Some i -> wf_instr i.
Proof.
  intros f WF pc' i' A.
  destruct (transf_function_code_inv _ _ _ A) as (pc & i & B & N & EQ).
  subst i'.
  apply renum_instr_wf. apply WF with pc; auto.
Qed.

(** * References to global definitions *)

(** An instruction and its image name the same identifiers, and call
  the same function with the same signature. *)

Lemma renum_instr_globals:
  forall pn i, instr_globals (renum_instr pn i) = instr_globals i.
Proof.
  intros pn i. destruct i; reflexivity.
Qed.

(** The function that the image of an instruction calls is usable in a
  program [p'] in which every function usable in [p] is usable. *)

Lemma renum_instr_calls_usable:
  forall (p p': program) pn i,
  (forall id sg, call_usable p id sg -> call_usable p' id sg) ->
  instr_calls_usable p i -> instr_calls_usable p' (renum_instr pn i).
Proof.
  intros p p' pn i CU.
  destruct i as [s | op args res s | chunk addr args dst s
                | chunk addr args src s | sig [r | id] args res s
                | sig [r | id] args | ef args res s | cond args s1 s2
                | arg tbl | optarg];
  simpl; auto.
Qed.

(** The image of a function names identifiers that are usable in the
  image of the program. *)

Lemma transf_function_references_usable:
  forall p f,
  references_usable p f ->
  references_usable (transf_program p) (transf_function f).
Proof.
  intros p f RU pc' i' A.
  destruct (transf_function_code_inv _ _ _ A) as (pc & i & B & N & EQ).
  subst i'.
  destruct (RU _ _ B) as [G C].
  split.
- rewrite renum_instr_globals. intros id IN.
  apply transf_program_global_usable; auto.
- apply renum_instr_calls_usable with p; auto.
  apply transf_program_call_usable.
Qed.

(** * The clauses on the global definitions *)

(** The three clauses on the global definitions carry over from a
  program to its image. *)

Lemma transf_program_public_defined:
  forall p, public_defined p -> public_defined (transf_program p).
Proof.
  unfold public_defined; intros p PD id IN.
  apply transf_program_global_defined. apply PD. exact IN.
Qed.

Lemma transf_program_init_refs_ok:
  forall p, init_refs_ok p -> init_refs_ok (transf_program p).
Proof.
  unfold init_refs_ok; intros p IR id v id' ofs IN INIT.
  apply transf_program_global_usable.
  apply IR with id v ofs; auto.
  apply transf_program_var_inv; auto.
Qed.

Lemma transf_program_defs_count_bounded:
  forall p, defs_count_bounded p -> defs_count_bounded (transf_program p).
Proof.
  unfold defs_count_bounded; intros p CNT.
  unfold transf_program, transform_program; simpl.
  rewrite list_length_z_map. exact CNT.
Qed.

(** * The image of a well-formed function and of a well-formed program *)

Lemma transf_function_wf:
  forall f, wf_function f -> wf_function (transf_function f).
Proof.
  intros f WF. constructor.
- destruct (wf_typing _ WF) as [env WT].
  exists env. apply transf_function_wt; auto.
- apply transf_function_wf_instrs. apply (wf_instrs _ WF).
- exact (wf_stacksize _ WF).
Qed.

Theorem transf_program_wf:
  forall p, wf_program p -> wf_program (transf_program p).
Proof.
  intros p (WFF & PUB & INIT & CNT).
  split; [| split; [| split]].
- intros id tf IN.
  destruct (transf_program_internal_inv _ _ _ IN) as (f & INF & EQ). subst tf.
  destruct (WFF _ _ INF) as [WF RU].
  split.
  + apply transf_function_wf; auto.
  + apply transf_function_references_usable; auto.
- apply transf_program_public_defined; auto.
- apply transf_program_init_refs_ok; auto.
- apply transf_program_defs_count_bounded; auto.
Qed.

(** The statement of [Renumbercomplete]. *)

Theorem transf_program_complete_proved:
  Renumbercomplete.transf_program_complete.
Proof.
  exact transf_program_wf.
Qed.
