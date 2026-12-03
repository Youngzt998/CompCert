(** Completeness of the pass [Tailcall]: the image of a well-formed
  program is well formed.

  The pass cannot fail.  Each clause of the predicate of RTL holds of
  the image of a program because it holds of the program:
  - the typing environment of a function types its image: a call that
    becomes a tail call passed the two tests that the typing rule of a
    tail call asks, and every other instruction is unchanged;
  - the clause on the instructions asks nothing of a tail call, and
    the size of the stack block is unchanged;
  - a call and the tail call that replaces it name the same function
    with the same signature, and every identifier that is usable in
    the program is usable in its image;
  - the image has the names, the public identifiers, the entry point
    and the variables of the program. *)

Require Import Coqlib Maps AST.
Require Import RTL RTLtyping Conventions.
Require Import Completeness Tailcallcomplete.
Require Import Tailcall Tailcallproof.
Require Import Tailcallcomplete_support.

(** * Typing *)

(** A node of a function is a node of its image. *)

Lemma transf_function_valid_successor:
  forall f s, valid_successor f s -> valid_successor (transf_function f) s.
Proof.
  intros f s [i A]. destruct (transf_instr_lookup _ _ _ A) as (i' & B & _).
  exists i'; exact B.
Qed.

(** The typing of an instruction reads two things of the function that
  contains it: its signature and the nodes of its code. *)

Lemma wt_instr_transfer:
  forall f tf env i,
  fn_sig tf = fn_sig f ->
  (forall s, valid_successor f s -> valid_successor tf s) ->
  wt_instr f env i -> wt_instr tf env i.
Proof.
  intros f tf env i SIG VS WT. inv WT; econstructor; eauto; congruence.
Qed.

(** The typing environment of a function types its image. *)

Lemma transf_function_wt:
  forall f env, wt_function f env -> wt_function (transf_function f) env.
Proof.
  intros f env WT. constructor.
- rewrite transf_function_params, transf_function_sig. apply (wt_params _ _ WT).
- rewrite transf_function_params. apply (wt_norepet _ _ WT).
- intros pc i' A.
  destruct (transf_function_code _ _ _ A) as (i & B & REL).
  assert (WTI: wt_instr (transf_function f) env i).
  { apply wt_instr_transfer with f.
    apply transf_function_sig.
    apply transf_function_valid_successor.
    apply (wt_instrs _ _ WT pc i B). }
  inv REL; auto.
  inv WTI. constructor; auto.
  + rewrite transf_function_sig; auto.
  + apply tailcall_is_possible_correct; auto.
- rewrite transf_function_entrypoint. apply transf_function_valid_successor.
  apply (wt_entrypoint _ _ WT).
Qed.

(** * Instructions *)

(** Every instruction of the image of a function is well formed when
  every instruction of the function is. *)

Lemma transf_function_wf_instrs:
  forall f,
  (forall pc i, (fn_code f)!pc = Some i -> wf_instr i) ->
  forall pc i, (fn_code (transf_function f))!pc = Some i -> wf_instr i.
Proof.
  intros f WF pc i' A.
  destruct (transf_function_code _ _ _ A) as (i & B & REL).
  inv REL.
- exact I.
- apply WF with pc; auto.
Qed.

(** * References to global definitions *)

(** An instruction and its image name the same identifiers, and call
  the same function with the same signature. *)

Lemma transf_instr_rel_globals:
  forall f i i', transf_instr_rel f i i' -> instr_globals i' = instr_globals i.
Proof.
  destruct 1; reflexivity.
Qed.

Lemma transf_instr_rel_calls_usable:
  forall p f i i',
  transf_instr_rel f i i' -> instr_calls_usable p i -> instr_calls_usable p i'.
Proof.
  destruct 1; simpl; auto.
Qed.

(** The function that an instruction calls stays usable in a program
  [p'] in which every function usable in [p] is usable. *)

Lemma instr_calls_usable_transfer:
  forall (p p': program) i,
  (forall id sg, call_usable p id sg -> call_usable p' id sg) ->
  instr_calls_usable p i -> instr_calls_usable p' i.
Proof.
  intros p p' i CU.
  destruct i as [s | op args res s | chunk addr args dst s | chunk addr args src s
                | sig [r | id] args res s | sig [r | id] args | ef args res s
                | cond args s1 s2 | arg tbl | optarg];
  simpl; auto.
Qed.

(** The image of a function names identifiers that are usable in the
  image of the program. *)

Lemma transf_function_references_usable:
  forall p f,
  references_usable p f ->
  references_usable (transf_program p) (transf_function f).
Proof.
  intros p f RU pc i' A.
  destruct (transf_function_code _ _ _ A) as (i & B & REL).
  destruct (RU _ _ B) as [G C].
  split.
- rewrite (transf_instr_rel_globals _ _ _ REL). intros id IN.
  apply transf_program_global_usable; auto.
- apply instr_calls_usable_transfer with p.
  apply transf_program_call_usable.
  apply transf_instr_rel_calls_usable with f i; auto.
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
- destruct (wf_typing _ WF) as [env WT]. exists env. apply transf_function_wt; auto.
- apply transf_function_wf_instrs. apply (wf_instrs _ WF).
- rewrite stacksize_preserved. apply (wf_stacksize _ WF).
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

(** The statement of [Tailcallcomplete]. *)

Theorem transf_program_complete_proved: transf_program_complete.
Proof.
  exact transf_program_wf.
Qed.
