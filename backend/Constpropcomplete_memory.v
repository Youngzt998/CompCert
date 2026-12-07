(** Completeness of the pass [Constprop]: the abstract memory.

  This file proves the two invariants of [Constpropcomplete_support]
  for the functions of [ValueDomain] and of [ValueAnalysis] that the
  transfer function of the value analysis applies to the abstract
  memory and to the arguments of a builtin:
  - kinds: [store_typed], [storebytes_typed], [load_typed] (for every
    chunk, [Many32] and [Many64] included), [analyze_call_typed],
    [abuiltin_arg_typed];
  - identifiers: [store_ids], [storebytes_ids], [load_ids],
    [loadbytes_ids], [analyze_call_ids], [abuiltin_arg_ids]. *)

Require Import Coqlib Maps Integers Floats Lattice Kildall.
Require Import AST Linking Values Builtins.
Require Compopts Machregs.
Require Import Op Registers RTL RTLtyping.
Require Import Liveness ValueDomain ValueAOp ValueAnalysis.
Require Import ConstpropOp Constprop.
Require Import Completeness Asmgencomplete Tailcallcomplete.
Require Import Constpropcomplete_support Constpropcomplete_ops.

(** * Kinds *)

(** ** Loads *)

(** A chunk satisfies [wf_chunk] or is one of [Many32] and [Many64]. *)

Lemma chunk_wf_or_many:
  forall chunk, wf_chunk chunk \/ (chunk = Many32 \/ chunk = Many64).
Proof.
  destruct chunk; auto; left; split; congruence.
Qed.

(** A load from a block whose contents have the types of their chunks
  has the type of the chunk of the load, for every chunk. *)

Lemma ablock_load_typed:
  forall chunk ab i,
  ablock_typed ab -> aval_has_type (ablock_load chunk ab i) (type_of_chunk chunk).
Proof.
  intros chunk ab i TY. destruct (chunk_wf_or_many chunk) as [WF | MANY].
- apply ablock_load_type; auto.
- apply aval_has_type_inexact. apply ablock_load_many_inexact; auto.
Qed.

Lemma vnormalize_ifptr_typed:
  forall chunk p, aval_has_type (vnormalize chunk (Ifptr p)) (type_of_chunk chunk).
Proof.
  intros. destruct (chunk_wf_or_many chunk) as [WF | MANY].
- apply vnormalize_type_chunk; auto.
- apply aval_has_type_inexact. apply vnormalize_inexact. reflexivity.
Qed.

Lemma load_typed:
  forall chunk rm am p,
  romem_typed rm -> amem_typed am ->
  aval_has_type (load chunk rm am p) (type_of_chunk chunk).
Proof.
  intros chunk rm am p RT [TS TG]. unfold load, ablock_load_anywhere.
  destruct p; try (apply vnormalize_ifptr_typed).
- destruct (Compopts.va_strict tt); exact Logic.I.
- destruct (rm!id) as [ab | ] eqn:R. apply ablock_load_typed; eauto.
  destruct ((am_glob am)!id) as [ab | ] eqn:G. apply ablock_load_typed; eauto.
  apply vnormalize_ifptr_typed.
- destruct (rm!id) as [ab | ]. apply vnormalize_ifptr_typed.
  destruct ((am_glob am)!id) as [ab | ]; apply vnormalize_ifptr_typed.
- apply ablock_load_typed; auto.
Qed.

Lemma loadv_typed:
  forall chunk rm am a,
  romem_typed rm -> amem_typed am ->
  aval_has_type (loadv chunk rm am a) (type_of_chunk chunk).
Proof.
  intros. unfold loadv. apply load_typed; auto.
Qed.

(** ** Stores *)

(** A store of a value that has the type of the chunk keeps the
  invariant of the memory. *)

Lemma store_typed:
  forall chunk am p av,
  amem_typed am -> aval_has_type av (type_of_chunk chunk) ->
  amem_typed (store chunk am p av).
Proof.
  intros chunk am p av [TS TG] V. unfold store. split; simpl.
- destruct p; auto using ablock_store_typed, ablock_store_anywhere_typed.
- intros id0 ab G. destruct p; eauto;
  try (rewrite PTree.gempty in G; discriminate).
  + rewrite PTree.gsspec in G. destruct (peq id0 id); eauto.
    inv G. apply ablock_store_typed; auto.
    destruct ((am_glob am)!id) as [ab0 | ] eqn:E; eauto. apply ablock_init_typed.
  + rewrite PTree.gsspec in G. destruct (peq id0 id); eauto.
    inv G. apply ablock_store_anywhere_typed.
Qed.

Lemma storev_typed:
  forall chunk am a av,
  amem_typed am -> aval_has_type av (type_of_chunk chunk) ->
  amem_typed (storev chunk am a av).
Proof.
  intros. unfold storev. apply store_typed; auto.
Qed.

(** A store of bytes creates no content. *)

Lemma storebytes_typed:
  forall am dst sz p, amem_typed am -> amem_typed (storebytes am dst sz p).
Proof.
  intros am dst sz p [TS TG]. unfold storebytes. split; simpl.
- destruct dst; auto using ablock_storebytes_typed, ablock_storebytes_anywhere_typed.
- intros id0 ab G. destruct dst; eauto;
  try (rewrite PTree.gempty in G; discriminate).
  + rewrite PTree.gsspec in G. destruct (peq id0 id); eauto.
    inv G. apply ablock_storebytes_typed.
    destruct ((am_glob am)!id) as [ab0 | ] eqn:E; eauto. apply ablock_init_typed.
  + rewrite PTree.gsspec in G. destruct (peq id0 id); eauto.
    inv G. apply ablock_storebytes_anywhere_typed.
Qed.

(** ** Calls *)

(** The result of a call is inexact, and the memory after a call
  satisfies the invariant. *)

Lemma analyze_call_typed:
  forall am aargs,
  amem_typed am ->
  aval_kind (fst (analyze_call am aargs)) = None
  /\ amem_typed (snd (analyze_call am aargs)).
Proof.
  intros am aargs [TS TG]. unfold analyze_call.
  destruct (pincl (am_nonstack am) Nonstack
            && forallb (fun av => vpincl av Nonstack) aargs); simpl; split; auto.
- split; simpl; auto. intros id ab G. rewrite PTree.gempty in G; discriminate.
- apply minit_typed.
Qed.

(** ** Arguments of builtins *)

(** The abstract value of an argument of a builtin has the type of
  the argument. *)

Lemma abuiltin_arg_typed:
  forall env ae am rm a,
  aenv_typed env ae -> amem_typed am -> romem_typed rm ->
  aval_has_type (abuiltin_arg ae am rm a) (type_of_builtin_arg env a).
Proof.
  intros env ae am rm a TE TM RT.
  induction a; simpl.
- apply TE.
- reflexivity.
- reflexivity.
- reflexivity.
- reflexivity.
- apply loadv_typed; auto.
- unfold Tptr; rewrite ptr64_true; reflexivity.
- apply loadv_typed; auto.
- unfold Tptr; rewrite ptr64_true; reflexivity.
- apply longofwords_type.
- unfold Tptr; rewrite ptr64_true. apply addl_type.
Qed.

(** * Identifiers *)

(** ** Loads *)

Lemma ablock_load_ids:
  forall P chunk ab i, ablock_ids P ab -> aval_ids P (ablock_load chunk ab i).
Proof.
  intros P chunk ab i [C S]. unfold ablock_load.
  destruct (ZTree.get i (ab_contents ab)) as [[chunk' av] | ] eqn:G.
- destruct (chunk_compat chunk chunk'); apply vnormalize_ids; simpl; eauto.
- apply vnormalize_ids; simpl; auto.
Qed.

Lemma load_ids:
  forall P chunk rm am p,
  romem_ids P rm -> amem_ids P am -> aval_ids P (load chunk rm am p).
Proof.
  intros P chunk rm am p RI (IS & IG & IN & IT). unfold load, ablock_load_anywhere.
  destruct p; try (apply vnormalize_ids; simpl; auto; fail).
- destruct (Compopts.va_strict tt); exact Logic.I.
- destruct (rm!id) as [ab | ] eqn:R. apply ablock_load_ids; eauto.
  destruct ((am_glob am)!id) as [ab | ] eqn:G. apply ablock_load_ids; eauto.
  apply vnormalize_ids; simpl; auto.
- destruct (rm!id) as [ab | ] eqn:R. apply vnormalize_ids; simpl. apply (RI _ _ R).
  destruct ((am_glob am)!id) as [ab | ] eqn:G; apply vnormalize_ids; simpl; auto.
  apply (IG _ _ G).
- apply ablock_load_ids; auto.
- apply vnormalize_ids; simpl. apply IS.
Qed.

Lemma loadv_ids:
  forall P chunk rm am a,
  romem_ids P rm -> amem_ids P am -> aval_ids P (loadv chunk rm am a).
Proof.
  intros. unfold loadv. apply load_ids; auto.
Qed.

Lemma loadbytes_ids:
  forall P am rm p,
  romem_ids P rm -> amem_ids P am -> aptr_ids P (loadbytes am rm p).
Proof.
  intros P am rm p RI (IS & IG & IN & IT). unfold loadbytes, ablock_loadbytes.
  destruct p; auto.
- destruct (Compopts.va_strict tt); exact Logic.I.
- destruct (rm!id) as [ab | ] eqn:R. apply (RI _ _ R).
  destruct ((am_glob am)!id) as [ab | ] eqn:G; auto. apply (IG _ _ G).
- destruct (rm!id) as [ab | ] eqn:R. apply (RI _ _ R).
  destruct ((am_glob am)!id) as [ab | ] eqn:G; auto. apply (IG _ _ G).
- apply IS.
- apply IS.
Qed.

(** ** Stores *)

Lemma store_ids:
  forall P chunk am p av,
  amem_ids P am -> aval_ids P av -> amem_ids P (store chunk am p av).
Proof.
  intros P chunk am p av (IS & IG & IN & IT) V. unfold store.
  split; [ | split; [ | split]]; simpl.
- destruct p; auto using ablock_store_ids, ablock_store_anywhere_ids.
- intros id0 ab G. destruct p; eauto;
  try (rewrite PTree.gempty in G; discriminate).
  + rewrite PTree.gsspec in G. destruct (peq id0 id); eauto.
    inv G. apply ablock_store_ids; auto.
    destruct ((am_glob am)!id) as [ab0 | ] eqn:E; eauto. apply ablock_init_ids; auto.
  + rewrite PTree.gsspec in G. destruct (peq id0 id); eauto.
    inv G. apply ablock_store_anywhere_ids; auto.
    destruct ((am_glob am)!id) as [ab0 | ] eqn:E; eauto. apply ablock_init_ids; auto.
- destruct p; auto using vplub_ids.
- apply vplub_ids; auto.
Qed.

Lemma storev_ids:
  forall P chunk am a av,
  amem_ids P am -> aval_ids P av -> amem_ids P (storev chunk am a av).
Proof.
  intros. unfold storev. apply store_ids; auto.
Qed.

Lemma storebytes_ids:
  forall P am dst sz p,
  amem_ids P am -> aptr_ids P p -> amem_ids P (storebytes am dst sz p).
Proof.
  intros P am dst sz p (IS & IG & IN & IT) A. unfold storebytes.
  split; [ | split; [ | split]]; simpl.
- destruct dst; auto using ablock_storebytes_ids, ablock_storebytes_anywhere_ids.
- intros id0 ab G. destruct dst; eauto;
  try (rewrite PTree.gempty in G; discriminate).
  + rewrite PTree.gsspec in G. destruct (peq id0 id); eauto.
    inv G. apply ablock_storebytes_ids; auto.
    destruct ((am_glob am)!id) as [ab0 | ] eqn:E; eauto. apply ablock_init_ids; auto.
  + rewrite PTree.gsspec in G. destruct (peq id0 id); eauto.
    inv G. apply ablock_storebytes_anywhere_ids; auto.
    destruct ((am_glob am)!id) as [ab0 | ] eqn:E; eauto. apply ablock_init_ids; auto.
- destruct dst; auto using plub_ids.
- apply plub_ids; auto.
Qed.

(** ** Calls *)

Lemma analyze_call_ids:
  forall P am aargs,
  amem_ids P am ->
  aval_ids P (fst (analyze_call am aargs))
  /\ amem_ids P (snd (analyze_call am aargs)).
Proof.
  intros P am aargs (IS & IG & IN & IT). unfold analyze_call.
  destruct (pincl (am_nonstack am) Nonstack
            && forallb (fun av => vpincl av Nonstack) aargs); simpl; split;
  try exact Logic.I.
- split; [ | split; [ | split]]; simpl; auto.
  + intros id ab G. rewrite PTree.gempty in G; discriminate.
  + apply plub_ids. apply IS. exact Logic.I.
- apply minit_ids. exact Logic.I.
Qed.

(** ** Arguments of builtins *)

(** The identifiers of the abstract value of an argument of a builtin
  are those of the state and those that the argument names. *)

Lemma abuiltin_arg_ids:
  forall P ae am rm a,
  aenv_ids P ae -> amem_ids P am -> romem_ids P rm ->
  (forall id, In id (globals_of_builtin_arg a) -> P id) ->
  aval_ids P (abuiltin_arg ae am rm a).
Proof.
  intros P ae am rm a IE IM RI.
  induction a; simpl; intros HG; try exact Logic.I.
- apply IE.
- apply loadv_ids; auto.
- apply loadv_ids; auto.
- apply HG; auto.
- apply longofwords_ids.
  apply IHa1. intros; apply HG; apply in_or_app; auto.
  apply IHa2. intros; apply HG; apply in_or_app; auto.
- rewrite ptr64_true. apply addl_ids.
  apply IHa1. intros; apply HG; apply in_or_app; auto.
  apply IHa2. intros; apply HG; apply in_or_app; auto.
Qed.

(** The same, for the arguments of a builtin instruction. *)

Lemma abuiltin_args_ids:
  forall P ae am rm args,
  aenv_ids P ae -> amem_ids P am -> romem_ids P rm ->
  (forall id, In id (globals_of_builtin_args args) -> P id) ->
  forall v, In v (map (abuiltin_arg ae am rm) args) -> aval_ids P v.
Proof.
  intros P ae am rm args IE IM RI.
  induction args as [ | a args IH]; simpl; intros HG v IN.
- contradiction.
- destruct IN as [E | IN].
  + subst v. apply abuiltin_arg_ids; auto.
    intros; apply HG; apply in_or_app; auto.
  + apply IH; auto. intros; apply HG; apply in_or_app; auto.
Qed.
