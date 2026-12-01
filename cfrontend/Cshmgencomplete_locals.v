(** Completeness of the pass [Cshmgen]: the temporaries, the memory
  chunks and the stack of a translated function.

  The temporaries that a translated function reads or assigns are
  those of its source, the destination of a call included when its
  result is normalized.  Every chunk of a load or of a store comes
  from [access_mode] or from [chunk_for_carrier].  The variables of
  the translated function have the sizes of the types of the
  variables of its source. *)

Require Import Coqlib Errors Maps Integers.
Require Import AST Linking Builtins.
Require Import Ctypes Cop Clight Cminor Csharpminor.
Require Import Cshmgen.
Require Import Completeness.
Require Asmgencomplete.
Require Import Cshmgencomplete Cminorgencomplete.
Require Import Cshmgencomplete_support Cshmgencomplete_exprs.

(** * Chunks of the stores *)

Lemma tr_stmt_store_chunks:
  forall ce rt,
     (forall nbrk ncnt s ts, tr_stmt ce rt nbrk ncnt s ts ->
        stmt_nodes store_chunk_ok ts)
  /\ (forall nbrk ncnt sl tsl, tr_lbl_stmt ce rt nbrk ncnt sl tsl ->
        lbl_stmt_nodes store_chunk_ok tsl).
Proof.
  intros ce rt. apply (tr_stmt_lbl_stmt_ind ce rt); simpl; intros; auto;
  try (intuition auto; fail).
  - (* Sassign, by value *)
    split; auto. eapply access_mode_chunk; eauto.
  - (* Sassign, bit-field *)
    split; auto. apply chunk_for_carrier_ok.
  - (* Scall *)
    apply make_funcall_cases; simpl; auto.
Qed.

(** * Temporaries that the statements assign *)

Ltac temp_hyp :=
  match goal with
  | H: forall id, _ -> temp_declared _ id |- temp_declared _ _ => apply H; simpl; in_app
  end.

Lemma tr_stmt_assigned_temps:
  forall ce rt tf,
     (forall nbrk ncnt s ts, tr_stmt ce rt nbrk ncnt s ts ->
        (forall id, In id (temps_of s) -> temp_declared tf id) ->
        stmt_nodes (temp_assigned_declared tf) ts)
  /\ (forall nbrk ncnt sl tsl, tr_lbl_stmt ce rt nbrk ncnt sl tsl ->
        (forall id, In id (temps_of_ls sl) -> temp_declared tf id) ->
        lbl_stmt_nodes (temp_assigned_declared tf) tsl).
Proof.
  intros ce rt tf. apply (tr_stmt_lbl_stmt_ind ce rt); simpl; intros; auto.
  - (* Scall *)
    apply make_funcall_cases; simpl.
    + split; auto. destruct x; auto. temp_hyp.
    + intros id EQ; subst x. simpl in *.
      assert (temp_declared tf id) by temp_hyp. auto.
  - (* Sbuiltin *)
    split; auto. destruct x; auto. temp_hyp.
  - (* Ssequence *)
    split; auto. split; [apply H0 | apply H2]; intros; temp_hyp.
  - (* Sifthenelse *)
    split; auto. split; [apply H1 | apply H3]; intros; temp_hyp.
  - (* Sloop *)
    assert (stmt_nodes (temp_assigned_declared tf) ts1) by (apply H0; intros; temp_hyp).
    assert (stmt_nodes (temp_assigned_declared tf) ts2) by (apply H2; intros; temp_hyp).
    intuition auto.
  - (* Sswitch *)
    assert (lbl_stmt_nodes (temp_assigned_declared tf) tsl) by (apply H1; intros; temp_hyp).
    intuition auto.
  - (* LScons *)
    split; [apply H0 | apply H2]; intros; temp_hyp.
Qed.

(** * The stack *)

Lemma transl_vars_stack:
  forall ce vars tvars,
  list_forall2 (fun (v: ident * type) (tv: ident * Z) => snd tv = Ctypes.sizeof ce (snd v)) vars tvars ->
  fold_right (fun (v: ident * Z) (n: Z) => Z.max 0 (snd v) + 7 + n) 0 tvars
  = fold_right (fun (v: ident * type) (n: Z) => Ctypes.sizeof ce (snd v) + 7 + n) 0 vars.
Proof.
  induction 1; simpl; auto.
  rewrite IHlist_forall2, H. rewrite Z.max_r; auto.
  generalize (Ctypes.sizeof_pos ce (snd a1)); lia.
Qed.

(** * The function *)

Theorem transl_function_locals:
  forall ce f tf, transl_function ce f = OK tf ->
     (Cshmgencomplete.temps_declared f -> temps_declared tf)
  /\ chunks_wf (fn_body tf)
  /\ (Cshmgencomplete.stack_bounded ce (Clight.fn_vars f) -> stack_bounded tf).
Proof.
  intros ce f tf TF.
  generalize (transl_function_body _ _ _ TF); intros TR.
  destruct (transl_function_inv _ _ _ TF) as (_ & VARS & _ & PARAMS & TEMPS).
  split; [| split].
  - intros TD.
    assert (D: forall id, In id (temps_of (Clight.fn_body f)) -> temp_declared tf id).
    { intros id IN. unfold temp_declared. rewrite PARAMS, TEMPS, <- map_app. apply TD; auto. }
    split.
    + apply transl_function_exprs with (ce := ce) (f := f); simpl; auto.
    + eapply (proj1 (tr_stmt_assigned_temps ce (Clight.fn_return f) tf)); eauto.
  - split.
    + apply transl_function_exprs with (ce := ce) (f := f); simpl; auto.
    + eapply (proj1 (tr_stmt_store_chunks ce (Clight.fn_return f))); eauto.
  - unfold Cshmgencomplete.stack_bounded, stack_bounded. intros B.
    destruct (transl_vars_inv _ _ _ VARS) as [_ SZ].
    rewrite (transl_vars_stack _ _ _ SZ). exact B.
Qed.
