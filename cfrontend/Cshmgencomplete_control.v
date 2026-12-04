(** Completeness of the pass [Cshmgen]: the control flow of a
  translated function.

  The clauses of [Cminorgencomplete.wf_function] on the exits, the
  returned values, the labels and the keys of the switches of a
  function follow from the same clauses of [Cshmgencomplete.wf_function]
  on its source: a [break] or a [continue] that has a target becomes an
  exit to a block that the translation of the enclosing loop or switch
  opens; a function whose result type has no Cminor type returns no
  value; labels, [goto] statements and the keys of the switches are
  copied. *)

Require Import Coqlib Errors Maps Integers.
Require Import AST Linking Builtins.
Require Import Ctypes Cop Clight Cminor Csharpminor.
Require Import Cshmgen.
Require Import Completeness.
Require Import Cshmgencomplete Cminorgencomplete.
Require Import Cshmgencomplete_support.

(** * Exits *)

(** A statement translated with the exit numbers [nbrk] and [ncnt]
  inside [k] blocks has its exits inside these blocks if a [break]
  with a target has [nbrk < k] and a [continue] with a target has
  [ncnt < k]. *)

Lemma tr_stmt_exits:
  forall ce rt,
     (forall nbrk ncnt s ts, tr_stmt ce rt nbrk ncnt s ts ->
        forall brk cnt k, exits_ok brk cnt s ->
        (brk = true -> (nbrk < k)%nat) -> (cnt = true -> (ncnt < k)%nat) ->
        exits_below k ts)
  /\ (forall nbrk ncnt sl tsl, tr_lbl_stmt ce rt nbrk ncnt sl tsl ->
        forall brk cnt k, exits_ok_ls brk cnt sl ->
        (brk = true -> (nbrk < k)%nat) -> (cnt = true -> (ncnt < k)%nat) ->
        exits_below_ls k tsl).
Proof.
  intros ce rt. apply (tr_stmt_lbl_stmt_ind ce rt); simpl; intros; auto.
  - (* Scall *)
    apply make_funcall_cases; simpl; auto.
  - (* Ssequence *)
    destruct H3; split; eauto.
  - (* Sifthenelse *)
    destruct H4; split; eauto.
  - (* Sloop *)
    destruct H3 as [E1 E2]. split.
    + eapply H0; eauto; intros; lia.
    + eapply H2; eauto; intros. lia. generalize (H5 H3). lia.
  - (* Sswitch *)
    eapply H1; eauto; intros. lia. generalize (H5 H6). lia.
  - (* Slabel *)
    eauto.
  - (* LScons *)
    destruct H3; split; eauto.
Qed.

(** * Labels *)

Lemma tr_stmt_labels:
  forall ce rt,
     (forall nbrk ncnt s ts, tr_stmt ce rt nbrk ncnt s ts ->
        labels_of ts = Cshmgencomplete.labels_of s
        /\ gotos_of ts = Cshmgencomplete.gotos_of s)
  /\ (forall nbrk ncnt sl tsl, tr_lbl_stmt ce rt nbrk ncnt sl tsl ->
        labels_of_ls tsl = Cshmgencomplete.labels_of_ls sl
        /\ gotos_of_ls tsl = Cshmgencomplete.gotos_of_ls sl).
Proof.
  intros ce rt. apply (tr_stmt_lbl_stmt_ind ce rt); simpl; intros; auto;
  try (apply make_funcall_cases; simpl; auto; fail);
  repeat match goal with H: _ /\ _ |- _ => destruct H end;
  split; first [congruence | f_equal; assumption].
Qed.

(** * Keys of the switches *)

Lemma tr_lbl_stmt_keys:
  forall ce rt nbrk ncnt sl tsl, tr_lbl_stmt ce rt nbrk ncnt sl tsl ->
  forall m, Cshmgencomplete.keys_in_range m sl -> keys_in_range m tsl.
Proof.
  induction 1; simpl; intros; auto. destruct c; intuition auto.
Qed.

Lemma tr_stmt_switch_keys:
  forall ce rt,
     (forall nbrk ncnt s ts, tr_stmt ce rt nbrk ncnt s ts ->
        Cshmgencomplete.switch_keys_in_range s -> stmt_nodes switch_keys_ok ts)
  /\ (forall nbrk ncnt sl tsl, tr_lbl_stmt ce rt nbrk ncnt sl tsl ->
        switch_keys_in_range_ls sl -> lbl_stmt_nodes switch_keys_ok tsl).
Proof.
  intros ce rt. apply (tr_stmt_lbl_stmt_ind ce rt); simpl; intros; auto.
  - (* Scall *)
    apply make_funcall_cases; simpl; auto.
  - (* Ssequence *)
    intuition auto.
  - (* Sifthenelse *)
    intuition auto.
  - (* Sloop *)
    intuition auto.
  - (* Sswitch *)
    destruct H3 as [K1 K2]. split; auto. split; auto.
    eapply tr_lbl_stmt_keys; eauto.
    unfold switch_modulus in K1. rewrite H2 in K1. destruct long; auto.
  - (* LScons *)
    intuition auto.
Qed.

(** * Returned values *)

(** A well-typed statement returns no value if the result type of the
  function has no Cminor type. *)

Lemma tr_stmt_returns:
  forall ce te rt, rettype_of_type rt = Xvoid ->
     (forall nbrk ncnt s ts, tr_stmt ce rt nbrk ncnt s ts ->
        Cshmgencomplete.wt_stmt ce te rt s -> stmt_nodes returns_nothing ts)
  /\ (forall nbrk ncnt sl tsl, tr_lbl_stmt ce rt nbrk ncnt sl tsl ->
        wt_lblstmts ce te rt sl -> lbl_stmt_nodes returns_nothing tsl).
Proof.
  intros ce te rt VOID. apply (tr_stmt_lbl_stmt_ind ce rt); simpl; intros; auto;
  try (apply make_funcall_cases; simpl; auto; fail);
  match goal with
  | H: Cshmgencomplete.wt_stmt _ _ _ _ |- _ => inv H
  | H: wt_lblstmts _ _ _ _ |- _ => inv H
  end; try contradiction; intuition auto.
Qed.

(** * The function *)

Theorem transl_function_control:
  forall ce f tf, transl_function ce f = OK tf ->
     (exits_ok false false (Clight.fn_body f) -> exits_below O (fn_body tf))
  /\ (Cshmgencomplete.wt_function ce f -> returns_wf tf)
  /\ (Cshmgencomplete.labels_wf f -> labels_wf tf)
  /\ (Cshmgencomplete.switch_keys_in_range (Clight.fn_body f) ->
      switch_keys_in_range (fn_body tf)).
Proof.
  intros ce f tf TF.
  generalize (transl_function_body _ _ _ TF); intros TR.
  destruct (transl_function_inv _ _ _ TF) as (_ & _ & SG & _ & _).
  split; [| split; [| split]].
  - intros EX. eapply (proj1 (tr_stmt_exits ce (Clight.fn_return f))); eauto; intros; discriminate.
  - intros (te & _ & WT) RES. unfold no_return_value.
    rewrite SG in RES. simpl in RES.
    eapply (proj1 (tr_stmt_returns ce te (Clight.fn_return f) RES)); eauto.
  - unfold Cshmgencomplete.labels_wf, labels_wf.
    destruct (proj1 (tr_stmt_labels ce (Clight.fn_return f)) _ _ _ _ TR) as [L G].
    rewrite L, G. auto.
  - intros K. unfold switch_keys_in_range.
    eapply (proj1 (tr_stmt_switch_keys ce (Clight.fn_return f))); eauto.
Qed.
