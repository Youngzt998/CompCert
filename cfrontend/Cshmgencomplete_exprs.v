(** Completeness of the pass [Cshmgen]: the nodes of a translated
  expression.

  Three clauses of [Cminorgencomplete.wf_function] constrain the
  nodes of the expressions of a function body: the temporaries that
  are read ([Evar]), the global identifiers that are named
  ([Eaddrof]) and the chunks of the loads ([Eload]).  This file
  proves them at once, for every predicate [P] on the nodes of an
  expression that holds of every constant, of every operator and of
  every load with a well-formed chunk: [P] holds of every node of the
  translation of an expression or of a statement as soon as it holds
  of [Evar id] for every temporary [id] of the source and of
  [Eaddrof id] for every variable [id] of the source. *)

Require Import Coqlib Errors Maps Integers Floats.
Require Import AST Linking Builtins.
Require Import Ctypes Cop Clight Cminor Csharpminor.
Require Import Cshmgen.
Require Import Completeness.
Require Asmgencomplete.
Require Import Cshmgencomplete Cminorgencomplete.
Require Import Cshmgencomplete_support.

Local Open Scope error_monad_scope.

(** * The variables that a Clight statement names *)

(** [evars_of s] lists the identifiers of the occurrences [Evar] of the
  statement [s], as [Cshmgencomplete.temps_of] lists its temporaries. *)

Fixpoint evars_of_expr (a: Clight.expr) : list ident :=
  match a with
  | Clight.Evar id _ => id :: nil
  | Clight.Ederef a1 _ | Clight.Eaddrof a1 _ | Clight.Eunop _ a1 _
  | Clight.Ecast a1 _ | Clight.Efield a1 _ _ =>
      evars_of_expr a1
  | Clight.Ebinop _ a1 a2 _ => evars_of_expr a1 ++ evars_of_expr a2
  | _ => nil
  end.

Definition evars_of_exprlist (al: list Clight.expr) : list ident :=
  flat_map evars_of_expr al.

Fixpoint evars_of (s: Clight.statement) : list ident :=
  match s with
  | Clight.Sassign a1 a2 => evars_of_expr a1 ++ evars_of_expr a2
  | Clight.Sset _ a => evars_of_expr a
  | Clight.Scall _ a al => evars_of_expr a ++ evars_of_exprlist al
  | Clight.Sbuiltin _ _ _ al => evars_of_exprlist al
  | Clight.Ssequence s1 s2 | Clight.Sloop s1 s2 => evars_of s1 ++ evars_of s2
  | Clight.Sifthenelse a s1 s2 => evars_of_expr a ++ evars_of s1 ++ evars_of s2
  | Clight.Sreturn (Some a) => evars_of_expr a
  | Clight.Sswitch a ls => evars_of_expr a ++ evars_of_ls ls
  | Clight.Slabel _ s1 => evars_of s1
  | _ => nil
  end

with evars_of_ls (ls: Clight.labeled_statements) : list ident :=
  match ls with
  | Clight.LSnil => nil
  | Clight.LScons _ s ls' => evars_of s ++ evars_of_ls ls'
  end.

(** [in_app] proves that an element is in a concatenation of lists
  from the hypothesis that it is in one of them. *)

Ltac in_app :=
  match goal with
  | |- In _ (_ ++ _) => apply in_or_app; first [ left; in_app | right; in_app ]
  | |- _ \/ _ => first [ left; in_app | right; in_app ]
  | |- _ = _ => reflexivity
  | |- In _ _ => assumption
  end.

(** [leaf_hyp] proves [P (Evar id)] or [P (Eaddrof id)] from a
  hypothesis on the identifiers of a list that contains [id]. *)

Ltac leaf_hyp :=
  match goal with
  | H: forall id, _ -> ?P (?c id) |- ?P (?c _) => apply H; simpl; in_app
  end.

Section EXPR_NODES.

Variable P: expr -> Prop.

Hypothesis P_const: forall c, P (Econst c).
Hypothesis P_unop: forall op a, P (Eunop op a).
Hypothesis P_binop: forall op a1 a2, P (Ebinop op a1 a2).
Hypothesis P_load: forall chunk a, Asmgencomplete.wf_chunk chunk -> P (Eload chunk a).

Local Notation N := (expr_nodes P).

(** * The constructors of the pass *)

Remark nodes_const: forall c, N (Econst c).
Proof. intros; simpl; auto. Qed.

Remark nodes_unop: forall op a, N a -> N (Eunop op a).
Proof. intros; simpl; auto. Qed.

Remark nodes_binop: forall op a1 a2, N a1 -> N a2 -> N (Ebinop op a1 a2).
Proof. intros; simpl; auto. Qed.

Remark nodes_load: forall chunk a, Asmgencomplete.wf_chunk chunk -> N a -> N (Eload chunk a).
Proof. intros; simpl; auto. Qed.

Lemma make_cmpu_ne_zero_nodes: forall e, N e -> N (make_cmpu_ne_zero e).
Proof.
  intros. unfold make_cmpu_ne_zero.
  destruct e; try (apply nodes_binop; [assumption | apply nodes_const]).
  destruct b; auto; (apply nodes_binop; [assumption | apply nodes_const]).
Qed.

Lemma make_cast_int_nodes: forall e sz si, N e -> N (make_cast_int e sz si).
Proof.
  intros; unfold make_cast_int; destruct sz, si; auto using make_cmpu_ne_zero_nodes, nodes_unop.
Qed.

(** [nodes] proves that the predicate holds of the nodes of an
  expression built with operators, constants and conversions from
  expressions of whose nodes it holds. *)

Ltac nodes :=
  unfold make_singleoffloat, make_floatofsingle, make_floatofint, make_singleofint,
         make_intoffloat, make_intofsingle, make_longofint, make_floatoflong,
         make_singleoflong, make_longoffloat, make_longofsingle,
         make_intconst, make_longconst, make_floatconst, make_singleconst in *;
  repeat match goal with s: signedness |- _ => destruct s end;
  repeat match goal with
  | |- _ => assumption
  | |- expr_nodes _ (Econst _) => apply nodes_const
  | |- expr_nodes _ (make_cast_int _ _ _) => apply make_cast_int_nodes
  | |- expr_nodes _ (make_cmpu_ne_zero _) => apply make_cmpu_ne_zero_nodes
  | |- expr_nodes _ (Eunop _ _) => apply nodes_unop
  | |- expr_nodes _ (Ebinop _ _ _) => apply nodes_binop
  end.

Lemma make_cast_nodes:
  forall from to e e', make_cast from to e = OK e' -> N e -> N e'.
Proof.
  unfold make_cast; intros. destruct (classify_cast from to); inv H; nodes.
Qed.

Lemma make_boolean_nodes: forall e ty, N e -> N (make_boolean e ty).
Proof.
  unfold make_boolean; intros. destruct (classify_bool ty); nodes.
Qed.

Lemma transl_unop_nodes:
  forall op e ty e', transl_unop op e ty = OK e' -> N e -> N e'.
Proof.
  unfold transl_unop, make_notbool, make_notint, make_neg, make_absfloat; intros.
  destruct op;
  [ destruct (classify_bool ty) | destruct (classify_notint ty)
  | destruct (classify_neg ty) | destruct (classify_neg ty) ]; inv H; nodes.
Qed.

Lemma make_binarith_nodes:
  forall iop iopu fop sop lop lopu e1 ty1 e2 ty2 e',
  make_binarith iop iopu fop sop lop lopu e1 ty1 e2 ty2 = OK e' -> N e1 -> N e2 -> N e'.
Proof.
  unfold make_binarith; intros. cbv zeta in H. monadInv H.
  apply make_cast_nodes in EQ; auto. apply make_cast_nodes in EQ1; auto.
  destruct (classify_binarith ty1 ty2); try destruct s; inv EQ2; nodes.
Qed.

Lemma make_binarith_int_nodes:
  forall iop iopu lop lopu e1 ty1 e2 ty2 e',
  make_binarith_int iop iopu lop lopu e1 ty1 e2 ty2 = OK e' -> N e1 -> N e2 -> N e'.
Proof.
  unfold make_binarith_int; intros. cbv zeta in H. monadInv H.
  apply make_cast_nodes in EQ; auto. apply make_cast_nodes in EQ1; auto.
  destruct (classify_binarith ty1 ty2); try destruct s; inv EQ2; nodes.
Qed.

Lemma make_cmp_nodes:
  forall c e1 ty1 e2 ty2 e',
  make_cmp c e1 ty1 e2 ty2 = OK e' -> N e1 -> N e2 -> N e'.
Proof.
  unfold make_cmp, make_cmp_ptr; intros c e1 ty1 e2 ty2 e' H N1 N2.
  rewrite ptr64_true in H. simpl in H.
  destruct (classify_cmp ty1 ty2);
  try (exact (make_binarith_nodes _ _ _ _ _ _ _ _ _ _ _ H N1 N2));
  inv H; nodes.
Qed.

Lemma transl_binop_nodes:
  forall ce op e1 ty1 e2 ty2 e',
  transl_binop ce op e1 ty1 e2 ty2 = OK e' -> N e1 -> N e2 -> N e'.
Proof.
  intros ce op e1 ty1 e2 ty2 e' H N1 N2.
  destruct op; simpl in H.
  - (* addition *)
    unfold make_add, make_add_ptr_int, make_add_ptr_long in H.
    rewrite ptr64_true in H. simpl in H.
    destruct (classify_add ty1 ty2);
    try (exact (make_binarith_nodes _ _ _ _ _ _ _ _ _ _ _ H N1 N2));
    monadInv H; nodes.
  - (* subtraction *)
    unfold make_sub in H. rewrite ptr64_true in H. simpl in H.
    destruct (classify_sub ty1 ty2);
    try (exact (make_binarith_nodes _ _ _ _ _ _ _ _ _ _ _ H N1 N2));
    monadInv H; nodes.
  - exact (make_binarith_nodes _ _ _ _ _ _ _ _ _ _ _ H N1 N2).
  - exact (make_binarith_nodes _ _ _ _ _ _ _ _ _ _ _ H N1 N2).
  - exact (make_binarith_int_nodes _ _ _ _ _ _ _ _ _ H N1 N2).
  - exact (make_binarith_int_nodes _ _ _ _ _ _ _ _ _ H N1 N2).
  - exact (make_binarith_int_nodes _ _ _ _ _ _ _ _ _ H N1 N2).
  - exact (make_binarith_int_nodes _ _ _ _ _ _ _ _ _ H N1 N2).
  - (* left shift *)
    unfold make_shl in H. destruct (classify_shift ty1 ty2); inv H; nodes.
  - (* right shift *)
    unfold make_shr in H. destruct (classify_shift ty1 ty2); try destruct s; inv H; nodes.
  - exact (make_cmp_nodes _ _ _ _ _ _ H N1 N2).
  - exact (make_cmp_nodes _ _ _ _ _ _ H N1 N2).
  - exact (make_cmp_nodes _ _ _ _ _ _ H N1 N2).
  - exact (make_cmp_nodes _ _ _ _ _ _ H N1 N2).
  - exact (make_cmp_nodes _ _ _ _ _ _ H N1 N2).
  - exact (make_cmp_nodes _ _ _ _ _ _ H N1 N2).
Qed.

Lemma make_field_access_nodes:
  forall ce ty i a a' bf, make_field_access ce ty i a = OK (a', bf) -> N a -> N a'.
Proof.
  intros. destruct (make_field_access_inv _ _ _ _ _ _ H) as (ofs & A & B). subst a'.
  apply nodes_binop; auto. apply nodes_const.
Qed.

Lemma make_load_nodes:
  forall addr ty bf e, make_load addr ty bf = OK e -> N addr -> N e.
Proof.
  unfold make_load; intros. destruct bf.
  - destruct (access_mode ty) eqn:AM; inv H; auto.
    apply nodes_load; auto. eapply access_mode_chunk; eauto.
  - unfold make_extract_bitfield in H.
    destruct (zle 0 pos && zlt 0 width && zle (pos + width) (bitsize_carrier sz)); inv H.
    apply nodes_binop; [ | apply nodes_const].
    apply nodes_binop; [ | apply nodes_const].
    apply nodes_load; auto. apply chunk_for_carrier_ok.
Qed.

Lemma bitfield_store_value_nodes:
  forall sz pos width addr val, N addr -> N val -> N (bitfield_store_value sz pos width addr val).
Proof.
  intros. unfold bitfield_store_value.
  repeat first [ assumption | apply nodes_const | apply nodes_binop ].
  apply nodes_load; auto. apply chunk_for_carrier_ok.
Qed.

Lemma make_normalization_nodes:
  forall ty a, N a -> N (make_normalization ty a).
Proof.
  intros. unfold make_normalization. destruct ty; auto.
  destruct i; auto; destruct s; auto using nodes_unop.
Qed.

(** * Expressions *)

Variable ce: composite_env.

Local Arguments make_load : simpl never.

Lemma transl_expr_lvalue_nodes:
  forall a,
  (forall id, In id (temps_of_expr a) -> P (Evar id)) ->
  (forall id, In id (evars_of_expr a) -> P (Eaddrof id)) ->
     (forall ta, transl_expr ce a = OK ta -> N ta)
  /\ (forall ta bf, transl_lvalue ce a = OK (ta, bf) -> N ta).
Proof.
  induction a; simpl; intros TMP VAR; split; intros; try discriminate.
  - (* Econst_int *) inv H; nodes.
  - (* Econst_float *) inv H; nodes.
  - (* Econst_single *) inv H; nodes.
  - (* Econst_long *) inv H; nodes.
  - (* Evar *)
    eapply make_load_nodes; eauto. simpl; split; auto.
  - (* Evar, l-value *)
    inv H. simpl; split; auto.
  - (* Etempvar *)
    inv H. simpl; split; auto.
  - (* Ederef *)
    monadInv H. eapply make_load_nodes; eauto. eapply (proj1 (IHa TMP VAR)); eauto.
  - (* Ederef, l-value *)
    monadInv H. eapply (proj1 (IHa TMP VAR)); eauto.
  - (* Eaddrof *)
    destruct (transl_lvalue ce a) as [[tb bf] | ] eqn:TL; simpl in H; try discriminate.
    destruct bf; inv H. eapply (proj2 (IHa TMP VAR)); eauto.
  - (* Eunop *)
    monadInv H. eapply transl_unop_nodes; eauto. eapply (proj1 (IHa TMP VAR)); eauto.
  - (* Ebinop *)
    monadInv H. eapply transl_binop_nodes; eauto.
    + eapply (proj1 (IHa1 ltac:(intros; leaf_hyp) ltac:(intros; leaf_hyp))); eauto.
    + eapply (proj1 (IHa2 ltac:(intros; leaf_hyp) ltac:(intros; leaf_hyp))); eauto.
  - (* Ecast *)
    monadInv H. eapply make_cast_nodes; eauto. eapply (proj1 (IHa TMP VAR)); eauto.
  - (* Efield *)
    monadInv H. eapply make_load_nodes; eauto. eapply make_field_access_nodes; eauto.
    eapply (proj1 (IHa TMP VAR)); eauto.
  - (* Efield, l-value *)
    monadInv H. eapply make_field_access_nodes; eauto. eapply (proj1 (IHa TMP VAR)); eauto.
  - (* Esizeof *)
    monadInv H. unfold make_ptrofsconst. destruct Archi.ptr64; nodes.
  - (* Ealignof *)
    monadInv H. unfold make_ptrofsconst. destruct Archi.ptr64; nodes.
Qed.

Lemma transl_expr_nodes:
  forall a ta, transl_expr ce a = OK ta ->
  (forall id, In id (temps_of_expr a) -> P (Evar id)) ->
  (forall id, In id (evars_of_expr a) -> P (Eaddrof id)) ->
  N ta.
Proof.
  intros. eapply (proj1 (transl_expr_lvalue_nodes a H0 H1)); eauto.
Qed.

Lemma transl_lvalue_nodes:
  forall a ta bf, transl_lvalue ce a = OK (ta, bf) ->
  (forall id, In id (temps_of_expr a) -> P (Evar id)) ->
  (forall id, In id (evars_of_expr a) -> P (Eaddrof id)) ->
  N ta.
Proof.
  intros. eapply (proj2 (transl_expr_lvalue_nodes a H0 H1)); eauto.
Qed.

Lemma transl_arglist_nodes:
  forall al tyl tal, transl_arglist ce al tyl = OK tal ->
  (forall id, In id (temps_of_exprlist al) -> P (Evar id)) ->
  (forall id, In id (evars_of_exprlist al) -> P (Eaddrof id)) ->
  Forall N tal.
Proof.
  unfold temps_of_exprlist, evars_of_exprlist.
  induction al; destruct tyl; simpl; intros; try discriminate.
  - inv H; constructor.
  - monadInv H. constructor.
    + eapply make_cast_nodes; eauto. eapply transl_expr_nodes; eauto; intros; leaf_hyp.
    + eapply IHal; eauto; intros; leaf_hyp.
  - monadInv H. constructor.
    + eapply make_cast_nodes; eauto. eapply transl_expr_nodes; eauto; intros; leaf_hyp.
    + eapply IHal; eauto; intros; leaf_hyp.
Qed.

(** * Statements *)

(** [expr_nodes_tac] proves that the predicate holds of the nodes of
  the translation of an expression of the current statement. *)

Ltac expr_nodes_tac :=
  match goal with
  | H: transl_expr _ _ = OK ?ta |- expr_nodes _ ?ta =>
      eapply transl_expr_nodes; [eexact H | intros; leaf_hyp | intros; leaf_hyp]
  | H: transl_lvalue _ _ = OK (?ta, _) |- expr_nodes _ ?ta =>
      eapply transl_lvalue_nodes; [eexact H | intros; leaf_hyp | intros; leaf_hyp]
  | H: make_cast _ _ _ = OK ?ta |- expr_nodes _ ?ta =>
      eapply make_cast_nodes; [eexact H | expr_nodes_tac]
  | H: transl_arglist _ _ _ = OK ?tal |- Forall _ ?tal =>
      eapply transl_arglist_nodes; [eexact H | intros; leaf_hyp | intros; leaf_hyp]
  end.

Lemma tr_stmt_exprs:
  forall rt,
     (forall nbrk ncnt s ts, tr_stmt ce rt nbrk ncnt s ts ->
        (forall id, In id (temps_of s) -> P (Evar id)) ->
        (forall id, In id (evars_of s) -> P (Eaddrof id)) ->
        stmt_exprs N ts)
  /\ (forall nbrk ncnt sl tsl, tr_lbl_stmt ce rt nbrk ncnt sl tsl ->
        (forall id, In id (temps_of_ls sl) -> P (Evar id)) ->
        (forall id, In id (evars_of_ls sl) -> P (Eaddrof id)) ->
        lbl_stmt_exprs N tsl).
Proof.
  intros rt. apply (tr_stmt_lbl_stmt_ind ce rt); simpl; intros; auto.
  - (* Sassign, by value *)
    split; expr_nodes_tac.
  - (* Sassign, by copy *)
    constructor; [ | constructor; [ | constructor]]; expr_nodes_tac.
  - (* Sassign, bit-field *)
    assert (N tb) by expr_nodes_tac. split; auto.
    apply bitfield_store_value_nodes; auto. expr_nodes_tac.
  - (* Sset *)
    expr_nodes_tac.
  - (* Scall *)
    apply make_funcall_cases; simpl.
    + split; expr_nodes_tac.
    + intros id EQ; subst x. split. split; expr_nodes_tac.
      apply make_normalization_nodes. simpl; split; auto. leaf_hyp.
  - (* Sbuiltin *)
    expr_nodes_tac.
  - (* Ssequence *)
    split; [apply H0 | apply H2]; intros; leaf_hyp.
  - (* Sifthenelse *)
    split; [ | split; [apply H1 | apply H3]; intros; leaf_hyp].
    apply make_boolean_nodes. expr_nodes_tac.
  - (* Sloop *)
    split; [apply H0 | apply H2]; intros; leaf_hyp.
  - (* Sreturn *)
    expr_nodes_tac.
  - (* Sswitch *)
    split; [expr_nodes_tac | apply H1; intros; leaf_hyp].
  - (* LScons *)
    split; [apply H0 | apply H2]; intros; leaf_hyp.
Qed.

End EXPR_NODES.

(** The clause on the expressions of the body of a translated
  function. *)

Theorem transl_function_exprs:
  forall (P: expr -> Prop) ce f tf,
  (forall c, P (Econst c)) ->
  (forall op a, P (Eunop op a)) ->
  (forall op a1 a2, P (Ebinop op a1 a2)) ->
  (forall chunk a, Asmgencomplete.wf_chunk chunk -> P (Eload chunk a)) ->
  transl_function ce f = OK tf ->
  (forall id, In id (temps_of (Clight.fn_body f)) -> P (Evar id)) ->
  (forall id, In id (evars_of (Clight.fn_body f)) -> P (Eaddrof id)) ->
  stmt_exprs (expr_nodes P) (fn_body tf).
Proof.
  intros.
  eapply (proj1 (tr_stmt_exprs P H H0 H1 H2 ce (Clight.fn_return f))); eauto.
  apply transl_function_body; auto.
Qed.
