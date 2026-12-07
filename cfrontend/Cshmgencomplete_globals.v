(** Completeness of the pass [Cshmgen]: the global identifiers that a
  translated function names.

  An occurrence [Eaddrof id] in a translated function comes from an
  occurrence [Evar id] of its source, which names a usable global
  identifier when [id] is not a variable of the function.  A call
  whose function expression translates to [Eaddrof id] has, in the
  source, the function expression [Evar id], whose type gives the
  signature of the call, or a function expression that uses [id] in
  the position of a value, which an external function that is
  inlined does not allow. *)

Require Import Coqlib Errors Maps Integers.
Require Import AST Linking Builtins.
Require Import Ctypes Cop Clight Cminor Csharpminor.
Require Import Cshmgen.
Require Import Completeness.
Require Asmgencomplete.
Require Import Cshmgencomplete Cminorgencomplete.
Require Import Cshmgencomplete_support Cshmgencomplete_exprs.

Local Open Scope error_monad_scope.

(** * The variables that a statement names are usable *)

Section EVARS.

Variable p: Clight.program.
Variable locals: list ident.

Lemma globals_expr_evars:
  forall a, globals_expr p locals a ->
  forall x, In x (evars_of_expr a) -> evar_value_ok p locals x.
Proof.
  induction a; simpl; intros G x IN; try contradiction; eauto.
  - (* Evar *)
    destruct IN as [E | []]. subst; auto.
  - (* Ebinop *)
    destruct G. apply in_app_or in IN. destruct IN; eauto.
Qed.

Lemma globals_exprlist_evars:
  forall al, Forall (globals_expr p locals) al ->
  forall x, In x (evars_of_exprlist al) -> evar_value_ok p locals x.
Proof.
  unfold evars_of_exprlist. induction 1; simpl; intros y IN.
  - contradiction.
  - apply in_app_or in IN. destruct IN; eauto using globals_expr_evars.
Qed.

Lemma evar_value_usable:
  forall x, evar_value_ok p locals x -> ~ In x locals -> Cshmgencomplete.global_usable p x.
Proof.
  unfold evar_value_ok; intros. apply H; auto.
Qed.

Lemma globals_callee_evars:
  forall a al, globals_callee p locals a al ->
  forall x, In x (evars_of_expr a) -> ~ In x locals -> Cshmgencomplete.global_usable p x.
Proof.
  intros a al G x IN NOTIN.
  destruct a; try (eapply evar_value_usable; eauto; eapply globals_expr_evars; eauto; fail).
  simpl in *. destruct IN as [E | []]. subst. apply G; auto.
Qed.

Lemma globals_stmt_evars:
     (forall s, globals_stmt p locals s ->
        forall x, In x (evars_of s) -> ~ In x locals -> Cshmgencomplete.global_usable p x)
  /\ (forall ls, globals_stmt_ls p locals ls ->
        forall x, In x (evars_of_ls ls) -> ~ In x locals -> Cshmgencomplete.global_usable p x).
Proof.
  apply cl_statement_lblstmt_ind; simpl; intros; try contradiction.
  - (* Sassign *)
    destruct H. apply in_app_or in H0.
    destruct H0; eauto using evar_value_usable, globals_expr_evars.
  - (* Sset *)
    eauto using evar_value_usable, globals_expr_evars.
  - (* Scall *)
    destruct H. apply in_app_or in H0. destruct H0.
    + eapply globals_callee_evars; eauto.
    + eauto using evar_value_usable, globals_exprlist_evars.
  - (* Sbuiltin *)
    eauto using evar_value_usable, globals_exprlist_evars.
  - (* Ssequence *)
    destruct H1. apply in_app_or in H2. destruct H2; eauto.
  - (* Sifthenelse *)
    destruct H1 as (G0 & G1 & G2). apply in_app_or in H2. destruct H2 as [IN | IN].
    + eauto using evar_value_usable, globals_expr_evars.
    + apply in_app_or in IN. destruct IN; eauto.
  - (* Sloop *)
    destruct H1. apply in_app_or in H2. destruct H2; eauto.
  - (* Sreturn *)
    destruct o; try contradiction. eauto using evar_value_usable, globals_expr_evars.
  - (* Sswitch *)
    destruct H0. apply in_app_or in H1. destruct H1.
    + eauto using evar_value_usable, globals_expr_evars.
    + eauto.
  - (* Slabel *)
    eauto.
  - (* LScons *)
    destruct H1. apply in_app_or in H2. destruct H2; eauto.
Qed.

End EVARS.

(** * Expressions that translate to the address of a variable *)

Remark make_cmpu_ne_zero_not_addrof:
  forall e id, make_cmpu_ne_zero e <> Eaddrof id.
Proof.
  intros; unfold make_cmpu_ne_zero. destruct e; try discriminate. destruct b; discriminate.
Qed.

Remark make_cast_int_addrof:
  forall e sz si id, make_cast_int e sz si = Eaddrof id -> e = Eaddrof id.
Proof.
  unfold make_cast_int; intros. destruct sz; try (destruct si; discriminate); auto.
  elim (make_cmpu_ne_zero_not_addrof _ _ H).
Qed.

Lemma make_cast_addrof:
  forall from to e id, make_cast from to e = OK (Eaddrof id) -> e = Eaddrof id.
Proof.
  unfold make_cast; intros from to e id H.
  destruct (classify_cast from to); try discriminate; injection H; clear H; intros H;
  unfold make_singleoffloat, make_floatofsingle, make_floatofint, make_singleofint,
         make_intoffloat, make_intofsingle, make_longofint, make_floatoflong,
         make_singleoflong, make_longoffloat, make_longofsingle in *;
  repeat match goal with s: signedness |- _ => destruct s end;
  try discriminate; auto;
  try (apply make_cast_int_addrof in H; (discriminate || auto); fail);
  try (elim (make_cmpu_ne_zero_not_addrof _ _ H)).
Qed.

Lemma transl_unop_not_addrof:
  forall op e ty id, transl_unop op e ty <> OK (Eaddrof id).
Proof.
  unfold transl_unop, make_notbool, make_notint, make_neg, make_absfloat; intros.
  destruct op;
  [ destruct (classify_bool ty) | destruct (classify_notint ty)
  | destruct (classify_neg ty) | destruct (classify_neg ty) ]; discriminate.
Qed.

Remark make_binarith_not_addrof:
  forall iop iopu fop sop lop lopu e1 ty1 e2 ty2 id,
  make_binarith iop iopu fop sop lop lopu e1 ty1 e2 ty2 <> OK (Eaddrof id).
Proof.
  unfold make_binarith; intros; red; intros H. cbv zeta in H. monadInv H.
  destruct (classify_binarith ty1 ty2); try destruct s; discriminate.
Qed.

Remark make_binarith_int_not_addrof:
  forall iop iopu lop lopu e1 ty1 e2 ty2 id,
  make_binarith_int iop iopu lop lopu e1 ty1 e2 ty2 <> OK (Eaddrof id).
Proof.
  unfold make_binarith_int; intros; red; intros H. cbv zeta in H. monadInv H.
  destruct (classify_binarith ty1 ty2); try destruct s; discriminate.
Qed.

Remark make_cmp_not_addrof:
  forall c e1 ty1 e2 ty2 id, make_cmp c e1 ty1 e2 ty2 <> OK (Eaddrof id).
Proof.
  unfold make_cmp, make_cmp_ptr; intros.
  destruct (classify_cmp ty1 ty2); try discriminate. apply make_binarith_not_addrof.
Qed.

Lemma transl_binop_not_addrof:
  forall ce op e1 ty1 e2 ty2 id, transl_binop ce op e1 ty1 e2 ty2 <> OK (Eaddrof id).
Proof.
  intros. destruct op; simpl;
  try (apply make_binarith_not_addrof);
  try (apply make_binarith_int_not_addrof);
  try (apply make_cmp_not_addrof).
  - (* addition *)
    unfold make_add, make_add_ptr_int, make_add_ptr_long. rewrite ptr64_true. simpl.
    destruct (classify_add ty1 ty2); try (apply make_binarith_not_addrof);
    red; intros H; monadInv H.
  - (* subtraction *)
    unfold make_sub. rewrite ptr64_true. simpl.
    destruct (classify_sub ty1 ty2); try (apply make_binarith_not_addrof);
    red; intros H; monadInv H.
  - (* left shift *)
    unfold make_shl. destruct (classify_shift ty1 ty2); discriminate.
  - (* right shift *)
    unfold make_shr. destruct (classify_shift ty1 ty2); try destruct s; discriminate.
Qed.

Remark make_load_addrof:
  forall addr ty bf id, make_load addr ty bf = OK (Eaddrof id) -> addr = Eaddrof id.
Proof.
  unfold make_load; intros. destruct bf.
  - destruct (access_mode ty); inv H; auto.
  - unfold make_extract_bitfield in H.
    destruct (zle 0 pos && zlt 0 width && zle (pos + width) (bitsize_carrier sz)); discriminate.
Qed.

Local Arguments make_load : simpl never.

(** An expression that translates to [Eaddrof id] names the variable
  [id]. *)

Lemma transl_expr_lvalue_addrof:
  forall ce a id,
     (transl_expr ce a = OK (Eaddrof id) -> In id (evars_of_expr a))
  /\ (forall bf, transl_lvalue ce a = OK (Eaddrof id, bf) -> In id (evars_of_expr a)).
Proof.
  induction a; intros id; simpl; split; intros; try discriminate.
  - (* Evar *)
    apply make_load_addrof in H. inv H. auto.
  - (* Evar, l-value *)
    inv H. auto.
  - (* Ederef *)
    monadInv H. apply make_load_addrof in EQ0. subst x. apply (proj1 (IHa id)); auto.
  - (* Ederef, l-value *)
    monadInv H. apply (proj1 (IHa id)); auto.
  - (* Eaddrof *)
    destruct (transl_lvalue ce a) as [[tb bf] | ] eqn:TL; simpl in H; try discriminate.
    destruct bf; inv H. eapply (proj2 (IHa id)); eauto.
  - (* Eunop *)
    monadInv H. elim (transl_unop_not_addrof _ _ _ _ EQ0).
  - (* Ebinop *)
    monadInv H. elim (transl_binop_not_addrof _ _ _ _ _ _ _ EQ2).
  - (* Ecast *)
    monadInv H. apply make_cast_addrof in EQ0. subst x. apply (proj1 (IHa id)); auto.
  - (* Efield *)
    monadInv H. apply make_load_addrof in EQ2. subst x0.
    destruct (make_field_access_inv _ _ _ _ _ _ EQ1) as (ofs & _ & E). discriminate.
  - (* Efield, l-value *)
    monadInv H.
    destruct (make_field_access_inv _ _ _ _ _ _ EQ0) as (ofs & _ & E). discriminate.
  - (* Esizeof *)
    monadInv H.
  - (* Ealignof *)
    monadInv H.
Qed.

Lemma transl_expr_addrof:
  forall ce a id, transl_expr ce a = OK (Eaddrof id) -> In id (evars_of_expr a).
Proof.
  intros. apply (proj1 (transl_expr_lvalue_addrof ce a id)); auto.
Qed.

(** * Calls to inlined external functions *)

Section INLINE_CALLS.

Variable p: Clight.program.
Variable tp: program.
Variable tf: function.

Hypothesis EXTERNALS:
  forall id ef, (prog_defmap tp)!id = Some (Gfun (AST.External ef)) ->
  exists targs tres cc, (prog_defmap p)!id = Some (Gfun (External ef targs tres cc)).

Lemma call_inline_ok:
  forall x b cl args res cconv tb tcl,
  classify_fun (typeof b) = fun_case_f args res cconv ->
  transl_expr (prog_comp_env p) b = OK tb ->
  globals_callee p (map fst (fn_vars tf)) b cl ->
  inline_call_ok tp tf
    (Scall x (mksignature (typlist_of_arglist cl args) (rettype_of_type res) cconv) tb tcl).
Proof.
  intros x b cl args res cconv tb tcl CF TB G.
  unfold inline_call_ok. destruct tb; auto.
  intros NOTIN ef DM INL.
  destruct (EXTERNALS _ _ DM) as (targs & tres & cc & DMP).
  generalize (transl_expr_addrof _ _ _ TB); intros IN.
  destruct b;
  try (destruct (globals_expr_evars _ _ _ G _ IN NOTIN) as [_ V];
       rewrite (V _ _ _ _ DMP) in INL; discriminate).
  (* the function expression is a variable *)
  simpl in *. destruct IN as [E | []]. subst i0.
  destruct (G NOTIN) as [_ V].
  destruct (V _ _ _ _ DMP INL) as (targs' & tres' & cc' & CF' & LEN & SIG).
  rewrite CF' in CF. inv CF.
  rewrite typlist_of_arglist_eq by auto. exact SIG.
Qed.

Lemma tr_stmt_inline_calls:
  forall rt,
     (forall nbrk ncnt s ts, tr_stmt (prog_comp_env p) rt nbrk ncnt s ts ->
        globals_stmt p (map fst (fn_vars tf)) s ->
        stmt_nodes (inline_call_ok tp tf) ts)
  /\ (forall nbrk ncnt sl tsl, tr_lbl_stmt (prog_comp_env p) rt nbrk ncnt sl tsl ->
        globals_stmt_ls p (map fst (fn_vars tf)) sl ->
        lbl_stmt_nodes (inline_call_ok tp tf) tsl).
Proof.
  intros rt. apply (tr_stmt_lbl_stmt_ind (prog_comp_env p) rt); simpl; intros; auto;
  try (intuition auto; fail).
  (* Scall *)
  destruct H2 as [G _].
  generalize (call_inline_ok x b cl args res cconv tb tcl H H0 G); intros OK.
  apply make_funcall_cases; simpl; auto.
Qed.

End INLINE_CALLS.

(** * The function *)

Theorem transl_function_globals:
  forall (p: Clight.program) (f: Clight.function) (tf: function) (tp: program),
  transl_function (prog_comp_env p) f = OK tf ->
  globals_ok p (var_names (Clight.fn_vars f)) f ->
  (forall id, Cshmgencomplete.global_usable p id -> Completeness.global_usable tp id) ->
  (forall id ef, (prog_defmap tp)!id = Some (Gfun (AST.External ef)) ->
     exists targs tres cc, (prog_defmap p)!id = Some (Gfun (External ef targs tres cc))) ->
  globals_usable tp tf /\ inline_external_calls tp tf.
Proof.
  intros p f tf tp TF G USABLE EXTERNALS.
  generalize (transl_function_body _ _ _ TF); intros TR.
  destruct (transl_function_inv _ _ _ TF) as (_ & VARS & _ & _ & _).
  destruct (transl_vars_inv _ _ _ VARS) as [NAMES _].
  unfold globals_ok, var_names in G. rewrite <- NAMES in G.
  split.
  - unfold globals_usable.
    apply transl_function_exprs with (ce := prog_comp_env p) (f := f); simpl; auto.
    intros id IN NOTIN. apply USABLE.
    eapply (proj1 (globals_stmt_evars p (map fst (fn_vars tf)))); eauto.
  - unfold inline_external_calls.
    eapply (proj1 (tr_stmt_inline_calls p tp tf EXTERNALS (Clight.fn_return f))); eauto.
Qed.
