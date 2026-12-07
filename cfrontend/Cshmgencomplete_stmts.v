(** Completeness of the pass [Cshmgen]: translation and typing of the
  statements and of the functions.

  Given that every well-typed expression translates to a Csharpminor
  expression of the Cminor type of its Clight type, every well-typed
  statement translates to a well-typed Csharpminor statement, and
  every well-typed function whose variables have complete types
  translates to a well-typed Csharpminor function. *)

Require Import Coqlib Errors Maps Integers Floats.
Require Import AST Linking Builtins.
Require Import Ctypes Cop Clight Cminor Csharpminor.
Require Import Cshmgen.
Require Ctyping Cminortyping.
Require Import Completeness.
Require Asmgencomplete.
Require Import Cshmgencomplete Cminorgencomplete.
Require Import Cshmgencomplete_support.

Local Open Scope error_monad_scope.

(** * Facts on types *)

Remark wt_args_nil:
  forall ce te al, wt_args ce te al nil <-> Forall (wt_rvalue ce te) al.
Proof.
  destruct al; simpl; tauto.
Qed.

Remark classify_fun_typ:
  forall ty targs tres cc,
  classify_fun ty = fun_case_f targs tres cc -> typ_of_type ty = AST.Tptr.
Proof.
  destruct ty; simpl; intros; try discriminate; auto.
Qed.

Remark classify_switch_typ:
  forall ty, classify_switch ty <> switch_default ->
  exists long: bool,
     classify_switch ty = (if long then switch_case_l else switch_case_i)
  /\ typ_of_type ty = (if long then AST.Tlong else AST.Tint).
Proof.
  destruct ty; simpl; intros; try congruence.
  exists false; auto. exists true; auto.
Qed.

Remark map_params_typ:
  forall (te: ident -> AST.typ) (params: list (ident * type)),
  (forall id ty, In (id, ty) params -> te id = typ_of_type ty) ->
  map te (map fst params) = map proj_xtype (map argtype_of_type (map snd params)).
Proof.
  induction params as [ | [id ty] params]; simpl; intros; auto.
  f_equal. rewrite proj_argtype. auto. auto.
Qed.

Remark map_argtypes_typ:
  forall tyl, map proj_xtype (map argtype_of_type tyl) = map typ_of_type tyl.
Proof.
  induction tyl; simpl; auto. f_equal; auto. apply proj_argtype.
Qed.

Section STATEMENTS.

Variable ce: composite_env.
Variable te: ident -> AST.typ.

(** The hypotheses on the expressions. *)

Hypothesis EXPR:
  forall a, wt_rvalue ce te a ->
  exists ta, transl_expr ce a = OK ta /\ wt_expr te ta (typ_of_type (typeof a)).

Hypothesis LVALUE:
  forall a bf, wt_lvalue ce te a bf ->
  exists ta, transl_lvalue ce a = OK (ta, bf) /\ wt_expr te ta AST.Tptr.

(** * The constructors of statements *)

Lemma make_boolean_wt:
  forall e ty, Ctyping.wt_bool ty -> wt_expr te e (typ_of_type ty) ->
  wt_expr te (make_boolean e ty) AST.Tint.
Proof.
  unfold Ctyping.wt_bool, make_boolean, classify_bool; intros e ty WB WT.
  destruct ty; simpl in *; try rewrite ptr64_true in *; try rewrite Tptr_Tlong in *;
  try congruence;
  try (destruct i); try (destruct f); simpl in *; wt_ops.
Qed.

Lemma make_store_wt:
  forall tret tb tc ty bf,
  wt_expr te tb AST.Tptr -> wt_expr te tc (typ_of_type ty) ->
  match bf with
  | Full =>
      match access_mode ty with
      | By_value _ => True
      | By_copy => complete_type ce ty = true
      | By_reference | By_nothing => False
      end
  | Bits sz sg pos width =>
      typ_of_type ty = AST.Tint
      /\ (0 <= pos /\ 0 < width /\ pos + width <= bitsize_carrier sz)
  end ->
  exists ts, make_store ce tb ty bf tc = OK ts /\ wt_stmt te tret ts.
Proof.
  intros until bf; intros WTB WTC C. unfold make_store. destruct bf.
  - destruct (access_mode ty) eqn:AM; try contradiction.
    + eexists; split; eauto. constructor; auto.
      destruct (access_mode_chunk _ _ AM) as [E _]. rewrite E; auto.
    + unfold make_memcpy, sizeof. rewrite C. simpl. eexists; split; eauto.
      rewrite (access_mode_address_typ ty) in WTC by auto.
      constructor; simpl; auto. repeat constructor; auto.
  - destruct C as (TI & RANGE). unfold make_store_bitfield.
    rewrite bits_range_test by auto.
    eexists; split; eauto.
    destruct (chunk_for_carrier_ok sz) as [E _]. rewrite TI in WTC.
    assert (L: wt_expr te (Eload (chunk_for_carrier sz) tb) AST.Tint).
    { rewrite <- E. constructor; auto. }
    constructor; auto. rewrite E. wt_ops.
Qed.

Lemma make_funcall_wt:
  forall tret x tres sg fn args,
  wt_expr te fn AST.Tptr -> list_forall2 (wt_expr te) args (proj_sig_args sg) ->
  sig_res sg = rettype_of_type tres ->
  (forall id, x = Some id -> te id = proj_xtype (rettype_of_type tres)) ->
  wt_stmt te tret (make_funcall x tres sg fn args).
Proof.
  intros tret x tres sg fn args WF WA RES DEST.
  assert (CALL: wt_stmt te tret (Scall x sg fn args)).
  { constructor; auto. unfold wt_opt_assign. destruct x; auto.
    rewrite RES. symmetry; auto. }
  unfold make_funcall. destruct x as [id | ]; auto.
  destruct (Conventions1.return_value_needs_normalization (sig_res sg)) eqn:NORM; auto.
  constructor; auto. constructor.
  rewrite RES in NORM. generalize (DEST id eq_refl); intros TE.
  assert (V: wt_expr te (Evar id) (te id)) by constructor.
  destruct tres; simpl in *; try discriminate;
  [ destruct i; destruct s; simpl in *; try discriminate;
    rewrite TE in *; (eapply wt_Eunop; [reflexivity | auto])
  | destruct f; discriminate ].
Qed.

Lemma transl_arglist_wt:
  forall al tyl, wt_args ce te al tyl ->
  exists tal, transl_arglist ce al tyl = OK tal
           /\ list_forall2 (wt_expr te) tal (map proj_xtype (typlist_of_arglist al tyl)).
Proof.
  induction al as [ | a al]; destruct tyl as [ | ty tyl]; simpl; intros WT.
  - exists (@nil expr); split; auto. constructor.
  - contradiction.
  - inv WT.
    destruct (EXPR a H1) as (ta & TA & WTA).
    destruct (make_cast_wt te (typeof a) (default_argument_conversion (typeof a)) ta)
      as (ta' & CA & WTA'); auto using default_arg_cast, default_arg_void.
    destruct (IHal nil) as (tal & TAL & WTAL). { apply wt_args_nil; auto. }
    rewrite TA; simpl. rewrite CA; simpl. rewrite TAL; simpl.
    eexists; split; eauto. constructor; auto. rewrite proj_argtype. auto.
  - destruct WT as (W1 & W2 & W3 & W4).
    destruct (EXPR a W1) as (ta & TA & WTA).
    destruct (make_cast_wt te (typeof a) ty ta) as (ta' & CA & WTA'); auto.
    destruct (IHal tyl W4) as (tal & TAL & WTAL).
    rewrite TA; simpl. rewrite CA; simpl. rewrite TAL; simpl.
    eexists; split; eauto. constructor; auto. rewrite proj_argtype. auto.
Qed.

(** * Statements *)

Lemma transl_statement_wt:
  forall rt,
     (forall s, Cshmgencomplete.wt_stmt ce te rt s ->
        forall nbrk ncnt,
        exists ts, transl_statement ce rt nbrk ncnt s = OK ts
                /\ wt_stmt te (rettype_of_type rt) ts)
  /\ (forall ls, wt_lblstmts ce te rt ls ->
        forall nbrk ncnt,
        exists tls, transl_lbl_stmt ce rt nbrk ncnt ls = OK tls
                 /\ wt_lbl_stmt te (rettype_of_type rt) tls).
Proof.
  intros rt. apply (wt_stmt_lblstmts_ind ce te rt); simpl; intros.
  - (* Sskip *)
    eexists; split; eauto. constructor.
  - (* Sassign *)
    destruct (LVALUE a1 bf H) as (tb & TB & WTB).
    destruct (EXPR a2 H0) as (tc & TC & WTC).
    assert (VOID: typeof a1 = Tvoid -> typ_of_type (typeof a2) = AST.Tint).
    { destruct bf. intros E; rewrite E in H2; simpl in H2; contradiction. tauto. }
    destruct (make_cast_wt te _ _ tc H1 VOID WTC) as (tc' & CA & WTC').
    destruct (make_store_wt (rettype_of_type rt) tb tc' (typeof a1) bf WTB WTC') as (ts & ST & WTS).
    { destruct bf; auto. split. tauto.
      inv H. eapply field_designator_bits_range; eauto. }
    rewrite TB; simpl. rewrite TC; simpl. rewrite CA; simpl. exists ts; auto.
  - (* Sset *)
    destruct (EXPR a H) as (ta & TA & WTA).
    rewrite TA; simpl. eexists; split; eauto. constructor. rewrite H0; auto.
  - (* Scall *)
    destruct (EXPR a H) as (ta & TA & WTA).
    destruct (transl_arglist_wt al targs H1) as (tal & TAL & WTAL).
    rewrite H0. rewrite TA; simpl. rewrite TAL; simpl.
    eexists; split; eauto.
    apply make_funcall_wt; auto.
    rewrite (classify_fun_typ _ _ _ _ H0) in WTA. auto.
  - (* Sbuiltin *)
    destruct (transl_arglist_wt al tyargs H) as (tal & TAL & WTAL).
    rewrite TAL; simpl. eexists; split; eauto.
    constructor.
    + rewrite H1. rewrite typlist_of_arglist_eq in WTAL by auto.
      rewrite map_argtypes_typ in WTAL. auto.
    + unfold wt_opt_assign. destruct optid; auto. symmetry. apply H2; auto.
  - (* Ssequence *)
    destruct (H0 nbrk ncnt) as (ts1 & T1 & W1). destruct (H2 nbrk ncnt) as (ts2 & T2 & W2).
    rewrite T1; simpl. rewrite T2; simpl. eexists; split; eauto. constructor; auto.
  - (* Sifthenelse *)
    destruct (EXPR a H) as (ta & TA & WTA).
    destruct (H2 nbrk ncnt) as (ts1 & T1 & W1). destruct (H4 nbrk ncnt) as (ts2 & T2 & W2).
    rewrite TA; simpl. rewrite T1; simpl. rewrite T2; simpl.
    eexists; split; eauto. constructor; auto. apply make_boolean_wt; auto.
  - (* Sloop *)
    destruct (H0 1%nat 0%nat) as (ts1 & T1 & W1).
    destruct (H2 0%nat (S ncnt)) as (ts2 & T2 & W2).
    rewrite T1; simpl. rewrite T2; simpl. eexists; split; eauto.
    repeat constructor; auto.
  - (* Sbreak *)
    eexists; split; eauto. constructor.
  - (* Scontinue *)
    eexists; split; eauto. constructor.
  - (* Sreturn None *)
    eexists; split; eauto. constructor.
  - (* Sreturn Some *)
    destruct (EXPR a H) as (ta & TA & WTA).
    destruct (make_cast_wt te (typeof a) rt ta) as (ta' & CA & WTA'); auto.
    { intros E. rewrite E in H1. simpl in H1. congruence. }
    rewrite TA; simpl. rewrite CA; simpl. eexists; split; eauto.
    constructor. rewrite proj_rettype by auto. auto.
  - (* Sswitch *)
    destruct (EXPR a H) as (ta & TA & WTA).
    destruct (H2 0%nat (S ncnt)) as (tls & TLS & WLS).
    destruct (classify_switch_typ _ H0) as (long & CS & TY).
    rewrite TA; simpl. rewrite TLS; simpl. rewrite CS. rewrite TY in WTA.
    destruct long; (eexists; split; [reflexivity | ]); constructor; constructor; auto.
  - (* Slabel *)
    destruct (H0 nbrk ncnt) as (ts & T & W).
    rewrite T; simpl. eexists; split; eauto. constructor; auto.
  - (* Sgoto *)
    eexists; split; eauto. constructor.
  - (* LSnil *)
    eexists; split; eauto. constructor.
  - (* LScons *)
    destruct (H0 nbrk ncnt) as (ts & T & W). destruct (H2 nbrk ncnt) as (tls & TLS & WLS).
    rewrite T; simpl. rewrite TLS; simpl. eexists; split; eauto. constructor; auto.
Qed.

End STATEMENTS.

(** * Functions *)

Theorem transl_function_typed:
  forall ce,
  (forall te,
       (forall a, wt_rvalue ce te a ->
          exists ta, transl_expr ce a = OK ta /\ wt_expr te ta (typ_of_type (typeof a)))
    /\ (forall a bf, wt_lvalue ce te a bf ->
          exists ta, transl_lvalue ce a = OK (ta, bf) /\ wt_expr te ta AST.Tptr)) ->
  forall f, Cshmgencomplete.wt_function ce f -> vars_complete ce f ->
  exists tf, transl_function ce f = OK tf /\ wt_function tf.
Proof.
  intros ce EXPRS f (te & PARAMS & BODY) VC.
  destruct (EXPRS te) as [E L].
  destruct (proj1 (transl_statement_wt ce te E L (Clight.fn_return f)) _ BODY 1%nat 0%nat)
    as (tbody & TB & WTB).
  destruct (transl_vars_ok ce (Clight.fn_vars f) VC) as (tvars & TV).
  unfold transl_function. rewrite TB; simpl. rewrite TV; simpl.
  eexists; split; eauto.
  exists te; simpl; split; auto.
  unfold proj_sig_args; simpl. apply map_params_typ; auto.
Qed.
