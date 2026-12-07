(** Completeness of the pass [SimplExpr]: the translation of a
  well-typed function that satisfies the clauses of the predicate of
  CompCert C is well typed.

  The translation of an expression is typed in
  [SimplExprcomplete_typing_expr], for an assignment of machine types
  to the temporaries that agrees with the declarations of the
  generator.  This file types the translation of a statement
  ([transl_stmt_wt]) by induction over the typing derivation of the
  statement, and the translation of a function
  ([typing_statement_holds]) with the assignment that gives every
  parameter and every temporary of the result the machine type of its
  declaration. *)

Require Import Coqlib Maps Integers Floats Values AST Memory Errors.
Require Import Ctypes Cop Csyntax Clight.
Require Import SimplExpr SimplExprspec.
Require Import Completeness Cshmgencomplete SimplExprcomplete SimplLocalscomplete.
Require Ctyping.
Require Import SimplExprcomplete_temps SimplExprcomplete_support SimplExprcomplete_types.
Require Import SimplExprcomplete_split.
Require Import SimplExprcomplete_typing_constr SimplExprcomplete_typing_inv.
Require Import SimplExprcomplete_typing_expr.

(** * The clauses on the nodes of a function body *)

(** A traversal with two predicates is a traversal with their
  conjunction. *)

Lemma expr_nodes_and:
  forall (P Q: Csyntax.expr -> Prop),
     (forall a, expr_nodes P a -> expr_nodes Q a -> expr_nodes (fun x => P x /\ Q x) a)
  /\ (forall al, exprlist_nodes P al -> exprlist_nodes Q al ->
                 exprlist_nodes (fun x => P x /\ Q x) al).
Proof.
  intros P Q. apply expr_exprlist_ind; simpl; intros; intuition auto.
Qed.

Lemma stmt_exprs_and:
  forall (P Q: Csyntax.expr -> Prop),
     (forall s, stmt_exprs P s -> stmt_exprs Q s -> stmt_exprs (fun x => P x /\ Q x) s)
  /\ (forall ls, lblstmts_exprs P ls -> lblstmts_exprs Q ls ->
                 lblstmts_exprs (fun x => P x /\ Q x) ls).
Proof.
  intros P Q. apply statement_lblstmts_ind; simpl; intros;
  try (match goal with o: option Csyntax.expr |- _ => destruct o end);
  intuition auto.
Qed.

Lemma body_nodes_and:
  forall (P Q: Csyntax.expr -> Prop) f,
  body_nodes P f -> body_nodes Q f -> body_nodes (fun x => P x /\ Q x) f.
Proof.
  unfold body_nodes; intros P Q f HP HQ.
  eapply stmt_exprs_impl.
  2: exact (proj1 (stmt_exprs_and (expr_nodes P) (expr_nodes Q)) _ HP HQ).
  intros a [A B]. apply (proj1 (expr_nodes_and P Q)); auto.
Qed.

(** The nodes of the body of a function that satisfies the clauses of
  the predicate satisfy [clauses]. *)

Lemma wf_function_clauses:
  forall p f,
  SimplExprcomplete.wf_function p f -> body_nodes (clauses p.(prog_comp_env)) f.
Proof.
  intros p f WF. unfold clauses.
  apply body_nodes_and. exact (SimplExprcomplete.wf_field_resolves _ _ WF).
  apply body_nodes_and. exact (SimplExprcomplete.wf_addrof_full _ _ WF).
  apply body_nodes_and. exact (SimplExprcomplete.wf_assign_complete _ _ WF).
  apply body_nodes_and. exact (SimplExprcomplete.wf_pointer_arith_complete _ _ WF).
  apply body_nodes_and. exact (SimplExprcomplete.wf_sizeof_complete _ _ WF).
  apply body_nodes_and. exact (SimplExprcomplete.wf_call_ok _ _ WF).
  exact (SimplExprcomplete.wf_builtin_ok _ _ WF).
Qed.

(** * Statements *)

(** Induction over the typing derivations of statements and of
  labeled statements. *)

Scheme wt_stmt_ind3 := Minimality for SimplExprcomplete.wt_stmt Sort Prop
  with wt_lblstmts_ind3 := Minimality for SimplExprcomplete.wt_lblstmts Sort Prop.
Combined Scheme wt_stmt_lblstmts_ind from wt_stmt_ind3, wt_lblstmts_ind3.

(** [add_stmt_steps] adds, for every translation of a statement or of
  the expression of a statement in the context, the fact that it
  reaches its final generator by calls of [gensym]. *)

Ltac add_stmt_steps :=
  repeat match goal with
  | H: transl_stmt ?ce ?s ?g = Res _ ?g' _ |- _ =>
      notHyp (gen_steps g g');
      assert (gen_steps g g') by (exact (transl_stmt_steps ce s g _ g' _ H))
  | H: transl_lblstmt ?ce ?ls ?g = Res _ ?g' _ |- _ =>
      notHyp (gen_steps g g');
      assert (gen_steps g g') by (exact (transl_lblstmt_steps ce ls g _ g' _ H))
  | H: transl_expression ?ce ?r ?g = Res _ ?g' _ |- _ =>
      notHyp (gen_steps g g');
      assert (gen_steps g g') by (exact (transl_expression_steps ce r g _ g' _ H))
  | H: transl_expr_stmt ?ce ?r ?g = Res _ ?g' _ |- _ =>
      notHyp (gen_steps g g');
      assert (gen_steps g g') by (exact (transl_expr_stmt_steps ce r g _ g' _ H))
  | H: transl_if ?ce ?r ?s1 ?s2 ?g = Res _ ?g' _ |- _ =>
      notHyp (gen_steps g g');
      assert (gen_steps g g') by (exact (transl_if_steps ce r s1 s2 g _ g' _ H))
  end.

Section STMT.

Variable ce: composite_env.
Variable ge: Ctyping.typenv.
Variable lv: list (ident * type).
Variable te: ident -> AST.typ.
Variable rt: type.

(** The translation of an expression for its value: the statement is
  well typed, and the expression is an r-value of the type of the
  expression. *)

Lemma transl_expr_val_wt:
  forall r g sl a g' I,
  transl_expr ce For_val r g = Res (sl, a) g' I -> te_agrees te g' ->
  SimplExprcomplete.wt_rvalue ce ge lv r -> expr_nodes (clauses ce) r ->
  Csyntax.typeof r <> Tvoid ->
  Forall (Cshmgencomplete.wt_stmt ce te rt) sl
  /\ Cshmgencomplete.wt_rvalue ce te a
  /\ typeof a = Csyntax.typeof r.
Proof.
  intros r g sl a g' I TR AG WT N NV.
  assert (R: rvalue_inv ce te rt r)
    by (apply (proj1 (transl_expr_wt ce ge lv te rt)); auto).
  destruct (rvalue_inv_val ce te rt r g sl a g' I R TR AG N NV) as [A B].
  split; auto. split; auto. eapply wt_rvalue_typeof; eauto.
Qed.

Lemma transl_expression_wt:
  forall r g s a g' I,
  transl_expression ce r g = Res (s, a) g' I -> te_agrees te g' ->
  SimplExprcomplete.wt_rvalue ce ge lv r -> expr_nodes (clauses ce) r ->
  Csyntax.typeof r <> Tvoid ->
  Cshmgencomplete.wt_stmt ce te rt s
  /\ Cshmgencomplete.wt_rvalue ce te a
  /\ typeof a = Csyntax.typeof r.
Proof.
  intros r g s a g' I TR AG WT N NV. unfold transl_expression in TR. monInv TR.
  match goal with
  | H: transl_expr ce For_val r _ = Res _ _ _ |- _ =>
      destruct (transl_expr_val_wt _ _ _ _ _ _ H AG WT N NV) as (A & B & C)
  end.
  split; auto. apply makeseq_wt; auto.
Qed.

(** The translation of an expression for its effects. *)

Lemma transl_expr_stmt_wt:
  forall r g s g' I,
  transl_expr_stmt ce r g = Res s g' I -> te_agrees te g' ->
  SimplExprcomplete.wt_rvalue ce ge lv r -> expr_nodes (clauses ce) r ->
  Cshmgencomplete.wt_stmt ce te rt s.
Proof.
  intros r g s g' I TR AG WT N. unfold transl_expr_stmt in TR. monInv TR.
  assert (R: rvalue_inv ce te rt r)
    by (apply (proj1 (transl_expr_wt ce ge lv te rt)); auto).
  apply makeseq_wt. eapply rvalue_inv_effects; eauto.
Qed.

(** The translation of the condition of a loop. *)

Lemma transl_if_wt:
  forall r s1 s2 g s g' I,
  transl_if ce r s1 s2 g = Res s g' I -> te_agrees te g' ->
  SimplExprcomplete.wt_rvalue ce ge lv r -> expr_nodes (clauses ce) r ->
  Ctyping.wt_bool (Csyntax.typeof r) ->
  Cshmgencomplete.wt_stmt ce te rt s1 -> Cshmgencomplete.wt_stmt ce te rt s2 ->
  Cshmgencomplete.wt_stmt ce te rt s.
Proof.
  intros r s1 s2 g s g' I TR AG WT N WB W1 W2. unfold transl_if in TR. monInv TR.
  assert (NV: Csyntax.typeof r <> Tvoid)
    by (intros E; rewrite E in WB; exact (wt_bool_not_void WB)).
  match goal with
  | H: transl_expr ce For_val r _ = Res _ _ _ |- _ =>
      destruct (transl_expr_val_wt _ _ _ _ _ _ H AG WT N NV) as (A & B & C)
  end.
  apply makeseq_wt. apply Forall_app; split; auto.
  constructor; [ | constructor ].
  apply makeif_wt; auto. rewrite C; auto.
Qed.

(** The invariants of the induction: the translation of a well-typed
  statement whose expressions satisfy the clauses is well typed.  In a
  function without a result, the statement returns no value. *)

Definition stmt_inv (s: Csyntax.statement) : Prop :=
  forall g ts g' I,
  transl_stmt ce s g = Res ts g' I -> te_agrees te g' ->
  stmt_exprs (expr_nodes (clauses ce)) s ->
  (rettype_of_type rt = Xvoid -> no_return_value s) ->
  Cshmgencomplete.wt_stmt ce te rt ts.

Definition lblstmts_inv (ls: Csyntax.labeled_statements) : Prop :=
  forall g tls g' I,
  transl_lblstmt ce ls g = Res tls g' I -> te_agrees te g' ->
  lblstmts_exprs (expr_nodes (clauses ce)) ls ->
  (rettype_of_type rt = Xvoid -> no_return_value_ls ls) ->
  Cshmgencomplete.wt_lblstmts ce te rt tls.

(** [ret_sub RET] proves that a substatement returns no value in a
  function without a result, from the same fact [RET] on the
  statement. *)

Ltac ret_sub RET :=
  let E := fresh "E" in intro E; generalize (RET E); simpl; tauto.

(** [stmt_ihs RET] applies the induction hypotheses to the
  translations of the substatements. *)

Ltac stmt_ihs RET :=
  repeat match goal with
  | IH: stmt_inv ?s, H: transl_stmt _ ?s ?g = Res ?ts ?g' ?I |- _ =>
      assert (Cshmgencomplete.wt_stmt ce te rt ts)
        by (apply (IH g ts g' I H); [ assumption | assumption | ret_sub RET ]);
      clear IH
  | IH: lblstmts_inv ?ls, H: transl_lblstmt _ ?ls ?g = Res ?tls ?g' ?I |- _ =>
      assert (Cshmgencomplete.wt_lblstmts ce te rt tls)
        by (apply (IH g tls g' I H); [ assumption | assumption | ret_sub RET ]);
      clear IH
  end.

(** [cond_wt r] types the translation of the condition [r] of a loop. *)

Ltac cond_wt r :=
  match goal with
  | H: transl_if _ r Sskip Sbreak _ = Res ?s' _ _ |- _ =>
      assert (Cshmgencomplete.wt_stmt ce te rt s')
        by (eapply transl_if_wt; eauto; constructor)
  end.

Theorem transl_stmt_wt:
     (forall s, SimplExprcomplete.wt_stmt ce ge lv rt s -> stmt_inv s)
  /\ (forall ls, SimplExprcomplete.wt_lblstmts ce ge lv rt ls -> lblstmts_inv ls).
Proof.
  apply wt_stmt_lblstmts_ind.
- (* Sskip *)
  red; intros g ts g' Ig TR AG N RET. monInv TR. constructor.
- (* Sdo *)
  intros r WR; red; intros g ts g' Ig TR AG N RET. simpl in TR, N.
  eapply transl_expr_stmt_wt; eauto.
- (* Ssequence *)
  intros s1 s2 W1 IH1 W2 IH2; red; intros g ts g' Ig TR AG N RET.
  simpl in N. destruct N as (N1 & N2).
  monInv TR. add_stmt_steps. agrees. stmt_ihs RET.
  constructor; auto.
- (* Sifthenelse *)
  intros r s1 s2 WR W1 IH1 W2 IH2 WB; red; intros g ts g' Ig TR AG N RET.
  simpl in N. destruct N as (N0 & N1 & N2).
  assert (NV: Csyntax.typeof r <> Tvoid)
    by (intros E; rewrite E in WB; exact (wt_bool_not_void WB)).
  monInv TR.
  match goal with
  | H: (if ?b then _ else _) _ = Res _ _ _ |- _ => destruct b; monInv H
  end;
  add_stmt_steps; agrees; stmt_ihs RET;
  match goal with
  | H: transl_expression _ r _ = Res _ _ _ |- _ =>
      destruct (transl_expression_wt _ _ _ _ _ _ H) as (A & B & C); auto
  end.
  + constructor; auto. constructor.
  + constructor; auto. constructor; auto. rewrite C; auto.
- (* Swhile *)
  intros r s WR W IH WB; red; intros g ts g' Ig TR AG N RET.
  simpl in N. destruct N as (N0 & N1).
  monInv TR. add_stmt_steps. agrees. stmt_ihs RET. cond_wt r.
  constructor; [ constructor; auto | constructor ].
- (* Sdowhile *)
  intros r s WR W IH WB; red; intros g ts g' Ig TR AG N RET.
  simpl in N. destruct N as (N0 & N1).
  monInv TR. add_stmt_steps. agrees. stmt_ihs RET. cond_wt r.
  constructor; auto.
- (* Sfor *)
  intros s1 r s2 s3 WR W1 IH1 W2 IH2 W3 IH3 WB; red; intros g ts g' Ig TR AG N RET.
  simpl in N. destruct N as (N1 & N0 & N2 & N3).
  monInv TR.
  match goal with
  | H: (if ?b then _ else _) _ = Res _ _ _ |- _ => destruct b; monInv H
  end;
  add_stmt_steps; agrees; stmt_ihs RET; cond_wt r.
  + constructor; [ constructor; auto | auto ].
  + constructor; [ auto | constructor; [ constructor; auto | auto ] ].
- (* Sbreak *)
  red; intros g ts g' Ig TR AG N RET. monInv TR. constructor.
- (* Scontinue *)
  red; intros g ts g' Ig TR AG N RET. monInv TR. constructor.
- (* Sreturn None *)
  red; intros g ts g' Ig TR AG N RET. monInv TR. constructor.
- (* Sreturn Some *)
  intros r WR WC; red; intros g ts g' Ig TR AG N RET. simpl in N.
  assert (RV: rettype_of_type rt <> Xvoid) by (intro E; exact (RET E)).
  assert (NV: Csyntax.typeof r <> Tvoid).
  { intros E. rewrite E in WC. apply wt_cast_from_void in WC.
    rewrite WC in RV. elim RV; reflexivity. }
  monInv TR.
  match goal with
  | H: transl_expression _ r _ = Res _ _ _ |- _ =>
      destruct (transl_expression_wt _ _ _ _ _ _ H) as (A & B & C); auto
  end.
  constructor; auto. constructor; auto. rewrite C; auto.
- (* Sswitch *)
  intros r ls sg sz a WR TY WL IHL; red; intros g ts g' Ig TR AG N RET.
  simpl in N. destruct N as (N0 & N1).
  assert (NV: Csyntax.typeof r <> Tvoid)
    by (destruct TY as [E | E]; rewrite E; discriminate).
  monInv TR. add_stmt_steps. agrees. stmt_ihs RET.
  match goal with
  | H: transl_expression _ r _ = Res _ _ _ |- _ =>
      destruct (transl_expression_wt _ _ _ _ _ _ H) as (A & B & C); auto
  end.
  constructor; auto. constructor; auto.
  rewrite C. destruct TY as [E | E]; rewrite E; simpl; discriminate.
- (* Slabel *)
  intros lbl s W IH; red; intros g ts g' Ig TR AG N RET. simpl in N.
  monInv TR. add_stmt_steps. agrees. stmt_ihs RET.
  constructor; auto.
- (* Sgoto *)
  intros lbl; red; intros g ts g' Ig TR AG N RET. monInv TR. constructor.
- (* LSnil *)
  red; intros g tls g' Ig TR AG N RET. monInv TR. constructor.
- (* LScons *)
  intros c s ls W IH WL IHL; red; intros g tls g' Ig TR AG N RET.
  simpl in N. destruct N as (N1 & N2).
  monInv TR. add_stmt_steps. agrees. stmt_ihs RET.
  constructor; auto.
Qed.

End STMT.

(** * Functions *)

Theorem typing_statement_holds: typing_statement.
Proof.
  red; intros p ge f tf WF WT TF.
  destruct (transl_function_inv _ _ _ TF) as (g & tbody & g' & i & T & NIL & E).
  set (tenv := PTree_Properties.of_list (Csyntax.fn_params f ++ gen_trail g')).
  set (te := fun id : ident =>
               match tenv!id with Some ty => typ_of_type ty | None => AST.Tint end).
  assert (NOREP: list_norepet (map fst (Csyntax.fn_params f ++ gen_trail g'))).
  { rewrite map_app. apply list_norepet_app. split; [ | split ].
    - generalize (SimplExprcomplete.wf_names_norepet _ _ WF).
      unfold names_norepet, locals. rewrite map_app.
      intros NR. apply list_norepet_app in NR. tauto.
    - generalize (transl_function_temps_norepet _ _ _ TF). subst tf; simpl. auto.
    - generalize (transl_function_wf_params_temps_disjoint _ _ _ TF). subst tf; simpl. auto. }
  assert (TE: forall id ty,
            In (id, ty) (Csyntax.fn_params f ++ gen_trail g') -> te id = typ_of_type ty).
  { intros id ty IN. unfold te, tenv.
    rewrite (PTree_Properties.of_list_norepet _ _ _ NOREP IN). auto. }
  exists te. subst tf; simpl. split.
- intros id ty IN. apply TE. apply in_or_app; auto.
- inv WT.
  eapply (proj1 (transl_stmt_wt _ _ _ _ _)); eauto.
  + red; intros t ty IN. apply TE. apply in_or_app; auto.
  + exact (wf_function_clauses _ _ WF).
  + exact (SimplExprcomplete.wf_returns _ _ WF).
Qed.
