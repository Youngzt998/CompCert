(** Completeness of the check of the well-formedness of CompCert C
  programs: the typing. *)

From Coq Require Import String.
Require Import Coqlib Errors Maps Integers AST Values Builtins Iteration.
Require Import Ctypes Cop Csyntax.
Require Import Completeness.
Require Cshmgencomplete Selectioncomplete.
Require Import Ctyping SimplExprcomplete Cwfcheck.
Require Import Cwfcheckcomplete_support.

Local Open Scope error_monad_scope.

(** This file proves that [Cwfcheck.check_wt_program] succeeds on every
  program that satisfies the typing judgment
  [SimplExprcomplete.wt_program] and whose internal functions satisfy
  the clauses [wf_names_norepet] and [wf_source_form] of
  [SimplExprcomplete.wf_function].

  The proof uses the two clauses.  The check reads the type of a
  parameter or of a local variable in a map from names to types, and
  the judgment reads it in the list of the parameters and of the local
  variables: the two agree when no name occurs twice in the list.  The
  check refuses the form [Eparen], which the judgment types and which
  [source_form] excludes. *)

(** * The premises of the typing rules *)

(** [check_annot] succeeds on the prescribed type. *)

Lemma check_annot_complete:
  forall rule ty, check_annot rule ty ty = OK tt.
Proof.
  unfold check_annot; intros. apply dec_eq_true.
Qed.

(** [wt_int] and [wt_val] imply their Boolean forms. *)

Lemma wt_int_b_complete:
  forall n sz sg, wt_int n sz sg -> wt_int_b n sz sg = true.
Proof.
  unfold wt_int_b, wt_int; intros n sz sg W.
  destruct sz; [ destruct sg | destruct sg | auto | ].
- rewrite W. apply Int.eq_true.
- rewrite W. apply Int.eq_true.
- rewrite W. apply Int.eq_true.
- rewrite W. apply Int.eq_true.
- destruct W; subst n; rewrite Int.eq_true; auto using orb_true_r.
Qed.

Local Opaque Archi.ptr64.

Lemma wt_val_b_complete:
  forall v ty, wt_val v ty -> wt_val_b v ty = true.
Proof.
  intros v ty W. destruct W; simpl;
  try match goal with [ H: Archi.ptr64 = _ |- _ ] => rewrite H end;
  auto using wt_int_b_complete.
- destruct ty; auto.
- destruct v; auto.
Qed.

Local Transparent Archi.ptr64.

(** [wt_cast], [wt_bool] and [wt_arguments] imply the success of their
  checks, which [Ctyping] defines. *)

Lemma check_cast_complete:
  forall t1 t2, wt_cast t1 t2 -> check_cast t1 t2 = OK tt.
Proof.
  unfold wt_cast, check_cast; intros t1 t2 W.
  destruct (classify_cast t1 t2); auto. congruence.
Qed.

Lemma check_bool_complete:
  forall t, wt_bool t -> check_bool t = OK tt.
Proof.
  unfold wt_bool, check_bool; intros t W.
  destruct (classify_bool t); auto. congruence.
Qed.

Lemma check_arguments_complete:
  forall el tl, wt_arguments el tl -> check_arguments el tl = OK tt.
Proof.
  induction 1; simpl.
- reflexivity.
- rewrite check_cast_complete by assumption. cbn [bind]. assumption.
- try rewrite H. reflexivity.
Qed.

(** The last premise of the rule [wt_Ebuiltin] implies [wt_builtin_b]. *)

Lemma wt_builtin_b_complete:
  forall ef tyargs ty,
  builtin_result_ok ef tyargs ty -> wt_builtin_b ef tyargs ty = true.
Proof.
  unfold wt_builtin_b, builtin_result_ok; intros ef tyargs ty [ [A B] | [A B] ].
- rewrite ! proj_sumbool_is_true by assumption. reflexivity.
- apply orb_true_iff; right.
  rewrite ! proj_sumbool_is_true by assumption. reflexivity.
Qed.

(** The tactic [Premise] rewrites, in a goal that says that a sequence
  of checks succeeds, one check whose success follows from a premise
  of a typing rule that is among the hypotheses. *)

Ltac Premise :=
  match goal with
  | [ |- context [check_annot ?rule ?t ?t] ] =>
      rewrite (check_annot_complete rule t)
  | [ H: wt_cast ?t1 ?t2 |- context [check_cast ?t1 ?t2] ] =>
      rewrite (check_cast_complete t1 t2 H)
  | [ H: wt_bool ?t |- context [check_bool ?t] ] =>
      rewrite (check_bool_complete t H)
  | [ H: wt_arguments ?el ?tl |- context [check_arguments ?el ?tl] ] =>
      rewrite (check_arguments_complete el tl H)
  | [ H: wt_val ?v ?t |- context [wt_val_b ?v ?t] ] =>
      rewrite (wt_val_b_complete v t H)
  | [ H: builtin_result_ok ?ef ?tl ?t |- context [wt_builtin_b ?ef ?tl ?t] ] =>
      rewrite (wt_builtin_b_complete ef tl t H)
  | [ H: ?x = OK _ |- context [?x] ] => rewrite H
  | [ H: ?x = Some _ |- context [?x] ] => rewrite H
  | [ H: ?x = fun_case_f _ _ _ |- context [?x] ] => rewrite H
  end;
  cbn [bind].

(** * Expressions *)

(** The checks of the typing of expressions succeed on every expression
  that is typed and that has no node outside the source forms.  The
  map [ls] binds the name of a parameter or of a local variable of
  [lv] to its type.  Every other identifier is unbound in [ls]. *)

Section WT_EXPR_STMT.

Variable ce: composite_env.
Variable ge: typenv.
Variable lv: list (ident * type).
Variable ls: PTree.t type.

Hypothesis ls_local: forall x ty, In (x, ty) lv -> ls!x = Some ty.
Hypothesis ls_global: forall x, ~ In x (map fst lv) -> ls!x = None.

Lemma check_wt_rvalue_complete:
  forall a, wt_rvalue ce ge lv a -> expr_nodes source_form a ->
  check_wt_rvalue ce ge ls a = OK tt
with check_wt_lvalue_complete:
  forall a, wt_lvalue ce ge lv a -> expr_nodes source_form a ->
  check_wt_lvalue ce ge ls a = OK tt
with check_wt_exprlist_complete:
  forall rl, wt_exprlist ce ge lv rl -> exprlist_nodes source_form rl ->
  check_wt_exprlist ce ge ls rl = OK tt.
Proof.
- destruct 1; simpl; intros SF; Conj; try contradiction;
  repeat match goal with
  | [ H: wt_rvalue ce ge lv ?r, S: expr_nodes source_form ?r |- _ ] =>
      rewrite (check_wt_rvalue_complete r H S); cbn [bind]
  | [ H: wt_lvalue ce ge lv ?r, S: expr_nodes source_form ?r |- _ ] =>
      rewrite (check_wt_lvalue_complete r H S); cbn [bind]
  | [ H: wt_exprlist ce ge lv ?rl, S: exprlist_nodes source_form ?rl |- _ ] =>
      rewrite (check_wt_exprlist_complete rl H S); cbn [bind]
  end;
  repeat Premise; reflexivity.
- destruct 1 as [ b ofs bf ty | x ty LOC | x ty ty' GLOB BOUND | r ty WR DEREF
                | r f id a co ty WR COMP DEF MEMB ];
  simpl; intros SF; Conj.
  + (* Eloc *)
    reflexivity.
  + (* Evar, a parameter or a local variable *)
    rewrite (ls_local x ty LOC). apply dec_eq_true.
  + (* Evar, a global identifier *)
    rewrite (ls_global x GLOB), BOUND. reflexivity.
  + (* Ederef *)
    rewrite (check_wt_rvalue_complete r WR) by assumption. cbn [bind].
    repeat Premise; reflexivity.
  + (* Efield *)
    rewrite (check_wt_rvalue_complete r WR) by assumption. cbn [bind].
    destruct COMP as [E | E]; rewrite E; repeat Premise; reflexivity.
- destruct 1 as [ | r1 rl WR WL ]; simpl; intros SF.
  + reflexivity.
  + destruct SF as [SF1 SF2].
    rewrite (check_wt_rvalue_complete r1 WR SF1). cbn [bind].
    exact (check_wt_exprlist_complete rl WL SF2).
Qed.

(** * Statements *)

(** The check of the typing of statements succeeds on every statement
  that is typed and whose expressions have no node outside the source
  forms. *)

Variable rt: type.

Lemma check_wt_stmt_complete:
  forall s, wt_stmt ce ge lv rt s -> stmt_exprs (expr_nodes source_form) s ->
  check_wt_stmt ce ge ls rt s = OK tt
with check_wt_lblstmts_complete:
  forall sl, wt_lblstmts ce ge lv rt sl ->
  lblstmts_exprs (expr_nodes source_form) sl ->
  check_wt_lblstmts ce ge ls rt sl = OK tt.
Proof.
- destruct 1; simpl; intros SF; Conj;
  repeat match goal with
  | [ H: wt_rvalue ce ge lv ?r, S: expr_nodes source_form ?r |- _ ] =>
      rewrite (check_wt_rvalue_complete r H S); cbn [bind]
  end;
  try match goal with
  | [ H: typeof ?r = _ \/ typeof ?r = _ |- _ ] =>
      destruct H as [E | E]; rewrite E
  end;
  repeat Premise;
  repeat match goal with
  | [ H: wt_stmt ce ge lv rt ?s1,
      S: stmt_exprs (expr_nodes source_form) ?s1 |- _ ] =>
      rewrite (check_wt_stmt_complete s1 H S); cbn [bind]
  | [ H: wt_lblstmts ce ge lv rt ?sl,
      S: lblstmts_exprs (expr_nodes source_form) ?sl |- _ ] =>
      rewrite (check_wt_lblstmts_complete sl H S); cbn [bind]
  end;
  reflexivity.
- destruct 1 as [ | c s sl WS WL ]; simpl; intros SF.
  + reflexivity.
  + destruct SF as [SF1 SF2].
    rewrite (check_wt_stmt_complete s WS SF1). cbn [bind].
    exact (check_wt_lblstmts_complete sl WL SF2).
Qed.

End WT_EXPR_STMT.

(** * Functions and programs *)

(** The check of the typing of a function succeeds on every function
  that is typed, in which no parameter and no local variable has the
  name of another, and whose body has no node outside the source
  forms. *)

Lemma check_wt_function_complete:
  forall ce ge f,
  wt_function ce ge f -> names_norepet f -> body_nodes source_form f ->
  check_wt_function ce ge f = OK tt.
Proof.
  intros ce ge f WT NR SF. destruct WT as [f WT].
  unfold check_wt_function, local_set.
  apply check_wt_stmt_complete with (lv := fn_params f ++ fn_vars f); auto.
- intros x ty IN. apply PTree_Properties.of_list_norepet; auto.
- intros x NI.
  destruct ((PTree_Properties.of_list (fn_params f ++ fn_vars f))!x)
    as [ty | ] eqn:E; auto.
  elim NI. apply PTree_Properties.in_of_list in E.
  change x with (fst (x, ty)). apply in_map; auto.
Qed.

Lemma check_wt_fundef_complete:
  forall ce ge id fd,
  wt_fundef ce ge fd ->
  (forall f, fd = Internal f -> names_norepet f /\ body_nodes source_form f) ->
  check_wt_fundef ce ge id fd = OK tt.
Proof.
  intros ce ge id fd WT CL. destruct WT as [f WT | ef targs tres cc WT]; simpl.
- destruct (CL f eq_refl) as [NR SF].
  rewrite check_wt_function_complete by assumption. reflexivity.
- apply pred_dec_true. exact WT.
Qed.

Theorem check_wt_program_complete:
  forall p: program,
  wt_program p ->
  (forall id f, In (id, Gfun (Internal f)) p.(prog_defs) ->
   names_norepet f /\ body_nodes source_form f) ->
  check_wt_program p = OK tt.
Proof.
  intros p WT CL. destruct WT as [p ge WT].
  unfold check_wt_program. cbv zeta. apply check_all_complete.
  intros [id [fd | v]] IN.
- cbv beta iota. apply check_wt_fundef_complete.
  + exact (WT id fd IN).
  + intros f E. subst fd. exact (CL id f IN).
- reflexivity.
Qed.
