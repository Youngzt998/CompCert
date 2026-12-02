(** Completeness of the check of the well-formedness of CompCert C
  programs: lemmas on the functions that the checks share. *)

From Coq Require Import String.
Require Import Coqlib Errors Maps Integers AST Values Builtins Iteration.
Require Import Ctypes Cop Csyntax.
Require Import Completeness.
Require Cshmgencomplete Selectioncomplete.
Require Import Ctyping SimplExprcomplete Cwfcheck.
Require Import Cwfchecksound_support.

Local Open Scope error_monad_scope.

(** * Results of checks *)

(** If [chk] succeeds on every element of [l], [check_all chk l]
  succeeds. *)

Lemma check_all_complete:
  forall (A: Type) (chk: A -> res unit) (l: list A),
  (forall a, In a l -> chk a = OK tt) -> check_all chk l = OK tt.
Proof.
  induction l as [ | a1 l]; simpl; intros CHK.
- auto.
- rewrite CHK by auto. cbn [bind]. auto.
Qed.

(** The tactic [Conj] splits the hypotheses that are conjunctions. *)

Ltac Conj :=
  repeat match goal with
  | [ H: _ /\ _ |- _ ] => destruct H
  end.

(** * Traversals of expressions and statements *)

(** If [chk] succeeds on every expression that satisfies [P], and [P]
  holds of every node of [a], then [check_expr_nodes chk a]
  succeeds. *)

Section EXPR_NODES.

Variable chk: expr -> res unit.
Variable P: expr -> Prop.
Hypothesis chk_complete: forall a, P a -> chk a = OK tt.

Lemma check_expr_nodes_complete:
  forall a, expr_nodes P a -> check_expr_nodes chk a = OK tt
with check_exprlist_nodes_complete:
  forall rl, exprlist_nodes P rl -> check_exprlist_nodes chk rl = OK tt.
Proof.
- destruct a; simpl; intros N; Conj;
  rewrite chk_complete by assumption; cbn [bind];
  repeat match goal with
  | [ H: expr_nodes P ?r |- _ ] =>
      rewrite (check_expr_nodes_complete r H); cbn [bind]
  | [ H: exprlist_nodes P ?rl |- _ ] =>
      rewrite (check_exprlist_nodes_complete rl H); cbn [bind]
  end;
  reflexivity.
- destruct rl as [ | r1 rl ]; simpl; intros N.
  + reflexivity.
  + destruct N as [N1 N2].
    rewrite (check_expr_nodes_complete r1 N1); cbn [bind].
    exact (check_exprlist_nodes_complete rl N2).
Qed.

End EXPR_NODES.

(** If [chk] succeeds on every expression that satisfies [P], and [P]
  holds of every expression of [s], then [check_stmt_exprs chk s]
  succeeds. *)

Section STMT_EXPRS.

Variable chk: expr -> res unit.
Variable P: expr -> Prop.
Hypothesis chk_complete: forall a, P a -> chk a = OK tt.

Lemma check_stmt_exprs_complete:
  forall s, stmt_exprs P s -> check_stmt_exprs chk s = OK tt
with check_lblstmts_exprs_complete:
  forall ls, lblstmts_exprs P ls -> check_lblstmts_exprs chk ls = OK tt.
Proof.
- destruct s; simpl; intros N;
  try (destruct o; [ | reflexivity ]);
  Conj;
  repeat match goal with
  | [ H: P ?r |- _ ] =>
      rewrite (chk_complete r H); cbn [bind]
  | [ H: stmt_exprs P ?s1 |- _ ] =>
      rewrite (check_stmt_exprs_complete s1 H); cbn [bind]
  | [ H: lblstmts_exprs P ?ls |- _ ] =>
      rewrite (check_lblstmts_exprs_complete ls H); cbn [bind]
  end;
  reflexivity.
- destruct ls as [ | c s ls ]; simpl; intros N.
  + reflexivity.
  + destruct N as [N1 N2].
    rewrite (check_stmt_exprs_complete s N1); cbn [bind].
    exact (check_lblstmts_exprs_complete ls N2).
Qed.

End STMT_EXPRS.

(** If [chk] succeeds on every expression that satisfies [P], and [P]
  holds of every node of every expression of the body of [f], the
  traversal of the body succeeds. *)

Lemma check_body_nodes_complete:
  forall (chk: expr -> res unit) (P: expr -> Prop) (f: function),
  (forall a, P a -> chk a = OK tt) ->
  body_nodes P f ->
  check_stmt_exprs (check_expr_nodes chk) f.(fn_body) = OK tt.
Proof.
  unfold body_nodes; intros chk P f CHK N.
  eapply check_stmt_exprs_complete; [ | eexact N ].
  intros a. apply check_expr_nodes_complete. exact CHK.
Qed.

(** The traversals of two predicates give the traversal of their
  conjunction. *)

Lemma expr_nodes_and:
  forall (P Q: expr -> Prop) a,
  expr_nodes P a -> expr_nodes Q a -> expr_nodes (fun r => P r /\ Q r) a
with exprlist_nodes_and:
  forall (P Q: expr -> Prop) rl,
  exprlist_nodes P rl -> exprlist_nodes Q rl ->
  exprlist_nodes (fun r => P r /\ Q r) rl.
Proof.
- intros P Q; destruct a; simpl; intros HP HQ; Conj; repeat split; auto.
- intros P Q; destruct rl; simpl; intros HP HQ.
  + exact I.
  + Conj; split; auto.
Qed.

Lemma stmt_exprs_and:
  forall (P Q: expr -> Prop) s,
  stmt_exprs P s -> stmt_exprs Q s -> stmt_exprs (fun r => P r /\ Q r) s
with lblstmts_exprs_and:
  forall (P Q: expr -> Prop) ls,
  lblstmts_exprs P ls -> lblstmts_exprs Q ls ->
  lblstmts_exprs (fun r => P r /\ Q r) ls.
Proof.
- intros P Q; destruct s; simpl; intros HP HQ; try exact I;
  try (destruct o; [ | exact I ]);
  Conj; repeat split; auto.
- intros P Q; destruct ls; simpl; intros HP HQ.
  + exact I.
  + Conj; split; auto.
Qed.

Lemma body_nodes_and:
  forall (P Q: expr -> Prop) (f: function),
  body_nodes P f -> body_nodes Q f -> body_nodes (fun r => P r /\ Q r) f.
Proof.
  unfold body_nodes; intros P Q f HP HQ.
  eapply stmt_exprs_mono; [ | exact (stmt_exprs_and _ _ _ HP HQ) ].
  cbv beta. intros a [A B]. apply expr_nodes_and; auto.
Qed.

(** If [P] implies [b], [exprlist_all P] implies [exprlist_forallb b]. *)

Lemma exprlist_all_forallb:
  forall (b: expr -> bool) (P: expr -> Prop),
  (forall r, P r -> b r = true) ->
  forall rl, exprlist_all P rl -> exprlist_forallb b rl = true.
Proof.
  intros b P BP. induction rl as [ | r1 rl ]; simpl; intros A.
- reflexivity.
- destruct A as [A1 A2]. rewrite (BP r1 A1). simpl. auto.
Qed.

(** * Sets of identifiers *)

(** If no identifier occurs twice in [l] and no identifier of [l] is in
  [seen], [add_norepet seen l] succeeds. *)

Lemma add_norepet_succeeds:
  forall l seen,
  list_norepet l -> (forall x, In x l -> seen!x = None) ->
  exists seen', add_norepet seen l = OK seen'.
Proof.
  induction l as [ | x l ]; simpl; intros seen N D.
- exists seen; auto.
- inv N. rewrite D by auto. apply IHl; auto.
  intros y IN. rewrite PTree.gso. auto. congruence.
Qed.

(** The set of the identifiers of a list in which no identifier occurs
  twice exists and contains the identifiers of the list. *)

Lemma add_norepet_empty_succeeds:
  forall l, list_norepet l ->
  exists s, add_norepet (PTree.empty unit) l = OK s
         /\ (forall x, In x l -> s!x = Some tt).
Proof.
  intros l N.
  destruct (add_norepet_succeeds l (PTree.empty unit) N) as (s & E).
  { intros; apply PTree.gempty. }
  exists s; split; auto.
  exploit add_norepet_sound; eauto. tauto.
Qed.

(** The name of a parameter or of a local variable of [f] is bound in
  [local_set f].  Every other identifier is unbound in [local_set f]. *)

Lemma local_set_local:
  forall f x, In x (locals f) -> exists ty, (local_set f)!x = Some ty.
Proof.
  unfold local_set, locals; intros.
  apply PTree_Properties.of_list_dom; auto.
Qed.

Lemma local_set_not_local:
  forall f x, ~ In x (locals f) -> (local_set f)!x = None.
Proof.
  intros f x N. destruct ((local_set f)!x) as [ty | ] eqn:E; auto.
  elim N. eapply local_set_in; eauto.
Qed.

(** * Global definitions *)

(** [known_runtime_b] is [false] of an identifier that is no known
  function of the run-time library. *)

Lemma known_runtime_b_complete:
  forall (p: program) x,
  ~ known_runtime p x -> known_runtime_b (prog_defmap p) x = false.
Proof.
  intros p x N. destruct (known_runtime_b (prog_defmap p) x) eqn:B; auto.
  elim N. apply known_runtime_b_true; auto.
Qed.

(** [global_defined] implies [defined_b]. *)

Lemma defined_b_complete:
  forall (p: program) x,
  global_defined p x -> defined_b (prog_defmap p) p.(prog_main) x = true.
Proof.
  unfold defined_b, global_defined; intros p x [IN | E].
- unfold prog_defs_names in IN. apply PTree_Properties.of_list_dom in IN.
  destruct IN as (g & D). unfold prog_defmap. rewrite D. auto.
- destruct ((prog_defmap p)!x); auto. apply proj_sumbool_is_true. exact E.
Qed.

(** [is_inline_external_b] is [false] of an identifier that is bound to
  no external function that the compiler inlines, and [inline_call_ok]
  holds when [inline_external] holds of every such function. *)

Lemma is_inline_external_b_complete:
  forall (p: program) x,
  ~ is_inline_external p x -> is_inline_external_b (prog_defmap p) x = false.
Proof.
  unfold is_inline_external_b, is_inline_external; intros p x N.
  destruct ((prog_defmap p)!x) as [ [ [ f | ef targs tres cc ] | v ] | ] eqn:D;
  auto.
  destruct (ef_inline ef) eqn:I; auto.
  elim N. exists ef, targs, tres, cc; auto.
Qed.

Lemma inline_call_ok_complete:
  forall (p: program) x ty n,
  (is_inline_external p x -> inline_external p x ty n) ->
  inline_call_ok (prog_defmap p) x ty n = true.
Proof.
  unfold inline_call_ok, is_inline_external, inline_external; intros p x ty n.
  destruct ((prog_defmap p)!x) as [ [ [ f | ef targs tres cc ] | v ] | ]; auto.
  destruct (ef_inline ef) eqn:I; auto.
  intros H. destruct H as (ef' & targs' & tres' & cc' & D' & I' & T & L).
  { exists ef, targs, tres, cc; auto. }
  inv D'.
  rewrite proj_sumbool_is_true by auto. simpl. apply Nat.eqb_refl.
Qed.
