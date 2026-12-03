(** Soundness of the check of the well-formedness of CompCert C programs:
  lemmas on the functions that the checks share. *)

From Coq Require Import String.
Require Import Coqlib Errors Maps Integers AST Values Builtins Iteration.
Require Import Ctypes Cop Csyntax.
Require Import Completeness.
Require Cshmgencomplete Selectioncomplete.
Require Import Ctyping SimplExprcomplete Cwfcheck.

Local Open Scope error_monad_scope.

(** * Results of checks *)

(** If [check_all chk l] succeeds, [chk] succeeds on every element of [l]. *)

Lemma check_all_sound:
  forall (A: Type) (chk: A -> res unit) (l: list A),
  check_all chk l = OK tt ->
  forall a, In a l -> chk a = OK tt.
Proof.
  induction l as [ | a1 l]; simpl; intros CHK a IN.
- contradiction.
- monadInv CHK. destruct x. destruct IN as [E | IN]. congruence. auto.
Qed.

(** A result with a longer error message succeeds only if the original
  result succeeds. *)

Lemma in_function_inv:
  forall (A: Type) (id: ident) (r: res A) (x: A),
  in_function id r = OK x -> r = OK x.
Proof.
  intros. destruct r; simpl in H; congruence.
Qed.

Lemma in_clause_inv:
  forall (A: Type) (c: string) (r: res A) (x: A),
  in_clause c r = OK x -> r = OK x.
Proof.
  intros. destruct r; simpl in H; congruence.
Qed.

(** The tactic [CheckInv] decomposes the hypotheses that say that a
  sequence of checks succeeded: a [bind] gives one hypothesis for each
  of its two parts, [in_function] and [in_clause] are removed, and a
  conditional whose second branch is an error gives the fact that its
  condition holds, in a hypothesis named [COND]. *)

Ltac CheckInv1 :=
  match goal with
  | [ H: Error _ = OK _ |- _ ] => discriminate H
  | [ H: OK _ = OK _ |- _ ] => inv H
  | [ x: unit |- _ ] => destruct x
  | [ H: bind _ _ = OK _ |- _ ] => monadInv1 H
  | [ H: in_function _ _ = OK _ |- _ ] => apply in_function_inv in H
  | [ H: in_clause _ _ = OK _ |- _ ] => apply in_clause_inv in H
  | [ H: (if ?b then _ else Error _) = OK _ |- _ ] =>
      let C := fresh "COND" in
      revert H; destruct b eqn:C; intro H; [ | discriminate H ]
  end.

Ltac CheckInv := repeat CheckInv1.

(** The tactic [CheckCase H] applies to a hypothesis [H] that says that
  a case analysis on a term returned [OK]: it performs the case
  analysis on this term, names [CASE] the equation of each case, and
  removes the cases in which [H] is an error. *)

Ltac CheckCase H :=
  match type of H with
  | match ?t with _ => _ end = OK _ =>
      let C := fresh "CASE" in
      revert H; destruct t eqn:C; intro H; try discriminate H
  end.

(** * Traversals of expressions and statements *)

(** If [check_expr_nodes chk a] succeeds and [chk] is sound for a
  predicate [P], then [P] holds of every node of [a]. *)

Section EXPR_NODES.

Variable chk: expr -> res unit.
Variable P: expr -> Prop.
Hypothesis chk_sound: forall a, chk a = OK tt -> P a.

Lemma check_expr_nodes_sound:
  forall a, check_expr_nodes chk a = OK tt -> expr_nodes P a
with check_exprlist_nodes_sound:
  forall rl, check_exprlist_nodes chk rl = OK tt -> exprlist_nodes P rl.
Proof.
- destruct a; simpl; intros CHK; CheckInv; repeat split; eauto.
- destruct rl; simpl; intros CHK.
  + exact I.
  + CheckInv; split; eauto.
Qed.

End EXPR_NODES.

(** If [check_stmt_exprs chk s] succeeds and [chk] is sound for a
  predicate [P], then [P] holds of every expression of [s]. *)

Section STMT_EXPRS.

Variable chk: expr -> res unit.
Variable P: expr -> Prop.
Hypothesis chk_sound: forall a, chk a = OK tt -> P a.

Lemma check_stmt_exprs_sound:
  forall s, check_stmt_exprs chk s = OK tt -> stmt_exprs P s
with check_lblstmts_exprs_sound:
  forall ls, check_lblstmts_exprs chk ls = OK tt -> lblstmts_exprs P ls.
Proof.
- destruct s; simpl; intros CHK; try exact I;
  try (destruct o; [ | exact I ]);
  CheckInv; repeat split; eauto.
- destruct ls; simpl; intros CHK.
  + exact I.
  + CheckInv; split; eauto.
Qed.

End STMT_EXPRS.

(** The traversals are monotone in the predicate. *)

Lemma expr_nodes_mono:
  forall (P Q: expr -> Prop), (forall a, P a -> Q a) ->
  forall a, expr_nodes P a -> expr_nodes Q a
with exprlist_nodes_mono:
  forall (P Q: expr -> Prop), (forall a, P a -> Q a) ->
  forall rl, exprlist_nodes P rl -> exprlist_nodes Q rl.
Proof.
- intros P Q HPQ; destruct a; simpl; intros [A B]; split; eauto;
  repeat (match goal with [ H: _ /\ _ |- _ ] => destruct H end);
  repeat split; eauto.
- intros P Q HPQ; destruct rl; simpl; intros H.
  + exact I.
  + destruct H; split; eauto.
Qed.

Lemma stmt_exprs_mono:
  forall (P Q: expr -> Prop), (forall a, P a -> Q a) ->
  forall s, stmt_exprs P s -> stmt_exprs Q s
with lblstmts_exprs_mono:
  forall (P Q: expr -> Prop), (forall a, P a -> Q a) ->
  forall ls, lblstmts_exprs P ls -> lblstmts_exprs Q ls.
Proof.
- intros P Q HPQ; destruct s; simpl; intros H; try exact I;
  try (destruct o; [ | exact I ]);
  repeat (match goal with [ H: _ /\ _ |- _ ] => destruct H end);
  repeat split; eauto.
- intros P Q HPQ; destruct ls; simpl; intros H.
  + exact I.
  + destruct H; split; eauto.
Qed.

Lemma body_nodes_mono:
  forall (P Q: expr -> Prop) (f: function),
  (forall a, P a -> Q a) -> body_nodes P f -> body_nodes Q f.
Proof.
  unfold body_nodes; intros. eapply stmt_exprs_mono; [ | eauto ].
  intros. eapply expr_nodes_mono; eauto.
Qed.

(** If [chk] is sound for [P], the nodes of every expression of the
  body of [f] satisfy [P] when the traversal of the body succeeds. *)

Lemma check_body_nodes_sound:
  forall (chk: expr -> res unit) (P: expr -> Prop) (f: function),
  (forall a, chk a = OK tt -> P a) ->
  check_stmt_exprs (check_expr_nodes chk) f.(fn_body) = OK tt ->
  body_nodes P f.
Proof.
  unfold body_nodes; intros. eapply check_stmt_exprs_sound; eauto.
  intros. eapply check_expr_nodes_sound; eauto.
Qed.

(** If [b] implies [P], [exprlist_forallb b] implies [exprlist_all P]. *)

Lemma exprlist_forallb_all:
  forall (b: expr -> bool) (P: expr -> Prop),
  (forall r, b r = true -> P r) ->
  forall rl, exprlist_forallb b rl = true -> exprlist_all P rl.
Proof.
  induction rl; simpl; intros.
- exact I.
- InvBooleans. split; auto.
Qed.

(** * Sets of identifiers *)

(** If [add_norepet seen l] succeeds, no identifier occurs twice in [l],
  no identifier of [l] is in [seen], and the result contains [seen]
  and the identifiers of [l]. *)

Lemma add_norepet_sound:
  forall l seen seen',
  add_norepet seen l = OK seen' ->
  list_norepet l
  /\ (forall x, In x l -> seen'!x = Some tt)
  /\ (forall x, seen!x = Some tt -> seen'!x = Some tt)
  /\ (forall x, In x l -> seen!x = None).
Proof.
  induction l as [ | x l ]; simpl; intros seen seen' H.
- inv H. split. constructor. split. tauto. split; auto. tauto.
- destruct (seen!x) as [ [] | ] eqn:S; try discriminate.
  exploit IHl; eauto. intros (A & B & C & D).
  split; [ | split; [ | split ] ].
  + constructor; auto. intros IN. exploit D; eauto. rewrite PTree.gss; congruence.
  + intros y [E | IN]. subst y. apply C. apply PTree.gss. auto.
  + intros y E. apply C. rewrite PTree.gso; auto. congruence.
  + intros y [E | IN]. congruence. exploit D; eauto. rewrite PTree.gsspec.
    destruct (peq y x); congruence.
Qed.

(** The result of [add_norepet seen l] contains nothing else. *)

Lemma add_norepet_complete:
  forall l seen seen' x u,
  add_norepet seen l = OK seen' -> seen'!x = Some u ->
  In x l \/ seen!x = Some u.
Proof.
  induction l as [ | y l ]; simpl; intros seen seen' x u H G.
- inv H. auto.
- destruct (seen!y) as [ [] | ] eqn:S; try discriminate.
  exploit IHl; eauto. intros [IN | E]. auto.
  rewrite PTree.gsspec in E. destruct (peq x y); auto.
Qed.

(** The two properties of the set of the identifiers of a list. *)

Lemma add_norepet_empty_norepet:
  forall l s, add_norepet (PTree.empty unit) l = OK s -> list_norepet l.
Proof.
  intros. exploit add_norepet_sound; eauto. tauto.
Qed.

Lemma add_norepet_empty_in:
  forall l s x u,
  add_norepet (PTree.empty unit) l = OK s -> s!x = Some u -> In x l.
Proof.
  intros. exploit add_norepet_complete; eauto. intros [IN | E]. auto.
  rewrite PTree.gempty in E; discriminate.
Qed.

(** An identifier is bound in [local_set f] if and only if it is the
  name of a parameter or of a local variable of [f]. *)

Lemma local_set_in:
  forall f x ty, (local_set f)!x = Some ty -> In x (locals f).
Proof.
  unfold local_set, locals; intros.
  apply PTree_Properties.in_of_list in H.
  change x with (fst (x, ty)). apply in_map; auto.
Qed.

Lemma local_set_none:
  forall f x, (local_set f)!x = None -> ~ In x (locals f).
Proof.
  unfold local_set, locals; intros f x N IN.
  apply PTree_Properties.of_list_dom in IN. destruct IN as (ty & S). congruence.
Qed.

(** * Global definitions *)

(** [known_runtime_b] decides [known_runtime]. *)

Lemma known_runtime_b_true:
  forall (p: program) x,
  known_runtime_b (prog_defmap p) x = true -> known_runtime p x.
Proof.
  unfold known_runtime_b, known_runtime; intros p x.
  destruct ((prog_defmap p)!x) as [ [ [ f | ef targs tres cc ] | v ] | ];
  try (intros B; discriminate B).
  destruct ef; try (intros B; discriminate B).
  destruct (lookup_builtin_function name sg) as [bf | ] eqn:L;
  try (intros B; discriminate B).
  intros _. exists name, sg, targs, tres, cc, bf; auto.
Qed.

Lemma known_runtime_b_false:
  forall (p: program) x,
  known_runtime_b (prog_defmap p) x = false -> ~ known_runtime p x.
Proof.
  unfold known_runtime_b, known_runtime;
  intros p x B (name & sg & targs & tres & cc & bf & D & L).
  rewrite D in B. cbv beta iota in B. rewrite L in B. discriminate B.
Qed.

(** [defined_b] implies [global_defined]. *)

Lemma defined_b_sound:
  forall (p: program) x,
  defined_b (prog_defmap p) p.(prog_main) x = true -> global_defined p x.
Proof.
  unfold defined_b, global_defined; intros p x.
  destruct ((prog_defmap p)!x) as [g | ] eqn:D; intros B.
- left. apply in_prog_defmap in D. unfold prog_defs_names.
  change x with (fst (x, g)). apply in_map; auto.
- right. InvBooleans. auto.
Qed.

(** [is_inline_external_b] decides [is_inline_external], and
  [inline_call_ok] gives [inline_external] for an external function
  that the compiler inlines. *)

Lemma is_inline_external_b_false:
  forall (p: program) x,
  is_inline_external_b (prog_defmap p) x = false -> ~ is_inline_external p x.
Proof.
  unfold is_inline_external_b, is_inline_external;
  intros p x B (ef & targs & tres & cc & D & I).
  rewrite D in B. cbv beta iota in B. congruence.
Qed.

Lemma inline_call_ok_sound:
  forall (p: program) x ty n,
  inline_call_ok (prog_defmap p) x ty n = true ->
  is_inline_external p x -> inline_external p x ty n.
Proof.
  unfold inline_call_ok, is_inline_external, inline_external;
  intros p x ty n B (ef & targs & tres & cc & D & I).
  rewrite D in B. cbv beta iota in B. rewrite I in B. InvBooleans.
  exists ef, targs, tres, cc. intuition auto. apply Nat.eqb_eq; auto.
Qed.
