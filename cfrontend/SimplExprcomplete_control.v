(** Completeness of the pass [SimplExpr]: the exits, the labels and the
  keys of the switches of the translation of a function.

  The statements that [SimplExpr] builds from an expression are built
  with [Ssequence] and [Sifthenelse] from [Sskip], [Sassign], [Sset],
  [Scall] and [Sbuiltin] ([transl_expr_jump_free]).  The test of a loop
  adds a [Sbreak], which stands in the loop.  The translation of a
  statement therefore keeps the exits enclosed ([transl_stmt_exits_ok]),
  has the labels and the targets of the [Sgoto] statements of the
  statement, in the same order ([transl_stmt_labels],
  [transl_stmt_gotos]), and keeps the keys of the switches in the range
  of the type of their argument ([transl_stmt_switch_keys]): the
  expression that translates the argument of a switch has the type of
  the argument.  The theorem [control_statement_holds] carries these
  facts to the translation of a function. *)

Require Import Coqlib Maps Integers Floats Values AST Memory Errors.
Require Import Ctypes Cop Csyntax Clight.
Require Import SimplExpr SimplExprspec.
Require Import Completeness Cshmgencomplete SimplExprcomplete SimplLocalscomplete.
Require Import SimplExprcomplete_temps SimplExprcomplete_support SimplExprcomplete_split.

(** * Statements without loop, switch, label and jump *)

(** [jump_free brk s]: the statement [s] is built with [Ssequence] and
  [Sifthenelse] from [Sskip], [Sassign], [Sset], [Scall] and [Sbuiltin],
  and from [Sbreak] when [brk] is [true].  Such a statement holds no
  loop, no switch, no label, no [Scontinue], no [Sreturn] and no
  [Sgoto]. *)

Fixpoint jump_free (brk: bool) (s: statement) : Prop :=
  match s with
  | Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ => True
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => jump_free brk s1 /\ jump_free brk s2
  | Sbreak => brk = true
  | _ => False
  end.

(** Its exits have a target wherever a [Sbreak] has one, and everywhere
  if it holds no [Sbreak]. *)

Lemma jump_free_exits_ok:
  forall b s, jump_free b s ->
  forall brk cnt, (b = true -> brk = true) -> exits_ok brk cnt s.
Proof.
  induction s; simpl; intros JF brk cnt IMP; auto; try contradiction.
- destruct JF; split; auto.
- destruct JF; split; auto.
Qed.

(** It has no label and no [Sgoto], and the clause on the keys of the
  switches holds of it. *)

Lemma jump_free_labels:
  forall b s, jump_free b s -> Cshmgencomplete.labels_of s = nil.
Proof.
  induction s; simpl; intros JF; auto; try contradiction.
- destruct JF as [A B]. rewrite IHs1, IHs2; auto.
- destruct JF as [A B]. rewrite IHs1, IHs2; auto.
Qed.

Lemma jump_free_gotos:
  forall b s, jump_free b s -> Cshmgencomplete.gotos_of s = nil.
Proof.
  induction s; simpl; intros JF; auto; try contradiction.
- destruct JF as [A B]. rewrite IHs1, IHs2; auto.
- destruct JF as [A B]. rewrite IHs1, IHs2; auto.
Qed.

Lemma jump_free_switch_keys:
  forall b s, jump_free b s -> Cshmgencomplete.switch_keys_in_range s.
Proof.
  induction s; simpl; intros JF; auto; try contradiction.
- destruct JF; split; auto.
- destruct JF; split; auto.
Qed.

(** A statement without [Sbreak] may stand where a [Sbreak] is
  allowed. *)

Lemma jump_free_break:
  forall s, jump_free false s -> forall b, jump_free b s.
Proof.
  induction s; simpl; intros JF b; auto; try discriminate.
- destruct JF; split; auto.
- destruct JF; split; auto.
Qed.

(** The constructions of the pass. *)

Lemma makeseq_jump_free:
  forall b sl, Forall (jump_free b) sl -> jump_free b (makeseq sl).
Proof.
  intros b.
  assert (REC: forall sl s, jump_free b s -> Forall (jump_free b) sl ->
               jump_free b (makeseq_rec s sl)).
  { induction sl; simpl; intros s JF ALL.
    - auto.
    - inv ALL. apply IHsl; simpl; auto. }
  intros. unfold makeseq. apply REC; simpl; auto.
Qed.

Lemma makeif_jump_free:
  forall b a s1 s2, jump_free b s1 -> jump_free b s2 -> jump_free b (makeif a s1 s2).
Proof.
  intros. unfold makeif.
  destruct (eval_simpl_expr a) as [v | ]; [ | simpl; auto ].
  destruct (bool_val v (typeof a) Mem.empty) as [[ | ] | ]; simpl; auto.
Qed.

Lemma make_set_jump_free:
  forall b bf t l, jump_free b (make_set bf t l).
Proof.
  intros. unfold make_set. destruct (chunk_for_volatile_type (typeof l) bf); simpl; auto.
Qed.

Lemma make_assign_jump_free:
  forall b bf l r, jump_free b (make_assign bf l r).
Proof.
  intros. unfold make_assign. destruct (chunk_for_volatile_type (typeof l) bf); simpl; auto.
Qed.

Lemma do_set_jump_free:
  forall b sd a, Forall (jump_free b) (do_set sd a).
Proof.
  induction sd; simpl; intros; constructor; simpl; auto.
Qed.

Lemma finish_jump_free:
  forall b dst sl a sl' a',
  finish dst sl a = (sl', a') -> Forall (jump_free b) sl -> Forall (jump_free b) sl'.
Proof.
  intros b dst sl a sl' a' E ALL. destruct dst; simpl in E; inv E; auto.
  apply Forall_app; split; auto. apply do_set_jump_free.
Qed.

Section TRANSL.

Variable ce: composite_env.

(** * The translation of an expression *)

Lemma transl_valof_jump_free:
  forall b ty a g sl a' g' i,
  transl_valof ce ty a g = Res (sl, a') g' i -> Forall (jump_free b) sl.
Proof.
  unfold transl_valof; intros.
  destruct (type_is_volatile ty); monInv H.
- constructor. apply make_set_jump_free. constructor.
- constructor.
Qed.

(** [jump_free_list] proves that every statement of a list that the
  translation of an expression returns satisfies [jump_free]. *)

Ltac jump_free_list :=
  repeat (first
    [ apply Forall_nil
    | apply Forall_cons
    | apply Forall_app; split
    | apply makeif_jump_free
    | apply makeseq_jump_free
    | apply make_set_jump_free
    | apply make_assign_jump_free
    | apply do_set_jump_free
    | solve [simpl; auto]
    | solve [eauto using transl_valof_jump_free]
    | match goal with
      | [ H: finish _ _ _ = (?sl, _) |- Forall _ ?sl ] =>
          eapply finish_jump_free; [ exact H | ]
      end ]).

(** The statements that translate an expression, for every
  destination.  The translation of a cast for its effects is the
  translation of its operand: the equation has no computation to
  invert, and the induction hypothesis applies to it as it stands. *)

Lemma transl_expr_jump_free:
  (forall r dst g sl a g' i,
   transl_expr ce dst r g = Res (sl, a) g' i -> Forall (jump_free false) sl)
  /\ (forall rl g sl al g' i,
   transl_exprlist ce rl g = Res (sl, al) g' i -> Forall (jump_free false) sl).
Proof.
  apply expr_exprlist_ind; intros;
  try (destruct dst); try (destruct v);
  try (match goal with
       | [ H: _ = Res _ _ _ |- _ ] => monInv H
       end);
  jump_free_list.
Qed.

(** The three uses of the translation of an expression in the
  translation of a statement. *)

Lemma transl_expression_jump_free:
  forall r g s a g' i,
  transl_expression ce r g = Res (s, a) g' i -> jump_free false s.
Proof.
  intros. monInv H. apply makeseq_jump_free.
  eapply (proj1 transl_expr_jump_free); eauto.
Qed.

Lemma transl_expression_typeof:
  forall r g s a g' i,
  transl_expression ce r g = Res (s, a) g' i ->
  expr_nodes annot_ok r ->
  typeof a = Csyntax.typeof r.
Proof.
  intros. monInv H. eapply transl_expr_typeof; eauto.
Qed.

Lemma transl_expr_stmt_jump_free:
  forall r g s g' i,
  transl_expr_stmt ce r g = Res s g' i -> jump_free false s.
Proof.
  intros. monInv H. apply makeseq_jump_free.
  eapply (proj1 transl_expr_jump_free); eauto.
Qed.

Lemma transl_if_jump_free:
  forall r g s g' i,
  transl_if ce r Sskip Sbreak g = Res s g' i -> jump_free true s.
Proof.
  intros. monInv H. apply makeseq_jump_free.
  apply Forall_app; split.
- eapply Forall_impl. 2: eapply (proj1 transl_expr_jump_free); eauto.
  intros; apply jump_free_break; auto.
- constructor. apply makeif_jump_free; simpl; auto. constructor.
Qed.

(** * The translation of a statement *)

(** [inv_transl_stmt] inverts the equation of the translation of a
  statement, then the test of [is_Sskip] in the translation of a
  conditional and of a [for] loop. *)

Ltac inv_transl_stmt :=
  match goal with
  | [ H: transl_stmt _ (Csyntax.Sdo _) _ = Res _ _ _ |- _ ] => simpl in H
  | [ H: transl_stmt _ (Csyntax.Sreturn ?o) _ = Res _ _ _ |- _ ] => destruct o; monInv H
  | [ H: transl_stmt _ _ _ = Res _ _ _ |- _ ] => monInv H
  | [ H: transl_lblstmt _ _ _ = Res _ _ _ |- _ ] => monInv H
  end;
  try (match goal with
       | [ H: (if proj_sumbool (is_Sskip ?s1) && proj_sumbool (is_Sskip ?s2) then _ else _) _
              = Res _ _ _ |- _ ] =>
           destruct (is_Sskip s1); [ destruct (is_Sskip s2) | ]; simpl in H; monInv H
       | [ H: (if is_Sskip ?s1 then _ else _) _ = Res _ _ _ |- _ ] =>
           destruct (is_Sskip s1); monInv H
       end);
  subst.

(** ** Exits *)

Lemma transl_stmt_exits_ok:
  (forall s g ts g' i,
   transl_stmt ce s g = Res ts g' i ->
   forall brk cnt, jumps_enclosed brk cnt s -> exits_ok brk cnt ts)
  /\ (forall ls g tls g' i,
   transl_lblstmt ce ls g = Res tls g' i ->
   forall brk cnt, jumps_enclosed_ls brk cnt ls -> exits_ok_ls brk cnt tls).
Proof.
  assert (EX: forall r g s a g' i, transl_expression ce r g = Res (s, a) g' i ->
              forall brk cnt, exits_ok brk cnt s).
  { intros. eapply jump_free_exits_ok. eapply transl_expression_jump_free; eauto.
    discriminate. }
  assert (ES: forall r g s g' i, transl_expr_stmt ce r g = Res s g' i ->
              forall brk cnt, exits_ok brk cnt s).
  { intros. eapply jump_free_exits_ok. eapply transl_expr_stmt_jump_free; eauto.
    discriminate. }
  assert (EI: forall r g s g' i, transl_if ce r Sskip Sbreak g = Res s g' i ->
              forall cnt, exits_ok true cnt s).
  { intros. eapply jump_free_exits_ok. eapply transl_if_jump_free; eauto. auto. }
  apply statement_lblstmts_ind; intros; inv_transl_stmt;
  match goal with
  | [ H: jumps_enclosed _ _ _ |- _ ] => simpl in H
  | [ H: jumps_enclosed_ls _ _ _ |- _ ] => simpl in H
  end;
  simpl; intuition eauto.
Qed.

(** ** Labels and targets of [Sgoto] statements *)

(** [rewrite_parts L] rewrites, in an equation between two lists, the
  list of every part of the translation of a statement: by the
  induction hypothesis for the translation of a substatement, and by
  the lemma [L] for a statement that is built from an expression. *)

Ltac rewrite_parts L :=
  repeat match goal with
  | [ IH: forall g ts g' i, transl_stmt _ ?s g = Res ts g' i -> _,
      H: transl_stmt _ ?s _ = Res _ _ _ |- _ ] =>
      apply IH in H; rewrite H; clear H
  | [ IH: forall g tls g' i, transl_lblstmt _ ?ls g = Res tls g' i -> _,
      H: transl_lblstmt _ ?ls _ = Res _ _ _ |- _ ] =>
      apply IH in H; rewrite H; clear H
  | [ H: transl_expression _ _ _ = Res _ _ _ |- _ ] =>
      apply transl_expression_jump_free in H; apply L in H; rewrite H; clear H
  | [ H: transl_expr_stmt _ _ _ = Res _ _ _ |- _ ] =>
      apply transl_expr_stmt_jump_free in H; apply L in H; rewrite H; clear H
  | [ H: transl_if _ _ _ _ _ = Res _ _ _ |- _ ] =>
      apply transl_if_jump_free in H; apply L in H; rewrite H; clear H
  end.

Lemma transl_stmt_labels:
  (forall s g ts g' i,
   transl_stmt ce s g = Res ts g' i ->
   Cshmgencomplete.labels_of ts = SimplExprcomplete.labels_of s)
  /\ (forall ls g tls g' i,
   transl_lblstmt ce ls g = Res tls g' i ->
   Cshmgencomplete.labels_of_ls tls = SimplExprcomplete.labels_of_ls ls).
Proof.
  apply statement_lblstmts_ind; intros; inv_transl_stmt; simpl;
  rewrite_parts jump_free_labels;
  simpl; rewrite ? app_nil_r; auto.
Qed.

Lemma transl_stmt_gotos:
  (forall s g ts g' i,
   transl_stmt ce s g = Res ts g' i ->
   Cshmgencomplete.gotos_of ts = SimplExprcomplete.gotos_of s)
  /\ (forall ls g tls g' i,
   transl_lblstmt ce ls g = Res tls g' i ->
   Cshmgencomplete.gotos_of_ls tls = SimplExprcomplete.gotos_of_ls ls).
Proof.
  apply statement_lblstmts_ind; intros; inv_transl_stmt; simpl;
  rewrite_parts jump_free_gotos;
  simpl; rewrite ? app_nil_r; auto.
Qed.

(** ** Keys of the switches *)

(** The translation of the cases of a switch keeps their keys. *)

Lemma transl_lblstmt_keys:
  forall m ls g tls g' i,
  transl_lblstmt ce ls g = Res tls g' i ->
  SimplExprcomplete.case_keys_in_range m ls ->
  Cshmgencomplete.keys_in_range m tls.
Proof.
  induction ls; intros until i; intros TR K; monInv TR; simpl in K; simpl.
- auto.
- destruct o; intuition eauto.
Qed.

(** The expression that translates the argument of a switch has the
  type of the argument, when the type annotations of the argument
  agree with the types of the operands. *)

Lemma transl_stmt_switch_keys:
  (forall s g ts g' i,
   transl_stmt ce s g = Res ts g' i ->
   stmt_exprs (expr_nodes annot_ok) s ->
   SimplExprcomplete.switch_keys_in_range s ->
   Cshmgencomplete.switch_keys_in_range ts)
  /\ (forall ls g tls g' i,
   transl_lblstmt ce ls g = Res tls g' i ->
   lblstmts_exprs (expr_nodes annot_ok) ls ->
   SimplExprcomplete.switch_keys_in_range_ls ls ->
   Cshmgencomplete.switch_keys_in_range_ls tls).
Proof.
  assert (EX: forall r g s a g' i, transl_expression ce r g = Res (s, a) g' i ->
              Cshmgencomplete.switch_keys_in_range s).
  { intros. eapply jump_free_switch_keys. eapply transl_expression_jump_free; eauto. }
  assert (ES: forall r g s g' i, transl_expr_stmt ce r g = Res s g' i ->
              Cshmgencomplete.switch_keys_in_range s).
  { intros. eapply jump_free_switch_keys. eapply transl_expr_stmt_jump_free; eauto. }
  assert (EI: forall r g s g' i, transl_if ce r Sskip Sbreak g = Res s g' i ->
              Cshmgencomplete.switch_keys_in_range s).
  { intros. eapply jump_free_switch_keys. eapply transl_if_jump_free; eauto. }
  apply statement_lblstmts_ind; intros; inv_transl_stmt;
  repeat match goal with
  | [ H: stmt_exprs _ _ |- _ ] => progress simpl in H
  | [ H: lblstmts_exprs _ _ |- _ ] => progress simpl in H
  | [ H: SimplExprcomplete.switch_keys_in_range _ |- _ ] => progress simpl in H
  | [ H: SimplExprcomplete.switch_keys_in_range_ls _ |- _ ] => progress simpl in H
  end;
  simpl; intuition eauto.
  (* Sswitch: the keys of the cases *)
  match goal with
  | [ EQ: transl_expression _ _ _ = Res (_, ?a) _ _
      |- Cshmgencomplete.keys_in_range (switch_modulus (typeof ?a)) _ ] =>
      rewrite (transl_expression_typeof _ _ _ _ _ _ EQ) by assumption
  end.
  eapply transl_lblstmt_keys; eauto.
Qed.

End TRANSL.

(** * The translation of a function *)

Theorem control_statement_holds: control_statement.
Proof.
  unfold control_statement. intros ce f tf TF.
  destruct (transl_function_inv ce f tf TF) as (g & tbody & g' & i & T & NIL & E).
  subst tf. unfold function_of; simpl.
  split; [ | split ].
- intros JE. eapply (proj1 (transl_stmt_exits_ok ce)); eauto.
- intros [NOREP INCL].
  unfold Cshmgencomplete.labels_wf; simpl.
  rewrite (proj1 (transl_stmt_labels ce) _ _ _ _ _ T).
  rewrite (proj1 (transl_stmt_gotos ce) _ _ _ _ _ T).
  split; assumption.
- intros AN KEYS. eapply (proj1 (transl_stmt_switch_keys ce)); eauto.
Qed.
