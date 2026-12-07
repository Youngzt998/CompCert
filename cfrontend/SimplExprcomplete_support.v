(** Completeness of the pass [SimplExpr]: definitions and lemmas that
  the files of the proof share.

  - The inversion of a successful computation of the monad of
    [SimplExpr] (the tactic [monInv]).
  - The traversals of [SimplExprcomplete] are monotone in the predicate
    ([body_nodes_impl]), and an induction principle for the statements
    of CompCert C with their labeled statements
    ([statement_lblstmts_ind]).
  - What the typing clause of the predicate of CompCert C gives on the
    body of a function: the typing of the body ([wf_program_wt_function]),
    the typing of every node of the body ([wf_program_typed_nodes]),
    and the three facts on the two rules that differ from [Ctyping]
    ([evar_local_type],
    [evar_global_defined], [builtin_result_type]).
  - The agreement of the type annotations of a node with the types of
    its operands ([annot_ok]) and what the pass makes of it: the
    expression that translates [r] for its value has the type of [r]
    ([transl_expr_typeof]).
  - A program and its image: the global definitions correspond one to
    one ([transl_program_defs]), the pass succeeds on the program when
    it succeeds on every function ([transl_program_succeeds_gen]), and
    the clauses on the global definitions carry over to the image
    ([transl_program_globdefs]). *)

Require Import Coqlib Maps Integers Floats Values AST Memory Errors.
Require Import Ctypes Cop Csyntax Clight.
Require Import SimplExpr SimplExprspec.
Require Import Completeness Cshmgencomplete SimplExprcomplete SimplLocalscomplete.
Require Ctyping.

(** * Inversion of a computation of the monad *)

(** [monInv H] inverts a hypothesis [H: m g = Res x g' i] where [m] is
  built with [ret], [error], [bind] and [bind2] of [SimplExpr], as the
  tactic [monadInv] of [SimplExprspec] does inside that file. *)

Ltac monInv1 H :=
  match type of H with
  | (Res _ _ _ = Res _ _ _) =>
      inversion H; clear H; try subst
  | (@SimplExpr.ret _ _ _ = Res _ _ _) =>
      inversion H; clear H; try subst
  | (@SimplExpr.error _ _ _ = Res _ _ _) =>
      inversion H
  | (SimplExpr.bind ?F ?G ?Z = Res ?X ?Z' ?I) =>
      let x := fresh "x" in (
      let z := fresh "z" in (
      let I1 := fresh "I" in (
      let I2 := fresh "I" in (
      let EQ1 := fresh "EQ" in (
      let EQ2 := fresh "EQ" in (
      destruct (bind_inversion _ _ F G X Z Z' I H) as [x [z [I1 [I2 [EQ1 EQ2]]]]];
      clear H;
      try (monInv1 EQ2)))))))
   | (SimplExpr.bind2 ?F ?G ?Z = Res ?X ?Z' ?I) =>
      let x := fresh "x" in (
      let y := fresh "y" in (
      let z := fresh "z" in (
      let I1 := fresh "I" in (
      let I2 := fresh "I" in (
      let EQ1 := fresh "EQ" in (
      let EQ2 := fresh "EQ" in (
      destruct (bind2_inversion _ _ _ F G X Z Z' I H) as [x [y [z [I1 [I2 [EQ1 EQ2]]]]]];
      clear H;
      try (monInv1 EQ2))))))))
 end.

Ltac monInv H :=
  match type of H with
  | (@SimplExpr.ret _ _ _ = Res _ _ _) => monInv1 H
  | (@SimplExpr.error _ _ _ = Res _ _ _) => monInv1 H
  | (SimplExpr.bind ?F ?G ?Z = Res ?X ?Z' ?I) => monInv1 H
  | (SimplExpr.bind2 ?F ?G ?Z = Res ?X ?Z' ?I) => monInv1 H
  | (?F _ _ _ _ _ _ _ _ = Res _ _ _) =>
      ((progress simpl in H) || unfold F in H); monInv1 H
  | (?F _ _ _ _ _ _ _ = Res _ _ _) =>
      ((progress simpl in H) || unfold F in H); monInv1 H
  | (?F _ _ _ _ _ _ = Res _ _ _) =>
      ((progress simpl in H) || unfold F in H); monInv1 H
  | (?F _ _ _ _ _ = Res _ _ _) =>
      ((progress simpl in H) || unfold F in H); monInv1 H
  | (?F _ _ _ _ = Res _ _ _) =>
      ((progress simpl in H) || unfold F in H); monInv1 H
  | (?F _ _ _ = Res _ _ _) =>
      ((progress simpl in H) || unfold F in H); monInv1 H
  | (?F _ _ = Res _ _ _) =>
      ((progress simpl in H) || unfold F in H); monInv1 H
  | (?F _ = Res _ _ _) =>
      ((progress simpl in H) || unfold F in H); monInv1 H
  end.

(** * Traversals *)

(** The traversals of expressions and statements are monotone in the
  predicate. *)

Lemma expr_nodes_impl:
  forall (P Q: Csyntax.expr -> Prop), (forall a, P a -> Q a) ->
  forall a, expr_nodes P a -> expr_nodes Q a
with exprlist_nodes_impl:
  forall (P Q: Csyntax.expr -> Prop), (forall a, P a -> Q a) ->
  forall rl, exprlist_nodes P rl -> exprlist_nodes Q rl.
Proof.
- intros P Q HPQ; destruct a; simpl; intros [A B]; split; eauto;
  repeat (match goal with [ H: _ /\ _ |- _ ] => destruct H end);
  repeat split; eauto.
- intros P Q HPQ; destruct rl; simpl; intros H.
  + exact I.
  + destruct H; split; eauto.
Qed.

Lemma stmt_exprs_impl:
  forall (P Q: Csyntax.expr -> Prop), (forall a, P a -> Q a) ->
  forall s, stmt_exprs P s -> stmt_exprs Q s
with lblstmts_exprs_impl:
  forall (P Q: Csyntax.expr -> Prop), (forall a, P a -> Q a) ->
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

Lemma body_nodes_impl:
  forall (P Q: Csyntax.expr -> Prop) (f: Csyntax.function),
  (forall a, P a -> Q a) -> body_nodes P f -> body_nodes Q f.
Proof.
  unfold body_nodes; intros. eapply stmt_exprs_impl; [ | eauto ].
  intros. eapply expr_nodes_impl; eauto.
Qed.

(** Induction over the statements of CompCert C and their labeled
  statements. *)

Scheme statement_ind2 := Induction for Csyntax.statement Sort Prop
  with lblstmts_ind2 := Induction for Csyntax.labeled_statements Sort Prop.
Combined Scheme statement_lblstmts_ind from statement_ind2, lblstmts_ind2.

(** * The typing of the nodes of a function body *)

Section TYPED_NODES.

Variable ce: composite_env.
Variable ge: Ctyping.typenv.
Variable lv: list (ident * type).

(** [typed_node a]: the expression [a] is well typed, as an r-value or
  as an l-value. *)

Definition typed_node (a: Csyntax.expr) : Prop :=
  SimplExprcomplete.wt_rvalue ce ge lv a \/ SimplExprcomplete.wt_lvalue ce ge lv a.

(** Every node of a well-typed expression is well typed. *)

Lemma typed_expr_nodes:
  (forall a, typed_node a -> expr_nodes typed_node a)
  /\ (forall al, SimplExprcomplete.wt_exprlist ce ge lv al -> exprlist_nodes typed_node al).
Proof.
  apply expr_exprlist_ind; simpl; intros;
  try (match goal with
       | [ H: typed_node _ |- _ ] =>
           split; [ exact H | destruct H as [H | H]; inv H ]
       | [ H: SimplExprcomplete.wt_exprlist _ _ _ _ |- _ ] => inv H
       end);
  repeat split; auto;
  match goal with
  | [ IH: typed_node ?r -> expr_nodes typed_node ?r |- expr_nodes typed_node ?r ] =>
      apply IH; solve [ left; assumption | right; assumption ]
  end.
Qed.

Lemma wt_rvalue_nodes:
  forall a, SimplExprcomplete.wt_rvalue ce ge lv a -> expr_nodes typed_node a.
Proof.
  intros. apply (proj1 typed_expr_nodes). left; auto.
Qed.

(** Every node of every expression of a well-typed statement is well
  typed. *)

Lemma wt_stmt_nodes:
  forall rt s,
  SimplExprcomplete.wt_stmt ce ge lv rt s -> stmt_exprs (expr_nodes typed_node) s
with wt_lblstmts_nodes:
  forall rt ls,
  SimplExprcomplete.wt_lblstmts ce ge lv rt ls -> lblstmts_exprs (expr_nodes typed_node) ls.
Proof.
- clear wt_stmt_nodes. intros rt.
  induction s; intros WT; inv WT; simpl; auto using wt_rvalue_nodes.
  eauto using wt_rvalue_nodes.
- clear wt_lblstmts_nodes. intros rt.
  induction ls; intros WT; inv WT; simpl; eauto.
Qed.

End TYPED_NODES.

(** * What the typing clause gives *)

(** The types of the global identifiers of a program, with which its
  functions are typed. *)

Definition global_types (p: Csyntax.program) : Ctyping.typenv :=
  Ctyping.bind_globdef (PTree.empty type) p.(prog_defs).

(** Every function that a well-formed program defines is well typed. *)

Lemma wf_program_wt_function:
  forall p id f,
  SimplExprcomplete.wf_program p -> In (id, Gfun (Internal f)) p.(prog_defs) ->
  SimplExprcomplete.wt_function p.(prog_comp_env) (global_types p) f.
Proof.
  intros p id f (WT & _) IN. inv WT.
  match goal with
  | [ H: forall id fd, In (id, Gfun fd) _ -> _ |- _ ] => generalize (H _ _ IN)
  end.
  intros WF. inv WF. assumption.
Qed.

(** Every node of its body is well typed. *)

Lemma wt_function_typed_nodes:
  forall ce ge f,
  SimplExprcomplete.wt_function ce ge f ->
  body_nodes (typed_node ce ge (Csyntax.fn_params f ++ Csyntax.fn_vars f)) f.
Proof.
  intros ce ge f WT. inv WT. unfold body_nodes. eapply wt_stmt_nodes; eauto.
Qed.

Lemma wf_program_typed_nodes:
  forall p id f,
  SimplExprcomplete.wf_program p -> In (id, Gfun (Internal f)) p.(prog_defs) ->
  body_nodes (typed_node p.(prog_comp_env) (global_types p)
                         (Csyntax.fn_params f ++ Csyntax.fn_vars f)) f.
Proof.
  intros. apply wt_function_typed_nodes. eapply wf_program_wt_function; eauto.
Qed.

(** A variable is typed as an l-value. *)

Lemma typed_node_evar:
  forall ce ge lv x ty,
  typed_node ce ge lv (Csyntax.Evar x ty) ->
  SimplExprcomplete.wt_lvalue ce ge lv (Csyntax.Evar x ty).
Proof.
  intros ce ge lv x ty [WT | WT]. inv WT. exact WT.
Qed.

(** A use of a parameter or of a local variable has the type of the
  declaration. *)

Lemma norepet_fst_inj:
  forall (A: Type) (l: list (ident * A)) x a b,
  list_norepet (map fst l) -> In (x, a) l -> In (x, b) l -> a = b.
Proof.
  induction l as [ | [y c] l]; simpl; intros x a b NOREP IN1 IN2.
- contradiction.
- inv NOREP. destruct IN1 as [E1 | IN1]; destruct IN2 as [E2 | IN2].
  + congruence.
  + inv E1. elim H1. change x with (fst (x, b)). apply in_map; auto.
  + inv E2. elim H1. change x with (fst (x, a)). apply in_map; auto.
  + eauto.
Qed.

Lemma evar_local_type:
  forall ce ge lv x ty ty',
  SimplExprcomplete.wt_lvalue ce ge lv (Csyntax.Evar x ty) ->
  list_norepet (map fst lv) ->
  In (x, ty') lv ->
  ty = ty'.
Proof.
  intros ce ge lv x ty ty' WT NOREP IN.
  inversion WT as [ | x0 ty0 IN' | x0 ty0 ty'' NOTIN B | | ]; subst.
- eapply norepet_fst_inj; eauto.
- elim NOTIN. change x with (fst (x, ty')). apply in_map; auto.
Qed.

(** An identifier that is no parameter and no local variable names a
  definition of the program. *)

Lemma bind_globdef_inv:
  forall l e x ty,
  (Ctyping.bind_globdef e l)!x = Some ty -> In x (map fst l) \/ e!x = Some ty.
Proof.
  induction l as [ | [id g] l]; simpl; intros e x ty B.
- auto.
- destruct g; apply IHl in B; (destruct B as [B | B]; [ auto | ]);
  rewrite PTree.gsspec in B; destruct (peq x id); auto.
Qed.

Lemma evar_global_defined:
  forall (p: Csyntax.program) lv x ty,
  SimplExprcomplete.wt_lvalue p.(prog_comp_env) (global_types p) lv (Csyntax.Evar x ty) ->
  ~ In x (map fst lv) ->
  In x (prog_defs_names p).
Proof.
  intros p lv x ty WT NOTIN.
  inversion WT as [ | x0 ty0 IN | x0 ty0 ty' NOTIN' B | | ]; subst.
- elim NOTIN. change x with (fst (x, ty)). apply in_map; auto.
- apply bind_globdef_inv in B. destruct B as [IN | B].
  + exact IN.
  + rewrite PTree.gempty in B. discriminate.
Qed.

(** The machine type of the result of a builtin function is that of
  its type annotation. *)

Lemma builtin_result_type:
  forall ef tyargs ty,
  builtin_result_ok ef tyargs ty -> proj_sig_res (ef_sig ef) = typ_of_type ty.
Proof.
  intros ef tyargs ty [[A B] | [A B]].
- unfold proj_sig_res. rewrite A. exact B.
- subst ef. unfold proj_sig_res; simpl. apply proj_inj_type.
Qed.

(** * Type annotations *)

(** [annot_ok a]: the type annotation of the node [a] is the type of
  the operand whose value the node returns.  [SimplExpr] builds the
  translation of these five nodes from the type of the operand. *)

Definition annot_ok (a: Csyntax.expr) : Prop :=
  match a with
  | Csyntax.Evalof l ty => ty = Csyntax.typeof l
  | Csyntax.Ecomma _ r2 ty => ty = Csyntax.typeof r2
  | Csyntax.Eassign l _ ty => ty = Csyntax.typeof l
  | Csyntax.Eassignop _ l _ _ ty => ty = Csyntax.typeof l
  | Csyntax.Epostincr _ l ty => ty = Csyntax.typeof l
  | _ => True
  end.

Lemma typed_node_annot_ok:
  forall ce ge lv a, typed_node ce ge lv a -> annot_ok a.
Proof.
  intros ce ge lv a [WT | WT]; inv WT; simpl; auto.
Qed.

Lemma wt_function_annot_ok:
  forall ce ge f,
  SimplExprcomplete.wt_function ce ge f -> body_nodes annot_ok f.
Proof.
  intros. eapply body_nodes_impl.
  2: eapply wt_function_typed_nodes; eauto.
  intros; eapply typed_node_annot_ok; eauto.
Qed.

Lemma wf_program_annot_ok:
  forall p id f,
  SimplExprcomplete.wf_program p -> In (id, Gfun (Internal f)) p.(prog_defs) ->
  body_nodes annot_ok f.
Proof.
  intros. eapply wt_function_annot_ok. eapply wf_program_wt_function; eauto.
Qed.

(** The types of the expressions that the smart constructors build. *)

Lemma typeof_Ederef':
  forall a ty, typeof (Ederef' a ty) = ty.
Proof.
  unfold Ederef'; intros; destruct a; simpl; auto.
  destruct (type_eq ty (typeof a)); auto.
Qed.

Lemma typeof_Eaddrof':
  forall a ty, typeof (Eaddrof' a ty) = ty.
Proof.
  unfold Eaddrof'; intros; destruct a; simpl; auto.
  destruct (type_eq ty (typeof a)); auto.
Qed.

Lemma typeof_make_assign_value:
  forall bf a, typeof (make_assign_value bf a) = typeof a.
Proof.
  intros. destruct bf; simpl; auto.
  unfold make_normalize. destruct (intsize_eq sz IBool || signedness_eq sg Unsigned); auto.
Qed.

(** The expression that translates [r] for its value has the type of
  [r].  This fails for a destination [For_set]: the translation of a
  conditional expression then returns a dummy expression of type
  [int]. *)

Lemma transl_valof_typeof:
  forall ce ty a g sl b g' I,
  transl_valof ce ty a g = Res (sl, b) g' I ->
  typeof a = ty -> typeof b = ty.
Proof.
  unfold transl_valof; intros.
  destruct (type_is_volatile ty); monInv H; auto.
Qed.

Lemma transl_expr_typeof:
  forall ce r g sl a g' I,
  transl_expr ce For_val r g = Res (sl, a) g' I ->
  expr_nodes annot_ok r ->
  typeof a = Csyntax.typeof r.
Proof.
  induction r; intros until I; intros TR AN; simpl in AN.
- (* Eval *)
  simpl in TR. destruct v; monInv TR; auto.
- (* Evar *)
  monInv TR; auto.
- (* Efield *)
  monInv TR; auto.
- (* Evalof *)
  monInv TR. destruct AN as (A1 & A2). simpl in A1; subst ty.
  eapply transl_valof_typeof; eauto.
- (* Ederef *)
  monInv TR. simpl. apply typeof_Ederef'.
- (* Eaddrof *)
  monInv TR. simpl. apply typeof_Eaddrof'.
- (* Eunop *)
  monInv TR; auto.
- (* Ebinop *)
  monInv TR; auto.
- (* Ecast *)
  monInv TR; auto.
- (* Eseqand *)
  monInv TR; auto.
- (* Eseqor *)
  monInv TR; auto.
- (* Econdition *)
  monInv TR; auto.
- (* Esizeof *)
  monInv TR; auto.
- (* Ealignof *)
  monInv TR; auto.
- (* Eassign *)
  monInv TR. destruct AN as (A1 & A2). simpl in A1; subst ty.
  simpl. apply typeof_make_assign_value.
- (* Eassignop *)
  monInv TR. destruct AN as (A1 & A2). simpl in A1; subst ty.
  simpl. apply typeof_make_assign_value.
- (* Epostincr *)
  monInv TR. destruct AN as (A1 & A2). simpl in A1; subst ty.
  auto.
- (* Ecomma *)
  monInv TR. destruct AN as (A1 & A2 & A3). simpl in A1; subst ty.
  simpl. eauto.
- (* Ecall *)
  monInv TR; auto.
- (* Ebuiltin *)
  monInv TR; auto.
- (* Eloc *)
  monInv TR.
- (* Eparen *)
  monInv TR.
Qed.

(** * A program and its image *)

(** [transl_globdef_rel ce g g']: the definition [g'] is the image of
  the definition [g]: a function definition becomes its image by
  [transl_fundef]; a variable is unchanged. *)

Definition transl_globdef_rel (ce: composite_env)
    (g: globdef Csyntax.fundef type) (g': globdef Clight.fundef type) : Prop :=
  match g with
  | Gfun fd => exists fd', g' = Gfun fd' /\ transl_fundef ce fd = OK fd'
  | Gvar v => g' = Gvar v
  end.

(** The same for a definition with its name. *)

Definition transl_ident_globdef_rel (ce: composite_env)
    (d: ident * globdef Csyntax.fundef type)
    (d': ident * globdef Clight.fundef type) : Prop :=
  fst d = fst d' /\ transl_globdef_rel ce (snd d) (snd d').

Lemma transf_globdefs_rel:
  forall ce (defs: list (ident * globdef Csyntax.fundef type)) defs',
  transf_globdefs (fun (_: ident) fd => transl_fundef ce fd)
                  (fun (_: ident) (v: type) => OK v) defs = OK defs' ->
  list_forall2 (transl_ident_globdef_rel ce) defs defs'.
Proof.
  induction defs as [ | [id g] defs]; simpl; intros defs' T.
- inv T. constructor.
- destruct g as [fd | v].
  + destruct (transl_fundef ce fd) as [tfd | msg] eqn:TF; try discriminate.
    Errors.monadInv T. constructor; auto.
    split; simpl; eauto.
  + unfold transf_globvar in T. simpl in T. Errors.monadInv T. constructor; auto.
    split; simpl; auto. destruct v; reflexivity.
Qed.

Lemma transl_program_defs:
  forall p p', transl_program p = OK p' ->
  list_forall2 (transl_ident_globdef_rel p.(prog_comp_env)) p.(prog_defs) p'.(prog_defs).
Proof.
  unfold transl_program; intros p p' T. Errors.monadInv T.
  unfold transform_partial_program, transform_partial_program2 in EQ.
  Errors.monadInv EQ. simpl. apply transf_globdefs_rel; auto.
Qed.

Lemma transl_program_comp_env:
  forall p p', transl_program p = OK p' -> prog_comp_env p' = prog_comp_env p.
Proof.
  unfold transl_program; intros p p' T. Errors.monadInv T. reflexivity.
Qed.

Lemma transl_program_main:
  forall p p', transl_program p = OK p' -> prog_main p' = prog_main p.
Proof.
  unfold transl_program; intros p p' T. Errors.monadInv T.
  unfold transform_partial_program, transform_partial_program2 in EQ.
  Errors.monadInv EQ. reflexivity.
Qed.

Lemma transl_program_public:
  forall p p', transl_program p = OK p' -> prog_public p' = prog_public p.
Proof.
  unfold transl_program; intros p p' T. Errors.monadInv T.
  unfold transform_partial_program, transform_partial_program2 in EQ.
  Errors.monadInv EQ. reflexivity.
Qed.

Remark transl_globdef_rel_names:
  forall ce l l', list_forall2 (transl_ident_globdef_rel ce) l l' -> map fst l' = map fst l.
Proof.
  induction 1; simpl; auto. destruct H as [A B]. congruence.
Qed.

Lemma transl_program_names:
  forall p p', transl_program p = OK p' -> prog_defs_names p' = prog_defs_names p.
Proof.
  intros. unfold prog_defs_names; simpl.
  eapply transl_globdef_rel_names. apply transl_program_defs; auto.
Qed.

Remark list_forall2_length_z:
  forall (A B: Type) (P: A -> B -> Prop) l1 l2,
  list_forall2 P l1 l2 -> list_length_z l2 = list_length_z l1.
Proof.
  induction 1. auto. rewrite ! list_length_z_cons. congruence.
Qed.

Lemma transl_program_defs_length:
  forall p p', transl_program p = OK p' ->
  list_length_z (prog_defs p') = list_length_z (prog_defs p).
Proof.
  intros. eapply list_forall2_length_z. apply transl_program_defs; auto.
Qed.

(** A definition of the image comes from a definition of the program. *)

Lemma transl_program_internal_inv:
  forall p p' id tf, transl_program p = OK p' ->
  In (id, Gfun (Internal tf)) (prog_defs p') ->
  exists f, In (id, Gfun (Internal f)) (prog_defs p)
         /\ transl_function p.(prog_comp_env) f = OK tf.
Proof.
  intros.
  destruct (list_forall2_in_right _ (transl_program_defs _ _ H) H0)
    as ([id1 g1] & IN & A & B).
  simpl in *. subst id1. destruct g1 as [fd | v].
  - destruct B as (fd' & E & T). inv E.
    destruct fd as [f | ef targs tres cc]; simpl in T.
    + Errors.monadInv T. exists f; auto.
    + inv T.
  - discriminate.
Qed.

Lemma transl_program_external_inv:
  forall p p' id ef targs tres cc, transl_program p = OK p' ->
  In (id, Gfun (External ef targs tres cc)) (prog_defs p') ->
  In (id, Gfun (External ef targs tres cc)) (prog_defs p).
Proof.
  intros.
  destruct (list_forall2_in_right _ (transl_program_defs _ _ H) H0)
    as ([id1 g1] & IN & A & B).
  simpl in *. subst id1. destruct g1 as [fd | v].
  - destruct B as (fd' & E & T). inv E.
    destruct fd as [f | ef1 targs1 tres1 cc1]; simpl in T.
    + Errors.monadInv T.
    + inv T. auto.
  - discriminate.
Qed.

Lemma transl_program_var_inv:
  forall p p' id v, transl_program p = OK p' ->
  In (id, Gvar v) (prog_defs p') -> In (id, Gvar v) (prog_defs p).
Proof.
  intros.
  destruct (list_forall2_in_right _ (transl_program_defs _ _ H) H0)
    as ([id1 g1] & IN & A & B).
  simpl in *. subst id1. destruct g1 as [fd | v1].
  - destruct B as (fd' & E & T). discriminate.
  - inv B. auto.
Qed.

(** The definition that an identifier is bound to in the image is the
  image of the definition that it is bound to in the program. *)

Lemma transl_program_defmap:
  forall p p' id, transl_program p = OK p' ->
  option_rel (transl_globdef_rel p.(prog_comp_env))
             (prog_defmap p)!id (prog_defmap p')!id.
Proof.
  intros. unfold prog_defmap; simpl.
  apply PTree_Properties.of_list_related. apply transl_program_defs; auto.
Qed.

(** An identifier is bound to an external function in the image
  exactly when it is bound to the same external function in the
  program. *)

Lemma transl_program_defmap_external:
  forall p p' id ef targs tres cc, transl_program p = OK p' ->
  (prog_defmap p)!id = Some (Gfun (External ef targs tres cc)) ->
  (prog_defmap p')!id = Some (Gfun (External ef targs tres cc)).
Proof.
  intros p p' id ef targs tres cc TP E.
  generalize (transl_program_defmap _ _ id TP). intros R.
  rewrite E in R. inv R.
  match goal with
  | [ HR: transl_globdef_rel _ _ _ |- _ ] => destruct HR as (fd' & E1 & E2)
  end.
  simpl in E2. inv E2. reflexivity.
Qed.

Lemma transl_program_defmap_external_inv:
  forall p p' id ef targs tres cc, transl_program p = OK p' ->
  (prog_defmap p')!id = Some (Gfun (External ef targs tres cc)) ->
  (prog_defmap p)!id = Some (Gfun (External ef targs tres cc)).
Proof.
  intros p p' id ef targs tres cc TP E.
  generalize (transl_program_defmap _ _ id TP). intros R.
  rewrite E in R. inv R.
  match goal with
  | [ HR: transl_globdef_rel _ ?g _ |- _ ] => destruct g as [fd | v]; simpl in HR
  end.
  - match goal with
    | [ HR: exists fd', _ |- _ ] => destruct HR as (fd' & E1 & E2)
    end.
    inv E1. destruct fd as [f | ef1 targs1 tres1 cc1]; simpl in E2.
    + Errors.monadInv E2.
    + inv E2. reflexivity.
  - discriminate.
Qed.

(** The clauses on identifiers carry over to the image. *)

Lemma transl_program_global_defined:
  forall p p' id, transl_program p = OK p' ->
  global_defined p id -> global_defined p' id.
Proof.
  unfold global_defined; intros p p' id TP D.
  rewrite (transl_program_names _ _ TP).
  simpl in *. rewrite (transl_program_main _ _ TP). exact D.
Qed.

Lemma transl_program_known_runtime_inv:
  forall p p' id, transl_program p = OK p' ->
  Cshmgencomplete.known_runtime p' id -> SimplExprcomplete.known_runtime p id.
Proof.
  unfold Cshmgencomplete.known_runtime, SimplExprcomplete.known_runtime;
  intros p p' id TP (name & sg & targs & tres & cc & bf & A & B).
  exists name, sg, targs, tres, cc, bf; split; auto.
  eapply transl_program_defmap_external_inv; eauto.
Qed.

(** The clauses on the global definitions carry over to the image. *)

Theorem transl_program_globdefs:
  forall p p',
  transl_program p = OK p' ->
     (SimplExprcomplete.externals_well_declared p -> Cshmgencomplete.externals_well_declared p')
  /\ (SimplExprcomplete.helpers_declared p -> Cshmgencomplete.helpers_declared p')
  /\ (public_defined p -> public_defined p')
  /\ (SimplExprcomplete.init_refs_ok p -> Cshmgencomplete.init_refs_ok p')
  /\ (defs_count_bounded p -> defs_count_bounded p').
Proof.
  intros p p' TP. split; [| split; [| split; [| split]]].
  - intros EXT id ef targs tres cc IN. eapply EXT.
    eapply transl_program_external_inv; eauto.
  - intros HELP name sg IN.
    destruct (HELP name sg IN) as (id & targs & tres & cc & D).
    exists id, targs, tres, cc. eapply transl_program_defmap_external; eauto.
  - intros PUB id IN. eapply transl_program_global_defined; eauto. apply PUB.
    simpl in *. rewrite (transl_program_public _ _ TP) in IN. exact IN.
  - intros INIT id v id' ofs IN INI.
    destruct (INIT id v id' ofs (transl_program_var_inv _ _ _ _ TP IN) INI) as [A B].
    split.
    + eapply transl_program_global_defined; eauto.
    + intro K. elim B. eapply transl_program_known_runtime_inv; eauto.
  - unfold defs_count_bounded. intros B.
    change (AST.prog_defs (program_of_program p')) with (prog_defs p').
    rewrite (transl_program_defs_length _ _ TP). exact B.
Qed.

(** [transl_program] succeeds when [transl_function] succeeds on every
  function that the program defines. *)

Lemma transf_globdefs_succeeds:
  forall ce (defs: list (ident * globdef Csyntax.fundef type)),
  (forall id f, In (id, Gfun (Internal f)) defs -> exists tf, transl_function ce f = OK tf) ->
  exists defs',
  transf_globdefs (fun (_: ident) fd => transl_fundef ce fd)
                  (fun (_: ident) (v: type) => OK v) defs = OK defs'.
Proof.
  induction defs as [ | [id g] defs]; simpl; intros.
  - eauto.
  - destruct IHdefs as [defs' E]. { intros; eapply H; eauto. }
    destruct g as [fd | v].
    + destruct fd as [f | ef targs tres cc].
      * destruct (H id f) as [tf TF]; auto. simpl. rewrite TF. simpl. rewrite E. simpl. eauto.
      * simpl. rewrite E. simpl. eauto.
    + simpl. rewrite E. simpl. eauto.
Qed.

Lemma transl_program_succeeds_gen:
  forall p,
  (forall id f, In (id, Gfun (Internal f)) (prog_defs p) ->
     exists tf, transl_function p.(prog_comp_env) f = OK tf) ->
  exists p', transl_program p = OK p'.
Proof.
  intros p H.
  destruct (transf_globdefs_succeeds p.(prog_comp_env) (prog_defs p) H) as [defs' E].
  unfold transl_program, transform_partial_program, transform_partial_program2. simpl.
  rewrite E. simpl. eauto.
Qed.
