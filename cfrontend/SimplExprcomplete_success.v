(** Completeness of the pass [SimplExpr]: [SimplExpr.transl_function]
  succeeds on a function whose nodes are source forms, resolve their
  members and have agreeing annotations.

  The pass fails at an [Eloc], at an [Eparen], at an [Eval] of a
  pointer or of [Vundef], and when [is_bitfield_access] receives a
  member access whose member has no designator in the type of the
  expression that the pass built for the struct or union.  The first
  three are no source forms.  For the fourth, the l-value that
  [is_bitfield_access] receives is an expression that a translation
  returned, and every member access inside such an expression resolves
  ([efield_ok]): the pass builds a member access at an [Efield] node
  only, from the translation of the operand for its value, which has
  the type of the operand ([transl_expr_typeof]); the other
  constructions of the pass keep the member accesses of their operands
  or build none.

  The proof shows that the translation of an expression succeeds from
  every generator and for every destination, and returns such an
  expression ([transl_expr_succeeds]); the translation of a statement
  then succeeds from every generator ([transl_stmt_succeeds]), and
  [transl_function_succeeds] of [SimplExprcomplete_temps] concludes. *)

Require Import Coqlib Maps Integers Floats Values AST Memory Errors.
Require Import Ctypes Cop Csyntax Clight.
Require Import SimplExpr SimplExprspec.
Require Import Completeness Cshmgencomplete SimplExprcomplete SimplLocalscomplete.
Require Import SimplExprcomplete_temps SimplExprcomplete_support SimplExprcomplete_types.
Require Import SimplExprcomplete_split.

(** * Computations of the monad that succeed *)

(** [succeeds P m]: from every generator, the computation [m] returns
  a result that satisfies [P]. *)

Definition succeeds {A: Type} (P: A -> Prop) (m: mon A) : Prop :=
  forall g, exists a g' I, m g = Res a g' I /\ P a.

Lemma ret_succeeds:
  forall (A: Type) (P: A -> Prop) (x: A), P x -> succeeds P (ret x).
Proof.
  intros A P x Px g. unfold ret. exists x, g, (Ple_refl (gen_next g)). auto.
Qed.

Lemma gensym_succeeds:
  forall ty, succeeds (fun _ => True) (gensym ty).
Proof.
  intros ty g. unfold gensym.
  exists (gen_next g), (mkgenerator (Pos.succ (gen_next g)) ((gen_next g, ty) :: gen_trail g)),
         (Ple_succ (gen_next g)).
  auto.
Qed.

Lemma bind_succeeds:
  forall (A B: Type) (Q: A -> Prop) (P: B -> Prop) (m: mon A) (f: A -> mon B),
  succeeds Q m -> (forall x, Q x -> succeeds P (f x)) -> succeeds P (bind m f).
Proof.
  intros A B Q P m f Hm Hf g. unfold bind.
  destruct (Hm g) as (a & g1 & I1 & E1 & Qa). rewrite E1.
  destruct (Hf a Qa g1) as (b & g2 & I2 & E2 & Pb). rewrite E2.
  exists b, g2, (Ple_trans _ _ _ I1 I2). auto.
Qed.

Lemma bind2_succeeds:
  forall (A B C: Type) (Q: A * B -> Prop) (P: C -> Prop)
         (m: mon (A * B)) (f: A -> B -> mon C),
  succeeds Q m -> (forall x y, Q (x, y) -> succeeds P (f x y)) -> succeeds P (bind2 m f).
Proof.
  intros. unfold bind2. eapply bind_succeeds; eauto.
  intros [x y] Qxy; simpl; auto.
Qed.

(** * Conjunction of two predicates over the nodes *)

Lemma expr_nodes_conj:
  forall (P Q: Csyntax.expr -> Prop),
  (forall a, expr_nodes P a -> expr_nodes Q a -> expr_nodes (fun a => P a /\ Q a) a)
  /\ (forall al, exprlist_nodes P al -> exprlist_nodes Q al ->
                 exprlist_nodes (fun a => P a /\ Q a) al).
Proof.
  intros P Q. apply expr_exprlist_ind; simpl; intros; intuition auto.
Qed.

Lemma stmt_exprs_conj:
  forall (P Q: Csyntax.expr -> Prop),
  (forall s, stmt_exprs P s -> stmt_exprs Q s -> stmt_exprs (fun a => P a /\ Q a) s)
  /\ (forall ls, lblstmts_exprs P ls -> lblstmts_exprs Q ls ->
                 lblstmts_exprs (fun a => P a /\ Q a) ls).
Proof.
  intros P Q. apply statement_lblstmts_ind; simpl; intros;
  try (match goal with o: option Csyntax.expr |- _ => destruct o end);
  intuition auto.
Qed.

Section SUCCESS.

Variable ce: composite_env.

(** * Member accesses that resolve *)

(** [efield_ok a]: every member access inside the expression [a] of
  Clight designates a member that has an offset and a bit-field
  designator in the type of the expression accessed. *)

Fixpoint efield_ok (a: expr) : Prop :=
  match a with
  | Efield a1 f _ =>
      (exists ofs bf, field_designator ce (typeof a1) f = OK (ofs, bf)) /\ efield_ok a1
  | Ederef a1 _ | Eaddrof a1 _ | Eunop _ a1 _ | Ecast a1 _ => efield_ok a1
  | Ebinop _ a1 a2 _ => efield_ok a1 /\ efield_ok a2
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _
  | Evar _ _ | Etempvar _ _ | Esizeof _ _ | Ealignof _ _ => True
  end.

(** The smart constructors of the pass keep the property. *)

Lemma efield_ok_Ederef':
  forall a ty, efield_ok a -> efield_ok (Ederef' a ty).
Proof.
  unfold Ederef'; intros. destruct a; auto.
  destruct (type_eq ty (typeof a)); auto.
Qed.

Lemma efield_ok_Eaddrof':
  forall a ty, efield_ok a -> efield_ok (Eaddrof' a ty).
Proof.
  unfold Eaddrof'; intros. destruct a; auto.
  destruct (type_eq ty (typeof a)); auto.
Qed.

Lemma efield_ok_make_assign_value:
  forall bf t ty, efield_ok (make_assign_value bf (Etempvar t ty)).
Proof.
  intros. destruct bf; simpl; auto.
  unfold make_normalize.
  destruct (intsize_eq sz IBool || signedness_eq sg Unsigned); simpl; auto.
Qed.

(** [is_bitfield_access] succeeds on an expression whose member
  accesses resolve. *)

Lemma is_bitfield_access_succeeds:
  forall a, efield_ok a -> succeeds (fun _ => True) (is_bitfield_access ce a).
Proof.
  intros a OKa g.
  destruct a; try (exists Full, g, (Ple_refl (gen_next g)); split; [reflexivity | exact I]).
  destruct OKa as ((ofs & bf & FD) & _).
  rewrite (is_bitfield_access_field ce a i t g ofs bf FD). eauto.
Qed.

(** The result of the translation of an expression: a list of
  statements and an expression whose member accesses resolve. *)

Definition expr_post (p: list statement * expr) : Prop := efield_ok (snd p).

Lemma transl_valof_succeeds:
  forall ty a, efield_ok a -> succeeds expr_post (transl_valof ce ty a).
Proof.
  intros ty a OKa. unfold transl_valof. destruct (type_is_volatile ty).
- eapply bind_succeeds. apply gensym_succeeds. intros t _.
  eapply bind_succeeds. apply is_bitfield_access_succeeds; auto. intros bf _.
  apply ret_succeeds. exact I.
- apply ret_succeeds. exact OKa.
Qed.

Lemma temp_for_sd_succeeds:
  forall ty sd, succeeds (fun _ => True) (temp_for_sd ty sd).
Proof.
  intros. unfold temp_for_sd. destruct (type_eq ty (sd_head_type sd)).
  apply ret_succeeds; exact I. apply gensym_succeeds.
Qed.

(** * The translation of an expression succeeds *)

(** [node_ok a]: the three hypotheses of the statement at the node [a]. *)

Definition node_ok (a: Csyntax.expr) : Prop :=
  source_form a /\ field_resolves ce a /\ annot_ok a.

(** The result of a translation for the value of [r]: moreover, the
  expression has the type of [r]. *)

Definition val_post (r: Csyntax.expr) (p: list statement * expr) : Prop :=
  efield_ok (snd p) /\ typeof (snd p) = Csyntax.typeof r.

Lemma transl_expr_val_succeeds:
  forall r,
  expr_nodes node_ok r ->
  succeeds expr_post (transl_expr ce For_val r) ->
  succeeds (val_post r) (transl_expr ce For_val r).
Proof.
  intros r N S g. destruct (S g) as ([sl a] & g' & I & E & OKa).
  exists (sl, a), g', I. split; auto. split; auto.
  simpl. eapply transl_expr_typeof; eauto.
  eapply expr_nodes_impl; [ | eexact N ]. intros a0 (_ & _ & AN); exact AN.
Qed.

Local Opaque bind bind2 ret error gensym is_bitfield_access transl_valof temp_for_sd
             makeseq makeif finish do_set Ederef' Eaddrof' make_assign_value
             make_assign make_set transl_incrdecr.

(** The hypotheses on the nodes of the operands, and the induction
  hypotheses applied to them. *)

Ltac node_hyps :=
  repeat match goal with
  | H: _ /\ _ |- _ => destruct H
  end;
  repeat match goal with
  | IH: expr_nodes node_ok ?r -> _, H: expr_nodes node_ok ?r |- _ => specialize (IH H)
  | IH: exprlist_nodes node_ok ?rl -> _, H: exprlist_nodes node_ok ?rl |- _ => specialize (IH H)
  end.

Ltac succ_post :=
  first [ exact I
        | red; rewrite ?snd_finish; simpl;
          auto using efield_ok_Ederef', efield_ok_Eaddrof', efield_ok_make_assign_value ].

Ltac succ_step :=
  match goal with
  | |- succeeds _ (bind2 (transl_expr _ _ _) _) =>
      eapply bind2_succeeds;
      [ solve [eauto] | let P := fresh "POST" in intros ? ? P; red in P; simpl in P ]
  | |- succeeds _ (bind2 (transl_exprlist _ _) _) =>
      eapply bind2_succeeds; [ solve [eauto] | intros ? ? _ ]
  | |- succeeds _ (bind2 (transl_valof _ _ _) _) =>
      eapply bind2_succeeds;
      [ apply transl_valof_succeeds; assumption
      | let P := fresh "POST" in intros ? ? P; red in P; simpl in P ]
  | |- succeeds _ (bind (gensym _) _) =>
      eapply bind_succeeds; [ apply gensym_succeeds | intros ? _ ]
  | |- succeeds _ (bind (temp_for_sd _ _) _) =>
      eapply bind_succeeds; [ apply temp_for_sd_succeeds | intros ? _ ]
  | |- succeeds _ (bind (is_bitfield_access _ _) _) =>
      eapply bind_succeeds; [ apply is_bitfield_access_succeeds; assumption | intros ? _ ]
  | |- succeeds _ (ret _) => apply ret_succeeds; succ_post
  | |- succeeds _ (transl_expr _ _ _) => solve [eauto]
  | |- succeeds _ (match ?d with For_val => _ | For_effects => _ | For_set _ => _ end) =>
      destruct d
  end.

Lemma transl_expr_succeeds:
  (forall r, expr_nodes node_ok r ->
     forall dst, succeeds expr_post (transl_expr ce dst r))
  /\ (forall rl, exprlist_nodes node_ok rl ->
     succeeds (fun _ => True) (transl_exprlist ce rl)).
Proof.
  apply expr_exprlist_ind; simpl; intros; node_hyps.
- (* Eval *)
  match goal with H: node_ok _ |- _ => destruct H as (SF & _ & _) end.
  destruct v; simpl in SF; try contradiction; repeat succ_step.
- (* Evar *)
  repeat succ_step.
- (* Efield *)
  match goal with H: node_ok _ |- _ => destruct H as (_ & FR & _) end.
  simpl in FR.
  eapply bind2_succeeds. apply transl_expr_val_succeeds; eauto.
  intros sl a (OKa & TY). simpl in OKa, TY.
  apply ret_succeeds. red. rewrite snd_finish. simpl. split; auto.
  rewrite TY. exact FR.
- (* Evalof *)
  repeat succ_step.
- (* Ederef *)
  repeat succ_step.
- (* Eaddrof *)
  repeat succ_step.
- (* Eunop *)
  repeat succ_step.
- (* Ebinop *)
  repeat succ_step.
- (* Ecast *)
  repeat succ_step.
- (* Eseqand *)
  repeat succ_step.
- (* Eseqor *)
  repeat succ_step.
- (* Econdition *)
  repeat succ_step.
- (* Esizeof *)
  repeat succ_step.
- (* Ealignof *)
  repeat succ_step.
- (* Eassign *)
  repeat succ_step.
- (* Eassignop *)
  repeat succ_step.
- (* Epostincr *)
  repeat succ_step.
- (* Ecomma *)
  repeat succ_step.
- (* Ecall *)
  repeat succ_step.
- (* Ebuiltin *)
  repeat succ_step.
- (* Eloc *)
  match goal with H: node_ok _ |- _ => destruct H as (SF & _ & _) end.
  simpl in SF; contradiction.
- (* Eparen *)
  match goal with H: node_ok _ |- _ => destruct H as (SF & _ & _) end.
  simpl in SF; contradiction.
- (* Enil *)
  repeat succ_step.
- (* Econs *)
  repeat succ_step.
Qed.

(** * The translation of a statement succeeds *)

Lemma transl_expression_succeeds:
  forall r, expr_nodes node_ok r -> succeeds (fun _ => True) (transl_expression ce r).
Proof.
  intros; unfold transl_expression. eapply bind2_succeeds.
  apply (proj1 transl_expr_succeeds); auto.
  intros; apply ret_succeeds; exact I.
Qed.

Lemma transl_expr_stmt_succeeds:
  forall r, expr_nodes node_ok r -> succeeds (fun _ => True) (transl_expr_stmt ce r).
Proof.
  intros; unfold transl_expr_stmt. eapply bind2_succeeds.
  apply (proj1 transl_expr_succeeds); auto.
  intros; apply ret_succeeds; exact I.
Qed.

Lemma transl_if_succeeds:
  forall r s1 s2, expr_nodes node_ok r -> succeeds (fun _ => True) (transl_if ce r s1 s2).
Proof.
  intros; unfold transl_if. eapply bind2_succeeds.
  apply (proj1 transl_expr_succeeds); auto.
  intros; apply ret_succeeds; exact I.
Qed.

Local Opaque transl_expression transl_expr_stmt transl_if.

Ltac stmt_hyps :=
  repeat match goal with
  | H: _ /\ _ |- _ => destruct H
  end;
  repeat match goal with
  | IH: stmt_exprs _ ?s -> _, H: stmt_exprs _ ?s |- _ => specialize (IH H)
  | IH: lblstmts_exprs _ ?ls -> _, H: lblstmts_exprs _ ?ls |- _ => specialize (IH H)
  end.

Ltac succ_stmt_step :=
  match goal with
  | |- succeeds _ (bind2 (transl_expression _ _) _) =>
      eapply bind2_succeeds; [ apply transl_expression_succeeds; assumption | intros ? ? _ ]
  | |- succeeds _ (bind (transl_if _ _ _ _) _) =>
      eapply bind_succeeds; [ apply transl_if_succeeds; assumption | intros ? _ ]
  | |- succeeds _ (bind _ _) =>
      eapply bind_succeeds; [ eassumption | intros ? _ ]
  | |- succeeds _ (ret _) => apply ret_succeeds; exact I
  | |- succeeds _ (transl_expr_stmt _ _) => apply transl_expr_stmt_succeeds; assumption
  | |- succeeds _ (if ?b then _ else _) => destruct b
  end.

Lemma transl_stmt_succeeds:
  (forall s, stmt_exprs (expr_nodes node_ok) s ->
     succeeds (fun _ => True) (transl_stmt ce s))
  /\ (forall ls, lblstmts_exprs (expr_nodes node_ok) ls ->
     succeeds (fun _ => True) (transl_lblstmt ce ls)).
Proof.
  apply statement_lblstmts_ind; simpl; intros;
  try (match goal with o: option Csyntax.expr |- _ => destruct o end);
  stmt_hyps; repeat succ_stmt_step.
Qed.

End SUCCESS.

(** * The statement *)

(** The three hypotheses of the statement give [node_ok] at every node
  of the body. *)

Lemma body_node_ok:
  forall ce f,
  body_nodes source_form f ->
  body_nodes (field_resolves ce) f ->
  body_nodes annot_ok f ->
  stmt_exprs (expr_nodes (node_ok ce)) (Csyntax.fn_body f).
Proof.
  unfold body_nodes; intros ce f SF FR AN.
  pose proof (proj1 (stmt_exprs_conj _ _) _ FR AN) as C1.
  pose proof (proj1 (stmt_exprs_conj _ _) _ SF C1) as C2.
  eapply stmt_exprs_impl; [ | eexact C2 ].
  simpl. intros a (A & B & C).
  pose proof (proj1 (expr_nodes_conj _ _) _ B C) as D1.
  exact (proj1 (expr_nodes_conj _ _) _ A D1).
Qed.

Theorem success_holds: success_statement.
Proof.
  intros ce f SF FR AN.
  destruct (proj1 (transl_stmt_succeeds ce) _ (body_node_ok ce f SF FR AN) (initial_generator tt))
    as (tbody & g' & I & T & _).
  eapply transl_function_succeeds; eauto.
Qed.
