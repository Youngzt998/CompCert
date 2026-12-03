(** Completeness of the pass [SimplExpr]: the invariants of the
  translation of a well-typed expression.

  The typing of the translation of an expression is proved by
  induction over the typing derivation of the expression
  ([wt_expr_ind3]).  This file defines what the induction proves of an
  r-value ([rvalue_inv]), of an l-value ([lvalue_inv]) and of a list of
  expressions ([exprlist_inv]), for a fixed assignment [te] of machine
  types to the temporaries, and the tactics that the cases of the
  induction share.

  A node of type [void] is translated for its effects only: the
  invariant of an r-value takes as a hypothesis that the type of the
  node is not [void] when the destination is not [For_effects], and the
  cases show it for the operands that they translate for their value.
  An l-value is always translated for its value, and its type may be
  [void] where its value is not read. *)

Require Import Coqlib Maps Integers Floats Values AST Memory Errors.
Require Import Ctypes Cop Csyntax Clight.
Require Import SimplExpr SimplExprspec.
Require Import Completeness Cshmgencomplete SimplExprcomplete SimplLocalscomplete.
Require Ctyping.
Require Import SimplExprcomplete_temps SimplExprcomplete_support SimplExprcomplete_types.
Require Import SimplExprcomplete_typing_constr.

(** Induction over the typing derivations of r-values, l-values and
  lists of expressions. *)

Scheme wt_rvalue_ind3 := Minimality for SimplExprcomplete.wt_rvalue Sort Prop
  with wt_lvalue_ind3 := Minimality for SimplExprcomplete.wt_lvalue Sort Prop
  with wt_exprlist_ind3 := Minimality for SimplExprcomplete.wt_exprlist Sort Prop.
Combined Scheme wt_expr_ind3 from wt_rvalue_ind3, wt_lvalue_ind3, wt_exprlist_ind3.

(** * The clauses on the nodes *)

(** [clauses ce a]: the clauses of [SimplExprcomplete.wf_function] on
  the node [a] that the typing of the translation uses. *)

Definition clauses (ce: composite_env) (a: Csyntax.expr) : Prop :=
  field_resolves ce a /\ addrof_full ce a /\ assign_complete ce a
  /\ pointer_arith_complete ce a /\ sizeof_complete ce a
  /\ call_ok a /\ builtin_ok a.

(** * The invariants *)

(** [lvalue_bf ce l bf]: [bf] is the bit-field designator of the
  l-value [l]. *)

Definition lvalue_bf (ce: composite_env) (l: Csyntax.expr) (bf: bitfield) : Prop :=
  match l with
  | Csyntax.Efield r f _ =>
      exists ofs, field_designator ce (Csyntax.typeof r) f = OK (ofs, bf)
  | _ => bf = Full
  end.

(** The translation of an r-value [r] for the destination [dst]: the
  statements are well typed, and the expression is an r-value when the
  destination is [For_val]. *)

Definition rvalue_inv (ce: composite_env) (te: ident -> AST.typ) (rt: type)
                      (r: Csyntax.expr) : Prop :=
  forall dst g sl a g' I,
  transl_expr ce dst r g = Res (sl, a) g' I ->
  te_agrees te g' ->
  expr_nodes (clauses ce) r ->
  (dst <> For_effects -> Csyntax.typeof r <> Tvoid) ->
  (forall sd, dst = For_set sd -> sd_wt te (Csyntax.typeof r) sd) ->
  Forall (Cshmgencomplete.wt_stmt ce te rt) sl
  /\ (dst = For_val -> Cshmgencomplete.wt_rvalue ce te a).

(** The translation of an l-value [l]: the statements are well typed,
  and the expression is an l-value with the designator of [l]. *)

Definition lvalue_inv (ce: composite_env) (te: ident -> AST.typ) (rt: type)
                      (l: Csyntax.expr) : Prop :=
  forall g sl a g' I,
  transl_expr ce For_val l g = Res (sl, a) g' I ->
  te_agrees te g' ->
  expr_nodes (clauses ce) l ->
  Forall (Cshmgencomplete.wt_stmt ce te rt) sl
  /\ exists bf, Cshmgencomplete.wt_lvalue ce te a bf
             /\ lvalue_bf ce l bf
             /\ bf_type bf (Csyntax.typeof l).

(** The translation of a list of expressions, none of type [void]:
  the statements are well typed, and the expressions are r-values that
  have the types of the expressions of the list. *)

Definition exprlist_inv (ce: composite_env) (te: ident -> AST.typ) (rt: type)
                        (rl: Csyntax.exprlist) : Prop :=
  forall g sl al g' I,
  transl_exprlist ce rl g = Res (sl, al) g' I ->
  te_agrees te g' ->
  exprlist_nodes (clauses ce) rl ->
  exprlist_all (fun r => Csyntax.typeof r <> Tvoid) rl ->
  Forall (Cshmgencomplete.wt_stmt ce te rt) sl
  /\ Forall (Cshmgencomplete.wt_rvalue ce te) al
  /\ map typeof al = exprlist_types rl.

(** The three uses of the invariant of an r-value. *)

Lemma rvalue_inv_val:
  forall ce te rt r g sl a g' I,
  rvalue_inv ce te rt r ->
  transl_expr ce For_val r g = Res (sl, a) g' I ->
  te_agrees te g' -> expr_nodes (clauses ce) r -> Csyntax.typeof r <> Tvoid ->
  Forall (Cshmgencomplete.wt_stmt ce te rt) sl /\ Cshmgencomplete.wt_rvalue ce te a.
Proof.
  intros until I; intros IH TR AG N NV.
  assert (S: forall sd, For_val = For_set sd -> sd_wt te (Csyntax.typeof r) sd)
    by (intros; discriminate).
  destruct (IH _ _ _ _ _ _ TR AG N (fun _ => NV) S) as [A B]. split; auto.
Qed.

Lemma rvalue_inv_effects:
  forall ce te rt r g sl a g' I,
  rvalue_inv ce te rt r ->
  transl_expr ce For_effects r g = Res (sl, a) g' I ->
  te_agrees te g' -> expr_nodes (clauses ce) r ->
  Forall (Cshmgencomplete.wt_stmt ce te rt) sl.
Proof.
  intros until I; intros IH TR AG N.
  assert (S: forall sd, For_effects = For_set sd -> sd_wt te (Csyntax.typeof r) sd)
    by (intros; discriminate).
  assert (T: For_effects <> For_effects -> Csyntax.typeof r <> Tvoid)
    by (intros NE; elim NE; reflexivity).
  destruct (IH _ _ _ _ _ _ TR AG N T S) as [A B]. auto.
Qed.

Lemma rvalue_inv_set:
  forall ce te rt r sd g sl a g' I,
  rvalue_inv ce te rt r ->
  transl_expr ce (For_set sd) r g = Res (sl, a) g' I ->
  te_agrees te g' -> expr_nodes (clauses ce) r -> Csyntax.typeof r <> Tvoid ->
  sd_wt te (Csyntax.typeof r) sd ->
  Forall (Cshmgencomplete.wt_stmt ce te rt) sl.
Proof.
  intros until I; intros IH TR AG N NV SD.
  assert (S: forall sd', For_set sd = For_set sd' -> sd_wt te (Csyntax.typeof r) sd')
    by (intros sd' E; inv E; auto).
  destruct (IH _ _ _ _ _ _ TR AG N (fun _ => NV) S) as [A B]. auto.
Qed.

(** * Types of the translations *)

(** The expression that translates a well-typed expression for its
  value has the type of the expression. *)

Lemma wt_rvalue_typeof:
  forall ce ge lv r g sl a g' I,
  SimplExprcomplete.wt_rvalue ce ge lv r ->
  transl_expr ce For_val r g = Res (sl, a) g' I ->
  typeof a = Csyntax.typeof r.
Proof.
  intros. eapply transl_expr_typeof; eauto.
  eapply expr_nodes_impl. 2: eapply wt_rvalue_nodes; eauto.
  intros; eapply typed_node_annot_ok; eauto.
Qed.

Lemma wt_lvalue_typeof:
  forall ce ge lv l g sl a g' I,
  SimplExprcomplete.wt_lvalue ce ge lv l ->
  transl_expr ce For_val l g = Res (sl, a) g' I ->
  typeof a = Csyntax.typeof l.
Proof.
  intros. eapply transl_expr_typeof; eauto.
  eapply expr_nodes_impl.
  2: eapply (proj1 (typed_expr_nodes ce ge lv)); right; eauto.
  intros; eapply typed_node_annot_ok; eauto.
Qed.

(** * Designators *)

(** An l-value whose address is taken is no bit-field. *)

Lemma addrof_full_bf:
  forall ce l ty bf,
  addrof_full ce (Csyntax.Eaddrof l ty) -> lvalue_bf ce l bf -> bf = Full.
Proof.
  intros ce l ty bf AF LB. destruct l; simpl in *; auto.
  destruct LB as (ofs & FD). eauto.
Qed.

(** The designator that [is_bitfield_access] returns for a well-typed
  l-value is the designator of its typing. *)

Lemma is_bitfield_access_unique:
  forall ce te a g bf g' I bf',
  is_bitfield_access ce a g = Res bf g' I ->
  Cshmgencomplete.wt_lvalue ce te a bf' ->
  bf = bf'.
Proof.
  intros. eapply wt_lvalue_bitfield_unique; eauto.
  eapply is_bitfield_access_meets_spec; eauto.
Qed.

(** * Tactics for the cases of the induction *)

Ltac notHyp P :=
  match goal with
  | _ : P |- _ => fail 1
  | _ => idtac
  end.

(** [add_steps] adds, for every computation of the monad in the
  context, the fact that it reaches its final generator by calls of
  [gensym]. *)

Ltac add_steps :=
  repeat match goal with
  | H: transl_expr ?ce ?dst ?r ?g = Res _ ?g' _ |- _ =>
      notHyp (gen_steps g g');
      assert (gen_steps g g') by (exact (proj1 (transl_expr_steps ce) r dst g _ g' _ H))
  | H: transl_exprlist ?ce ?rl ?g = Res _ ?g' _ |- _ =>
      notHyp (gen_steps g g');
      assert (gen_steps g g') by (exact (proj2 (transl_expr_steps ce) rl g _ g' _ H))
  | H: gensym ?ty ?g = Res _ ?g' _ |- _ =>
      notHyp (gen_steps g g');
      assert (gen_steps g g') by (exact (gensym_steps ty g _ g' _ H))
  | H: transl_valof ?ce ?ty ?l ?g = Res _ ?g' _ |- _ =>
      notHyp (gen_steps g g');
      assert (gen_steps g g') by (exact (transl_valof_steps ce ty l g _ g' _ H))
  | H: is_bitfield_access ?ce ?l ?g = Res _ ?g' _ |- _ =>
      notHyp (gen_steps g g');
      assert (gen_steps g g') by (exact (is_bitfield_access_steps ce l g _ g' _ H))
  | H: temp_for_sd ?ty ?sd ?g = Res _ ?g' _ |- _ =>
      notHyp (gen_steps g g');
      assert (gen_steps g g') by (exact (temp_for_sd_steps ty sd g _ g' _ H))
  end.

(** [agrees] adds the agreement of [te] with every generator of the
  computation. *)

Ltac agrees :=
  add_steps;
  repeat match goal with
  | S: gen_steps ?g1 ?g2, A: te_agrees ?te ?g2 |- _ =>
      notHyp (te_agrees te g1);
      assert (te_agrees te g1) by (exact (te_agrees_steps te g1 g2 S A))
  end.

(** [temps] adds the machine type of every temporary that the
  computation takes from [gensym] or from [temp_for_sd], and the
  typing of the temporary as an expression. *)

Ltac temps :=
  repeat match goal with
  | H: gensym ?ty ?g = Res ?t ?g' ?I, A: te_agrees ?te ?g' |- _ =>
      notHyp (te t = typ_of_type ty);
      assert (te t = typ_of_type ty) by (exact (gensym_te te ty g t g' I H A))
  | H: temp_for_sd ?ty ?sd ?g = Res ?t ?g' ?I, A: te_agrees ?te ?g',
    S: sd_wt ?te ?tyr ?sd |- _ =>
      notHyp (te t = typ_of_type ty);
      assert (te t = typ_of_type ty)
        by (exact (temp_for_sd_te te ty sd g t g' I tyr H A S))
  end.

Ltac tempvars ce :=
  repeat match goal with
  | H: ?te ?t = typ_of_type ?ty |- _ =>
      notHyp (Cshmgencomplete.wt_rvalue ce te (Etempvar t ty));
      assert (Cshmgencomplete.wt_rvalue ce te (Etempvar t ty))
        by (constructor; exact H)
  end.

(** [types] adds the type of every expression that translates a
  well-typed expression for its value. *)

Ltac types :=
  repeat match goal with
  | W: SimplExprcomplete.wt_rvalue ?ce ?ge ?lv ?r,
    H: transl_expr ?ce For_val ?r ?g = Res (?sl, ?a) ?g' ?I |- _ =>
      notHyp (typeof a = Csyntax.typeof r);
      assert (typeof a = Csyntax.typeof r)
        by (exact (wt_rvalue_typeof ce ge lv r g sl a g' I W H))
  | W: SimplExprcomplete.wt_lvalue ?ce ?ge ?lv ?r,
    H: transl_expr ?ce For_val ?r ?g = Res (?sl, ?a) ?g' ?I |- _ =>
      notHyp (typeof a = Csyntax.typeof r);
      assert (typeof a = Csyntax.typeof r)
        by (exact (wt_lvalue_typeof ce ge lv r g sl a g' I W H))
  end.

(** [use_ihs] applies the induction hypotheses to the translations of
  the operands for their value or for their effects.  The hypotheses
  on the operand are taken from the context. *)

Ltac use_ihs :=
  repeat match goal with
  | IH: rvalue_inv ?ce ?te ?rt ?r,
    H: transl_expr ?ce For_val ?r ?g = Res (?sl, ?a) ?g' ?I |- _ =>
      let W := fresh "WV" in
      assert (W: Forall (Cshmgencomplete.wt_stmt ce te rt) sl
                 /\ Cshmgencomplete.wt_rvalue ce te a)
        by (apply (rvalue_inv_val ce te rt r g sl a g' I IH H); assumption);
      clear IH; destruct W
  | IH: rvalue_inv ?ce ?te ?rt ?r,
    H: transl_expr ?ce For_effects ?r ?g = Res (?sl, ?a) ?g' ?I |- _ =>
      assert (Forall (Cshmgencomplete.wt_stmt ce te rt) sl)
        by (apply (rvalue_inv_effects ce te rt r g sl a g' I IH H); assumption);
      clear IH
  | IH: lvalue_inv ?ce ?te ?rt ?l,
    H: transl_expr ?ce For_val ?l ?g = Res (?sl, ?a) ?g' ?I |- _ =>
      let W := fresh "WL" in
      assert (W: Forall (Cshmgencomplete.wt_stmt ce te rt) sl
                 /\ exists bf, Cshmgencomplete.wt_lvalue ce te a bf
                            /\ lvalue_bf ce l bf
                            /\ bf_type bf (Csyntax.typeof l))
        by (apply (IH g sl a g' I H); assumption);
      clear IH; destruct W as (? & ? & ? & ? & ?)
  | IH: exprlist_inv ?ce ?te ?rt ?rl,
    H: transl_exprlist ?ce ?rl ?g = Res (?sl, ?al) ?g' ?I |- _ =>
      let W := fresh "WA" in
      assert (W: Forall (Cshmgencomplete.wt_stmt ce te rt) sl
                 /\ Forall (Cshmgencomplete.wt_rvalue ce te) al
                 /\ map typeof al = exprlist_types rl)
        by (apply (IH g sl al g' I H); assumption);
      clear IH; destruct W as (? & ? & ?)
  end.

(** [bf_unique] identifies the designator that [is_bitfield_access]
  returns with the designator of the typing of the l-value. *)

Ltac bf_unique :=
  repeat match goal with
  | B: is_bitfield_access ?ce ?a ?g = Res ?bf ?g' ?I,
    W: Cshmgencomplete.wt_lvalue ?ce ?te ?a ?bf' |- _ =>
      assert (bf = bf') by (exact (is_bitfield_access_unique ce te a g bf g' I bf' B W));
      clear B; subst bf
  end.

(** [forall_wt] reduces the typing of a list of statements to the
  typing of the statements that the case adds. *)

Ltac forall_wt :=
  repeat first [ assumption | apply Forall_nil | apply Forall_cons
               | (apply Forall_app; split) ].

(** [ty_rw] rewrites the types of the translations of the operands. *)

Ltac ty_rw :=
  repeat match goal with
  | E: typeof ?a = _ |- context [typeof ?a] => rewrite E
  end.

(** [nodes N] splits the clauses on a node and on its operands. *)

Ltac nodes N :=
  simpl in N;
  repeat match goal with
  | H: _ /\ _ |- _ => destruct H
  end;
  repeat match goal with
  | H: clauses _ _ |- _ =>
      let CF := fresh "CF" in let CA := fresh "CA" in let CS := fresh "CS" in
      let CP := fresh "CP" in let CZ := fresh "CZ" in let CC := fresh "CC" in
      let CB := fresh "CB" in
      destruct H as (CF & CA & CS & CP & CZ & CC & CB);
      simpl in CF, CA, CS, CP, CZ, CC, CB
  end.

(** [use_finish] reduces a case that ends with [finish] to the typing
  of the statements, the typing of the expression when it is used, and
  the invariant of the destination. *)

Ltac use_finish :=
  match goal with
  | F: finish ?dst ?sl0 ?a0 = (?sl, ?a) |- _ =>
      apply (finish_wt _ _ _ dst sl0 a0 sl a F)
  end.

(** [spec_t1] and [spec_sd] specialize, once the destination is known,
  the hypothesis on the type of the node and the invariant of the
  destination. *)

Ltac spec_t1 :=
  repeat match goal with
  | T1: ?d <> For_effects -> ?ty <> Tvoid |- _ =>
      notHyp (ty <> Tvoid); assert (ty <> Tvoid) by (apply T1; discriminate)
  end.

Ltac spec_sd :=
  match goal with
  | SD: forall sd, For_set ?sd0 = For_set sd -> sd_wt ?te ?ty sd |- _ =>
      assert (sd_wt te ty sd0) by (apply SD; reflexivity)
  | _ => idtac
  end.

(** [finish_dst] concludes a case whose destination is known, from
  the typing of the statements and of the expression of the case,
  taken from the context. *)

Ltac finish_dst :=
  split;
  [ forall_wt;
    try (apply do_set_wt; [ | rewrite ?typeof_make_assign_value; simpl ]); auto
  | first [ intros; discriminate | intros _; auto ] ].

(** [set_ih IH r] applies the induction hypothesis [IH] to the
  translation of the operand [r] for a destination [For_set]. *)

Ltac set_ih IH r :=
  match goal with
  | H: transl_expr ?ce (For_set ?sd) r ?g = Res (?sl, ?a) ?g' ?I |- _ =>
      assert (Forall (Cshmgencomplete.wt_stmt ce _ _) sl)
        by (apply (rvalue_inv_set _ _ _ r sd g sl a g' I IH H); auto;
            simpl; repeat split; auto; try (unfold type_bool; discriminate))
  end.
