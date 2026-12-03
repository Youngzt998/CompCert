(** Completeness of the pass [SimplLocals]: the function that
  [transf_function] returns is well typed.

  The assignment of Cminor types to the temporaries of the output
  gives a lifted identifier the Cminor type of its declaration and
  agrees elsewhere with the assignment that types the input.  Under
  this assignment, [simpl_stmt] keeps the typing of the body, and the
  statements added at function entry are well typed. *)

Require Import Coqlib Errors Maps Integers AST Linking.
Require Import Ctypes Cop Clight.
Require Import Completeness Cshmgencomplete SimplLocalscomplete.
Require Import SimplLocals SimplLocalsproof.
Require Import SimplLocalscomplete_support.

Local Hint Resolve compat_cenv_union_l compat_cenv_union_r compat_cenv_empty: slc.

(** * The types of the temporaries of the output *)

(** For a function whose variable occurrences agree in Cminor type
  with their declarations, whose parameters and variables have
  distinct names, whose variables and temporaries have distinct names
  and whose body names declared temporaries only, every type
  assignment [te] of the parameters extends to a [te'] that agrees
  with the parameters, gives every lifted occurrence its annotated
  Cminor type, and agrees with [te] on the temporaries of the body. *)

Lemma lifted_temp_env_exists:
  forall f te,
  evar_types_agree f ->
  list_norepet (var_names (fn_params f ++ fn_vars f)) ->
  list_disjoint (var_names (fn_vars f)) (var_names (fn_temps f)) ->
  temps_declared f ->
  (forall id ty, In (id, ty) (fn_params f) -> te id = typ_of_type ty) ->
  exists te',
     (forall id ty, In (id, ty) (fn_params f) -> te' id = typ_of_type ty)
  /\ (forall id ty, evar_occurs (fn_body f) id ty -> VSet.In id (cenv_for f) -> te' id = typ_of_type ty)
  /\ (forall id, In id (temps_of (fn_body f)) -> te' id = te id).
Proof.
  intros f te AGREE NR DISJ TD TE. red in AGREE. red in TD.
  set (decls := fn_params f ++ fn_vars f) in *.
  set (m := PTree_Properties.of_list decls).
  set (te' := fun id => if VSet.mem id (cenv_for f)
                        then match m!id with Some ty => typ_of_type ty | None => te id end
                        else te id).
  assert (LOOK: forall id ty, In (id, ty) decls -> m!id = Some ty).
  { intros. apply PTree_Properties.of_list_norepet; auto. }
  assert (DOM: forall id, VSet.In id (cenv_for f) -> exists ty, In (id, ty) decls).
  { intros. exploit lifted_in_locals; eauto. intros IN.
    unfold var_names in IN. rewrite in_map_iff in IN.
    destruct IN as [[id' ty] [E I]]; simpl in E; subst id'. eauto. }
  exists te'. split; [| split].
  - intros id ty IN. unfold te'. destruct (VSet.mem id (cenv_for f)); auto.
    rewrite (LOOK id ty); auto. unfold decls; apply in_or_app; auto.
  - intros id ty OCC LIFT. unfold te'.
    rewrite (proj1 (VSF.mem_iff _ _) LIFT).
    destruct (DOM id LIFT) as [ty' IN]. rewrite (LOOK id ty' IN).
    symmetry. exact (AGREE id ty ty' OCC IN).
  - intros id INT. unfold te'. destruct (VSet.mem id (cenv_for f)) eqn:M; auto.
    assert (LIFT: VSet.In id (cenv_for f)) by (apply VSet.mem_2; auto).
    destruct (DOM id LIFT) as [ty IN]. assert (L1 := LOOK id ty IN). rewrite L1.
    unfold decls in IN. apply in_app_iff in IN. destruct IN as [INP | INV].
    + symmetry. apply TE; auto.
    + exploit TD; eauto. intros IN2. unfold var_names in IN2.
      rewrite map_app, in_app_iff in IN2. destruct IN2 as [INP | INT2].
      * rewrite in_map_iff in INP. destruct INP as [[id' typ] [E INP]]; simpl in E; subst id'.
        assert (m!id = Some typ). { apply LOOK. unfold decls; apply in_or_app; auto. }
        assert (typ = ty) by congruence. subst typ.
        symmetry. apply TE; auto.
      * elim (DISJ id id); auto. unfold var_names. rewrite in_map_iff. exists (id, ty); auto.
Qed.

(** * The statements added at function entry *)

(** The statements that the pass puts in front of a well-typed body
  give a well-typed statement, when every parameter has a type that an
  assignment stores and the Cminor type of its declaration. *)

Lemma entry_code_wt:
  forall ce te rt cenv params vars s,
  (forall id ty, In (id, ty) params -> store_ok ce ty /\ te id = typ_of_type ty) ->
  wt_stmt ce te rt s ->
  wt_stmt ce te rt (add_debug_params params (store_params cenv params (add_debug_vars vars s))).
Proof.
  intros ce te rt cenv params vars s PARAMS WT.
  apply (entry_code_ind (wt_stmt ce te rt)); auto.
  - intros id ty s1 IN WT1. apply wt_Ssequence; auto.
    apply debug_temp_wt. apply PARAMS; auto.
  - intros id ty s1 IN M WT1. apply wt_Ssequence; auto.
    destruct (PARAMS id ty IN). apply store_param_wt; auto.
  - intros id ty s1 IN WT1. apply wt_Ssequence; auto.
    apply debug_var_wt.
Qed.

(** * The statement that replaces an assignment to a lifted variable *)

Lemma sset_debug_wt:
  forall ce te' rt id ty a',
  wt_rvalue ce te' a' -> Ctyping.wt_cast (typeof a') ty -> ty <> Tvoid ->
  te' id = typ_of_type ty ->
  wt_stmt ce te' rt (Sset_debug id ty a').
Proof.
  intros.
  assert (W: wt_stmt ce te' rt (Sset id (make_cast a' ty))).
  { apply wt_Sset.
    - unfold make_cast.
      destruct (classify_cast (typeof a') ty); auto;
      repeat match goal with i : intsize |- _ => destruct i end; auto;
      (apply wt_Ecast; [auto | auto | intro E; congruence]).
    - rewrite make_cast_typ; auto. }
  apply Sset_debug_cases; auto.
  apply wt_Ssequence; auto. apply debug_temp_wt; auto.
Qed.

(** * [simpl_expr] and [simpl_stmt] keep the typing *)

Section SIMPL_WT.

Variable ce: composite_env.
Variables te te': ident -> AST.typ.
Variable rt: type.
Variable cenv: compilenv.

(** The hypotheses on an expression, on a statement and on a list of
  labeled statements: [te'] gives every lifted occurrence [Evar id ty]
  the type [typ_of_type ty]; [te'] agrees with [te] on the temporaries;
  no lifted identifier has its address taken. *)

Definition expr_hyps (a: expr) : Prop :=
     (forall id ty, evar_occurs_expr a id ty -> VSet.In id cenv -> te' id = typ_of_type ty)
  /\ (forall id, In id (temps_of_expr a) -> te' id = te id)
  /\ compat_cenv (addr_taken_expr a) cenv.

Definition stmt_hyps (s: statement) : Prop :=
     (forall id ty, evar_occurs s id ty -> VSet.In id cenv -> te' id = typ_of_type ty)
  /\ (forall id, In id (temps_of s) -> te' id = te id)
  /\ compat_cenv (addr_taken_stmt s) cenv.

Definition lblstmt_hyps (ls: labeled_statements) : Prop :=
     (forall id ty, evar_occurs_ls ls id ty -> VSet.In id cenv -> te' id = typ_of_type ty)
  /\ (forall id, In id (temps_of_ls ls) -> te' id = te id)
  /\ compat_cenv (addr_taken_lblstmt ls) cenv.

Lemma simpl_expr_wt:
  forall a, expr_hyps a ->
     (wt_rvalue ce te a -> wt_rvalue ce te' (simpl_expr cenv a))
  /\ (forall bf, wt_lvalue ce te a bf -> is_liftable_var cenv a = None ->
      wt_lvalue ce te' (simpl_expr cenv a) bf).
Proof.
  induction a; intros (H1 & H2 & H3); simpl in *; split; intros.
  - (* Econst_int *) inv H; constructor; auto.
  - inv H.
  - (* Econst_float *) inv H; constructor; auto.
  - inv H.
  - (* Econst_single *) inv H; constructor; auto.
  - inv H.
  - (* Econst_long *) inv H; constructor; auto.
  - inv H.
  - (* Evar, rvalue *) inv H. destruct (VSet.mem i cenv) eqn:M.
    + constructor. apply H1; auto. apply VSet.mem_2; auto.
    + constructor; auto.
  - (* Evar, lvalue *) inv H. destruct (VSet.mem i cenv) eqn:M. discriminate. constructor.
  - (* Etempvar *) inv H. constructor. rewrite H2; auto.
  - inv H.
  - (* Ederef, rvalue *) inv H. destruct (IHa (conj H1 (conj H2 H3))) as [R L].
    constructor; [eauto | rewrite typeof_simpl_expr; eauto | eauto].
  - (* Ederef, lvalue *) inv H. destruct (IHa (conj H1 (conj H2 H3))) as [R L].
    constructor; [eauto | rewrite typeof_simpl_expr; eauto].
  - (* Eaddrof *) inv H.
    assert (CP: compat_cenv (addr_taken_expr a) cenv /\ is_liftable_var cenv a = None).
    { destruct a; simpl in *; try (split; [exact H3 | reflexivity]).
      split. apply compat_cenv_empty.
      destruct (VSet.mem i cenv) eqn:M; auto.
      elim (H3 i). apply VSet.singleton_2. reflexivity. apply VSet.mem_2; auto. }
    destruct CP as [CP1 CP2].
    destruct (IHa (conj H1 (conj H2 CP1))) as [R L].
    constructor; auto.
  - inv H.
  - (* Eunop *) inv H. destruct (IHa (conj H1 (conj H2 H3))) as [R L].
    econstructor; [eauto | rewrite typeof_simpl_expr; eauto | eauto].
  - inv H.
  - (* Ebinop *) inv H.
    destruct (IHa1 (conj (fun id ty O => H1 id ty (or_introl O))
                   (conj (fun id I => H2 id (in_or_app _ _ _ (or_introl I)))
                         (compat_cenv_union_l _ _ _ H3)))) as [R1 L1].
    destruct (IHa2 (conj (fun id ty O => H1 id ty (or_intror O))
                   (conj (fun id I => H2 id (in_or_app _ _ _ (or_intror I)))
                         (compat_cenv_union_r _ _ _ H3)))) as [R2 L2].
    econstructor; [eauto | eauto | rewrite ! typeof_simpl_expr; eauto | eauto
                  | rewrite ! typeof_simpl_expr; eauto].
  - inv H.
  - (* Ecast *) inv H. destruct (IHa (conj H1 (conj H2 H3))) as [R L].
    constructor; [eauto | rewrite typeof_simpl_expr; eauto | rewrite typeof_simpl_expr; eauto].
  - inv H.
  - (* Efield, rvalue *) inv H.
    match goal with HL: wt_lvalue _ _ (Efield _ _ _) _ |- _ => inv HL end.
    destruct (IHa (conj H1 (conj H2 H3))) as [R L].
    eapply wt_Efield; [eapply wt_lv_field; [eauto | rewrite typeof_simpl_expr; eauto] | eauto].
  - (* Efield, lvalue *) inv H. destruct (IHa (conj H1 (conj H2 H3))) as [R L].
    eapply wt_lv_field; [eauto | rewrite typeof_simpl_expr; eauto].
  - (* Esizeof *) inv H; constructor; auto.
  - inv H.
  - (* Ealignof *) inv H; constructor; auto.
  - inv H.
Qed.

Lemma simpl_expr_wt_rvalue:
  forall a, expr_hyps a -> wt_rvalue ce te a -> wt_rvalue ce te' (simpl_expr cenv a).
Proof.
  intros. apply (proj1 (simpl_expr_wt a H)); auto.
Qed.

Lemma simpl_expr_wt_lvalue:
  forall a bf, expr_hyps a -> wt_lvalue ce te a bf -> is_liftable_var cenv a = None ->
  wt_lvalue ce te' (simpl_expr cenv a) bf.
Proof.
  intros. apply (proj2 (simpl_expr_wt a H)); auto.
Qed.

Lemma wt_args_nil:
  forall te0 l, wt_args ce te0 l nil <-> Forall (wt_rvalue ce te0) l.
Proof. intros; destruct l; simpl; tauto. Qed.

Lemma simpl_exprlist_wt_args:
  forall al tyl,
  (forall a, In a al -> expr_hyps a) ->
  wt_args ce te al tyl -> wt_args ce te' (simpl_exprlist cenv al) tyl.
Proof.
  induction al as [ | a al]; intros tyl HY WT.
  - destruct tyl; simpl in *; auto; constructor.
  - destruct tyl as [ | ty tyl].
    + rewrite wt_args_nil in WT |- *. inv WT.
      change (simpl_exprlist cenv (a :: al)) with (simpl_expr cenv a :: simpl_exprlist cenv al).
      constructor.
      * apply simpl_expr_wt_rvalue; auto. apply HY; left; auto.
      * rewrite <- wt_args_nil. apply IHal.
        intros; apply HY; right; auto.
        rewrite wt_args_nil; auto.
    + change (simpl_exprlist cenv (a :: al)) with (simpl_expr cenv a :: simpl_exprlist cenv al).
      simpl in WT. destruct WT as (A & B & C & D). simpl.
      split; [| split; [| split]].
      * apply simpl_expr_wt_rvalue; auto. apply HY; left; auto.
      * rewrite typeof_simpl_expr; auto.
      * rewrite typeof_simpl_expr; auto.
      * apply IHal; auto. intros; apply HY; right; auto.
Qed.

(** The hypotheses on a list of expressions give the hypotheses on
  each of its members. *)

Lemma exprlist_hyps:
  forall al,
  (forall id ty, evar_occurs_exprlist al id ty -> VSet.In id cenv -> te' id = typ_of_type ty) ->
  (forall id, In id (temps_of_exprlist al) -> te' id = te id) ->
  compat_cenv (addr_taken_exprlist al) cenv ->
  forall a, In a al -> expr_hyps a.
Proof.
  unfold evar_occurs_exprlist, temps_of_exprlist.
  induction al as [ | a1 al]; simpl; intros H1 H2 H3 a IN.
  - contradiction.
  - destruct IN as [E | IN].
    + subst a1. split; [| split].
      * intros id ty O L. apply H1; auto.
      * intros id I. apply H2. apply in_or_app; auto.
      * eapply compat_cenv_union_l; eauto.
    + apply IHal.
      * intros id ty O L. apply H1; auto.
      * intros id I. apply H2. apply in_or_app; auto.
      * eapply compat_cenv_union_r; eauto.
      * exact IN.
Qed.

(** The assignment to a lifted variable. *)

Lemma sassign_lifted_wt:
  forall id ty a2,
  VSet.mem id cenv = true ->
  stmt_hyps (Sassign (Evar id ty) a2) ->
  wt_stmt ce te rt (Sassign (Evar id ty) a2) ->
  wt_stmt ce te' rt (Sset_debug id ty (simpl_expr cenv a2)).
Proof.
  intros id ty a2 M (H1 & H2 & H3) WT. simpl in *. inv WT.
  match goal with HL: wt_lvalue _ _ (Evar _ _) _ |- _ => inv HL end.
  simpl in *.
  assert (NV: ty <> Tvoid).
  { intro; subst ty. simpl in *. contradiction. }
  apply sset_debug_wt; auto.
  - apply simpl_expr_wt_rvalue; auto.
    split; [| split].
    + intros. apply H1; auto.
    + intros. apply H2; auto.
    + eapply compat_cenv_union_r; eauto.
  - rewrite typeof_simpl_expr; auto.
  - apply H1; auto. apply VSet.mem_2; auto.
Qed.

(** The hypotheses on a statement give the hypotheses on its parts. *)

Ltac sub_hyps H1 H2 H3 :=
  split;
  [ intros; apply H1; simpl; tauto
  | split;
    [ intros; apply H2; simpl; rewrite ? in_app_iff; tauto
    | eauto with slc ] ].

Lemma simpl_stmt_wt_gen:
     (forall s s', simpl_stmt_spec cenv s s' ->
        stmt_hyps s -> wt_stmt ce te rt s -> wt_stmt ce te' rt s')
  /\ (forall ls ls', simpl_lblstmt_spec cenv ls ls' ->
        lblstmt_hyps ls -> wt_lblstmts ce te rt ls -> wt_lblstmts ce te' rt ls').
Proof.
  apply simpl_stmt_lblstmt_spec_ind.
  - (* Sskip *)
    intros; constructor.
  - (* Sassign to a lifted variable *)
    intros id ty a M HY WT. apply sassign_lifted_wt; auto.
  - (* Sassign *)
    intros a1 a2 L (H1 & H2 & H3) WT. simpl in *. inv WT.
    assert (HA1: expr_hyps a1) by (sub_hyps H1 H2 H3).
    assert (HA2: expr_hyps a2) by (sub_hyps H1 H2 H3).
    apply wt_Sassign with (bf := bf).
    + apply simpl_expr_wt_lvalue; auto.
    + apply simpl_expr_wt_rvalue; auto.
    + rewrite ! typeof_simpl_expr; auto.
    + rewrite ! typeof_simpl_expr; auto.
  - (* Sset *)
    intros id a M (H1 & H2 & H3) WT. simpl in *. inv WT.
    assert (HA: expr_hyps a) by (sub_hyps H1 H2 H3).
    apply wt_Sset.
    + apply simpl_expr_wt_rvalue; auto.
    + rewrite typeof_simpl_expr. rewrite H2 by auto. auto.
  - (* Scall *)
    intros optid a al M (H1 & H2 & H3) WT. simpl in *. inv WT.
    assert (HA: expr_hyps a) by (sub_hyps H1 H2 H3).
    assert (HL: forall a0, In a0 al -> expr_hyps a0).
    { apply exprlist_hyps.
      intros; apply H1; tauto.
      intros; apply H2; rewrite ? in_app_iff; tauto.
      eauto with slc. }
    eapply wt_Scall.
    + apply simpl_expr_wt_rvalue; eauto.
    + rewrite typeof_simpl_expr; eauto.
    + apply simpl_exprlist_wt_args; eauto.
    + intros id E. rewrite H2. eauto. subst optid; simpl; auto.
  - (* Sbuiltin *)
    intros optid ef tyargs al M (H1 & H2 & H3) WT. simpl in *. inv WT.
    assert (HL: forall a0, In a0 al -> expr_hyps a0).
    { apply exprlist_hyps.
      intros; apply H1; tauto.
      intros; apply H2; rewrite ? in_app_iff; tauto.
      eauto with slc. }
    apply wt_Sbuiltin.
    + apply simpl_exprlist_wt_args; auto.
    + rewrite simpl_exprlist_length; auto.
    + auto.
    + intros id E. rewrite H2. eauto. subst optid; simpl; auto.
  - (* Ssequence *)
    intros s1 s2 s1' s2' S1 IH1 S2 IH2 (H1 & H2 & H3) WT. simpl in *. inv WT.
    constructor.
    + apply IH1; auto. sub_hyps H1 H2 H3.
    + apply IH2; auto. sub_hyps H1 H2 H3.
  - (* Sifthenelse *)
    intros a s1 s2 s1' s2' S1 IH1 S2 IH2 (H1 & H2 & H3) WT. simpl in *. inv WT.
    assert (HA: expr_hyps a) by (sub_hyps H1 H2 H3).
    constructor.
    + apply simpl_expr_wt_rvalue; auto.
    + rewrite typeof_simpl_expr; auto.
    + apply IH1; auto. sub_hyps H1 H2 H3.
    + apply IH2; auto. sub_hyps H1 H2 H3.
  - (* Sloop *)
    intros s1 s2 s1' s2' S1 IH1 S2 IH2 (H1 & H2 & H3) WT. simpl in *. inv WT.
    constructor.
    + apply IH1; auto. sub_hyps H1 H2 H3.
    + apply IH2; auto. sub_hyps H1 H2 H3.
  - (* Sbreak *)
    intros; constructor.
  - (* Scontinue *)
    intros; constructor.
  - (* Sreturn *)
    intros opta (H1 & H2 & H3) WT. destruct opta as [a | ]; simpl in *; inv WT.
    + assert (HA: expr_hyps a) by (sub_hyps H1 H2 H3).
      apply wt_Sreturn_some; auto.
      * apply simpl_expr_wt_rvalue; auto.
      * rewrite typeof_simpl_expr; auto.
    + constructor.
  - (* Sswitch *)
    intros a ls ls' S IH (H1 & H2 & H3) WT. simpl in *. inv WT.
    assert (HA: expr_hyps a) by (sub_hyps H1 H2 H3).
    constructor.
    + apply simpl_expr_wt_rvalue; auto.
    + rewrite typeof_simpl_expr; auto.
    + apply IH; auto. sub_hyps H1 H2 H3.
  - (* Slabel *)
    intros lbl s s' S IH (H1 & H2 & H3) WT. simpl in *. inv WT.
    constructor. apply IH; auto. sub_hyps H1 H2 H3.
  - (* Sgoto *)
    intros; constructor.
  - (* LSnil *)
    intros; constructor.
  - (* LScons *)
    intros c s s' ls ls' S1 IH1 S2 IH2 (H1 & H2 & H3) WT. simpl in *. inv WT.
    constructor.
    + apply IH1; auto. sub_hyps H1 H2 H3.
    + apply IH2; auto. sub_hyps H1 H2 H3.
Qed.

End SIMPL_WT.

(** [simpl_stmt] keeps the typing of a statement when the new type
  assignment [te'] agrees with [te] on the temporaries of the
  statement, gives every lifted occurrence [Evar id ty] the type
  [typ_of_type ty], and no lifted identifier has its address taken in
  the statement. *)

Theorem simpl_stmt_wt:
  forall ce te te' rt cenv s s',
  simpl_stmt cenv s = OK s' ->
  wt_stmt ce te rt s ->
  (forall id ty, evar_occurs s id ty -> VSet.In id cenv -> te' id = typ_of_type ty) ->
  (forall id, In id (temps_of s) -> te' id = te id) ->
  compat_cenv (addr_taken_stmt s) cenv ->
  wt_stmt ce te' rt s'.
Proof.
  intros. eapply (proj1 (simpl_stmt_wt_gen ce te te' rt cenv)); eauto.
  apply simpl_stmt_spec_of; auto.
  split; auto.
Qed.

(** * The typing of the output function *)

Theorem transf_function_typed:
  forall p f tf,
  wf_function p f -> transf_function f = OK tf ->
  wt_function (prog_comp_env p) tf.
Proof.
  intros p f tf WF TR.
  destruct (transf_function_shape _ _ TR) as (body' & SB & DISJ & EQ).
  destruct (wf_typed _ _ WF) as (te & PARAMS & BODY).
  destruct (lifted_temp_env_exists f te (wf_evar_types_agree _ _ WF) (wf_locals_norepet _ _ WF)
              (wf_vars_temps_disjoint _ _ WF) (wf_temps_declared _ _ WF) PARAMS)
    as (te' & P1 & P2 & P3).
  exists te'. subst tf; simpl. split.
  - exact P1.
  - apply entry_code_wt.
    + intros. split. eapply (wf_params_storable _ _ WF); eauto. eauto.
    + eapply simpl_stmt_wt; eauto. apply compat_cenv_for.
Qed.
