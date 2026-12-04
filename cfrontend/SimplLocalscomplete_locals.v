(** Completeness of the pass [SimplLocals]: the variables and the
  temporaries of the function that [transf_function] returns.

  The variables of the output are the parameters and the variables of
  the input that are not lifted; its temporaries are the lifted
  variables and the temporaries of the input.  The output therefore
  has complete variables, declared temporaries and a bounded stack
  when the input has them. *)

Require Import Coqlib Errors Maps Integers AST Linking.
Require Import Ctypes Cop Clight.
Require Import Completeness Cshmgencomplete SimplLocalscomplete.
Require Import SimplLocals SimplLocalsproof.
Require Import SimplLocalscomplete_support.

(** * The temporaries of the output body *)

(** A temporary of the result of [simpl_expr] is a temporary of its
  argument or a lifted identifier. *)

Lemma simpl_expr_temps:
  forall cenv a id,
  In id (temps_of_expr (simpl_expr cenv a)) ->
  In id (temps_of_expr a) \/ VSet.In id cenv.
Proof.
  induction a; simpl; intros id IN; auto.
  - (* Evar *)
    destruct (VSet.mem i cenv) eqn:M; simpl in IN.
    + destruct IN as [E | F]; [subst; right; apply VSet.mem_2; auto | contradiction].
    + contradiction.
  - (* Ebinop *)
    rewrite in_app_iff in *.
    destruct IN as [IN | IN]; [apply IHa1 in IN | apply IHa2 in IN]; tauto.
Qed.

Lemma simpl_exprlist_temps:
  forall cenv al id,
  In id (temps_of_exprlist (simpl_exprlist cenv al)) ->
  In id (temps_of_exprlist al) \/ VSet.In id cenv.
Proof.
  unfold temps_of_exprlist, simpl_exprlist.
  induction al as [ | a al]; simpl; intros id IN; auto.
  rewrite in_app_iff in *.
  destruct IN as [IN | IN]; [apply simpl_expr_temps in IN | apply IHal in IN]; tauto.
Qed.

Lemma make_cast_temps:
  forall a ty, temps_of_expr (make_cast a ty) = temps_of_expr a.
Proof.
  intros. destruct (make_cast_cases a ty) as [E | E]; rewrite E; auto.
Qed.

(** A temporary of the result of [simpl_stmt] is a temporary of its
  argument or a lifted identifier. *)

Ltac temps_tac :=
  repeat match goal with
  | H: False |- _ => contradiction
  | H: In _ nil |- _ => destruct H
  | H: In _ (_ :: _) |- _ => destruct H
  | H: In _ (_ ++ _) |- _ => apply in_app_or in H
  | H: _ \/ _ |- _ => destruct H
  | H: In _ (temps_of_expr (make_cast _ _)) |- _ => rewrite make_cast_temps in H
  | H: In _ (temps_of_expr (simpl_expr _ _)) |- _ => apply simpl_expr_temps in H
  | H: In _ (temps_of_exprlist (simpl_exprlist _ _)) |- _ => apply simpl_exprlist_temps in H
  end;
  subst; rewrite ? in_app_iff; simpl; intuition auto.

Lemma simpl_stmt_temps:
  forall cenv,
     (forall s s', simpl_stmt_spec cenv s s' ->
        forall id, In id (temps_of s') -> In id (temps_of s) \/ VSet.In id cenv)
  /\ (forall ls ls', simpl_lblstmt_spec cenv ls ls' ->
        forall id, In id (temps_of_ls ls') -> In id (temps_of_ls ls) \/ VSet.In id cenv).
Proof.
  intros cenv. apply simpl_stmt_lblstmt_spec_ind.
  - (* Sskip *)
    simpl; tauto.
  - (* Sassign to a lifted variable *)
    intros id ty a M id0 IN.
    assert (L: VSet.In id cenv) by (apply VSet.mem_2; auto).
    unfold Sset_debug, Sdebug_temp in IN.
    destruct (Compopts.debug tt); simpl in *; temps_tac.
  - (* Sassign *)
    intros a1 a2 L id0 IN. simpl in *. temps_tac.
  - (* Sset *)
    intros id a M id0 IN. simpl in *. temps_tac.
  - (* Scall *)
    intros optid a al M id0 IN. simpl in *. temps_tac.
  - (* Sbuiltin *)
    intros optid ef tyargs al M id0 IN. simpl in *. temps_tac.
  - (* Ssequence *)
    intros s1 s2 s1' s2' S1 IH1 S2 IH2 id IN. simpl in *.
    apply in_app_or in IN.
    destruct IN as [IN | IN]; [apply IH1 in IN | apply IH2 in IN];
    rewrite in_app_iff; tauto.
  - (* Sifthenelse *)
    intros a s1 s2 s1' s2' S1 IH1 S2 IH2 id IN. simpl in *.
    apply in_app_or in IN. destruct IN as [IN | IN].
    + apply simpl_expr_temps in IN. rewrite ! in_app_iff; tauto.
    + apply in_app_or in IN.
      destruct IN as [IN | IN]; [apply IH1 in IN | apply IH2 in IN];
      rewrite ! in_app_iff; tauto.
  - (* Sloop *)
    intros s1 s2 s1' s2' S1 IH1 S2 IH2 id IN. simpl in *.
    apply in_app_or in IN.
    destruct IN as [IN | IN]; [apply IH1 in IN | apply IH2 in IN];
    rewrite in_app_iff; tauto.
  - (* Sbreak *)
    simpl; tauto.
  - (* Scontinue *)
    simpl; tauto.
  - (* Sreturn *)
    intros opta id IN. destruct opta as [a | ]; simpl in *; temps_tac.
  - (* Sswitch *)
    intros a ls ls' S IH id IN. simpl in *.
    apply in_app_or in IN.
    destruct IN as [IN | IN]; [apply simpl_expr_temps in IN | apply IH in IN];
    rewrite in_app_iff; tauto.
  - (* Slabel *)
    intros lbl s s' S IH id IN. simpl in *. auto.
  - (* Sgoto *)
    simpl; tauto.
  - (* LSnil *)
    simpl; tauto.
  - (* LScons *)
    intros c s s' ls ls' S1 IH1 S2 IH2 id IN. simpl in *.
    apply in_app_or in IN.
    destruct IN as [IN | IN]; [apply IH1 in IN | apply IH2 in IN];
    rewrite in_app_iff; tauto.
Qed.

(** A temporary of the statements added at function entry is a
  parameter. *)

Lemma entry_code_temps:
  forall cenv params vars s id,
  In id (temps_of (add_debug_params params (store_params cenv params (add_debug_vars vars s)))) ->
  In id (temps_of s) \/ In id (var_names params).
Proof.
  intros cenv params vars s id.
  apply (entry_code_ind
           (fun s1 => In id (temps_of s1) -> In id (temps_of s) \/ In id (var_names params))).
  - intros id1 ty s1 IN IH I. unfold Sdebug_temp in I. simpl in I.
    destruct I as [E | I]; auto.
    subst id1. right. change id with (fst (id, ty)). apply in_map; auto.
  - intros id1 ty s1 IN M IH I. simpl in I.
    destruct I as [E | I]; auto.
    subst id1. right. change id with (fst (id, ty)). apply in_map; auto.
  - intros id1 ty s1 IN IH I. unfold Sdebug_var in I. simpl in I. auto.
  - auto.
Qed.

(** * The size of the stack *)

Lemma stack_size_filter:
  forall ce (flt: ident * type -> bool) vars,
  fold_right (fun (v: ident * type) (n: Z) => sizeof ce (snd v) + 7 + n) 0 (filter flt vars)
  <= fold_right (fun (v: ident * type) (n: Z) => sizeof ce (snd v) + 7 + n) 0 vars.
Proof.
  induction vars as [ | v vars]; simpl.
  - lia.
  - generalize (sizeof_pos ce (snd v)); intros.
    destruct (flt v); simpl; lia.
Qed.

(** * The clauses on the variables and the temporaries *)

Theorem transf_function_vars_temps:
  forall ce f tf,
  transf_function f = OK tf ->
  params_storable ce f ->
  vars_complete ce f ->
  temps_declared f ->
  stack_bounded ce (fn_params f ++ fn_vars f) ->
  vars_complete ce tf /\ temps_declared tf /\ stack_bounded ce (fn_vars tf).
Proof.
  intros ce f tf TF PS VC TD SB.
  destruct (transf_function_shape _ _ TF) as (body' & SBODY & DISJ & EQ).
  split; [| split].
  - (* vars_complete *)
    red; intros id ty IN. subst tf; simpl in IN.
    apply remove_lifted_charact in IN. destruct IN as [IN M].
    apply in_app_or in IN. destruct IN as [IN | IN].
    + generalize (PS id ty IN). unfold store_ok.
      destruct (access_mode ty) eqn:AM; try contradiction; intros.
      eapply by_value_complete; eauto.
      auto.
    + eapply VC; eauto.
  - (* temps_declared *)
    red; intros id IN. subst tf; simpl in *.
    apply entry_code_temps in IN.
    rewrite var_names_app. apply in_or_app.
    destruct IN as [IN | IN]; auto.
    apply (proj1 (simpl_stmt_temps (cenv_for f)) _ _ (simpl_stmt_spec_of _ _ _ SBODY)) in IN.
    destruct IN as [IN | LIFT].
    + apply TD in IN. rewrite var_names_app in IN. apply in_app_or in IN.
      destruct IN as [IN | IN]; auto.
      right. unfold add_lifted. rewrite var_names_app. apply in_or_app; auto.
    + assert (M: VSet.mem id (cenv_for f) = true) by (apply VSet.mem_1; auto).
      apply lifted_in_locals in LIFT. rewrite var_names_app in LIFT.
      apply in_app_or in LIFT. destruct LIFT as [IN | IN]; auto.
      right. unfold var_names in IN. apply list_in_map_inv in IN.
      destruct IN as ([id' ty] & E & IN). simpl in E; subst id'.
      change id with (fst (id, ty)). apply in_map.
      apply add_lifted_charact. auto.
  - (* stack_bounded *)
    subst tf; simpl. unfold stack_bounded, remove_lifted in *.
    eapply Z.le_trans. apply stack_size_filter. exact SB.
Qed.
