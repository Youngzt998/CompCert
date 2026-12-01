(** Completeness of the pass [SimplLocals]: the references to global
  definitions and the clauses on the global definitions.

  An occurrence [Evar x] that [simpl_stmt] keeps names a global of the
  output exactly when it names a global of the input, and the image
  of the program binds [x] to the same external function, if any.
  The occurrences in the statements added at function entry name
  variables of the output.  The clauses on the global definitions
  carry over because [transf_program] keeps the names, the variables
  and the external functions. *)

Require Import Coqlib Errors Maps Integers AST Linking.
Require Import Ctypes Cop Clight.
Require Import Completeness Cshmgencomplete SimplLocalscomplete.
Require Import SimplLocals SimplLocalsproof.
Require Import SimplLocalscomplete_support.

(** * References to global definitions in a function body *)

Section GLOBALS.

Variables p p': program.
Hypothesis TRANSF: transf_program p = OK p'.

(** [locals] lists the variables of the input function and [locals']
  those of the output function: an identifier of [locals] that is not
  lifted is in [locals']. *)

Variable cenv: compilenv.
Variables locals locals': list ident.
Hypothesis KEEP: forall x, VSet.mem x cenv = false -> In x locals -> In x locals'.

Lemma evar_value_ok_transf:
  forall x, VSet.mem x cenv = false ->
  evar_value_ok p locals x -> evar_value_ok p' locals' x.
Proof.
  unfold evar_value_ok; intros x M H NOTIN.
  destruct H as [U V]. { intro; elim NOTIN; auto. }
  split.
  - eapply transf_program_global_usable; eauto.
  - intros ef targs tres cc D. eapply V.
    eapply transf_program_defmap_external_inv; eauto.
Qed.

Lemma evar_callee_ok_transf:
  forall x ty al al', length al' = length al -> VSet.mem x cenv = false ->
  evar_callee_ok p locals x ty al -> evar_callee_ok p' locals' x ty al'.
Proof.
  unfold evar_callee_ok; intros x ty al al' LEN M H NOTIN.
  destruct H as [U V]. { intro; elim NOTIN; auto. }
  split.
  - eapply transf_program_global_usable; eauto.
  - intros ef targs tres cc D INL. rewrite LEN. eapply V; eauto.
    eapply transf_program_defmap_external_inv; eauto.
Qed.

Lemma simpl_expr_globals:
  forall a, globals_expr p locals a -> globals_expr p' locals' (simpl_expr cenv a).
Proof.
  induction a; simpl; intros G; auto.
  - (* Evar *)
    destruct (VSet.mem i cenv) eqn:M; simpl.
    + exact I.
    + apply evar_value_ok_transf; auto.
  - (* Ebinop *)
    destruct G; split; auto.
Qed.

Lemma simpl_exprlist_globals:
  forall al, Forall (globals_expr p locals) al ->
  Forall (globals_expr p' locals') (simpl_exprlist cenv al).
Proof.
  unfold simpl_exprlist. induction 1; simpl; constructor; auto.
  apply simpl_expr_globals; auto.
Qed.

Lemma simpl_callee_globals:
  forall a al, globals_callee p locals a al ->
  globals_callee p' locals' (simpl_expr cenv a) (simpl_exprlist cenv al).
Proof.
  intros a al G.
  destruct a; try (exact (simpl_expr_globals _ G)).
  simpl in *. destruct (VSet.mem i cenv) eqn:M; simpl.
  - exact I.
  - apply evar_callee_ok_transf with (al := al); auto. apply simpl_exprlist_length.
Qed.

Lemma simpl_stmt_globals:
     (forall s s', simpl_stmt_spec cenv s s' ->
        globals_stmt p locals s -> globals_stmt p' locals' s')
  /\ (forall ls ls', simpl_lblstmt_spec cenv ls ls' ->
        globals_stmt_ls p locals ls -> globals_stmt_ls p' locals' ls').
Proof.
  apply simpl_stmt_lblstmt_spec_ind.
  - (* Sskip *)
    simpl; auto.
  - (* Sassign to a lifted variable *)
    intros id ty a M [G1 G2].
    assert (G: globals_expr p' locals' (make_cast (simpl_expr cenv a) ty)).
    { destruct (make_cast_cases (simpl_expr cenv a) ty) as [E | E]; rewrite E; simpl;
      apply simpl_expr_globals; auto. }
    unfold Sset_debug, Sdebug_temp. destruct (Compopts.debug tt); simpl.
    + split; [exact G | ]. constructor; [exact I | constructor].
    + exact G.
  - (* Sassign *)
    intros a1 a2 L [G1 G2]. simpl. split; apply simpl_expr_globals; auto.
  - (* Sset *)
    intros id a M G. simpl in *. apply simpl_expr_globals; auto.
  - (* Scall *)
    intros optid a al M [G1 G2]. simpl. split.
    + apply simpl_callee_globals; auto.
    + apply simpl_exprlist_globals; auto.
  - (* Sbuiltin *)
    intros optid ef tyargs al M G. simpl in *. apply simpl_exprlist_globals; auto.
  - (* Ssequence *)
    intros s1 s2 s1' s2' S1 IH1 S2 IH2 [G1 G2]. simpl. split; auto.
  - (* Sifthenelse *)
    intros a s1 s2 s1' s2' S1 IH1 S2 IH2 (G0 & G1 & G2). simpl.
    split; [apply simpl_expr_globals; auto | split; auto].
  - (* Sloop *)
    intros s1 s2 s1' s2' S1 IH1 S2 IH2 [G1 G2]. simpl. split; auto.
  - (* Sbreak *)
    simpl; auto.
  - (* Scontinue *)
    simpl; auto.
  - (* Sreturn *)
    intros opta G. destruct opta as [a | ]; simpl in *.
    + apply simpl_expr_globals; auto.
    + exact I.
  - (* Sswitch *)
    intros a ls ls' S IH [G1 G2]. simpl.
    split; [apply simpl_expr_globals; auto | auto].
  - (* Slabel *)
    intros lbl s s' S IH G. simpl in *. auto.
  - (* Sgoto *)
    simpl; auto.
  - (* LSnil *)
    simpl; auto.
  - (* LScons *)
    intros c s s' ls ls' S1 IH1 S2 IH2 [G1 G2]. simpl. split; auto.
Qed.

End GLOBALS.

(** The statements added at function entry name parameters that stay
  in memory and variables of the output. *)

Lemma entry_code_globals:
  forall p' locals' cenv params vars s,
  (forall id ty, In (id, ty) params -> VSet.mem id cenv = false -> In id locals') ->
  (forall id ty, In (id, ty) vars -> In id locals') ->
  globals_stmt p' locals' s ->
  globals_stmt p' locals' (add_debug_params params (store_params cenv params (add_debug_vars vars s))).
Proof.
  intros p' locals' cenv params vars s PL VL G.
  apply (entry_code_ind (globals_stmt p' locals')); auto.
  - intros id ty s1 IN G1. unfold Sdebug_temp. simpl.
    split; [ | exact G1]. constructor; [exact I | constructor].
  - intros id ty s1 IN M G1. simpl.
    split; [ | exact G1]. split; [ | exact I].
    red; intros NOTIN. elim NOTIN. eapply PL; eauto.
  - intros id ty s1 IN G1. unfold Sdebug_var. simpl.
    split; [ | exact G1]. constructor; [ | constructor].
    simpl. red; intros NOTIN. elim NOTIN. eapply VL; eauto.
Qed.

(** The clause on the references to global definitions. *)

Theorem transf_function_globals:
  forall p p' f tf,
  transf_program p = OK p' ->
  transf_function f = OK tf ->
  globals_ok p (var_names (fn_params f ++ fn_vars f)) f ->
  globals_ok p' (var_names (fn_vars tf)) tf.
Proof.
  intros p p' f tf TP TF G.
  destruct (transf_function_shape _ _ TF) as (body' & SB & DISJ & EQ).
  unfold globals_ok in *. subst tf; simpl.
  assert (KEEP: forall x, VSet.mem x (cenv_for f) = false ->
                In x (var_names (fn_params f ++ fn_vars f)) ->
                In x (var_names (remove_lifted (cenv_for f) (fn_params f ++ fn_vars f)))).
  { intros. apply remove_lifted_names; auto. }
  apply entry_code_globals.
  - intros id ty IN M. apply KEEP; auto.
    rewrite var_names_app. apply in_or_app. left.
    change id with (fst (id, ty)). apply in_map; auto.
  - intros id ty IN. change id with (fst (id, ty)). apply in_map; auto.
  - eapply (proj1 (simpl_stmt_globals _ _ TP _ _ _ KEEP)); eauto.
    apply simpl_stmt_spec_of; auto.
Qed.

(** * The clauses on the global definitions *)

Theorem transf_program_globdefs:
  forall p p',
  transf_program p = OK p' ->
     (externals_well_declared p -> externals_well_declared p')
  /\ (helpers_declared p -> helpers_declared p')
  /\ (public_defined p -> public_defined p')
  /\ (init_refs_ok p -> init_refs_ok p')
  /\ (defs_count_bounded p -> defs_count_bounded p').
Proof.
  intros p p' TP. split; [| split; [| split; [| split]]].
  - intros EXT id ef targs tres cc IN. eapply EXT.
    eapply transf_program_external_inv; eauto.
  - intros HELP name sg IN.
    destruct (HELP name sg IN) as (id & targs & tres & cc & D).
    exists id, targs, tres, cc. eapply transf_program_defmap_external; eauto.
  - intros PUB id IN. eapply transf_program_global_defined; eauto. apply PUB.
    simpl in *. rewrite (transf_program_public _ _ TP) in IN. exact IN.
  - intros INIT id v id' ofs IN INI.
    destruct (INIT id v id' ofs (transf_program_var_inv _ _ _ _ TP IN) INI) as [A B].
    split.
    + eapply transf_program_global_defined; eauto.
    + intro K. elim B. eapply transf_program_known_runtime_inv; eauto.
  - unfold defs_count_bounded. intros B.
    change (AST.prog_defs (program_of_program p')) with (prog_defs p').
    rewrite (transf_program_defs_length _ _ TP). exact B.
Qed.
