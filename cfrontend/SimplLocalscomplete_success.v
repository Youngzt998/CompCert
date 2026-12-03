(** Completeness of the pass [SimplLocals]: the pass succeeds on every
  well-formed program.

  The pass returns an error at two places: the assertion of
  [transf_function], which the clause [wf_params_temps_disjoint]
  decides, and [check_temp], which the clause [wf_written_temps_fresh]
  excludes for every temporary that the body of a function sets. *)

Require Import Coqlib Errors Maps Integers AST Linking.
Require Import Ctypes Cop Clight.
Require Import Completeness Cshmgencomplete SimplLocalscomplete.
Require Import SimplLocals SimplLocalsproof.
Require Import SimplLocalscomplete_support.

(** [simpl_stmt] succeeds on every statement none of whose written
  temporaries is lifted. *)

Lemma simpl_stmt_succeeds:
  forall cenv,
     (forall s, (forall id, In id (written_temps s) -> ~ VSet.In id cenv) ->
        exists s', simpl_stmt cenv s = OK s')
  /\ (forall ls, (forall id, In id (written_temps_ls ls) -> ~ VSet.In id cenv) ->
        exists ls', simpl_lblstmt cenv ls = OK ls').
Proof.
  intros cenv.
  apply statement_lblstmt_ind; simpl; intros; try (econstructor; reflexivity).
  - (* Sassign *) destruct (is_liftable_var cenv e); econstructor; reflexivity.
  - (* Sset *) rewrite check_temp_ok by (apply H; left; auto); simpl; eauto.
  - (* Scall *) rewrite check_opttemp_ok; simpl; eauto.
  - (* Sbuiltin *) rewrite check_opttemp_ok; simpl; eauto.
  - (* Ssequence *)
    destruct H as [s1' E1]. intros; apply H1; apply in_or_app; auto.
    destruct H0 as [s2' E2]. intros; apply H1; apply in_or_app; auto.
    rewrite E1, E2; simpl; eauto.
  - (* Sifthenelse *)
    destruct H as [s1' E1]. intros; apply H1; apply in_or_app; auto.
    destruct H0 as [s2' E2]. intros; apply H1; apply in_or_app; auto.
    rewrite E1, E2; simpl; eauto.
  - (* Sloop *)
    destruct H as [s1' E1]. intros; apply H1; apply in_or_app; auto.
    destruct H0 as [s2' E2]. intros; apply H1; apply in_or_app; auto.
    rewrite E1, E2; simpl; eauto.
  - (* Sswitch *) destruct H as [ls' E]; auto. rewrite E; simpl; eauto.
  - (* Slabel *) destruct H as [s' E]; auto. rewrite E; simpl; eauto.
  - (* LScons *)
    destruct H as [s' E1]. intros; apply H1; apply in_or_app; auto.
    destruct H0 as [ls' E2]. intros; apply H1; apply in_or_app; auto.
    rewrite E1, E2; simpl; eauto.
Qed.

(** [transf_function] succeeds on every well-formed function. *)

Lemma transf_function_succeeds:
  forall p f, wf_function p f -> exists tf, transf_function f = OK tf.
Proof.
  intros p f WF.
  destruct (proj1 (simpl_stmt_succeeds (cenv_for f)) (fn_body f)) as (s' & S).
  { intros id IN LIFT. eapply (wf_written_temps_fresh _ _ WF); eauto.
    apply lifted_in_locals; auto. }
  unfold transf_function.
  destruct (list_disjoint_dec ident_eq (var_names (fn_params f)) (var_names (fn_temps f))) as [D|D].
  rewrite S. simpl. eauto.
  elim D. apply (wf_params_temps_disjoint _ _ WF).
Qed.

(** [transf_program] succeeds when [transf_function] succeeds on every
  function that the program defines. *)

Lemma transf_globdefs_succeeds:
  forall (defs: list (ident * globdef fundef type)),
  (forall id f, In (id, Gfun (Internal f)) defs -> exists tf, transf_function f = OK tf) ->
  exists defs',
  transf_globdefs (fun (_: ident) fd => transf_fundef fd) (fun (_: ident) (v: type) => OK v) defs = OK defs'.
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

Lemma transf_program_succeeds_gen:
  forall p,
  (forall id f, In (id, Gfun (Internal f)) (prog_defs p) -> exists tf, transf_function f = OK tf) ->
  exists p', transf_program p = OK p'.
Proof.
  intros p H.
  destruct (transf_globdefs_succeeds (prog_defs p) H) as [defs' E].
  unfold transf_program, transform_partial_program, transform_partial_program2. simpl.
  rewrite E. simpl. eauto.
Qed.

(** The pass succeeds on every well-formed program. *)

Theorem transf_program_succeeds:
  forall p, wf_program p -> exists p', transf_program p = OK p'.
Proof.
  intros p (WFF & _). apply transf_program_succeeds_gen.
  intros id f IN. eapply transf_function_succeeds; eauto.
Qed.
