(** Completeness of the check of the well-formedness of CompCert C
  programs: the clauses on a function. *)

From Coq Require Import String.
Require Import Coqlib Errors Maps Integers AST Values Builtins Iteration.
Require Import Ctypes Cop Csyntax.
Require Import Completeness.
Require Cshmgencomplete Selectioncomplete.
Require Import Ctyping SimplExprcomplete Cwfcheck.
Require Import Cwfchecksound_support Cwfchecksound_function.
Require Import Cwfcheckcomplete_support.

Local Open Scope error_monad_scope.

(** This file proves that [Cwfcheck.check_function] succeeds on every
  function [f] of a program [p] that satisfies
  [SimplExprcomplete.wf_function p f]. *)

(** * Clauses on the nodes of an expression *)

Remark not_void_complete:
  forall ty, ty <> Tvoid -> negb (is_void ty) = true.
Proof.
  destruct ty; simpl; congruence.
Qed.

Remark forallb_not_void_complete:
  forall tyl, ~ In Tvoid tyl -> forallb (fun t => negb (is_void t)) tyl = true.
Proof.
  intros tyl N. apply forallb_forall. intros t IN.
  apply not_void_complete. intros E. subst t. contradiction.
Qed.

Lemma pointee_complete_b_complete:
  forall ce op ty1 ty2,
  Cshmgencomplete.pointee_complete ce op ty1 ty2 ->
  pointee_complete_b ce op ty1 ty2 = true.
Proof.
  unfold pointee_complete_b, Cshmgencomplete.pointee_complete;
  intros ce op ty1 ty2.
  destruct op; auto.
- destruct (classify_add ty1 ty2); auto.
- destruct (classify_sub ty1 ty2); auto.
Qed.

Section NODES.

Variable p: program.
Variable f: function.

Let ce := p.(prog_comp_env).

Lemma check_source_form_complete:
  forall a, source_form a -> check_source_form a = OK tt.
Proof.
  destruct a; simpl; intros S; auto; try contradiction.
  destruct v; auto; contradiction.
Qed.

Lemma check_field_resolves_complete:
  forall a, field_resolves ce a -> check_field_resolves ce a = OK tt.
Proof.
  destruct a; simpl; auto. intros (ofs & bf & E). rewrite E. reflexivity.
Qed.

Lemma check_addrof_full_complete:
  forall a, addrof_full ce a -> check_addrof_full ce a = OK tt.
Proof.
  destruct a; simpl; auto. destruct a; auto.
  match goal with
  | [ |- context [Cshmgencomplete.field_designator ?c ?t ?i] ] =>
      destruct (Cshmgencomplete.field_designator c t i) as [ [ofs bf] | ]
  end; auto.
  intros FULL. rewrite (FULL ofs bf) by reflexivity. reflexivity.
Qed.

Lemma check_assign_complete_complete:
  forall a, assign_complete ce a -> check_assign_complete ce a = OK tt.
Proof.
  destruct a; simpl; auto. intros C. rewrite C. reflexivity.
Qed.

Lemma check_pointer_arith_complete_complete:
  forall a,
  pointer_arith_complete ce a -> check_pointer_arith_complete ce a = OK tt.
Proof.
  destruct a; simpl; auto; intros C;
  rewrite pointee_complete_b_complete by assumption; reflexivity.
Qed.

Lemma check_sizeof_complete_complete:
  forall a, sizeof_complete ce a -> check_sizeof_complete ce a = OK tt.
Proof.
  destruct a; simpl; auto; intros C; rewrite C; reflexivity.
Qed.

Lemma check_call_ok_complete:
  forall a, call_ok a -> check_call_ok a = OK tt.
Proof.
  destruct a; simpl; auto. intros (A & B & C).
  rewrite (exprlist_all_forallb _ (fun r => typeof r <> Tvoid))
    by (auto using not_void_complete).
  match goal with
  | [ |- context [classify_fun ?t] ] =>
      destruct (classify_fun t) as [targs tres cc | ] eqn:CF
  end.
- rewrite forallb_not_void_complete by (eapply B; eauto).
  apply pred_dec_true. exact C.
- apply pred_dec_true. exact C.
Qed.

Lemma check_builtin_ok_complete:
  forall a, builtin_ok a -> check_builtin_ok a = OK tt.
Proof.
  destruct a; simpl; auto. intros (A & B & C).
  rewrite A, Nat.eqb_refl. rewrite forallb_not_void_complete by assumption.
  apply pred_dec_true. exact C.
Qed.

Lemma check_evar_not_runtime_complete:
  forall a,
  evar_not_runtime p f a ->
  check_evar_not_runtime (prog_defmap p) (local_set f) a = OK tt.
Proof.
  destruct a as [ | x ty | | | | | | | | | | | | | | | | | | | | ];
  simpl; auto. intros [L | N].
- destruct (local_set_local _ _ L) as (ty' & E). rewrite E. reflexivity.
- destruct ((local_set f)!x); auto.
  rewrite known_runtime_b_complete by assumption. reflexivity.
Qed.

(** The check of a node succeeds when the node satisfies the nine
  clauses that [Cwfchecksound_function.node_clauses] collects. *)

Lemma check_node_complete:
  forall a,
  node_clauses p f a ->
  check_node ce (prog_defmap p) (local_set f) a = OK tt.
Proof.
  intros a (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). unfold check_node.
  rewrite check_source_form_complete by assumption. cbn [bind].
  rewrite check_field_resolves_complete by assumption. cbn [bind].
  rewrite check_addrof_full_complete by assumption. cbn [bind].
  rewrite check_assign_complete_complete by assumption. cbn [bind].
  rewrite check_pointer_arith_complete_complete by assumption. cbn [bind].
  rewrite check_sizeof_complete_complete by assumption. cbn [bind].
  rewrite check_call_ok_complete by assumption. cbn [bind].
  rewrite check_builtin_ok_complete by assumption. cbn [bind].
  apply check_evar_not_runtime_complete. assumption.
Qed.

(** * Calls to the external functions that the compiler inlines *)

(** [inline_calls_expr] and [check_inline_calls_expr] have one case for
  a variable, one case for a call whose function is a variable and one
  case for every other call.  The two remarks below are the first two
  cases.  [Cwfchecksound_function] proves the equations of the third
  case. *)

Remark check_inline_calls_expr_var:
  forall x ty,
  (~ In x (locals f) -> ~ is_inline_external p x) ->
  check_inline_calls_expr (prog_defmap p) (local_set f) (Evar x ty) = OK tt.
Proof.
  intros x ty IC. simpl.
  destruct ((local_set f)!x) as [ty' | ] eqn:L; auto.
  rewrite is_inline_external_b_complete. reflexivity.
  apply IC. apply local_set_none; auto.
Qed.

Remark check_inline_calls_expr_call_var:
  forall x tyx ty1 rargs ty,
  (~ In x (locals f) -> is_inline_external p x ->
   inline_external p x tyx (exprlist_length rargs)) ->
  check_inline_calls_exprlist (prog_defmap p) (local_set f) rargs = OK tt ->
  check_inline_calls_expr (prog_defmap p) (local_set f)
                          (Ecall (Evalof (Evar x tyx) ty1) rargs ty) = OK tt.
Proof.
  intros x tyx ty1 rargs ty IC CL. simpl. rewrite CL.
  destruct ((local_set f)!x) as [ty' | ] eqn:L; auto.
  rewrite inline_call_ok_complete. reflexivity.
  intros INL. apply IC; auto. apply local_set_none; auto.
Qed.

Lemma check_inline_calls_expr_complete:
  forall a,
  inline_calls_expr p f a ->
  check_inline_calls_expr (prog_defmap p) (local_set f) a = OK tt
with check_inline_calls_exprlist_complete:
  forall rl,
  inline_calls_exprlist p f rl ->
  check_inline_calls_exprlist (prog_defmap p) (local_set f) rl = OK tt.
Proof.
- intros a.
  destruct a as [ v ty | x ty | l fld ty | l ty | r ty | l ty | op r ty
                | op r1 r2 ty | r ty | r1 r2 ty | r1 r2 ty | r1 r2 r3 ty
                | ty' ty | ty' ty | l r ty | op l r tyres ty | id l ty
                | r1 r2 ty | r1 rargs ty | ef tyargs rargs ty | b ofs bf ty
                | r tycast ty ];
  try (simpl; intros IC; Conj;
       repeat match goal with
       | [ H: inline_calls_expr p f ?r |- _ ] =>
           rewrite (check_inline_calls_expr_complete r H); cbn [bind]
       | [ H: inline_calls_exprlist p f ?rl |- _ ] =>
           rewrite (check_inline_calls_exprlist_complete rl H); cbn [bind]
       end;
       reflexivity).
  + (* Evar *)
    intros IC. apply check_inline_calls_expr_var. exact IC.
  + (* Ecall *)
    intros IC. destruct (is_callee_var r1) eqn:V.
    * destruct r1; try discriminate. destruct r1; try discriminate.
      simpl in IC. destruct IC as [IC1 IC2].
      apply check_inline_calls_expr_call_var. exact IC1.
      exact (check_inline_calls_exprlist_complete rargs IC2).
    * rewrite check_inline_calls_expr_call_other by assumption.
      rewrite inline_calls_expr_call_other in IC by assumption.
      destruct IC as [IC1 IC2].
      rewrite (check_inline_calls_expr_complete r1 IC1). cbn [bind].
      exact (check_inline_calls_exprlist_complete rargs IC2).
- destruct rl as [ | r1 rl ]; simpl; intros IC.
  + reflexivity.
  + destruct IC as [IC1 IC2].
    rewrite (check_inline_calls_expr_complete r1 IC1). cbn [bind].
    exact (check_inline_calls_exprlist_complete rl IC2).
Qed.

End NODES.

(** The nodes of the body of a well-formed function satisfy the nine
  clauses on a node. *)

Lemma wf_function_node_clauses:
  forall p f, wf_function p f -> body_nodes (node_clauses p f) f.
Proof.
  intros p f WF. unfold node_clauses.
  apply body_nodes_and. exact (wf_source_form _ _ WF).
  apply body_nodes_and. exact (wf_field_resolves _ _ WF).
  apply body_nodes_and. exact (wf_addrof_full _ _ WF).
  apply body_nodes_and. exact (wf_assign_complete _ _ WF).
  apply body_nodes_and. exact (wf_pointer_arith_complete _ _ WF).
  apply body_nodes_and. exact (wf_sizeof_complete _ _ WF).
  apply body_nodes_and. exact (wf_call_ok _ _ WF).
  apply body_nodes_and. exact (wf_builtin_ok _ _ WF).
  exact (wf_runtime_unreferenced _ _ WF).
Qed.

(** * Clauses on the parameters and the local variables of a function *)

Lemma check_params_storable_complete:
  forall ce f, params_storable ce f -> check_params_storable ce f = OK tt.
Proof.
  unfold check_params_storable, params_storable; intros ce f PS.
  apply check_all_complete. intros [id ty] IN. simpl.
  destruct (PS id ty IN) as [A B]. rewrite A. simpl.
  destruct (access_mode ty) eqn:M; auto. congruence.
Qed.

Lemma check_vars_complete_complete:
  forall ce f, vars_complete ce f -> check_vars_complete ce f = OK tt.
Proof.
  unfold check_vars_complete, vars_complete; intros ce f VC.
  apply check_all_complete. intros [id ty] IN. simpl.
  rewrite (VC id ty IN). reflexivity.
Qed.

Lemma check_names_norepet_complete:
  forall f, names_norepet f -> check_names_norepet f = OK tt.
Proof.
  unfold check_names_norepet, names_norepet; intros f NR.
  destruct (add_norepet_empty_succeeds _ NR) as (s & E & _).
  rewrite E. reflexivity.
Qed.

Lemma check_stack_bounded_complete:
  forall ce f, stack_bounded ce f -> check_stack_bounded ce f = OK tt.
Proof.
  unfold check_stack_bounded, stack_bounded; intros ce f SB.
  apply zle_true. exact SB.
Qed.

(** * Clauses on the body of a function as a statement *)

(** The tactic [Conjb] splits a goal that says that a conjunction of
  Booleans is [true]. *)

Ltac Conjb := repeat (apply andb_true_intro; split).

Lemma no_return_value_b_complete:
  forall s, no_return_value s -> no_return_value_b s = true
with no_return_value_ls_b_complete:
  forall ls, no_return_value_ls ls -> no_return_value_ls_b ls = true.
Proof.
- destruct s; simpl; intros N;
  try (destruct o; [ contradiction | ]);
  Conj; Conjb; auto.
- destruct ls; simpl; intros N; Conj; Conjb; auto.
Qed.

Lemma check_returns_wf_complete:
  forall f, returns_wf f -> check_returns_wf f = OK tt.
Proof.
  unfold check_returns_wf, returns_wf; intros f R.
  destruct (xtype_eq (rettype_of_type (fn_return f)) Xvoid); auto.
  rewrite no_return_value_b_complete by auto. reflexivity.
Qed.

Lemma check_labels_wf_complete:
  forall f, labels_wf f -> check_labels_wf f = OK tt.
Proof.
  unfold check_labels_wf, labels_wf; intros f [NR INCL].
  destruct (add_norepet_empty_succeeds _ NR) as (s & E & IN).
  rewrite E. cbn [in_clause bind].
  apply check_all_complete. intros lbl G. cbv beta.
  rewrite (IN lbl) by (apply INCL; assumption). reflexivity.
Qed.

Lemma jumps_enclosed_b_complete:
  forall s brk cnt,
  jumps_enclosed brk cnt s -> jumps_enclosed_b brk cnt s = true
with jumps_enclosed_ls_b_complete:
  forall ls brk cnt,
  jumps_enclosed_ls brk cnt ls -> jumps_enclosed_ls_b brk cnt ls = true.
Proof.
- destruct s; simpl; intros brk cnt J; Conj; Conjb; auto.
- destruct ls; simpl; intros brk cnt J; Conj; Conjb; auto.
Qed.

Lemma check_jumps_enclosed_complete:
  forall f,
  jumps_enclosed false false f.(fn_body) -> check_jumps_enclosed f = OK tt.
Proof.
  unfold check_jumps_enclosed; intros f J.
  rewrite jumps_enclosed_b_complete by assumption. reflexivity.
Qed.

Lemma case_keys_in_range_b_complete:
  forall m ls, case_keys_in_range m ls -> case_keys_in_range_b m ls = true.
Proof.
  induction ls as [ | [ n | ] s ls ]; simpl; intros K; auto.
  destruct K as [[A B] C].
  destruct (zle 0 n); [ | contradiction ].
  destruct (zlt n m); [ | contradiction ].
  simpl. auto.
Qed.

Lemma switch_keys_in_range_b_complete:
  forall s, switch_keys_in_range s -> switch_keys_in_range_b s = true
with switch_keys_in_range_ls_b_complete:
  forall ls, switch_keys_in_range_ls ls -> switch_keys_in_range_ls_b ls = true.
Proof.
- destruct s; simpl; intros K; Conj; Conjb;
  auto using case_keys_in_range_b_complete.
- destruct ls; simpl; intros K; Conj; Conjb; auto.
Qed.

Lemma check_switch_keys_in_range_complete:
  forall f,
  switch_keys_in_range f.(fn_body) -> check_switch_keys_in_range f = OK tt.
Proof.
  unfold check_switch_keys_in_range; intros f K.
  rewrite switch_keys_in_range_b_complete by assumption. reflexivity.
Qed.

(** * Well-formed functions *)

Theorem check_function_complete:
  forall (p: program) (f: function),
  wf_function p f ->
  check_function p.(prog_comp_env) (prog_defmap p) f = OK tt.
Proof.
  intros p f WF. unfold check_function. cbv zeta.
  rewrite check_params_storable_complete
    by exact (wf_params_storable _ _ WF). cbn [bind].
  rewrite check_vars_complete_complete
    by exact (wf_vars_complete _ _ WF). cbn [bind].
  rewrite check_names_norepet_complete
    by exact (wf_names_norepet _ _ WF). cbn [bind].
  rewrite check_stack_bounded_complete
    by exact (wf_stack_bounded _ _ WF). cbn [bind].
  rewrite (check_body_nodes_complete _ (node_clauses p f) f
             (check_node_complete p f) (wf_function_node_clauses p f WF)).
  cbn [bind].
  rewrite (check_stmt_exprs_complete _ (inline_calls_expr p f)
             (check_inline_calls_expr_complete p f) _
             (wf_inline_external_calls _ _ WF)).
  cbn [bind].
  rewrite check_returns_wf_complete by exact (wf_returns _ _ WF). cbn [bind].
  rewrite check_labels_wf_complete by exact (wf_labels _ _ WF). cbn [bind].
  rewrite check_jumps_enclosed_complete
    by exact (wf_jumps_enclosed _ _ WF). cbn [bind].
  apply check_switch_keys_in_range_complete.
  exact (wf_switch_keys_in_range _ _ WF).
Qed.
