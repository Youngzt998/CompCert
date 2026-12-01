(** Soundness of the check of the well-formedness of CompCert C programs:
  the clauses on a function. *)

From Coq Require Import String.
Require Import Coqlib Errors Maps Integers AST Values Builtins Iteration.
Require Import Ctypes Cop Csyntax.
Require Import Completeness.
Require Cshmgencomplete Selectioncomplete.
Require Import Ctyping SimplExprcomplete Cwfcheck.
Require Import Cwfchecksound_support.

Local Open Scope error_monad_scope.

(** This file proves that [Cwfcheck.check_function] is sound: if it
  succeeds on a function [f] of a program [p], then
  [SimplExprcomplete.wf_function p f] holds. *)

(** * Clauses on the nodes of an expression *)

Remark not_void_sound:
  forall ty, negb (is_void ty) = true -> ty <> Tvoid.
Proof.
  destruct ty; simpl; congruence.
Qed.

Remark forallb_not_void_sound:
  forall tyl, forallb (fun t => negb (is_void t)) tyl = true -> ~ In Tvoid tyl.
Proof.
  intros tyl B IN. rewrite forallb_forall in B. apply B in IN.
  simpl in IN. discriminate.
Qed.

Lemma pointee_complete_b_sound:
  forall ce op ty1 ty2,
  pointee_complete_b ce op ty1 ty2 = true ->
  Cshmgencomplete.pointee_complete ce op ty1 ty2.
Proof.
  unfold pointee_complete_b, Cshmgencomplete.pointee_complete; intros ce op ty1 ty2.
  destruct op; auto.
- destruct (classify_add ty1 ty2); auto.
- destruct (classify_sub ty1 ty2); auto.
Qed.

Section NODES.

Variable p: program.
Variable f: function.

Let ce := p.(prog_comp_env).

Lemma check_source_form_sound:
  forall a, check_source_form a = OK tt -> source_form a.
Proof.
  destruct a; simpl; intros CHK; auto; try discriminate.
  destruct v; auto; discriminate.
Qed.

Lemma check_field_resolves_sound:
  forall a, check_field_resolves ce a = OK tt -> field_resolves ce a.
Proof.
  destruct a; simpl; auto. intros CHK. CheckCase CHK.
  match goal with
  | [ |- exists ofs bf, OK ?r = OK (ofs, bf) ] =>
      destruct r as [ofs bf]; exists ofs, bf; auto
  end.
Qed.

Lemma check_addrof_full_sound:
  forall a, check_addrof_full ce a = OK tt -> addrof_full ce a.
Proof.
  destruct a; simpl; auto. destruct a; auto.
  intros CHK ofs bf FD. rewrite FD in CHK.
  destruct bf; simpl in CHK; [ auto | discriminate ].
Qed.

Lemma check_assign_complete_sound:
  forall a, check_assign_complete ce a = OK tt -> assign_complete ce a.
Proof.
  destruct a; simpl; auto. intros CHK. CheckInv. auto.
Qed.

Lemma check_pointer_arith_complete_sound:
  forall a,
  check_pointer_arith_complete ce a = OK tt -> pointer_arith_complete ce a.
Proof.
  destruct a; simpl; auto; intros CHK; CheckInv;
  apply pointee_complete_b_sound; auto.
Qed.

Lemma check_sizeof_complete_sound:
  forall a, check_sizeof_complete ce a = OK tt -> sizeof_complete ce a.
Proof.
  destruct a; simpl; auto; intros CHK; CheckInv; auto.
Qed.

Lemma check_call_ok_sound:
  forall a, check_call_ok a = OK tt -> call_ok a.
Proof.
  destruct a; simpl; auto. intros CHK. CheckInv.
  split; [ | split ].
- eapply exprlist_forallb_all; [ | eassumption ].
  intros r B. apply not_void_sound; auto.
- intros targs tres cc CF.
  match goal with
  | [ H: match classify_fun _ with _ => _ end = true |- _ ] => rewrite CF in H
  end.
  apply forallb_not_void_sound; auto.
- auto.
Qed.

Lemma check_builtin_ok_sound:
  forall a, check_builtin_ok a = OK tt -> builtin_ok a.
Proof.
  destruct a; simpl; auto. intros CHK. CheckInv.
  split; [ | split ].
- apply Nat.eqb_eq; auto.
- apply forallb_not_void_sound; auto.
- auto.
Qed.

Lemma check_evar_not_runtime_sound:
  forall a,
  check_evar_not_runtime (prog_defmap p) (local_set f) a = OK tt ->
  evar_not_runtime p f a.
Proof.
  destruct a; simpl; auto. intros CHK. CheckCase CHK.
- left. eapply local_set_in; eauto.
- CheckCase CHK. right. apply known_runtime_b_false; auto.
Qed.

(** [node_clauses a] collects the nine clauses that [wf_function p f]
  asks of every node [a] of every expression of the body of [f]. *)

Definition node_clauses (a: expr) : Prop :=
     source_form a
  /\ field_resolves ce a
  /\ addrof_full ce a
  /\ assign_complete ce a
  /\ pointer_arith_complete ce a
  /\ sizeof_complete ce a
  /\ call_ok a
  /\ builtin_ok a
  /\ evar_not_runtime p f a.

Lemma check_node_sound:
  forall a,
  check_node ce (prog_defmap p) (local_set f) a = OK tt -> node_clauses a.
Proof.
  intros a CHK. unfold check_node in CHK. CheckInv.
  repeat split.
- apply check_source_form_sound; auto.
- apply check_field_resolves_sound; auto.
- apply check_addrof_full_sound; auto.
- apply check_assign_complete_sound; auto.
- apply check_pointer_arith_complete_sound; auto.
- apply check_sizeof_complete_sound; auto.
- apply check_call_ok_sound; auto.
- apply check_builtin_ok_sound; auto.
- apply check_evar_not_runtime_sound; auto.
Qed.

(** * Calls to the external functions that the compiler inlines *)

(** [inline_calls_expr] and [check_inline_calls_expr] treat a call whose
  function is a variable apart from the other calls.  For the other
  calls, they unfold as follows. *)

Definition is_callee_var (r: expr) : bool :=
  match r with Evalof (Evar _ _) _ => true | _ => false end.

Remark inline_calls_expr_call_other:
  forall r1 rargs ty, is_callee_var r1 = false ->
  inline_calls_expr p f (Ecall r1 rargs ty)
  = (inline_calls_expr p f r1 /\ inline_calls_exprlist p f rargs).
Proof.
  intros. destruct r1; try reflexivity. destruct r1; try reflexivity.
  discriminate.
Qed.

Remark check_inline_calls_expr_call_other:
  forall dm ls r1 rargs ty, is_callee_var r1 = false ->
  check_inline_calls_expr dm ls (Ecall r1 rargs ty)
  = (do _ <- check_inline_calls_expr dm ls r1;
     check_inline_calls_exprlist dm ls rargs).
Proof.
  intros. destruct r1; try reflexivity. destruct r1; try reflexivity.
  discriminate.
Qed.

Lemma check_inline_calls_expr_sound:
  forall a,
  check_inline_calls_expr (prog_defmap p) (local_set f) a = OK tt ->
  inline_calls_expr p f a
with check_inline_calls_exprlist_sound:
  forall rl,
  check_inline_calls_exprlist (prog_defmap p) (local_set f) rl = OK tt ->
  inline_calls_exprlist p f rl.
Proof.
- destruct a; try (simpl; intros CHK; CheckInv; auto; fail).
  + (* Evar *)
    simpl; intros CHK NOTLOCAL. CheckCase CHK.
    * elim NOTLOCAL. eapply local_set_in; eauto.
    * CheckCase CHK. apply is_inline_external_b_false; auto.
  + (* Ecall *)
    intros CHK.
    assert (IH1 := check_inline_calls_expr_sound a).
    assert (IHL := check_inline_calls_exprlist_sound rargs).
    destruct (is_callee_var a) eqn:V.
    * destruct a; try discriminate. destruct a; try discriminate.
      simpl in CHK. simpl. CheckInv. split; auto.
      intros NOTLOCAL INL. CheckCase EQ.
      { elim NOTLOCAL. eapply local_set_in; eauto. }
      CheckInv. apply inline_call_ok_sound; auto.
    * rewrite check_inline_calls_expr_call_other in CHK by auto.
      rewrite inline_calls_expr_call_other by auto.
      CheckInv. split; auto.
- destruct rl; simpl; intros CHK.
  + exact I.
  + CheckInv; split; auto.
Qed.

End NODES.

(** * Clauses on the parameters and the local variables of a function *)

Lemma check_params_storable_sound:
  forall ce f, check_params_storable ce f = OK tt -> params_storable ce f.
Proof.
  unfold check_params_storable, params_storable; intros ce f CHK id ty IN.
  exploit check_all_sound. eexact CHK. eexact IN. simpl. intros C.
  CheckInv. InvBooleans. split; auto.
  intros E.
  match goal with
  | [ H: match access_mode ty with _ => _ end = true |- _ ] =>
      rewrite E in H; discriminate H
  end.
Qed.

Lemma check_vars_complete_sound:
  forall ce f, check_vars_complete ce f = OK tt -> vars_complete ce f.
Proof.
  unfold check_vars_complete, vars_complete; intros ce f CHK id ty IN.
  exploit check_all_sound. eexact CHK. eexact IN. simpl. intros C.
  CheckInv. auto.
Qed.

Lemma check_names_norepet_sound:
  forall f, check_names_norepet f = OK tt -> names_norepet f.
Proof.
  unfold check_names_norepet, names_norepet; intros f CHK. CheckInv.
  eapply add_norepet_empty_norepet; eauto.
Qed.

Lemma check_stack_bounded_sound:
  forall ce f, check_stack_bounded ce f = OK tt -> stack_bounded ce f.
Proof.
  unfold check_stack_bounded, stack_bounded; intros ce f CHK. CheckInv. auto.
Qed.

(** * Clauses on the body of a function as a statement *)

Lemma no_return_value_b_sound:
  forall s, no_return_value_b s = true -> no_return_value s
with no_return_value_ls_b_sound:
  forall ls, no_return_value_ls_b ls = true -> no_return_value_ls ls.
Proof.
- destruct s; simpl; intros B; try (destruct o; [ discriminate | ]);
  InvBooleans; repeat split; auto.
- destruct ls; simpl; intros B; InvBooleans; repeat split; auto.
Qed.

Lemma check_returns_wf_sound:
  forall f, check_returns_wf f = OK tt -> returns_wf f.
Proof.
  unfold check_returns_wf, returns_wf; intros f CHK V.
  CheckCase CHK; [ | contradiction ]. CheckInv.
  apply no_return_value_b_sound; auto.
Qed.

Lemma check_labels_wf_sound:
  forall f, check_labels_wf f = OK tt -> labels_wf f.
Proof.
  unfold check_labels_wf, labels_wf; intros f CHK. CheckInv. split.
- eapply add_norepet_empty_norepet; eauto.
- intros lbl IN. exploit check_all_sound. eexact EQ0. eexact IN.
  cbv beta. intros C. CheckCase C. eapply add_norepet_empty_in; eauto.
Qed.

Lemma jumps_enclosed_b_sound:
  forall s brk cnt, jumps_enclosed_b brk cnt s = true -> jumps_enclosed brk cnt s
with jumps_enclosed_ls_b_sound:
  forall ls brk cnt,
  jumps_enclosed_ls_b brk cnt ls = true -> jumps_enclosed_ls brk cnt ls.
Proof.
- destruct s; simpl; intros brk cnt B; InvBooleans; repeat split; auto.
- destruct ls; simpl; intros brk cnt B; InvBooleans; repeat split; auto.
Qed.

Lemma check_jumps_enclosed_sound:
  forall f,
  check_jumps_enclosed f = OK tt -> jumps_enclosed false false f.(fn_body).
Proof.
  unfold check_jumps_enclosed; intros f CHK. CheckInv.
  apply jumps_enclosed_b_sound; auto.
Qed.

Lemma case_keys_in_range_b_sound:
  forall m ls, case_keys_in_range_b m ls = true -> case_keys_in_range m ls.
Proof.
  induction ls as [ | [ n | ] s ls ]; simpl; intros B; auto.
  InvBooleans. split; auto.
Qed.

Lemma switch_keys_in_range_b_sound:
  forall s, switch_keys_in_range_b s = true -> switch_keys_in_range s
with switch_keys_in_range_ls_b_sound:
  forall ls, switch_keys_in_range_ls_b ls = true -> switch_keys_in_range_ls ls.
Proof.
- destruct s; simpl; intros B; InvBooleans; repeat split;
  auto using case_keys_in_range_b_sound.
- destruct ls; simpl; intros B; InvBooleans; repeat split; auto.
Qed.

Lemma check_switch_keys_in_range_sound:
  forall f,
  check_switch_keys_in_range f = OK tt -> switch_keys_in_range f.(fn_body).
Proof.
  unfold check_switch_keys_in_range; intros f CHK. CheckInv.
  apply switch_keys_in_range_b_sound; auto.
Qed.

(** * Well-formed functions *)

Theorem check_function_sound:
  forall (p: program) (f: function),
  check_function p.(prog_comp_env) (prog_defmap p) f = OK tt ->
  wf_function p f.
Proof.
  intros p f CHK.
  unfold check_function in CHK. cbv zeta in CHK. CheckInv.
  assert (N: body_nodes (node_clauses p f) f).
  { eapply check_body_nodes_sound; [ | eassumption ].
    intros a C. apply check_node_sound. exact C. }
  assert (M: forall (Q: expr -> Prop),
             (forall a, node_clauses p f a -> Q a) -> body_nodes Q f).
  { intros Q HQ. eapply body_nodes_mono; eauto. }
  constructor.
- apply M. unfold node_clauses; tauto.
- apply M. unfold node_clauses; tauto.
- apply M. unfold node_clauses; tauto.
- apply M. unfold node_clauses; tauto.
- apply M. unfold node_clauses; tauto.
- apply M. unfold node_clauses; tauto.
- apply M. unfold node_clauses; tauto.
- apply M. unfold node_clauses; tauto.
- apply check_params_storable_sound; auto.
- apply check_vars_complete_sound; auto.
- apply check_names_norepet_sound; auto.
- apply check_stack_bounded_sound; auto.
- apply check_returns_wf_sound; auto.
- apply check_labels_wf_sound; auto.
- apply check_jumps_enclosed_sound; auto.
- apply check_switch_keys_in_range_sound; auto.
- apply M. unfold node_clauses; tauto.
- unfold inline_external_calls. eapply check_stmt_exprs_sound; [ | eassumption ].
  intros a C. apply check_inline_calls_expr_sound. exact C.
Qed.
