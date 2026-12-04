(** Completeness of the check of the well-formedness of CompCert C
  programs: the error message.

  [Cwfcheck.check_program] is the sequence of one check per clause of
  [SimplExprcomplete.wf_program].  This file proves that, when
  [check_program] returns an error, this error is the error of one
  check of the sequence, and the clause of this check does not hold:
  [check_program_error] for the checks of [check_program],
  [check_function_error] for the checks on a function and
  [check_node_error] for the checks on a node of an expression.  It
  then proves that the message names a clause that the program
  violates ([check_program_names_violated_clause]) and that, when
  [check_functions] returns an error, the message also names an
  internal function of the program that violates this clause
  ([check_functions_names_function]). *)

From Coq Require Import String.
Require Import Coqlib Errors Maps Integers AST Values Builtins.
Require Import Ctypes Cop Csyntax.
Require Import Completeness.
Require Import Ctyping SimplExprcomplete Cwfcheck.
Require Import Cwfchecksound_support Cwfchecksound_function.
Require Import Cwfchecksound_program.
Require Import Cwfcheckcomplete_support Cwfcheckcomplete_typing.
Require Import Cwfcheckcomplete_function Cwfcheckcomplete_program.

Local Open Scope error_monad_scope.
Local Open Scope string_scope.

(** * Sequences of checks that return an error *)

(** If a sequence of two checks returns an error, the first check
  returns this error, or the first check succeeds and the second
  check returns this error. *)

Lemma bind_error:
  forall (r: res unit) (k: unit -> res unit) (e: errmsg),
  bind r k = Error e -> r = Error e \/ (r = OK tt /\ k tt = Error e).
Proof.
  intros r k e H. destruct r as [ [] | e' ]; simpl in H.
- right; auto.
- left; congruence.
Qed.

(** If a check succeeds whenever a proposition holds, and the check
  returns an error, the proposition does not hold. *)

Lemma complete_error:
  forall (P: Prop) (r: res unit) (e: errmsg),
  (P -> r = OK tt) -> r = Error e -> ~ P.
Proof.
  intros P r e C H HP. rewrite (C HP) in H. discriminate.
Qed.

(** * The check whose error a sequence returns *)

(** The theorems [check_node_error], [check_function_error] and
  [check_program_error] have one case per check of a sequence: the
  check returns the error of the sequence, and the clause of the
  check does not hold.  The clause does not hold because the check
  succeeds when the clause holds.  [Cwfcheckcomplete_function] proves
  it for the checks on a node and on a function, with the lemmas of
  [Cwfcheckcomplete_support] on the traversals;
  [Cwfcheckcomplete_program] proves it for the checks on the global
  definitions of a program; [check_wt_program_after_functions] proves
  it for the check of the typing, when the check of the functions
  succeeds. *)

(** The nine checks of [check_node]. *)

Theorem check_node_error:
  forall (p: program) (f: function) (a: expr) (e: errmsg),
  check_node p.(prog_comp_env) (prog_defmap p) (local_set f) a = Error e ->
     (check_source_form a = Error e /\ ~ source_form a)
  \/ (check_field_resolves p.(prog_comp_env) a = Error e
      /\ ~ field_resolves p.(prog_comp_env) a)
  \/ (check_addrof_full p.(prog_comp_env) a = Error e
      /\ ~ addrof_full p.(prog_comp_env) a)
  \/ (check_assign_complete p.(prog_comp_env) a = Error e
      /\ ~ assign_complete p.(prog_comp_env) a)
  \/ (check_pointer_arith_complete p.(prog_comp_env) a = Error e
      /\ ~ pointer_arith_complete p.(prog_comp_env) a)
  \/ (check_sizeof_complete p.(prog_comp_env) a = Error e
      /\ ~ sizeof_complete p.(prog_comp_env) a)
  \/ (check_call_ok a = Error e /\ ~ call_ok a)
  \/ (check_builtin_ok a = Error e /\ ~ builtin_ok a)
  \/ (check_evar_not_runtime (prog_defmap p) (local_set f) a = Error e
      /\ ~ evar_not_runtime p f a).
Proof.
  intros p f a e H. unfold check_node in H.
  apply bind_error in H. destruct H as [H | [K1 H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_source_form_complete a) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K2 H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_field_resolves_complete p a) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K3 H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_addrof_full_complete p a) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K4 H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_assign_complete_complete p a) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K5 H]].
  { left. split. exact H.
    exact (complete_error _ _ _
             (check_pointer_arith_complete_complete p a) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K6 H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_sizeof_complete_complete p a) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K7 H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_call_ok_complete a) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K8 H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_builtin_ok_complete a) H). }
  cbv beta in H. right.
  split. exact H.
  exact (complete_error _ _ _ (check_evar_not_runtime_complete p f a) H).
Qed.

(** The ten checks of [check_function].  The fifth check runs
  [check_node] on every node of the body of the function, and its
  clause is that every node satisfies the nine clauses that
  [Cwfchecksound_function.node_clauses] collects. *)

Theorem check_function_error:
  forall (p: program) (f: function) (e: errmsg),
  check_function p.(prog_comp_env) (prog_defmap p) f = Error e ->
     (check_params_storable p.(prog_comp_env) f = Error e
      /\ ~ params_storable p.(prog_comp_env) f)
  \/ (check_vars_complete p.(prog_comp_env) f = Error e
      /\ ~ vars_complete p.(prog_comp_env) f)
  \/ (check_names_norepet f = Error e /\ ~ names_norepet f)
  \/ (check_stack_bounded p.(prog_comp_env) f = Error e
      /\ ~ stack_bounded p.(prog_comp_env) f)
  \/ (check_stmt_exprs
        (check_expr_nodes
           (check_node p.(prog_comp_env) (prog_defmap p) (local_set f)))
        f.(fn_body) = Error e
      /\ ~ body_nodes (node_clauses p f) f)
  \/ (check_stmt_exprs
        (check_inline_calls_expr (prog_defmap p) (local_set f))
        f.(fn_body) = Error e
      /\ ~ inline_external_calls p f)
  \/ (check_returns_wf f = Error e /\ ~ returns_wf f)
  \/ (check_labels_wf f = Error e /\ ~ labels_wf f)
  \/ (check_jumps_enclosed f = Error e
      /\ ~ jumps_enclosed false false f.(fn_body))
  \/ (check_switch_keys_in_range f = Error e
      /\ ~ switch_keys_in_range f.(fn_body)).
Proof.
  intros p f e H. unfold check_function in H. cbv zeta in H.
  apply bind_error in H. destruct H as [H | [K1 H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_params_storable_complete _ f) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K2 H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_vars_complete_complete _ f) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K3 H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_names_norepet_complete f) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K4 H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_stack_bounded_complete _ f) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K5 H]].
  { left. split. exact H.
    exact (complete_error _ _ _
             (check_body_nodes_complete _ (node_clauses p f) f
                (check_node_complete p f)) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K6 H]].
  { left. split. exact H.
    exact (complete_error _ _ _
             (check_stmt_exprs_complete _ (inline_calls_expr p f)
                (check_inline_calls_expr_complete p f) (fn_body f)) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K7 H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_returns_wf_complete f) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K8 H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_labels_wf_complete f) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [K9 H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_jumps_enclosed_complete f) H). }
  cbv beta in H. right.
  split. exact H.
  exact (complete_error _ _ _ (check_switch_keys_in_range_complete f) H).
Qed.

(** The check of the typing.  [Cwfcheckcomplete_typing] proves that
  [check_wt_program] succeeds on every program that satisfies
  [wt_program] and whose internal functions satisfy the clauses
  [wf_names_norepet] and [wf_source_form].  When [check_functions]
  succeeds, every internal function satisfies these two clauses
  ([Cwfchecksound_program.check_functions_sound]), and
  [check_wt_program] succeeds on every program that satisfies
  [wt_program]. *)

Theorem check_wt_program_after_functions:
  forall p: program,
  check_functions p (prog_defmap p) = OK tt ->
  wt_program p ->
  check_wt_program p = OK tt.
Proof.
  intros p F WT. apply check_wt_program_complete. exact WT.
  intros id f IN. assert (WF := check_functions_sound p F id f IN).
  split. exact (wf_names_norepet _ _ WF). exact (wf_source_form _ _ WF).
Qed.

(** The seven checks of [check_program].  [check_wt_program] runs after
  [check_functions]: when it returns the error of the sequence,
  [check_functions] succeeded, and the theorem above gives that
  [wt_program] does not hold. *)

Theorem check_program_error:
  forall (p: program) (e: errmsg),
  check_program p = Error e ->
     (check_functions p (prog_defmap p) = Error e
      /\ ~ (forall id f,
            In (id, Gfun (Internal f)) p.(prog_defs) -> wf_function p f))
  \/ (check_wt_program p = Error e /\ ~ wt_program p)
  \/ (check_externals_well_declared p = Error e
      /\ ~ externals_well_declared p)
  \/ (check_helpers_declared (prog_defmap p) = Error e
      /\ ~ helpers_declared p)
  \/ (check_public_defined p (prog_defmap p) = Error e
      /\ ~ public_defined p)
  \/ (check_init_refs_ok p (prog_defmap p) = Error e /\ ~ init_refs_ok p)
  \/ (check_defs_count_bounded p = Error e /\ ~ defs_count_bounded p).
Proof.
  intros p e H. unfold check_program in H. cbv zeta in H.
  apply bind_error in H. destruct H as [H | [F H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_functions_complete p) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [T H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_wt_program_after_functions p F) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [X H]].
  { left. split. exact H.
    exact (complete_error _ _ _
             (check_externals_well_declared_complete p) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [L H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_helpers_declared_complete p) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [B H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_public_defined_complete p) H). }
  cbv beta in H. right.
  apply bind_error in H. destruct H as [H | [R H]].
  { left. split. exact H.
    exact (complete_error _ _ _ (check_init_refs_ok_complete p) H). }
  cbv beta in H. right.
  split. exact H.
  exact (complete_error _ _ _ (check_defs_count_bounded_complete p) H).
Qed.

(** * Messages that name a clause *)

(** [starts c e] holds if the first element of the message [e] is the
  text [c], or a text that starts with [c] followed by a colon and a
  space. *)

Definition starts (c: string) (e: errmsg) : Prop :=
  match e with
  | MSG s :: _ => s = c \/ String.prefix (c ++ ": ") s = true
  | _ => False
  end.

(** [names c e] holds if the message [e] starts with the name [c] of a
  clause, or if [e] is a message that starts with [c], preceded by
  the name of a function in the form that [Cwfcheck.in_function]
  gives to the message of a check on a function. *)

Definition names (c: string) (e: errmsg) : Prop :=
  starts c e
  \/ exists id e',
     e = MSG "In function " :: CTX id :: MSG ": " :: e' /\ starts c e'.

(** * Programs that violate a clause *)

(** [violates_function p f c] holds if [c] is the name of a clause of
  [SimplExprcomplete.wf_function] and the function [f] of the program
  [p] does not satisfy this clause.  There is one case per clause. *)

Inductive violates_function (p: program) (f: function) : string -> Prop :=
  | viol_source_form:
      ~ body_nodes source_form f ->
      violates_function p f "wf_source_form"
  | viol_field_resolves:
      ~ body_nodes (field_resolves p.(prog_comp_env)) f ->
      violates_function p f "wf_field_resolves"
  | viol_addrof_full:
      ~ body_nodes (addrof_full p.(prog_comp_env)) f ->
      violates_function p f "wf_addrof_full"
  | viol_assign_complete:
      ~ body_nodes (assign_complete p.(prog_comp_env)) f ->
      violates_function p f "wf_assign_complete"
  | viol_pointer_arith_complete:
      ~ body_nodes (pointer_arith_complete p.(prog_comp_env)) f ->
      violates_function p f "wf_pointer_arith_complete"
  | viol_sizeof_complete:
      ~ body_nodes (sizeof_complete p.(prog_comp_env)) f ->
      violates_function p f "wf_sizeof_complete"
  | viol_call_ok:
      ~ body_nodes call_ok f ->
      violates_function p f "wf_call_ok"
  | viol_builtin_ok:
      ~ body_nodes builtin_ok f ->
      violates_function p f "wf_builtin_ok"
  | viol_params_storable:
      ~ params_storable p.(prog_comp_env) f ->
      violates_function p f "wf_params_storable"
  | viol_vars_complete:
      ~ vars_complete p.(prog_comp_env) f ->
      violates_function p f "wf_vars_complete"
  | viol_names_norepet:
      ~ names_norepet f ->
      violates_function p f "wf_names_norepet"
  | viol_stack_bounded:
      ~ stack_bounded p.(prog_comp_env) f ->
      violates_function p f "wf_stack_bounded"
  | viol_returns:
      ~ returns_wf f ->
      violates_function p f "wf_returns"
  | viol_labels:
      ~ labels_wf f ->
      violates_function p f "wf_labels"
  | viol_jumps_enclosed:
      ~ jumps_enclosed false false f.(fn_body) ->
      violates_function p f "wf_jumps_enclosed"
  | viol_switch_keys_in_range:
      ~ switch_keys_in_range f.(fn_body) ->
      violates_function p f "wf_switch_keys_in_range"
  | viol_runtime_unreferenced:
      ~ runtime_unreferenced p f ->
      violates_function p f "wf_runtime_unreferenced"
  | viol_inline_external_calls:
      ~ inline_external_calls p f ->
      violates_function p f "wf_inline_external_calls".

(** A function that violates a clause does not satisfy [wf_function]. *)

Lemma violates_function_field:
  forall p f c, violates_function p f c -> ~ wf_function p f.
Proof.
  intros p f c V WF.
  destruct V as [H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H]; apply H.
- exact (wf_source_form _ _ WF).
- exact (wf_field_resolves _ _ WF).
- exact (wf_addrof_full _ _ WF).
- exact (wf_assign_complete _ _ WF).
- exact (wf_pointer_arith_complete _ _ WF).
- exact (wf_sizeof_complete _ _ WF).
- exact (wf_call_ok _ _ WF).
- exact (wf_builtin_ok _ _ WF).
- exact (wf_params_storable _ _ WF).
- exact (wf_vars_complete _ _ WF).
- exact (wf_names_norepet _ _ WF).
- exact (wf_stack_bounded _ _ WF).
- exact (wf_returns _ _ WF).
- exact (wf_labels _ _ WF).
- exact (wf_jumps_enclosed _ _ WF).
- exact (wf_switch_keys_in_range _ _ WF).
- exact (wf_runtime_unreferenced _ _ WF).
- exact (wf_inline_external_calls _ _ WF).
Qed.

(** [violates p c] holds if [c] is the name of a clause of
  [SimplExprcomplete.wf_program] and the program [p] does not satisfy
  this clause, or if an internal function of [p] violates the clause
  of name [c]. *)

Inductive violates (p: program) : string -> Prop :=
  | viol_wt_program:
      ~ wt_program p ->
      violates p "wt_program"
  | viol_function: forall id f c,
      In (id, Gfun (Internal f)) p.(prog_defs) ->
      violates_function p f c ->
      violates p c
  | viol_externals_well_declared:
      ~ externals_well_declared p ->
      violates p "externals_well_declared"
  | viol_helpers_declared:
      ~ helpers_declared p ->
      violates p "helpers_declared"
  | viol_public_defined:
      ~ public_defined p ->
      violates p "public_defined"
  | viol_init_refs_ok:
      ~ init_refs_ok p ->
      violates p "init_refs_ok"
  | viol_defs_count_bounded:
      ~ defs_count_bounded p ->
      violates p "defs_count_bounded".

(** A program that violates a clause does not satisfy [wf_program]. *)

Lemma violates_not_wf:
  forall p c, violates p c -> ~ wf_program p.
Proof.
  intros p c V (WT & WF & EXT & HLP & PUB & INI & CNT).
  destruct V as [H | id f c IN V | H | H | H | H | H];
  try (apply H; assumption).
  exact (violates_function_field p f c V (WF id f IN)).
Qed.

(** * Traversals that return an error *)

(** If [check_all chk l] returns an error, [chk] returns this error on
  an element of [l]. *)

Lemma check_all_error:
  forall (A: Type) (chk: A -> res unit) (l: list A) (e: errmsg),
  check_all chk l = Error e -> exists a, In a l /\ chk a = Error e.
Proof.
  induction l as [ | a1 l ]; simpl; intros e H.
- discriminate.
- apply bind_error in H. destruct H as [H | [_ H]].
  + exists a1; auto.
  + destruct (IHl e H) as (a & IN & E). exists a; auto.
Qed.

(** An error of [in_function id r] is an error of [r], preceded by the
  name of the function [id].  An error of [in_clause c r] starts with
  the name [c]. *)

Lemma in_function_error:
  forall (id: ident) (r: res unit) (e: errmsg),
  in_function id r = Error e ->
  exists e',
     r = Error e'
  /\ e = MSG "In function " :: CTX id :: MSG ": " :: e'.
Proof.
  intros id r e H. destruct r as [ x | e' ]; simpl in H; inv H.
  exists e'; auto.
Qed.

Lemma in_clause_error:
  forall (A: Type) (c: string) (r: res A) (e: errmsg),
  in_clause c r = Error e -> starts c e.
Proof.
  intros A c r e H. destruct r as [ x | e' ]; simpl in H; inv H.
  simpl. auto.
Qed.

(** The tactic [Seq] decomposes the hypotheses that say that a sequence
  of checks returned an error: it leaves one goal per check of the
  sequence, with the hypothesis that this check returned the error. *)

Ltac Seq :=
  repeat match goal with
  | [ H: bind _ _ = Error _ |- _ ] =>
      apply bind_error in H; destruct H as [H | [_ H]];
      [ | cbv beta in H ]
  | [ H: OK _ = Error _ |- _ ] => discriminate H
  end.

(** If [check_expr_nodes chk a] returns an error, [chk] returns this
  error on a node of [a]: on an expression that satisfies every
  predicate that holds of all the nodes of [a]. *)

Section EXPR_NODES.

Variable chk: expr -> res unit.
Variable e: errmsg.

Lemma check_expr_nodes_error:
  forall a, check_expr_nodes chk a = Error e ->
  exists a', chk a' = Error e
          /\ (forall P: expr -> Prop, expr_nodes P a -> P a')
with check_exprlist_nodes_error:
  forall rl, check_exprlist_nodes chk rl = Error e ->
  exists a', chk a' = Error e
          /\ (forall P: expr -> Prop, exprlist_nodes P rl -> P a').
Proof.
- destruct a; simpl; intros H; Seq;
  match goal with
  | [ H: chk ?a = Error e |- _ ] =>
      exists a; split; [ exact H | intros P N; simpl in N; tauto ]
  | [ H: check_expr_nodes chk ?r = Error e |- _ ] =>
      destruct (check_expr_nodes_error r H) as (a' & A & B);
      exists a'; split; [ exact A | intros P N; apply B; simpl in N; tauto ]
  | [ H: check_exprlist_nodes chk ?rl = Error e |- _ ] =>
      destruct (check_exprlist_nodes_error rl H) as (a' & A & B);
      exists a'; split; [ exact A | intros P N; apply B; simpl in N; tauto ]
  end.
- destruct rl as [ | r1 rl ]; simpl; intros H; Seq.
  + destruct (check_expr_nodes_error r1 H) as (a' & A & B).
    exists a'; split; [ exact A | intros P N; apply B; tauto ].
  + destruct (check_exprlist_nodes_error rl H) as (a' & A & B).
    exists a'; split; [ exact A | intros P N; apply B; tauto ].
Qed.

End EXPR_NODES.

(** If [check_stmt_exprs chk s] returns an error, [chk] returns this
  error on an expression of [s]: on an expression that satisfies
  every predicate that holds of all the expressions of [s]. *)

Section STMT_EXPRS.

Variable chk: expr -> res unit.
Variable e: errmsg.

Lemma check_stmt_exprs_error:
  forall s, check_stmt_exprs chk s = Error e ->
  exists r, chk r = Error e
         /\ (forall P: expr -> Prop, stmt_exprs P s -> P r)
with check_lblstmts_exprs_error:
  forall ls, check_lblstmts_exprs chk ls = Error e ->
  exists r, chk r = Error e
         /\ (forall P: expr -> Prop, lblstmts_exprs P ls -> P r).
Proof.
- destruct s; simpl; intros H;
  try (destruct o; [ | discriminate H ]);
  Seq;
  match goal with
  | [ H: chk ?r = Error e |- _ ] =>
      exists r; split; [ exact H | intros P N; simpl in N; tauto ]
  | [ H: check_stmt_exprs chk ?s1 = Error e |- _ ] =>
      destruct (check_stmt_exprs_error s1 H) as (r' & A & B);
      exists r'; split; [ exact A | intros P N; apply B; simpl in N; tauto ]
  | [ H: check_lblstmts_exprs chk ?ls = Error e |- _ ] =>
      destruct (check_lblstmts_exprs_error ls H) as (r' & A & B);
      exists r'; split; [ exact A | intros P N; apply B; simpl in N; tauto ]
  end.
- destruct ls as [ | c s ls ]; simpl; intros H; Seq.
  + destruct (check_stmt_exprs_error s H) as (r' & A & B).
    exists r'; split; [ exact A | intros P N; apply B; tauto ].
  + destruct (check_lblstmts_exprs_error ls H) as (r' & A & B).
    exists r'; split; [ exact A | intros P N; apply B; tauto ].
Qed.

End STMT_EXPRS.

(** If the traversal of the body of [f] returns an error, [chk]
  returns this error on a node of an expression of the body. *)

Lemma check_body_nodes_error:
  forall (chk: expr -> res unit) (e: errmsg) (f: function),
  check_stmt_exprs (check_expr_nodes chk) f.(fn_body) = Error e ->
  exists a, chk a = Error e
         /\ (forall P: expr -> Prop, body_nodes P f -> P a).
Proof.
  intros chk e f H.
  destruct (check_stmt_exprs_error _ _ _ H) as (r & A & B).
  destruct (check_expr_nodes_error _ _ _ A) as (a & C & D).
  exists a; split. exact C.
  intros P N. apply D. exact (B (expr_nodes P) N).
Qed.

(** * The message of each check starts with the name of its clause *)

(** The tactic [Starts] proves that a message given in full starts with
  a name. *)

Ltac Starts :=
  cbv [starts msg]; first [ left; reflexivity | right; reflexivity ].

(** The tactic [Leaf H] applies to a hypothesis [H] that says that a
  check returned the error [e], for a check that is a case analysis:
  it performs the case analysis, and in the cases that return an
  error it proves that the message starts with the name. *)

Ltac Leaf H :=
  repeat match type of H with
  | Error _ = Error _ => fail 1
  | OK _ = Error _ => discriminate H
  | context [match ?t with _ => _ end] => destruct t; try discriminate H
  end;
  inv H; Starts.

(** The checks on a node of an expression. *)

Lemma check_source_form_starts:
  forall a e, check_source_form a = Error e -> starts "wf_source_form" e.
Proof.
  intros a e H. unfold check_source_form in H. Leaf H.
Qed.

Lemma check_field_resolves_starts:
  forall ce a e,
  check_field_resolves ce a = Error e -> starts "wf_field_resolves" e.
Proof.
  intros ce a e H. unfold check_field_resolves in H. Leaf H.
Qed.

Lemma check_addrof_full_starts:
  forall ce a e,
  check_addrof_full ce a = Error e -> starts "wf_addrof_full" e.
Proof.
  intros ce a e H. unfold check_addrof_full in H. Leaf H.
Qed.

Lemma check_assign_complete_starts:
  forall ce a e,
  check_assign_complete ce a = Error e -> starts "wf_assign_complete" e.
Proof.
  intros ce a e H. unfold check_assign_complete in H. Leaf H.
Qed.

Lemma check_pointer_arith_complete_starts:
  forall ce a e,
  check_pointer_arith_complete ce a = Error e ->
  starts "wf_pointer_arith_complete" e.
Proof.
  intros ce a e H. unfold check_pointer_arith_complete in H. Leaf H.
Qed.

Lemma check_sizeof_complete_starts:
  forall ce a e,
  check_sizeof_complete ce a = Error e -> starts "wf_sizeof_complete" e.
Proof.
  intros ce a e H. unfold check_sizeof_complete in H. Leaf H.
Qed.

Lemma check_call_ok_starts:
  forall a e, check_call_ok a = Error e -> starts "wf_call_ok" e.
Proof.
  intros a e H. unfold check_call_ok in H. Leaf H.
Qed.

Lemma check_builtin_ok_starts:
  forall a e, check_builtin_ok a = Error e -> starts "wf_builtin_ok" e.
Proof.
  intros a e H. unfold check_builtin_ok in H. Leaf H.
Qed.

Lemma check_evar_not_runtime_starts:
  forall dm ls a e,
  check_evar_not_runtime dm ls a = Error e ->
  starts "wf_runtime_unreferenced" e.
Proof.
  intros dm ls a e H. unfold check_evar_not_runtime in H. Leaf H.
Qed.

(** The check of the calls to the external functions that the compiler
  inlines. *)

Lemma check_inline_calls_expr_starts:
  forall dm ls a e,
  check_inline_calls_expr dm ls a = Error e ->
  starts "wf_inline_external_calls" e
with check_inline_calls_exprlist_starts:
  forall dm ls rl e,
  check_inline_calls_exprlist dm ls rl = Error e ->
  starts "wf_inline_external_calls" e.
Proof.
- intros dm ls a e.
  destruct a as [ v ty | x ty | l fld ty | l ty | r ty | l ty | op r ty
                | op r1 r2 ty | r ty | r1 r2 ty | r1 r2 ty | r1 r2 r3 ty
                | ty' ty | ty' ty | l r ty | op l r tyres ty | id l ty
                | r1 r2 ty | r1 rargs ty | ef tyargs rargs ty | b ofs bf ty
                | r tycast ty ];
  try (simpl; intros H; Seq; eauto; fail).
  + (* Evar *)
    simpl; intros H. Leaf H.
  + (* Ecall *)
    intros H. destruct (is_callee_var r1) eqn:V.
    * destruct r1; try discriminate. destruct r1; try discriminate.
      simpl in H. Seq; eauto. Leaf H.
    * rewrite check_inline_calls_expr_call_other in H by assumption.
      Seq; eauto.
- intros dm ls rl e. destruct rl as [ | r1 rl ]; simpl; intros H; Seq; eauto.
Qed.

(** The checks on the parameters and the local variables of a
  function. *)

Lemma check_params_storable_starts:
  forall ce f e,
  check_params_storable ce f = Error e -> starts "wf_params_storable" e.
Proof.
  intros ce f e H. unfold check_params_storable in H.
  apply check_all_error in H. destruct H as (v & IN & H). Leaf H.
Qed.

Lemma check_vars_complete_starts:
  forall ce f e,
  check_vars_complete ce f = Error e -> starts "wf_vars_complete" e.
Proof.
  intros ce f e H. unfold check_vars_complete in H.
  apply check_all_error in H. destruct H as (v & IN & H). Leaf H.
Qed.

Lemma check_names_norepet_starts:
  forall f e, check_names_norepet f = Error e -> starts "wf_names_norepet" e.
Proof.
  intros f e H. unfold check_names_norepet in H.
  destruct (in_clause "wf_names_norepet"
              (add_norepet (PTree.empty unit) (locals f)))
    as [ s | e' ] eqn:C; simpl in H; inv H.
  eapply in_clause_error; eauto.
Qed.

Lemma check_stack_bounded_starts:
  forall ce f e,
  check_stack_bounded ce f = Error e -> starts "wf_stack_bounded" e.
Proof.
  intros ce f e H. unfold check_stack_bounded in H. Leaf H.
Qed.

(** The checks on the body of a function as a statement. *)

Lemma check_returns_wf_starts:
  forall f e, check_returns_wf f = Error e -> starts "wf_returns" e.
Proof.
  intros f e H. unfold check_returns_wf in H. Leaf H.
Qed.

Lemma check_labels_wf_starts:
  forall f e, check_labels_wf f = Error e -> starts "wf_labels" e.
Proof.
  intros f e H. unfold check_labels_wf in H.
  destruct (in_clause "wf_labels"
              (add_norepet (PTree.empty unit) (labels_of (fn_body f))))
    as [ s | e' ] eqn:C; simpl in H.
- apply check_all_error in H. destruct H as (lbl & IN & H). Leaf H.
- inv H. eapply in_clause_error; eauto.
Qed.

Lemma check_jumps_enclosed_starts:
  forall f e, check_jumps_enclosed f = Error e -> starts "wf_jumps_enclosed" e.
Proof.
  intros f e H. unfold check_jumps_enclosed in H. Leaf H.
Qed.

Lemma check_switch_keys_in_range_starts:
  forall f e,
  check_switch_keys_in_range f = Error e ->
  starts "wf_switch_keys_in_range" e.
Proof.
  intros f e H. unfold check_switch_keys_in_range in H. Leaf H.
Qed.

(** The check of the typing.  Its message starts with the name
  [wt_program] for an external function, and with the name of the
  function followed by [wt_program] for an internal function. *)

Lemma check_wt_program_names:
  forall (p: program) e, check_wt_program p = Error e -> names "wt_program" e.
Proof.
  intros p e H. unfold check_wt_program in H. cbv zeta in H.
  apply check_all_error in H. destruct H as ([id [fd | v]] & IN & H);
  [ | discriminate H ].
  destruct fd as [ f | ef targs tres cc ]; simpl in H.
- apply in_function_error in H. destruct H as (e' & H & E). subst e.
  right. exists id, e'; split; auto. eapply in_clause_error; eauto.
- left. Leaf H.
Qed.

(** The checks on the global definitions of a program. *)

Lemma check_externals_well_declared_starts:
  forall (p: program) e,
  check_externals_well_declared p = Error e ->
  starts "externals_well_declared" e.
Proof.
  intros p e H. unfold check_externals_well_declared in H.
  apply check_all_error in H. destruct H as ([id g] & IN & H). Leaf H.
Qed.

Lemma check_helpers_declared_starts:
  forall dm e,
  check_helpers_declared dm = Error e -> starts "helpers_declared" e.
Proof.
  intros dm e H. unfold check_helpers_declared in H. cbv zeta in H.
  apply check_all_error in H. destruct H as (h & IN & H). Leaf H.
Qed.

Lemma check_public_defined_starts:
  forall (p: program) dm e,
  check_public_defined p dm = Error e -> starts "public_defined" e.
Proof.
  intros p dm e H. unfold check_public_defined in H.
  apply check_all_error in H. destruct H as (x & IN & H). Leaf H.
Qed.

Lemma check_init_refs_ok_starts:
  forall (p: program) dm e,
  check_init_refs_ok p dm = Error e -> starts "init_refs_ok" e.
Proof.
  intros p dm e H. unfold check_init_refs_ok in H.
  apply check_all_error in H. destruct H as ([id g] & IN & H).
  destruct g as [ fd | v ]; [ discriminate H | ].
  apply check_all_error in H. destruct H as (i & IN' & H). Leaf H.
Qed.

Lemma check_defs_count_bounded_starts:
  forall (p: program) e,
  check_defs_count_bounded p = Error e -> starts "defs_count_bounded" e.
Proof.
  intros p e H. unfold check_defs_count_bounded in H. Leaf H.
Qed.

(** * The clause that the message names *)

(** If [check_node] returns an error on a node of the body of [f], the
  message starts with the name of a clause that [f] violates. *)

Lemma check_node_named:
  forall (p: program) (f: function) (a: expr) (e: errmsg),
  check_node p.(prog_comp_env) (prog_defmap p) (local_set f) a = Error e ->
  (forall P: expr -> Prop, body_nodes P f -> P a) ->
  exists c, starts c e /\ violates_function p f c.
Proof.
  intros p f a e H NODE.
  destruct (check_node_error p f a e H)
    as [ [E V] | [ [E V] | [ [E V] | [ [E V] | [ [E V] | [ [E V] | [ [E V]
       | [ [E V] | [E V] ] ] ] ] ] ] ] ].
- exists "wf_source_form"; split.
  eapply check_source_form_starts; eauto.
  apply viol_source_form. intros B. exact (V (NODE _ B)).
- exists "wf_field_resolves"; split.
  eapply check_field_resolves_starts; eauto.
  apply viol_field_resolves. intros B. exact (V (NODE _ B)).
- exists "wf_addrof_full"; split.
  eapply check_addrof_full_starts; eauto.
  apply viol_addrof_full. intros B. exact (V (NODE _ B)).
- exists "wf_assign_complete"; split.
  eapply check_assign_complete_starts; eauto.
  apply viol_assign_complete. intros B. exact (V (NODE _ B)).
- exists "wf_pointer_arith_complete"; split.
  eapply check_pointer_arith_complete_starts; eauto.
  apply viol_pointer_arith_complete. intros B. exact (V (NODE _ B)).
- exists "wf_sizeof_complete"; split.
  eapply check_sizeof_complete_starts; eauto.
  apply viol_sizeof_complete. intros B. exact (V (NODE _ B)).
- exists "wf_call_ok"; split.
  eapply check_call_ok_starts; eauto.
  apply viol_call_ok. intros B. exact (V (NODE _ B)).
- exists "wf_builtin_ok"; split.
  eapply check_builtin_ok_starts; eauto.
  apply viol_builtin_ok. intros B. exact (V (NODE _ B)).
- exists "wf_runtime_unreferenced"; split.
  eapply check_evar_not_runtime_starts; eauto.
  apply viol_runtime_unreferenced. intros B. exact (V (NODE _ B)).
Qed.

(** If [check_function] returns an error on [f], the message starts
  with the name of a clause that [f] violates. *)

Lemma check_function_named:
  forall (p: program) (f: function) (e: errmsg),
  check_function p.(prog_comp_env) (prog_defmap p) f = Error e ->
  exists c, starts c e /\ violates_function p f c.
Proof.
  intros p f e H.
  destruct (check_function_error p f e H)
    as [ [E V] | [ [E V] | [ [E V] | [ [E V] | [ [E V] | [ [E V] | [ [E V]
       | [ [E V] | [ [E V] | [E V] ] ] ] ] ] ] ] ] ].
- exists "wf_params_storable"; split.
  eapply check_params_storable_starts; eauto.
  apply viol_params_storable; auto.
- exists "wf_vars_complete"; split.
  eapply check_vars_complete_starts; eauto.
  apply viol_vars_complete; auto.
- exists "wf_names_norepet"; split.
  eapply check_names_norepet_starts; eauto.
  apply viol_names_norepet; auto.
- exists "wf_stack_bounded"; split.
  eapply check_stack_bounded_starts; eauto.
  apply viol_stack_bounded; auto.
- destruct (check_body_nodes_error _ _ _ E) as (a & C & NODE).
  eapply check_node_named; eauto.
- exists "wf_inline_external_calls"; split.
  + destruct (check_stmt_exprs_error _ _ _ E) as (r & C & _).
    eapply check_inline_calls_expr_starts; eauto.
  + apply viol_inline_external_calls; auto.
- exists "wf_returns"; split.
  eapply check_returns_wf_starts; eauto.
  apply viol_returns; auto.
- exists "wf_labels"; split.
  eapply check_labels_wf_starts; eauto.
  apply viol_labels; auto.
- exists "wf_jumps_enclosed"; split.
  eapply check_jumps_enclosed_starts; eauto.
  apply viol_jumps_enclosed; auto.
- exists "wf_switch_keys_in_range"; split.
  eapply check_switch_keys_in_range_starts; eauto.
  apply viol_switch_keys_in_range; auto.
Qed.

(** If [check_functions] returns an error, the message names an
  internal function of the program and starts, after this name, with
  the name of a clause that this function violates. *)

Theorem check_functions_names_function:
  forall (p: program) (e: errmsg),
  check_functions p (prog_defmap p) = Error e ->
  exists id f e' c,
     In (id, Gfun (Internal f)) p.(prog_defs)
  /\ e = MSG "In function " :: CTX id :: MSG ": " :: e'
  /\ starts c e'
  /\ violates_function p f c.
Proof.
  intros p e H. unfold check_functions in H.
  apply check_all_error in H. destruct H as ([id g] & IN & H).
  destruct g as [ [ f | ef targs tres cc ] | v ]; try discriminate H.
  apply in_function_error in H. destruct H as (e' & H & E).
  destruct (check_function_named p f e' H) as (c & S & V).
  exists id, f, e', c; auto.
Qed.

(** The message of [check_functions] therefore names a clause that the
  program violates. *)

Lemma check_functions_named:
  forall (p: program) (e: errmsg),
  check_functions p (prog_defmap p) = Error e ->
  exists c, names c e /\ violates p c.
Proof.
  intros p e H.
  destruct (check_functions_names_function p e H)
    as (id & f & e' & c & IN & E & S & V).
  exists c; split.
- right. exists id, e'; auto.
- eapply viol_function; eauto.
Qed.

(** When [check_program] returns an error, the message names a clause
  that the program violates. *)

Theorem check_program_names_violated_clause:
  forall (p: program) (e: errmsg),
  check_program p = Error e ->
  exists c, names c e /\ violates p c.
Proof.
  intros p e H.
  destruct (check_program_error p e H)
    as [ [E V] | [ [E V] | [ [E V] | [ [E V] | [ [E V] | [ [E V]
       | [E V] ] ] ] ] ] ].
- apply check_functions_named; auto.
- exists "wt_program"; split.
  apply check_wt_program_names with p; auto.
  apply viol_wt_program; auto.
- exists "externals_well_declared"; split.
  left. eapply check_externals_well_declared_starts; eauto.
  apply viol_externals_well_declared; auto.
- exists "helpers_declared"; split.
  left. eapply check_helpers_declared_starts; eauto.
  apply viol_helpers_declared; auto.
- exists "public_defined"; split.
  left. eapply check_public_defined_starts; eauto.
  apply viol_public_defined; auto.
- exists "init_refs_ok"; split.
  left. eapply check_init_refs_ok_starts; eauto.
  apply viol_init_refs_ok; auto.
- exists "defs_count_bounded"; split.
  left. eapply check_defs_count_bounded_starts; eauto.
  apply viol_defs_count_bounded; auto.
Qed.
