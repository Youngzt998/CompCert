(** Completeness of the pass [SimplLocals]: the control flow of the
  function that [transf_function] returns.

  [simpl_stmt] keeps the structure of a statement, its labels, its
  [Sgoto] statements and the keys of its switches; the statements that
  replace an assignment and the statements added at function entry are
  sequences of [Sset], [Sassign] and [Sbuiltin].  The output therefore
  has well-placed exits, well-formed labels and in-range switch keys
  when the input has them. *)

Require Import Coqlib Errors Maps Integers AST Linking.
Require Import Ctypes Cop Clight.
Require Import Completeness Cshmgencomplete SimplLocalscomplete.
Require Import SimplLocals SimplLocalsproof.
Require Import SimplLocalscomplete_support.

(** [control_same s s']: the statement [s'] has the exits, the labels,
  the [Sgoto] statements and the switch keys of the statement [s]. *)

Definition control_same (s s': statement) : Prop :=
     (forall brk cnt, exits_ok brk cnt s -> exits_ok brk cnt s')
  /\ labels_of s' = labels_of s
  /\ gotos_of s' = gotos_of s
  /\ (switch_keys_in_range s -> switch_keys_in_range s').

Definition control_same_ls (ls ls': labeled_statements) : Prop :=
     (forall brk cnt, exits_ok_ls brk cnt ls -> exits_ok_ls brk cnt ls')
  /\ labels_of_ls ls' = labels_of_ls ls
  /\ gotos_of_ls ls' = gotos_of_ls ls
  /\ (forall m, keys_in_range m ls -> keys_in_range m ls')
  /\ (switch_keys_in_range_ls ls -> switch_keys_in_range_ls ls').

Lemma simpl_stmt_control:
  forall cenv,
     (forall s s', simpl_stmt_spec cenv s s' -> control_same s s')
  /\ (forall ls ls', simpl_lblstmt_spec cenv ls ls' -> control_same_ls ls ls').
Proof.
  intros cenv. unfold control_same, control_same_ls.
  apply simpl_stmt_lblstmt_spec_ind.
  - (* Sskip *)
    simpl; auto.
  - (* Sassign to a lifted variable *)
    intros id ty a M. unfold Sset_debug, Sdebug_temp.
    destruct (Compopts.debug tt); simpl; auto.
  - (* Sassign *)
    intros; simpl; auto.
  - (* Sset *)
    intros; simpl; auto.
  - (* Scall *)
    intros; simpl; auto.
  - (* Sbuiltin *)
    intros; simpl; auto.
  - (* Ssequence *)
    intros s1 s2 s1' s2' S1 (A1 & B1 & C1 & D1) S2 (A2 & B2 & C2 & D2). simpl.
    rewrite B1, B2, C1, C2. intuition auto.
  - (* Sifthenelse *)
    intros a s1 s2 s1' s2' S1 (A1 & B1 & C1 & D1) S2 (A2 & B2 & C2 & D2). simpl.
    rewrite B1, B2, C1, C2. intuition auto.
  - (* Sloop *)
    intros s1 s2 s1' s2' S1 (A1 & B1 & C1 & D1) S2 (A2 & B2 & C2 & D2). simpl.
    rewrite B1, B2, C1, C2. intuition auto.
  - (* Sbreak *)
    simpl; auto.
  - (* Scontinue *)
    simpl; auto.
  - (* Sreturn *)
    intros; simpl; auto.
  - (* Sswitch *)
    intros a ls ls' S (A & B & C & D & E). simpl.
    rewrite typeof_simpl_expr. intuition auto.
  - (* Slabel *)
    intros lbl s s' S (A & B & C & D). simpl.
    rewrite B, C. intuition auto.
  - (* Sgoto *)
    intros; simpl; auto.
  - (* LSnil *)
    simpl; auto.
  - (* LScons *)
    intros c s s' ls ls' S1 (A1 & B1 & C1 & D1) S2 (A2 & B2 & C2 & D2 & E2). simpl.
    rewrite B1, B2, C1, C2.
    split. intuition auto.
    split. auto.
    split. auto.
    split. intros m. destruct c; simpl; intuition auto.
    intuition auto.
Qed.

(** The statements added at function entry keep the exits, the labels,
  the [Sgoto] statements and the switch keys of the statement that
  they precede. *)

Lemma entry_code_control:
  forall cenv params vars s,
  control_same s (add_debug_params params (store_params cenv params (add_debug_vars vars s))).
Proof.
  intros cenv params vars s.
  apply (entry_code_ind (control_same s)); unfold control_same.
  - intros id ty s1 IN (A & B & C & D). unfold Sdebug_temp. simpl. intuition auto.
  - intros id ty s1 IN M (A & B & C & D). simpl. intuition auto.
  - intros id ty s1 IN (A & B & C & D). unfold Sdebug_var. simpl. intuition auto.
  - intuition auto.
Qed.

(** The clauses on the control flow. *)

Theorem transf_function_control:
  forall f tf,
  transf_function f = OK tf ->
  exits_ok false false (fn_body f) ->
  labels_wf f ->
  switch_keys_in_range (fn_body f) ->
  exits_ok false false (fn_body tf) /\ labels_wf tf /\ switch_keys_in_range (fn_body tf).
Proof.
  intros f tf TF EX [LN LI] SW.
  destruct (transf_function_shape _ _ TF) as (body' & SB & DISJ & EQ).
  destruct (proj1 (simpl_stmt_control (cenv_for f)) _ _ (simpl_stmt_spec_of _ _ _ SB))
    as (A1 & B1 & C1 & D1).
  destruct (entry_code_control (cenv_for f) (fn_params f)
              (remove_lifted (cenv_for f) (fn_params f ++ fn_vars f)) body')
    as (A2 & B2 & C2 & D2).
  unfold labels_wf. subst tf; simpl.
  rewrite B2, C2, B1, C1. auto.
Qed.
