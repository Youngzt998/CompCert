(** Completeness of the pass [Selection]: shared definitions and lemmas.

  The file defines the invariant that the completeness proof carries
  through the functions of the pass, with its introduction and
  inversion lemmas, and proves the parts of the proof that do not
  depend on the selection of operators: the success of the type
  inference of [Cminortyping] on a typable function, the lookup of the
  runtime helper functions, the actions of a validated decision tree,
  and the clauses on the global definitions of the translated
  program. *)

Require Import Coqlib Maps Errors AST Linking Integers Builtins Op.
Require Import Cminor CminorSel Cminortyping Switch.
Require Import SelectOp SplitLong SelectLong SelectDiv Selection.
Require Import SplitLongproof SelectSwitchproof Selectionproof.
Require Import Completeness Asmgencomplete Selectioncomplete RTLgencomplete.

Local Open Scope cminorsel_scope.

(** * Facts about the x86-64 target *)

Lemma ptr64_true: Archi.ptr64 = true.
Proof. reflexivity. Qed.

Lemma proj_inj_type: forall t, proj_xtype (inj_type t) = t.
Proof. destruct t; reflexivity. Qed.

Lemma select_supported_cases:
  forall ty, select_supported ty = true -> ty = Tint \/ ty = Tlong.
Proof. destruct ty; simpl; intros; try discriminate; auto. Qed.

Lemma select_condition_supported:
  forall c, sel_condition_supported (if select_swap c then negate_condition c else c).
Proof. destruct c; simpl; auto; destruct c; simpl; auto. Qed.

Lemma type_negate_condition:
  forall c, type_of_condition (negate_condition c) = type_of_condition c.
Proof. destruct c; reflexivity. Qed.

Lemma offset_addressing_total_type:
  forall ty addr d,
  type_of_addressing_gen ty (offset_addressing_total addr d) = type_of_addressing_gen ty addr.
Proof. destruct addr; reflexivity. Qed.

Lemma offset_addressing_total_globals:
  forall addr d,
  globals_addressing (offset_addressing_total addr d) = globals_addressing addr.
Proof. destruct addr; reflexivity. Qed.

Lemma offset_addressing_total_wf:
  forall addr d,
  wf_operation (Olea addr) -> wf_operation (Olea (offset_addressing_total addr d)).
Proof. destruct addr; simpl; auto. Qed.

Lemma list_length_z_nat:
  forall (A: Type) (l: list A), list_length_z l = Z.of_nat (length l).
Proof.
  induction l; simpl. reflexivity. rewrite list_length_z_cons. lia.
Qed.

(** * The clauses of the output predicate, stated over the source function *)

(** The clauses [RTLgencomplete.expr_ok] and [RTLgencomplete.stmt_ok]
  on the body of the output, stated over the Cminor function [f] that
  is translated, so that they can be stated before the output function
  exists. *)

Definition expr_ok' (f: Cminor.function) (a: expr) : Prop :=
  match a with
  | Evar id => In id f.(Cminor.fn_params) \/ In id f.(Cminor.fn_vars)
  | Eop op _ => wf_operation op
  | Eload chunk _ _ => wf_chunk chunk
  | _ => True
  end.

Definition stmt_ok' (f: Cminor.function) (k: nat) (s: stmt) : Prop :=
  match s with
  | Sassign id _ | Scall (Some id) _ _ _ | Sbuiltin (BR id) _ _ =>
      In id f.(Cminor.fn_params) \/ In id f.(Cminor.fn_vars)
  | Sbuiltin (BR_splitlong _ _) _ _ => False
  | Sstore chunk _ _ _ => wf_chunk chunk
  | Sexit n => (n < k)%nat
  | Sreturn (Some _) => f.(Cminor.fn_sig).(sig_res) <> Xvoid
  | Sgoto lbl => In lbl (Selectioncomplete.labels_of f.(Cminor.fn_body))
  | _ => True
  end.

(** The runtime helper function that an [Eexternal] names is declared
  in the source program [p] with the signature of the call. *)

Definition ext_ok (p: Cminor.program) (a: expr) : Prop :=
  match a with
  | Eexternal id sg _ => exists name, helper_declared p id name sg
  | _ => True
  end.

(** The function that a call by name names is a usable global of [p]. *)

Definition calls_ok (p: Cminor.program) (k: nat) (s: stmt) : Prop :=
  match s with
  | Scall _ _ (inr id) _ | Stailcall _ (inr id) _ => global_usable p id
  | _ => True
  end.

Definition expr_clause (p: Cminor.program) (f: Cminor.function) (a: expr) : Prop :=
  expr_ok' f a /\ ext_ok p a.

Definition stmt_clause (p: Cminor.program) (f: Cminor.function) (k: nat) (s: stmt) : Prop :=
  stmt_ok' f k s /\ calls_ok p k s.

Definition globals_usable_list (p: Cminor.program) (l: list ident) : Prop :=
  forall id, In id l -> global_usable p id.

(** * The invariant *)

(** [good_expr p env f le a t]: the CminorSel expression [a], built for
  the function [f] of the program [p], has the type [t] when the
  variables have the types [env] and the enclosing let-bound values the
  types [le]; every node of [a] satisfies the clauses above; and every
  global identifier that [a] names is usable in [p].  The other
  predicates say the same of an expression list, of a conditional
  expression, of an argument of a builtin and of a statement that [k]
  blocks enclose. *)

Definition good_expr (p: Cminor.program) (env: ident -> typ) (f: Cminor.function)
                     (le: list typ) (a: expr) (t: typ) : Prop :=
  RTLgencomplete.wt_expr env le a t
  /\ all_expr (expr_clause p f) a
  /\ globals_usable_list p (globals_expr a).

Definition good_exprlist (p: Cminor.program) (env: ident -> typ) (f: Cminor.function)
                         (le: list typ) (al: exprlist) (tl: list typ) : Prop :=
  RTLgencomplete.wt_exprlist env le al tl
  /\ all_exprlist (expr_clause p f) al
  /\ globals_usable_list p (globals_exprlist al).

Definition good_condexpr (p: Cminor.program) (env: ident -> typ) (f: Cminor.function)
                         (le: list typ) (c: condexpr) : Prop :=
  RTLgencomplete.wt_condexpr env le c
  /\ all_condexpr (expr_clause p f) c
  /\ globals_usable_list p (globals_condexpr c).

Definition good_builtin_arg (p: Cminor.program) (env: ident -> typ) (f: Cminor.function)
                            (ba: AST.builtin_arg expr) (t: typ) : Prop :=
  RTLgencomplete.wt_builtin_arg env ba t
  /\ Forall (all_expr (expr_clause p f)) (params_of_builtin_arg ba)
  /\ globals_usable_list p (globals_of_builtin_arg ba)
  /\ globals_usable_list p (flat_map globals_expr (params_of_builtin_arg ba)).

Definition good_stmt (p: Cminor.program) (env: ident -> typ) (f: Cminor.function)
                     (k: nat) (s: stmt) : Prop :=
  RTLgencomplete.wt_stmt env f.(Cminor.fn_sig).(sig_res) s
  /\ all_stmt (expr_clause p f) exit_ok (stmt_clause p f) k s
  /\ globals_usable_list p (globals_stmt s).

(** The clauses of [Selectioncomplete.wf_function] on a subexpression
  and on a substatement of the body of [f] that [d] blocks enclose. *)

Definition sub_expr_wf (p: Cminor.program) (f: Cminor.function) (a: Cminor.expr) : Prop :=
  expr_nodes (var_declared f) a
  /\ expr_nodes load_chunk_ok a
  /\ expr_nodes (symbol_usable p) a.

Definition sub_stmt_wf (p: Cminor.program) (f: Cminor.function) (d: nat) (s: Cminor.stmt) : Prop :=
  stmt_exprs (expr_nodes (var_declared f)) s
  /\ stmt_nodes (dest_declared f) s
  /\ exits_bounded d s
  /\ (f.(Cminor.fn_sig).(sig_res) = Xvoid -> no_return_value s)
  /\ incl (gotos_of s) (Selectioncomplete.labels_of f.(Cminor.fn_body))
  /\ switch_keys_in_range s
  /\ chunks_wf s
  /\ tailcalls_possible s
  /\ globals_usable p s
  /\ inline_external_calls p s.

(** What the clauses on the translated program need of a translated
  function, stated over the source program. *)

Definition function_refs_ok (p: Cminor.program) (tf: CminorSel.function) : Prop :=
  globals_usable_list p (globals_stmt tf.(CminorSel.fn_body))
  /\ all_stmt (ext_ok p) (fun _ _ => True) (calls_ok p) O tf.(CminorSel.fn_body).

(** What the translation of statements needs of the functions that do
  not depend on a Cminor operator: the addressing modes of loads and
  stores, the two conversions of conditions, the conditional move, the
  arguments of builtins and the known builtins. *)

Definition misc_good (p: Cminor.program) (env: ident -> typ) (f: Cminor.function) : Prop :=
  forall le,
     (forall chunk a,
        good_expr p env f le a Tptr ->
        good_exprlist p env f le (snd (addressing chunk a))
                      (type_of_addressing (fst (addressing chunk a)))
        /\ globals_usable_list p (globals_addressing (fst (addressing chunk a))))
  /\ (forall a,
        good_expr p env f le a Tint ->
        good_condexpr p env f le (condexpr_of_expr a))
  /\ (forall a,
        good_expr p env f le a Tint ->
        good_exprlist p env f le (snd (condition_of_expr a))
                      (type_of_condition (fst (condition_of_expr a))))
  /\ (forall ty cond args a1 a2,
        select_supported ty = true ->
        good_exprlist p env f le args (type_of_condition cond) ->
        good_expr p env f le a1 ty -> good_expr p env f le a2 ty ->
        good_expr p env f le (select ty cond args a1 a2) ty)
  /\ (forall a t,
        good_expr p env f nil a t ->
        good_builtin_arg p env f (builtin_arg a) t)
  /\ (forall bf al a,
        good_exprlist p env f le al (proj_sig_args (builtin_function_sig bf)) ->
        sel_known_builtin bf al = Some a ->
        good_expr p env f le a (proj_sig_res (builtin_function_sig bf))).

(** What the translation of statements needs of the translation of a
  switch: the statement built from a tree that [sel_switch_tree]
  returns is good when the default exit and the exits of the cases
  are below the number [k] of enclosing blocks. *)

Definition switch_good (p: Cminor.program) (env: ident -> typ) (f: Cminor.function) : Prop :=
  forall (k: nat) a dfl cases t,
  (dfl < k)%nat ->
  (forall key act, In (key, act) cases -> (act < k)%nat) ->
     (good_expr p env f nil a Tint ->
      sel_switch_tree Int.modulus dfl cases = Some t ->
      good_stmt p env f k (Sswitch (XElet a (sel_switch_int O t))))
  /\ (good_expr p env f nil a Tlong ->
      sel_switch_tree Int64.modulus dfl cases = Some t ->
      good_stmt p env f k (Sswitch (XElet a (sel_switch_long O t)))).

(** * Lists of usable identifiers *)

Lemma gul_nil: forall p, globals_usable_list p nil.
Proof. red; simpl; intros; contradiction. Qed.

Lemma gul_app:
  forall p l1 l2,
  globals_usable_list p l1 -> globals_usable_list p l2 ->
  globals_usable_list p (l1 ++ l2).
Proof.
  unfold globals_usable_list; intros. apply in_app_or in H1. destruct H1; auto.
Qed.

Lemma gul_app_inv:
  forall p l1 l2,
  globals_usable_list p (l1 ++ l2) ->
  globals_usable_list p l1 /\ globals_usable_list p l2.
Proof.
  unfold globals_usable_list; intros; split; intros; apply H; apply in_or_app; auto.
Qed.

Lemma gul_cons:
  forall p id l,
  global_usable p id -> globals_usable_list p l -> globals_usable_list p (id :: l).
Proof.
  unfold globals_usable_list; intros. destruct H1; subst; auto.
Qed.

Global Hint Resolve gul_nil gul_app gul_cons: good.

(** * Monotonicity of the traversals of [RTLgencomplete] *)

Scheme expr_ind3 := Induction for expr Sort Prop
  with exprlist_ind3 := Induction for exprlist Sort Prop
  with condexpr_ind3 := Induction for condexpr Sort Prop.
Combined Scheme expr_exprlist_condexpr_ind from expr_ind3, exprlist_ind3, condexpr_ind3.

Lemma all_expr_mono_gen:
  forall (Q Q': expr -> Prop), (forall a, Q a -> Q' a) ->
     (forall a, all_expr Q a -> all_expr Q' a)
  /\ (forall al, all_exprlist Q al -> all_exprlist Q' al)
  /\ (forall c, all_condexpr Q c -> all_condexpr Q' c).
Proof.
  intros Q Q' QQ. apply expr_exprlist_condexpr_ind; simpl; intros; intuition auto.
Qed.

Lemma all_expr_mono:
  forall (Q Q': expr -> Prop), (forall a, Q a -> Q' a) ->
  forall a, all_expr Q a -> all_expr Q' a.
Proof. intros. eapply (proj1 (all_expr_mono_gen Q Q' H)); eauto. Qed.

Lemma all_exprlist_mono:
  forall (Q Q': expr -> Prop), (forall a, Q a -> Q' a) ->
  forall al, all_exprlist Q al -> all_exprlist Q' al.
Proof. intros. eapply (proj1 (proj2 (all_expr_mono_gen Q Q' H))); eauto. Qed.

Lemma all_condexpr_mono:
  forall (Q Q': expr -> Prop), (forall a, Q a -> Q' a) ->
  forall c, all_condexpr Q c -> all_condexpr Q' c.
Proof. intros. eapply (proj2 (proj2 (all_expr_mono_gen Q Q' H))); eauto. Qed.

Lemma all_exitexpr_mono:
  forall (Q Q': expr -> Prop) (Qx Qx': nat -> exitexpr -> Prop),
  (forall a, Q a -> Q' a) -> (forall k x, Qx k x -> Qx' k x) ->
  forall k x, all_exitexpr Q Qx k x -> all_exitexpr Q' Qx' k x.
Proof.
  intros Q Q' Qx Qx' QQ QQx k.
  induction x; simpl; intros; intuition eauto using all_expr_mono, all_condexpr_mono.
Qed.

Lemma all_stmt_mono:
  forall (Q Q': expr -> Prop) (Qx Qx': nat -> exitexpr -> Prop)
         (Qs Qs': nat -> stmt -> Prop),
  (forall a, Q a -> Q' a) -> (forall k x, Qx k x -> Qx' k x) ->
  (forall k s, Qs k s -> Qs' k s) ->
  forall s k, all_stmt Q Qx Qs k s -> all_stmt Q' Qx' Qs' k s.
Proof.
  intros Q Q' Qx Qx' Qs Qs' QQ QQx QQs.
  assert (E: forall a, all_expr Q a -> all_expr Q' a) by (apply all_expr_mono; auto).
  assert (EL: forall al, all_exprlist Q al -> all_exprlist Q' al) by (apply all_exprlist_mono; auto).
  assert (C: forall c, all_condexpr Q c -> all_condexpr Q' c) by (apply all_condexpr_mono; auto).
  assert (X: forall k x, all_exitexpr Q Qx k x -> all_exitexpr Q' Qx' k x)
    by (apply all_exitexpr_mono; auto).
  induction s; simpl; intros k [A B]; (split; [auto|]);
  try (eapply Forall_impl; eassumption);
  repeat match goal with
  | [ H: match ?x with _ => _ end |- _ ] => destruct x
  end;
  intuition auto.
Qed.

(** * From the clauses over the source function to those over the output *)

Lemma expr_ok'_ok:
  forall (f: Cminor.function) (tf: CminorSel.function),
  tf.(CminorSel.fn_params) = f.(Cminor.fn_params) ->
  tf.(CminorSel.fn_vars) = f.(Cminor.fn_vars) ->
  forall a, expr_ok' f a -> expr_ok tf a.
Proof.
  intros f tf P V a H. unfold expr_ok, expr_ok' in *. unfold bound_var. rewrite P, V. auto.
Qed.

Lemma stmt_ok'_ok:
  forall (f: Cminor.function) (tf: CminorSel.function),
  tf.(CminorSel.fn_params) = f.(Cminor.fn_params) ->
  tf.(CminorSel.fn_vars) = f.(Cminor.fn_vars) ->
  tf.(CminorSel.fn_sig) = f.(Cminor.fn_sig) ->
  RTLgencomplete.labels_of tf.(CminorSel.fn_body) = Selectioncomplete.labels_of f.(Cminor.fn_body) ->
  forall k s, stmt_ok' f k s -> stmt_ok tf k s.
Proof.
  intros f tf P V S L k s H. unfold stmt_ok, stmt_ok' in *.
  unfold bound_var. rewrite P, V, S, L.
  destruct s; auto; try (destruct o; auto); try (destruct b; auto).
Qed.

(** * Introduction and inversion lemmas for the invariant *)

Section GOOD.

Variable p: Cminor.program.
Variable env: ident -> typ.
Variable f: Cminor.function.

Lemma good_Evar:
  forall le id,
  In id f.(Cminor.fn_params) \/ In id f.(Cminor.fn_vars) ->
  good_expr p env f le (Evar id) (env id).
Proof.
  intros; split; [|split].
  constructor.
  simpl. unfold expr_clause; simpl; auto.
  simpl. apply gul_nil.
Qed.

Lemma good_Eletvar:
  forall le n t, nth_error le n = Some t -> good_expr p env f le (Eletvar n) t.
Proof.
  intros; split; [|split].
  constructor; auto.
  simpl. unfold expr_clause; simpl; auto.
  simpl. apply gul_nil.
Qed.

Lemma good_Eop_gen:
  forall le op al t,
  op <> Omove -> wf_operation op ->
  globals_usable_list p (globals_operation op) ->
  good_exprlist p env f le al (fst (type_of_operation op)) ->
  t = snd (type_of_operation op) ->
  good_expr p env f le (Eop op al) t.
Proof.
  intros le op al t NM WF GL (A & B & C) E; subst t; split; [|split].
  constructor; auto.
  simpl. unfold expr_clause; simpl; auto.
  simpl. apply gul_app; auto.
Qed.

Lemma good_Eload:
  forall le chunk addr al,
  wf_chunk chunk ->
  globals_usable_list p (globals_addressing addr) ->
  good_exprlist p env f le al (type_of_addressing addr) ->
  good_expr p env f le (Eload chunk addr al) (type_of_chunk chunk).
Proof.
  intros le chunk addr al WF GL (A & B & C); split; [|split].
  constructor; auto.
  simpl. unfold expr_clause; simpl; auto.
  simpl. apply gul_app; auto.
Qed.

Lemma good_Econdition:
  forall le c a1 a2 t,
  good_condexpr p env f le c -> good_expr p env f le a1 t -> good_expr p env f le a2 t ->
  good_expr p env f le (Econdition c a1 a2) t.
Proof.
  intros le c a1 a2 t (A & B & C) (A1 & B1 & C1) (A2 & B2 & C2); split; [|split].
  constructor; auto.
  simpl. unfold expr_clause; simpl; auto.
  simpl. auto using gul_app.
Qed.

Lemma good_Elet:
  forall le a1 a2 t1 t2,
  good_expr p env f le a1 t1 -> good_expr p env f (t1 :: le) a2 t2 ->
  good_expr p env f le (Elet a1 a2) t2.
Proof.
  intros le a1 a2 t1 t2 (A1 & B1 & C1) (A2 & B2 & C2); split; [|split].
  econstructor; eauto.
  simpl. unfold expr_clause; simpl; auto.
  simpl. auto using gul_app.
Qed.

Lemma good_Eexternal:
  forall le id sg al name,
  helper_declared p id name sg ->
  good_exprlist p env f le al (proj_sig_args sg) ->
  good_expr p env f le (Eexternal id sg al) (proj_sig_res sg).
Proof.
  intros le id sg al name HD (A & B & C); split; [|split].
  constructor; auto.
  simpl. unfold expr_clause; simpl. split; auto. split; auto. exists name; auto.
  simpl. auto.
Qed.

Lemma good_Enil:
  forall le, good_exprlist p env f le Enil nil.
Proof.
  intros; split; [|split]. constructor. simpl; auto. simpl; apply gul_nil.
Qed.

Lemma good_Econs:
  forall le a al t tl,
  good_expr p env f le a t -> good_exprlist p env f le al tl ->
  good_exprlist p env f le (a ::: al) (t :: tl).
Proof.
  intros le a al t tl (A1 & B1 & C1) (A2 & B2 & C2); split; [|split].
  constructor; auto.
  simpl; auto.
  simpl; auto using gul_app.
Qed.

Lemma good_CEcond:
  forall le c al,
  good_exprlist p env f le al (type_of_condition c) ->
  good_condexpr p env f le (CEcond c al).
Proof.
  intros le c al (A & B & C); split; [|split].
  constructor; auto.
  simpl; auto.
  simpl; auto.
Qed.

Lemma good_CEcondition:
  forall le c1 c2 c3,
  good_condexpr p env f le c1 -> good_condexpr p env f le c2 -> good_condexpr p env f le c3 ->
  good_condexpr p env f le (CEcondition c1 c2 c3).
Proof.
  intros le c1 c2 c3 (A1 & B1 & C1) (A2 & B2 & C2) (A3 & B3 & C3); split; [|split].
  constructor; auto.
  simpl; auto.
  simpl; auto using gul_app.
Qed.

Lemma good_CElet:
  forall le a c t,
  good_expr p env f le a t -> good_condexpr p env f (t :: le) c ->
  good_condexpr p env f le (CElet a c).
Proof.
  intros le a c t (A1 & B1 & C1) (A2 & B2 & C2); split; [|split].
  econstructor; eauto.
  simpl; auto.
  simpl; auto using gul_app.
Qed.

(** Inversion.  The lemma on lists is stated with a pattern matching,
  which [simpl] reduces when the list and its types are known. *)

Lemma good_Eop_inv:
  forall le op al t,
  good_expr p env f le (Eop op al) t -> op <> Omove ->
  t = snd (type_of_operation op)
  /\ wf_operation op
  /\ globals_usable_list p (globals_operation op)
  /\ good_exprlist p env f le al (fst (type_of_operation op)).
Proof.
  intros le op al t (A & B & C) NM. simpl in B, C. destruct B as [[B1 B2] B3].
  apply gul_app_inv in C. destruct C as [C1 C2].
  inv A. congruence.
  split; auto. split; auto. split; auto. split; auto.
Qed.

Lemma good_exprlist_inv:
  forall le al tl,
  good_exprlist p env f le al tl ->
  match al, tl with
  | Enil, nil => True
  | a ::: al', t :: tl' => good_expr p env f le a t /\ good_exprlist p env f le al' tl'
  | _, _ => False
  end.
Proof.
  intros le al tl (A & B & C). inv A.
  auto.
  simpl in B, C. destruct B as [B1 B2]. apply gul_app_inv in C. destruct C as [C1 C2].
  split; split; auto.
Qed.

Lemma good_Eload_inv:
  forall le chunk addr al t,
  good_expr p env f le (Eload chunk addr al) t ->
  t = type_of_chunk chunk
  /\ wf_chunk chunk
  /\ globals_usable_list p (globals_addressing addr)
  /\ good_exprlist p env f le al (type_of_addressing addr).
Proof.
  intros le chunk addr al t (A & B & C). simpl in B, C. destruct B as [[B1 B2] B3].
  apply gul_app_inv in C. destruct C as [C1 C2].
  inv A. split; auto. split; auto. split; auto. split; auto.
Qed.

Lemma good_Econdition_inv:
  forall le c a1 a2 t,
  good_expr p env f le (Econdition c a1 a2) t ->
  good_condexpr p env f le c /\ good_expr p env f le a1 t /\ good_expr p env f le a2 t.
Proof.
  intros le c a1 a2 t (A & B & C). simpl in B, C. destruct B as (B0 & B1 & B2 & B3).
  apply gul_app_inv in C. destruct C as [C1 C2].
  apply gul_app_inv in C2. destruct C2 as [C2 C3].
  inv A. split; [|split]; split; auto.
Qed.

Lemma good_Elet_inv:
  forall le a1 a2 t,
  good_expr p env f le (Elet a1 a2) t ->
  exists t1, good_expr p env f le a1 t1 /\ good_expr p env f (t1 :: le) a2 t.
Proof.
  intros le a1 a2 t (A & B & C). simpl in B, C. destruct B as (B0 & B1 & B2).
  apply gul_app_inv in C. destruct C as [C1 C2].
  inv A. exists t1. split; split; auto.
Qed.

End GOOD.

Global Hint Resolve good_Enil good_Econs good_Eletvar good_CEcond: good.

(** [InvGood] inverts the hypotheses that say that an operator
  application or a list of known length is good.  [GoodOp] proves that
  an operator application is good from the invariant on its arguments;
  it is tried by [auto with good]. *)

Ltac InvGoodList H :=
  let H' := fresh in
  pose proof (good_exprlist_inv _ _ _ _ _ _ H) as H';
  simpl in H';
  match type of H' with
  | False => contradiction
  | True => clear H'; clear H
  | _ /\ _ => clear H; destruct H' as [? ?]
  end.

Ltac InvGoodOp H :=
  let TY := fresh "TY" in
  let WF := fresh "WF" in
  let GL := fresh "GL" in
  let GA := fresh "GA" in
  destruct (good_Eop_inv _ _ _ _ _ _ _ H) as (TY & WF & GL & GA);
  [ discriminate | idtac ];
  clear H; simpl in TY, WF, GL, GA;
  match type of TY with
  | ?x = ?x => clear TY
  | ?x = _ => is_var x; subst x
  | _ => try discriminate TY
  end.

Ltac InvGood :=
  repeat match goal with
  | [ H: good_expr _ _ _ _ (Eop _ _) _ |- _ ] => InvGoodOp H
  | [ H: good_exprlist _ _ _ _ (Econs _ _) _ |- _ ] => InvGoodList H
  | [ H: good_exprlist _ _ _ _ Enil _ |- _ ] => InvGoodList H
  end.

Ltac GoodOp :=
  eapply good_Eop_gen;
  [ discriminate
  | simpl; auto
  | simpl; auto with good
  | simpl; auto with good
  | reflexivity ].

Global Hint Extern 4 (good_expr _ _ _ _ (Eop _ _) _) => GoodOp : good.

(** Two worked examples, used by several operators: the constructors
  [andimm] and [addimm] preserve the invariant. *)

Lemma andimm_good:
  forall p env f le n a,
  good_expr p env f le a Tint -> good_expr p env f le (andimm n a) Tint.
Proof.
  intros. unfold andimm.
  destruct (Int.eq n Int.zero). auto with good.
  destruct (Int.eq n Int.mone). auto.
  destruct (andimm_match a); InvGood; auto with good.
Qed.

Lemma addimm_good:
  forall p env f le n a,
  good_expr p env f le a Tint -> good_expr p env f le (addimm n a) Tint.
Proof.
  intros. unfold addimm.
  destruct (Int.eq n Int.zero). auto.
  destruct (addimm_match a); InvGood; auto with good.
  eapply good_Eop_gen.
  discriminate.
  apply offset_addressing_total_wf; auto.
  simpl. rewrite offset_addressing_total_globals; auto.
  simpl. unfold type_of_addressing32. rewrite offset_addressing_total_type. auto.
  reflexivity.
Qed.

(** * Completeness of the type inference of [Cminortyping] *)

Lemma expect_complete:
  forall e t, expect e t t = OK e.
Proof.
  intros. unfold expect. rewrite dec_eq_true. auto.
Qed.

Lemma type_expr_complete:
  forall te a t,
  Cminortyping.wt_expr te a t ->
  forall e, S.satisf te e ->
  exists e', type_expr e a t = OK e' /\ S.satisf te e'.
Proof.
  induction 1; simpl; intros e SAT.
- apply S.set_complete; auto.
- rewrite expect_complete. eauto.
- rewrite H. destruct (IHwt_expr e SAT) as (e1 & A & B). rewrite A; simpl.
  rewrite expect_complete. eauto.
- rewrite H. destruct (IHwt_expr1 e SAT) as (e1 & A & B). rewrite A; simpl.
  destruct (IHwt_expr2 e1 B) as (e2 & C & D). rewrite C; simpl.
  rewrite expect_complete. eauto.
- destruct (IHwt_expr e SAT) as (e1 & A & B). rewrite A; simpl.
  rewrite expect_complete. eauto.
Qed.

Lemma type_exprlist_complete:
  forall te al tl,
  list_forall2 (Cminortyping.wt_expr te) al tl ->
  forall e, S.satisf te e ->
  exists e', type_exprlist e al tl = OK e' /\ S.satisf te e'.
Proof.
  induction 1; simpl; intros e SAT.
- eauto.
- destruct (type_expr_complete _ _ _ H e SAT) as (e1 & A & B). rewrite A; simpl. auto.
Qed.

Lemma type_assign_complete:
  forall te id a,
  Cminortyping.wt_expr te a (te id) ->
  forall e, S.satisf te e ->
  exists e', type_assign e id a = OK e' /\ S.satisf te e'.
Proof.
  intros te id a WT e SAT. inv WT; simpl.
- destruct (S.move_complete te e id id0 SAT) as (changed & e' & A & B). auto.
  rewrite A; simpl. eauto.
- apply S.set_complete; auto.
- rewrite H. destruct (type_expr_complete _ _ _ H0 e SAT) as (e1 & A & B). rewrite A; simpl.
  apply S.set_complete; auto.
- rewrite H. destruct (type_expr_complete _ _ _ H0 e SAT) as (e1 & A & B). rewrite A; simpl.
  destruct (type_expr_complete _ _ _ H1 e1 B) as (e2 & C & D). rewrite C; simpl.
  apply S.set_complete; auto.
- destruct (type_expr_complete _ _ _ H1 e SAT) as (e1 & A & B). rewrite A; simpl.
  apply S.set_complete; auto.
Qed.

Lemma opt_set_complete:
  forall te optid ty,
  wt_opt_assign te optid ty ->
  forall e, S.satisf te e ->
  exists e', opt_set e optid (proj_xtype ty) = OK e' /\ S.satisf te e'.
Proof.
  intros te optid ty WT e SAT. destruct optid as [id|]; simpl in *.
- apply S.set_complete; auto.
- eauto.
Qed.

Lemma type_stmt_complete:
  forall te tret s,
  Cminortyping.wt_stmt te tret s ->
  forall e, S.satisf te e ->
  exists e', type_stmt tret e s = OK e' /\ S.satisf te e'.
Proof.
  induction 1; simpl; intros e SAT.
- eauto.
- apply type_assign_complete; auto.
- destruct (type_expr_complete _ _ _ H e SAT) as (e1 & A & B). rewrite A; simpl.
  apply type_expr_complete; auto.
- destruct (type_expr_complete _ _ _ H e SAT) as (e1 & A & B). rewrite A; simpl.
  destruct (type_exprlist_complete _ _ _ H0 e1 B) as (e2 & C & D). rewrite C; simpl.
  apply opt_set_complete; auto.
- subst tret. rewrite dec_eq_true. simpl.
  destruct (type_expr_complete _ _ _ H e SAT) as (e1 & A & B). rewrite A; simpl.
  apply type_exprlist_complete; auto.
- destruct (type_exprlist_complete _ _ _ H e SAT) as (e1 & A & B). rewrite A; simpl.
  apply opt_set_complete; auto.
- destruct (IHwt_stmt1 e SAT) as (e1 & A & B). rewrite A; simpl. auto.
- destruct (type_expr_complete _ _ _ H e SAT) as (e1 & A & B). rewrite A; simpl.
  destruct (IHwt_stmt1 e1 B) as (e2 & C & D). rewrite C; simpl. auto.
- auto.
- auto.
- eauto.
- apply type_expr_complete; auto.
- eauto.
- apply type_expr_complete; auto.
- auto.
- eauto.
Qed.

(** The type inference succeeds on every function that the clause
  [Selectioncomplete.wt_function] types. *)

Theorem type_function_complete:
  forall f: Cminor.function,
  Selectioncomplete.wt_function f ->
  exists env, Cminortyping.type_function f = OK env.
Proof.
  intros f (te & P & B). unfold type_function.
  destruct (S.set_list_complete te (Cminor.fn_params f) (proj_sig_args (Cminor.fn_sig f))
                                S.initial (S.satisf_initial te) P) as (e1 & A1 & S1).
  rewrite A1; simpl.
  destruct (type_stmt_complete _ _ _ B e1 S1) as (e2 & A2 & S2). rewrite A2; simpl.
  eapply S.solve_complete; eauto.
Qed.

(** * The runtime helper functions *)

Lemma record_globdefs_complete:
  forall dm id name sg,
  dm!id = Some (Gfun (External (EF_runtime name sg))) ->
  (record_globdefs dm)!id = Some (Gfun (External (EF_runtime name sg))).
Proof.
  intros. unfold record_globdefs.
  set (gd := Gfun (External (EF_runtime name sg))) in *.
  set (g := fun m id gd => if globdef_of_interest gd then PTree.set id gd m else m).
  set (P := fun (m a: PTree.t globdef) => m!id = Some gd -> a!id = Some gd).
  assert (X: P dm (PTree.fold g dm (PTree.empty _))).
  { apply PTree_Properties.fold_rec; unfold P; intros.
  - apply H1. rewrite H0; auto.
  - rewrite PTree.gempty in H0; discriminate.
  - unfold g. rewrite PTree.gsspec in H3. destruct (peq id k).
    + inv H3. simpl. apply PTree.gss.
    + destruct (globdef_of_interest v). rewrite PTree.gso; auto. auto. }
  apply X; auto.
Qed.

Lemma lookup_helper_complete_1:
  forall globs name sg id,
  globs!id = Some (Gfun (External (EF_runtime name sg))) ->
  exists id', PTree.fold (lookup_helper_aux name sg) globs None = Some id'.
Proof.
  intros.
  set (gd := Gfun (External (EF_runtime name sg))) in *.
  set (P := fun (m: PTree.t globdef) (a: option ident) => m!id = Some gd -> exists id', a = Some id').
  assert (X: P globs (PTree.fold (lookup_helper_aux name sg) globs None)).
  { apply PTree_Properties.fold_rec; unfold P; intros.
  - apply H1. rewrite H0; auto.
  - rewrite PTree.gempty in H0; discriminate.
  - rewrite PTree.gsspec in H3. destruct (peq id k).
    + inv H3. unfold lookup_helper_aux, gd. simpl.
      destruct (String.string_dec name name); [ | congruence].
      destruct (signature_eq sg sg); [ | congruence]. simpl. exists k; reflexivity.
    + destruct (H2 H3) as [id' A]. subst a. unfold lookup_helper_aux.
      destruct v; try (exists id'; reflexivity). destruct f; try (exists id'; reflexivity).
      destruct e; try (exists id'; reflexivity).
      destruct (String.string_dec name name0 && signature_eq sg sg0); eexists; reflexivity. }
  apply X; auto.
Qed.

Lemma lookup_helper_complete:
  forall (p: Cminor.program) name sg,
  (exists id, (prog_defmap p)!id = Some (Gfun (External (EF_runtime name sg)))) ->
  exists id', lookup_helper (record_globdefs (prog_defmap p)) name sg = OK id'.
Proof.
  intros p name sg [id H]. apply record_globdefs_complete in H.
  exploit lookup_helper_complete_1; eauto. intros [id' E].
  exists id'. unfold lookup_helper. rewrite E. auto.
Qed.

(** The lookup of the helper functions succeeds on a program that
  declares them. *)

Theorem get_helpers_complete:
  forall (p: Cminor.program),
  helpers_declared p -> exists hf, get_helpers (prog_defmap p) = OK hf.
Proof.
  intros p HD. unfold helpers_declared in HD.
  assert (L: forall name sg, In (name, sg) helper_signatures ->
             exists id', lookup_helper (record_globdefs (prog_defmap p)) name sg = OK id').
  { intros. apply lookup_helper_complete. auto. }
  unfold get_helpers.
  destruct (L "__compcert_i64_dtos"%string sig_f_l) as [i1 E1]; [simpl; tauto|]; rewrite E1; simpl.
  destruct (L "__compcert_i64_dtou"%string sig_f_l) as [i2 E2]; [simpl; tauto|]; rewrite E2; simpl.
  destruct (L "__compcert_i64_stod"%string sig_l_f) as [i3 E3]; [simpl; tauto|]; rewrite E3; simpl.
  destruct (L "__compcert_i64_utod"%string sig_l_f) as [i4 E4]; [simpl; tauto|]; rewrite E4; simpl.
  destruct (L "__compcert_i64_stof"%string sig_l_s) as [i5 E5]; [simpl; tauto|]; rewrite E5; simpl.
  destruct (L "__compcert_i64_utof"%string sig_l_s) as [i6 E6]; [simpl; tauto|]; rewrite E6; simpl.
  destruct (L "__compcert_i64_sdiv"%string sig_ll_l) as [i7 E7]; [simpl; tauto|]; rewrite E7; simpl.
  destruct (L "__compcert_i64_udiv"%string sig_ll_l) as [i8 E8]; [simpl; tauto|]; rewrite E8; simpl.
  destruct (L "__compcert_i64_smod"%string sig_ll_l) as [i9 E9]; [simpl; tauto|]; rewrite E9; simpl.
  destruct (L "__compcert_i64_umod"%string sig_ll_l) as [i10 E10]; [simpl; tauto|]; rewrite E10; simpl.
  destruct (L "__compcert_i64_shl"%string sig_li_l) as [i11 E11]; [simpl; tauto|]; rewrite E11; simpl.
  destruct (L "__compcert_i64_shr"%string sig_li_l) as [i12 E12]; [simpl; tauto|]; rewrite E12; simpl.
  destruct (L "__compcert_i64_sar"%string sig_li_l) as [i13 E13]; [simpl; tauto|]; rewrite E13; simpl.
  destruct (L "__compcert_i64_umulh"%string sig_ll_l) as [i14 E14]; [simpl; tauto|]; rewrite E14; simpl.
  destruct (L "__compcert_i64_smulh"%string sig_ll_l) as [i15 E15]; [simpl; tauto|]; rewrite E15; simpl.
  eauto.
Qed.

(** * The actions of a validated decision tree *)

(** [tree_actions t] lists the exits that the translation of the tree
  [t] can take: its actions and the entries of its jump tables. *)

Fixpoint tree_actions (t: comptree) : list nat :=
  match t with
  | CTaction act => act :: nil
  | CTifeq _ act t1 => act :: tree_actions t1
  | CTiflt _ t1 t2 => tree_actions t1 ++ tree_actions t2
  | CTjumptable _ _ tbl t1 => tbl ++ tree_actions t1
  end.

Definition from_table (dfl: nat) (cases: table) (act: nat) : Prop :=
  act = dfl \/ exists key, In (key, act) cases.

Lemma split_eq_in:
  forall pivot cases key act,
  In (key, act) (snd (split_eq pivot cases)) -> In (key, act) cases.
Proof.
  induction cases as [ | [k a] rem]; simpl; intros.
- auto.
- destruct (split_eq pivot rem) as [same others] eqn:E; simpl in *.
  destruct (zeq k pivot); simpl in *.
  + right. apply IHrem. auto.
  + destruct H as [EQ|IN]. left; auto. right. apply IHrem. auto.
Qed.

Lemma split_eq_some:
  forall pivot cases act others,
  split_eq pivot cases = (Some act, others) -> exists key, In (key, act) cases.
Proof.
  induction cases as [ | [k a] rem]; simpl; intros.
- inv H.
- destruct (split_eq pivot rem) as [same others'] eqn:E.
  destruct (zeq k pivot); inv H.
  + eexists; left; reflexivity.
  + exploit IHrem; eauto. intros [key IN]. exists key; right; auto.
Qed.

Lemma split_lt_in:
  forall pivot cases key act,
  (In (key, act) (fst (split_lt pivot cases)) \/ In (key, act) (snd (split_lt pivot cases))) ->
  In (key, act) cases.
Proof.
  induction cases as [ | [k a] rem]; simpl; intros.
- tauto.
- destruct (split_lt pivot rem) as [l r] eqn:E; simpl in *.
  destruct (zlt k pivot); simpl in *.
  + destruct H as [[A|A]|A].
    * left; auto.
    * right; apply IHrem; auto.
    * right; apply IHrem; auto.
  + destruct H as [A|[A|A]].
    * right; apply IHrem; auto.
    * left; auto.
    * right; apply IHrem; auto.
Qed.

Lemma split_between_in:
  forall modulus dfl ofs sz cases key act,
  In (key, act) (snd (split_between modulus dfl ofs sz cases)) -> In (key, act) cases.
Proof.
  induction cases as [ | [k a] rem]; simpl; intros.
- auto.
- destruct (split_between modulus dfl ofs sz rem) as [ins out] eqn:E; simpl in *.
  destruct (zlt ((k - ofs) mod modulus) sz); simpl in *.
  + right; apply IHrem; auto.
  + destruct H as [EQ|IN]. left; auto. right; apply IHrem; auto.
Qed.

Lemma split_between_get:
  forall modulus dfl ofs sz cases v,
  from_table dfl cases (ZMap.get v (fst (split_between modulus dfl ofs sz cases))).
Proof.
  induction cases as [ | [k a] rem]; simpl; intros.
- rewrite ZMap.gi. left; auto.
- destruct (split_between modulus dfl ofs sz rem) as [ins out] eqn:E; simpl in *.
  destruct (zlt ((k - ofs) mod modulus) sz); simpl.
  + rewrite ZMap.gsspec. destruct (ZIndexed.eq v k).
    * right. exists k; left; auto.
    * destruct (IHrem v) as [A | [key IN]]. left; auto. right; exists key; right; auto.
  + destruct (IHrem v) as [A | [key IN]]. left; auto. right; exists key; right; auto.
Qed.

Lemma validate_jumptable_in:
  forall inside tbl n act,
  validate_jumptable inside tbl n = true -> In act tbl ->
  exists v, act = ZMap.get v inside.
Proof.
  induction tbl as [ | a rem]; simpl; intros.
- contradiction.
- InvBooleans. apply Nat.eqb_eq in H1. destruct H0.
  + subst. exists n; auto.
  + eapply IHrem; eauto.
Qed.

Lemma from_table_mono:
  forall dfl (cases cases': table) act,
  (forall key act, In (key, act) cases' -> In (key, act) cases) ->
  from_table dfl cases' act -> from_table dfl cases act.
Proof.
  unfold from_table; intros. destruct H0 as [A | [key IN]]; auto. right; exists key; auto.
Qed.

Lemma validate_actions:
  forall modulus dfl t cases lo hi,
  validate modulus dfl cases t lo hi = true ->
  forall act, In act (tree_actions t) -> from_table dfl cases act.
Proof.
  induction t as [a0 | key a0 t1 IHt1 | key t1 IHt1 t2 IHt2 | ofs sz tbl t1 IHt1];
  simpl; intros cases lo hi V act IN.
- destruct IN as [A|A]; [subst a0 | contradiction].
  destruct cases as [ | [key1 act1] rem].
  + apply Nat.eqb_eq in V. left; auto.
  + apply andb_prop in V. destruct V as [_ V]. apply Nat.eqb_eq in V.
    right. exists key1. left; congruence.
- apply andb_prop in V. destruct V as [_ V].
  destruct (split_eq key cases) as [[act'|] others] eqn:E; try discriminate.
  apply andb_prop in V. destruct V as [EQ V]. apply Nat.eqb_eq in EQ. destruct IN as [A|A].
  + subst. right. eapply split_eq_some; eauto.
  + eapply from_table_mono.
    intros; eapply split_eq_in; rewrite E; simpl; eauto.
    eapply IHt1; eauto.
- apply andb_prop in V. destruct V as [_ V].
  destruct (split_lt key cases) as [lc rc] eqn:E. apply andb_prop in V. destruct V as [V1 V2].
  apply in_app in IN. destruct IN.
  + eapply from_table_mono.
    intros; eapply split_lt_in; rewrite E; simpl; left; eauto.
    eapply IHt1; eauto.
  + eapply from_table_mono.
    intros; eapply split_lt_in; rewrite E; simpl; right; eauto.
    eapply IHt2; eauto.
- apply andb_prop in V. destruct V as [_ V].
  destruct (split_between modulus dfl ofs sz cases) as [ins out] eqn:E.
  apply andb_prop in V. destruct V as [VJ V].
  apply in_app in IN. destruct IN.
  + exploit validate_jumptable_in; eauto. intros [v EQ]. subst act.
    generalize (split_between_get modulus dfl ofs sz cases v). rewrite E. simpl. auto.
  + eapply from_table_mono.
    intros; eapply split_between_in; rewrite E; simpl; eauto.
    eapply IHt1; eauto.
Qed.

(** Every exit of a tree that [sel_switch_tree] returns is the default
  exit or the exit of a case of the table. *)

Theorem sel_switch_tree_actions:
  forall modulus dfl cases t,
  sel_switch_tree modulus dfl cases = Some t ->
  forall act, In act (tree_actions t) -> from_table dfl cases act.
Proof.
  intros. apply sel_switch_tree_valid in H. unfold validate_switch in H.
  eapply validate_actions; eauto.
Qed.

(** * Traversals of a Cminor statement *)

Lemma stmt_exprs_and:
  forall (P Q: Cminor.expr -> Prop) s,
  stmt_exprs P s -> stmt_exprs Q s -> stmt_exprs (fun a => P a /\ Q a) s.
Proof.
  assert (F: forall (P Q: Cminor.expr -> Prop) l,
             Forall P l -> Forall Q l -> Forall (fun a => P a /\ Q a) l).
  { induction 1; intros FQ; inv FQ; constructor; auto. }
  induction s; simpl; intros; auto; try tauto.
- destruct H, H0; auto.
- destruct H, H0; auto.
- destruct o; auto.
Qed.

(** The expressions of a substatement of the body satisfy the clauses
  on expressions. *)

Lemma sub_stmt_wf_exprs:
  forall p f d s, sub_stmt_wf p f d s -> stmt_exprs (sub_expr_wf p f) s.
Proof.
  intros p f d s (A & _ & _ & _ & _ & _ & (C & _) & _ & G & _).
  unfold sub_expr_wf. apply stmt_exprs_and; auto. apply stmt_exprs_and; auto.
Qed.

(** The body of a well-formed function satisfies the clauses on a
  substatement. *)

Lemma wf_function_sub_stmt_wf:
  forall p f,
  Selectioncomplete.wf_function p f -> sub_stmt_wf p f O f.(Cminor.fn_body).
Proof.
  intros p f WF. destruct WF as [TY [V1 V2] EX RET [L1 L2] SK CH TC SS GL IC].
  red. tauto.
Qed.

(** The clauses on a substatement pass to its parts. *)

Ltac UnfoldSubWf :=
  unfold sub_stmt_wf, sub_expr_wf, switch_keys_in_range, chunks_wf, tailcalls_possible,
         globals_usable, inline_external_calls, no_return_value in *;
  simpl in *.

Lemma sub_stmt_wf_seq:
  forall p f d s1 s2,
  sub_stmt_wf p f d (Cminor.Sseq s1 s2) -> sub_stmt_wf p f d s1 /\ sub_stmt_wf p f d s2.
Proof.
  intros p f d s1 s2 H.
  assert (E: incl (gotos_of s1) (Selectioncomplete.labels_of (Cminor.fn_body f))
          /\ incl (gotos_of s2) (Selectioncomplete.labels_of (Cminor.fn_body f))).
  { destruct H as (_ & _ & _ & _ & E & _). simpl in E.
    split; red; intros; apply E; apply in_or_app; auto. }
  UnfoldSubWf. intuition auto.
Qed.

Lemma sub_stmt_wf_ifthenelse:
  forall p f d a s1 s2,
  sub_stmt_wf p f d (Cminor.Sifthenelse a s1 s2) ->
  sub_expr_wf p f a /\ sub_stmt_wf p f d s1 /\ sub_stmt_wf p f d s2.
Proof.
  intros p f d a s1 s2 H.
  assert (E: incl (gotos_of s1) (Selectioncomplete.labels_of (Cminor.fn_body f))
          /\ incl (gotos_of s2) (Selectioncomplete.labels_of (Cminor.fn_body f))).
  { destruct H as (_ & _ & _ & _ & E & _). simpl in E.
    split; red; intros; apply E; apply in_or_app; auto. }
  UnfoldSubWf. intuition auto.
Qed.

Lemma sub_stmt_wf_loop:
  forall p f d s1,
  sub_stmt_wf p f d (Cminor.Sloop s1) -> sub_stmt_wf p f d s1.
Proof.
  intros p f d s1 H. UnfoldSubWf. intuition auto.
Qed.

Lemma sub_stmt_wf_block:
  forall p f d s1,
  sub_stmt_wf p f d (Cminor.Sblock s1) -> sub_stmt_wf p f (S d) s1.
Proof.
  intros p f d s1 H. UnfoldSubWf. intuition auto.
Qed.

Lemma sub_stmt_wf_label:
  forall p f d lbl s1,
  sub_stmt_wf p f d (Cminor.Slabel lbl s1) -> sub_stmt_wf p f d s1.
Proof.
  intros p f d lbl s1 H. UnfoldSubWf. intuition auto.
Qed.

(** A statement that the if-conversion classifies as an assignment or
  as a no-operation defines no label and holds no goto, and its
  assigned expression is one of its expressions. *)

Lemma classify_stmt_no_labels:
  forall s, classify_stmt s <> SCother ->
  Selectioncomplete.labels_of s = nil /\ gotos_of s = nil.
Proof.
  induction s; simpl; intros; try congruence; auto.
- destruct (classify_stmt s1) eqn:C1; destruct (classify_stmt s2) eqn:C2; try congruence;
  destruct IHs1 as [A B]; try congruence; destruct IHs2 as [C D]; try congruence;
  rewrite A, B, C, D; auto.
Qed.

Lemma classify_stmt_exprs:
  forall (P: Cminor.expr -> Prop) id a s,
  classify_stmt s = SCassign id a -> stmt_exprs P s -> P a.
Proof.
  induction s; simpl; intros CL SE; try discriminate.
- destruct e; try destruct (ident_eq i i0); inv CL; auto.
- destruct o; try discriminate. destruct e; discriminate.
- destruct SE. destruct (classify_stmt s1), (classify_stmt s2); try discriminate; eauto.
Qed.

(** * The global definitions of the translated program *)

(** The relation between a definition of the source program and its
  translation, with the helper functions [hf] that [sel_program]
  found.  The first argument, the compilation unit, is not used. *)

Definition sel_match_fundef (p: Cminor.program) (hf: helper_functions)
    (cu: Cminor.program) (fd: Cminor.fundef) (tfd: CminorSel.fundef) : Prop :=
  sel_fundef (prog_defmap p) hf fd = OK tfd.

Lemma sel_program_match:
  forall p hf tp,
  get_helpers (prog_defmap p) = OK hf -> sel_program p = OK tp ->
  match_program_gen (sel_match_fundef p hf) eq p p tp.
Proof.
  intros p hf tp GH T. unfold sel_program in T. rewrite GH in T. simpl in T.
  eapply match_transform_partial_program2. eexact T.
  intros. exact H.
  simpl; intros. congruence.
Qed.

Lemma forall2_map_fst:
  forall (B D: Type) (P: ident * B -> ident * D -> Prop)
         (l1: list (ident * B)) (l2: list (ident * D)),
  list_forall2 P l1 l2 -> (forall x y, P x y -> fst x = fst y) ->
  map fst l1 = map fst l2 /\ length l1 = length l2.
Proof.
  induction 1; simpl; intros FST.
  - auto.
  - destruct IHlist_forall2 as [E L]; auto. rewrite (FST _ _ H), E, L. auto.
Qed.

Section PROGRAM.

Variable p: Cminor.program.
Variable hf: helper_functions.
Variable tp: CminorSel.program.
Hypothesis GH: get_helpers (prog_defmap p) = OK hf.
Hypothesis TP: sel_program p = OK tp.

(** The translation keeps the names of the definitions, the entry
  point, the public identifiers and the number of definitions. *)

Lemma sel_program_names:
     prog_defs_names tp = prog_defs_names p
  /\ prog_main tp = prog_main p
  /\ prog_public tp = prog_public p
  /\ length (prog_defs tp) = length (prog_defs p).
Proof.
  destruct (sel_program_match _ _ _ GH TP) as [D [M PU]].
  destruct (forall2_map_fst _ _ _ _ _ D) as [E L]. { intros x y [E _]. auto. }
  split; [| split; [auto | split; [auto |]]].
  - unfold prog_defs_names. symmetry. exact E.
  - symmetry. exact L.
Qed.

(** An identifier names the same external function, if any, in the
  two programs. *)

Lemma sel_defmap_external:
  forall id ef,
  (prog_defmap tp)!id = Some (Gfun (External ef))
  <-> (prog_defmap p)!id = Some (Gfun (External ef)).
Proof.
  intros id ef.
  generalize (match_program_defmap _ _ _ _ _ (sel_program_match _ _ _ GH TP) id). intro R.
  split; intro E; rewrite E in R; inversion R as [| x y M]; subst;
  inversion M as [ctx' f1 f2 LO MF | v1 v2 MV]; subst; unfold sel_match_fundef in MF.
  - destruct f1 as [f0|e]; simpl in MF. monadInv MF. inv MF. auto.
  - simpl in MF. inv MF. auto.
Qed.

(** Every internal function of the translated program is the
  translation of an internal function of the source program, defined
  under the same identifier. *)

Lemma sel_internal_function_source:
  forall id tf,
  In (id, Gfun (Internal tf)) (prog_defs tp) ->
  exists f, In (id, Gfun (Internal f)) (prog_defs p)
         /\ sel_function (prog_defmap p) hf f = OK tf.
Proof.
  intros id tf I.
  destruct (sel_program_match _ _ _ GH TP) as [D _].
  exploit list_forall2_in_right; eauto. intros [[id' g] [I' [E M]]].
  simpl in E, M. subst id'.
  inversion M as [ctx' f1 f2 LO MF | v1 v2 MV]; subst; unfold sel_match_fundef in MF.
  destruct f1 as [f0|e]; simpl in MF; monadInv MF. exists f0; split; auto.
Qed.

(** Every variable of the translated program is a variable of the
  source program, defined under the same identifier. *)

Lemma sel_variable_source:
  forall id v,
  In (id, Gvar v) (prog_defs tp) -> In (id, Gvar v) (prog_defs p).
Proof.
  intros id v I.
  destruct (sel_program_match _ _ _ GH TP) as [D _].
  exploit list_forall2_in_right; eauto. intros [[id' g] [I' [E M]]].
  simpl in E, M. subst id'.
  inversion M as [ctx' f1 f2 LO MF | v1 v2 MV]; subst.
  inversion MV; subst. exact I'.
Qed.

(** The clauses of [Completeness] on the global identifiers pass from
  the source program to the translated program. *)

Lemma sel_global_defined:
  forall id, global_defined p id -> global_defined tp id.
Proof.
  intros id D. destruct sel_program_names as [N [M _]].
  unfold global_defined in *. destruct D as [D|D].
  - left. change (In id (prog_defs_names tp)). rewrite N. exact D.
  - right. change (id = prog_main tp). rewrite M. exact D.
Qed.

Lemma sel_global_usable:
  forall id, global_usable p id -> global_usable tp id.
Proof.
  intros id [D K]. split.
  - apply sel_global_defined; auto.
  - intro K'. apply K. destruct K' as [name [sg [bf [E B]]]].
    exists name, sg, bf. split; auto.
    apply sel_defmap_external. exact E.
Qed.

(** A usable global is usable as the function of a call, whatever the
  signature of the call. *)

Lemma sel_global_call_usable:
  forall id sg, global_usable p id -> call_usable tp id sg.
Proof.
  intros id sg [D K]. split.
  - apply sel_global_defined; auto.
  - intros name sg' bf E B. elim K. exists name, sg', bf. split; auto.
    apply sel_defmap_external. exact E.
Qed.

(** A declared helper function is usable as the function of a call
  that has the signature of the declaration. *)

Lemma sel_helper_call_usable:
  forall id name sg, helper_declared p id name sg -> call_usable tp id sg.
Proof.
  intros id name sg HD. unfold helper_declared in HD. split.
  - apply sel_global_defined. left.
    apply in_prog_defmap in HD.
    change id with (fst (id, @Gfun Cminor.fundef unit (External (EF_runtime name sg)))).
    unfold prog_defs_names. apply in_map. exact HD.
  - intros name' sg' bf E B. apply sel_defmap_external in E.
    unfold Cminor.fundef in *. congruence.
Qed.

(** The clauses on the identifiers that a translated function names. *)

Lemma sel_references_usable:
  forall tf, function_refs_ok p tf -> references_usable tp tf.
Proof.
  intros tf [G A]. split.
  - intros id IN. apply sel_global_usable. apply G; auto.
  - eapply all_stmt_mono; [ | | | eexact A].
    + intros a; unfold ext_ok, expr_calls_usable; destruct a; auto.
      intros [name HD]. eapply sel_helper_call_usable; eauto.
    + auto.
    + intros k s; unfold calls_ok, stmt_calls_usable; destruct s; auto;
      destruct s0; auto; apply sel_global_call_usable.
Qed.

End PROGRAM.

(** The translation of a program succeeds as soon as the lookup of the
  helper functions and the translation of each internal function
  succeed. *)

Lemma sel_globdefs_succeed:
  forall dm hf (l: list (ident * AST.globdef Cminor.fundef unit)),
  (forall id f, In (id, Gfun (Internal f)) l -> exists tf, sel_function dm hf f = OK tf) ->
  exists l', transf_globdefs (fun (i: ident) (fd: Cminor.fundef) => sel_fundef dm hf fd)
                             (fun (i: ident) (v: unit) => OK v) l = OK l'.
Proof.
  induction l as [| [id g] l IHl]; intros H.
  - simpl. eauto.
  - destruct IHl as [l' E]. { intros id0 f I. apply (H id0 f). simpl; auto. }
    destruct g as [fd | v].
    + destruct fd as [f | ef].
      * destruct (H id f) as [tf TF]. simpl; auto.
        simpl. rewrite TF. simpl. rewrite E. simpl. eauto.
      * simpl. rewrite E. simpl. eauto.
    + simpl. rewrite E. simpl. eauto.
Qed.

Lemma sel_program_succeeds:
  forall (p: Cminor.program) hf,
  get_helpers (prog_defmap p) = OK hf ->
  (forall id f, In (id, Gfun (Internal f)) (prog_defs p) ->
   exists tf, sel_function (prog_defmap p) hf f = OK tf) ->
  exists tp, sel_program p = OK tp.
Proof.
  intros p hf GH H. unfold sel_program. rewrite GH. simpl.
  unfold transform_partial_program, transform_partial_program2.
  destruct (sel_globdefs_succeed (prog_defmap p) hf (prog_defs p) H) as [l' E].
  rewrite E. simpl. eauto.
Qed.

(** The pass succeeds on a well-formed program and its output is a
  well-formed CminorSel program, as soon as the translation of every
  well-formed function succeeds, gives a well-formed function, and
  names usable identifiers of the source program alone. *)

Theorem sel_program_wf:
  forall p: Cminor.program,
  Selectioncomplete.wf_program p ->
  (forall (hf: helper_functions) f,
     helper_functions_declared p hf ->
     Selectioncomplete.wf_function p f ->
     exists tf, sel_function (prog_defmap p) hf f = OK tf
             /\ RTLgencomplete.wf_function tf
             /\ function_refs_ok p tf) ->
  exists tp, sel_program p = OK tp /\ RTLgencomplete.wf_program tp.
Proof.
  intros p (WFF & HD & PD & IR & DC) FUN.
  destruct (get_helpers_complete p HD) as [hf GH].
  assert (HF: helper_functions_declared p hf) by (apply get_helpers_correct; auto).
  destruct (sel_program_succeeds p hf GH) as [tp TP].
  { intros id f IN. destruct (FUN hf f HF (WFF id f IN)) as (tf & A & _). eauto. }
  exists tp; split; auto.
  destruct (sel_program_names p hf tp GH TP) as (N & M & PU & L).
  split; [|split; [|split]].
- intros id tf IN.
  destruct (sel_internal_function_source p hf tp GH TP id tf IN) as (f & INf & SF).
  destruct (FUN hf f HF (WFF id f INf)) as (tf' & A & B & C).
  rewrite SF in A; inv A. split; auto.
  eapply sel_references_usable; eauto.
- intros id IN. rewrite PU in IN. eapply sel_global_defined; eauto.
- intros id v id' ofs IN INI. eapply sel_global_usable; eauto.
  eapply IR; eauto. eapply sel_variable_source; eauto.
- unfold defs_count_bounded in *. rewrite list_length_z_nat in *. rewrite L. auto.
Qed.
