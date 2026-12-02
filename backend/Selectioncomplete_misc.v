(** Completeness of the pass [Selection]: the functions that do not
  depend on a Cminor operator preserve the invariant of
  [Selectioncomplete_support]: the addressing modes of loads and
  stores, the two conversions of conditions, the conditional move, the
  arguments of builtins and the known builtins. *)

From Coq Require Import FunInd.
Require Import Coqlib Maps Errors AST Linking Integers Builtins Op.
Require Import Cminor CminorSel Cminortyping Switch.
Require Import SelectOp SplitLong SelectLong SelectDiv Selection.
Require Import Completeness Asmgencomplete Selectioncomplete RTLgencomplete.
Require Import Selectioncomplete_support.

Local Open Scope cminorsel_scope.

Section MISC.

Variable p: Cminor.program.
Variable env: ident -> typ.
Variable f: Cminor.function.

(** ** Addressing modes *)

Lemma addressing_good:
  forall le chunk a,
  good_expr p env f le a Tptr ->
  good_exprlist p env f le (snd (addressing chunk a))
                (type_of_addressing (fst (addressing chunk a)))
  /\ globals_usable_list p (globals_addressing (fst (addressing chunk a))).
Proof.
  intros le chunk a G.
  assert (D: good_exprlist p env f le (a ::: Enil) (type_of_addressing (Aindexed 0))
             /\ globals_usable_list p (globals_addressing (Aindexed 0))).
  { split. apply good_Econs; auto with good. simpl; apply gul_nil. }
  unfold addressing. destruct (addressing_match a).
- rewrite ptr64_true. simpl. exact D.
- rewrite ptr64_true. simpl. destruct (addressing_valid addr); [ | exact D ].
  simpl. InvGood. split. exact GA. exact GL.
- exact D.
Qed.

(** ** Conditions *)

Lemma condexpr_of_expr_good:
  forall a le,
  good_expr p env f le a Tint -> good_condexpr p env f le (condexpr_of_expr a).
Proof.
  intros a. functional induction (condexpr_of_expr a); intros le G.
- InvGood. apply good_CEcond; auto.
- apply good_Econdition_inv in G. destruct G as (A & B & C). apply good_CEcondition; auto.
- apply good_Elet_inv in G. destruct G as (t1 & A & B). eapply good_CElet; eauto.
- apply good_CEcond. simpl. auto with good.
Qed.

Lemma condition_of_expr_good:
  forall le a,
  good_expr p env f le a Tint ->
  good_exprlist p env f le (snd (condition_of_expr a))
                (type_of_condition (fst (condition_of_expr a))).
Proof.
  intros le a G. functional induction (condition_of_expr a); simpl.
- InvGood. auto.
- auto with good.
Qed.

(** ** The conditional move *)

Lemma select_good:
  forall le ty cond args a1 a2,
  select_supported ty = true ->
  good_exprlist p env f le args (type_of_condition cond) ->
  good_expr p env f le a1 ty -> good_expr p env f le a2 ty ->
  good_expr p env f le (select ty cond args a1 a2) ty.
Proof.
  intros le ty cond args a1 a2 SUP GA G1 G2. unfold select.
  generalize (select_condition_supported cond). destruct (select_swap cond); intros SC.
- eapply good_Eop_gen.
  discriminate.
  simpl. split; auto. apply select_supported_cases; auto.
  simpl. apply gul_nil.
  simpl. rewrite type_negate_condition. auto with good.
  reflexivity.
- eapply good_Eop_gen.
  discriminate.
  simpl. split; auto. apply select_supported_cases; auto.
  simpl. apply gul_nil.
  simpl. auto with good.
  reflexivity.
Qed.

Lemma sel_select_good:
  forall le ty a1 a2 a3,
  good_expr p env f le a1 Tint ->
  good_expr p env f le a2 ty -> good_expr p env f le a3 ty ->
  good_expr p env f le (sel_select ty a1 a2 a3) ty.
Proof.
  intros le ty a1 a2 a3 G1 G2 G3. unfold sel_select.
  generalize (condition_of_expr_good le a1 G1).
  destruct (condition_of_expr a1) as [cond args]; simpl; intros GA.
  destruct (select_supported ty) eqn:SUP.
- apply select_good; auto.
- apply good_Econdition; auto. apply condexpr_of_expr_good; auto.
Qed.

(** ** Arguments of builtins *)

Lemma good_BA:
  forall a t, good_expr p env f nil a t -> good_builtin_arg p env f (BA a) t.
Proof.
  intros a t (A & B & C). red; simpl. split; [|split; [|split]].
- split; auto. constructor; eauto.
- constructor; auto.
- apply gul_nil.
- rewrite app_nil_r. auto.
Qed.

Lemma good_BA_leaf:
  forall (ba: AST.builtin_arg expr) t,
  params_of_builtin_arg ba = nil ->
  globals_usable_list p (globals_of_builtin_arg ba) ->
  match ba with
  | BA_int _ => t = Tint
  | BA_long _ => t = Tlong
  | BA_loadstack chunk _ | BA_loadglobal chunk _ _ => t = type_of_chunk chunk
  | BA_addrstack _ | BA_addrglobal _ _ => t = Tptr
  | _ => False
  end ->
  good_builtin_arg p env f ba t.
Proof.
  intros ba t PA GL TY. red. unfold wt_builtin_arg. rewrite PA. simpl.
  split; [|split; [|split]]; auto using gul_nil.
  split; auto. destruct ba; auto; contradiction.
Qed.

Lemma builtin_arg_good:
  forall a t,
  good_expr p env f nil a t -> good_builtin_arg p env f (builtin_arg a) t.
Proof.
  intros a t G. generalize (good_BA a t G); intros D.
  unfold builtin_arg. destruct (builtin_arg_match a).
- InvGood. apply good_BA_leaf; simpl; auto using gul_nil.
- InvGood. apply good_BA_leaf; simpl; auto using gul_nil.
- rewrite ptr64_true. exact D.
- rewrite ptr64_true. unfold builtin_arg_addr.
  destruct (negb (addressing_valid addr)); [ exact D | ].
  destruct (builtin_arg_addr_match addr el).
  + rewrite ptr64_true. InvGood. destruct H as (A & B & C).
    red; simpl. split; [|split; [|split]].
    * split; auto. constructor; eauto.
    * constructor; auto.
    * apply gul_nil.
    * rewrite app_nil_r. auto.
  + InvGood. apply good_BA_leaf; simpl; auto.
  + InvGood. apply good_BA_leaf; simpl; auto using gul_nil.
  + exact D.
- InvGood. contradiction.
- InvGood. contradiction.
- apply good_Eload_inv in G. destruct G as (TY & WF & GL & GA). subst t.
  apply good_BA_leaf; simpl; auto.
- apply good_Eload_inv in G. destruct G as (TY & WF & GL & GA). subst t.
  apply good_BA_leaf; simpl; auto using gul_nil.
- exact D.
Qed.

(** ** Known builtins *)

Lemma sel_known_builtin_good:
  forall le bf al a,
  good_exprlist p env f le al (proj_sig_args (builtin_function_sig bf)) ->
  sel_known_builtin bf al = Some a ->
  good_expr p env f le a (proj_sig_res (builtin_function_sig bf)).
Proof.
  intros le bf al a GA SK.
  functional inversion SK; subst; unfold proj_sig_args, proj_sig_res in *; simpl in *.
- unfold platform_builtin in H.
  destruct b; destruct al as [ | e1 [ | e2 [ | e3 al']]]; inv H; InvGood; auto with good.
- rewrite proj_inj_type in *. InvGood. apply sel_select_good; auto.
- InvGood. unfold absf. auto with good.
- InvGood. unfold absfs. auto with good.
Qed.

(** The functions above together. *)

Theorem misc_good_holds: misc_good p env f.
Proof.
  red; intros le.
  split. intros; apply addressing_good; auto.
  split. intros; apply condexpr_of_expr_good; auto.
  split. intros; apply condition_of_expr_good; auto.
  split. intros; apply select_good; auto.
  split. intros; apply builtin_arg_good; auto.
  intros; eapply sel_known_builtin_good; eauto.
Qed.

End MISC.
