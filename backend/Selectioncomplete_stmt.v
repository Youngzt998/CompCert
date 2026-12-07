(** Completeness of the pass [Selection]: the translation of
  statements succeeds on the statements that the predicate of Cminor
  accepts and preserves the invariant of [Selectioncomplete_support]. *)

Require Import Coqlib Maps Errors AST Linking Integers Builtins Op.
Require Import Cminor CminorSel Cminortyping Switch.
Require Import SelectOp SplitLong SelectLong SelectDiv Selection.
Require Import SplitLongproof SelectSwitchproof Selectionproof.
Require Import Completeness Asmgencomplete Selectioncomplete RTLgencomplete.
Require Import Selectioncomplete_support.

Local Open Scope cminorsel_scope.

Section STMT.

Variable p: Cminor.program.
Variable hf: helper_functions.
Variable env: ident -> typ.
Variable f: Cminor.function.

Hypothesis MISC: misc_good p env f.
Hypothesis SWITCH: switch_good p env f.
Hypothesis EXPR:
  forall le a t,
  Cminortyping.wt_expr env a t -> sub_expr_wf p f a ->
  good_expr p env f le (sel_expr a) t.

Notation tret := (sig_res (Cminor.fn_sig f)).
Notation bound id := (In id (Cminor.fn_params f) \/ In id (Cminor.fn_vars f)).

(** * Introduction lemmas for the invariant on statements *)

Lemma good_Sskip:
  forall k, good_stmt p env f k Sskip.
Proof.
  intros; split; [|split]. constructor. simpl; split; auto. split; simpl; auto.
  simpl; apply gul_nil.
Qed.

Lemma good_Sassign:
  forall k id a,
  good_expr p env f nil a (env id) -> bound id ->
  good_stmt p env f k (Sassign id a).
Proof.
  intros k id a (A & B & C) IN; split; [|split].
  constructor; auto.
  simpl. split; auto. split; simpl; auto.
  simpl; auto.
Qed.

Lemma good_Sstore:
  forall k chunk addr al b,
  wf_chunk chunk ->
  globals_usable_list p (globals_addressing addr) ->
  good_exprlist p env f nil al (type_of_addressing addr) ->
  good_expr p env f nil b (type_of_chunk chunk) ->
  good_stmt p env f k (Sstore chunk addr al b).
Proof.
  intros k chunk addr al b WF GL (A1 & B1 & C1) (A2 & B2 & C2); split; [|split].
  constructor; auto.
  simpl. split; auto. split; simpl; auto.
  simpl; auto using gul_app.
Qed.

Lemma good_Scall:
  forall k optid sg (fn: expr + ident) cl,
  match fn with
  | inl b => good_expr p env f nil b Tptr
  | inr id => global_usable p id
  end ->
  good_exprlist p env f nil cl (proj_sig_args sg) ->
  match optid with
  | Some id => env id = proj_sig_res sg /\ bound id
  | None => True
  end ->
  good_stmt p env f k (Scall optid sg fn cl).
Proof.
  intros k optid sg fn cl FN (A & B & C) DEST; split; [|split].
- constructor; auto.
  destruct fn; auto. apply FN.
  destruct optid; auto. apply DEST.
- simpl. split.
  + split; simpl. destruct optid; auto. apply DEST. destruct fn; auto.
  + destruct fn; auto. split; auto. apply FN.
- simpl. destruct fn; auto. apply gul_app; auto. apply FN.
Qed.

Lemma good_Stailcall:
  forall k sg (fn: expr + ident) cl,
  match fn with
  | inl b => good_expr p env f nil b Tptr
  | inr id => global_usable p id
  end ->
  good_exprlist p env f nil cl (proj_sig_args sg) ->
  sig_res sg = tret -> Conventions.tailcall_possible sg ->
  good_stmt p env f k (Stailcall sg fn cl).
Proof.
  intros k sg fn cl FN (A & B & C) RES TC; split; [|split].
- constructor; auto.
  destruct fn; auto. apply FN.
- simpl. split.
  + split; simpl; auto. destruct fn; auto.
  + destruct fn; auto. split; auto. apply FN.
- simpl. destruct fn; auto. apply gul_app; auto. apply FN.
Qed.

Lemma good_Sseq:
  forall k s1 s2,
  good_stmt p env f k s1 -> good_stmt p env f k s2 -> good_stmt p env f k (Sseq s1 s2).
Proof.
  intros k s1 s2 (A1 & B1 & C1) (A2 & B2 & C2); split; [|split].
  constructor; auto.
  simpl. split; auto. split; simpl; auto.
  simpl; auto using gul_app.
Qed.

Lemma good_Sifthenelse:
  forall k c s1 s2,
  good_condexpr p env f nil c ->
  good_stmt p env f k s1 -> good_stmt p env f k s2 ->
  good_stmt p env f k (Sifthenelse c s1 s2).
Proof.
  intros k c s1 s2 (A & B & C) (A1 & B1 & C1) (A2 & B2 & C2); split; [|split].
  constructor; auto.
  simpl. split; auto. split; simpl; auto.
  simpl; auto using gul_app.
Qed.

Lemma good_Sloop:
  forall k s, good_stmt p env f k s -> good_stmt p env f k (Sloop s).
Proof.
  intros k s (A & B & C); split; [|split].
  constructor; auto.
  simpl. split; auto. split; simpl; auto.
  simpl; auto.
Qed.

Lemma good_Sblock:
  forall k s, good_stmt p env f (S k) s -> good_stmt p env f k (Sblock s).
Proof.
  intros k s (A & B & C); split; [|split].
  constructor; auto.
  simpl. split; auto. split; simpl; auto.
  simpl; auto.
Qed.

Lemma good_Slabel:
  forall k lbl s, good_stmt p env f k s -> good_stmt p env f k (Slabel lbl s).
Proof.
  intros k lbl s (A & B & C); split; [|split].
  constructor; auto.
  simpl. split; auto. split; simpl; auto.
  simpl; auto.
Qed.

Lemma good_Sexit:
  forall k n, (n < k)%nat -> good_stmt p env f k (Sexit n).
Proof.
  intros; split; [|split]. constructor. simpl; split; auto. split; simpl; auto.
  simpl; apply gul_nil.
Qed.

Lemma good_Sgoto:
  forall k lbl,
  In lbl (Selectioncomplete.labels_of (Cminor.fn_body f)) ->
  good_stmt p env f k (Sgoto lbl).
Proof.
  intros; split; [|split]. constructor. simpl; split; auto. split; simpl; auto.
  simpl; apply gul_nil.
Qed.

Lemma good_Sreturn_none:
  forall k, good_stmt p env f k (Sreturn None).
Proof.
  intros; split; [|split]. constructor. simpl; split; auto. split; simpl; auto.
  simpl; apply gul_nil.
Qed.

Lemma good_Sreturn_some:
  forall k a,
  good_expr p env f nil a (proj_xtype tret) -> tret <> Xvoid ->
  good_stmt p env f k (Sreturn (Some a)).
Proof.
  intros k a (A & B & C) RES; split; [|split].
  constructor; auto.
  simpl. split; auto. split; simpl; auto.
  simpl; auto.
Qed.

(** * Expression lists *)

Lemma sel_exprlist_good:
  forall le al tl,
  list_forall2 (Cminortyping.wt_expr env) al tl ->
  Forall (sub_expr_wf p f) al ->
  good_exprlist p env f le (sel_exprlist al) tl.
Proof.
  induction 1; intros SE; simpl.
- apply good_Enil.
- inv SE. apply good_Econs; auto.
Qed.

(** * Stores *)

Lemma store_good:
  forall k chunk a1 a2,
  good_expr p env f nil a1 Tptr ->
  good_expr p env f nil a2 (type_of_chunk chunk) ->
  wf_chunk chunk ->
  good_stmt p env f k (store chunk a1 a2)
  /\ RTLgencomplete.labels_of (store chunk a1 a2) = nil.
Proof.
  intros k chunk a1 a2 G1 G2 WF.
  destruct (MISC nil) as (ADDR & _).
  destruct (ADDR chunk a1 G1) as [GA GG].
  unfold store. destruct (addressing chunk a1) as [mode args]; simpl in *.
  split; auto. apply good_Sstore; auto.
Qed.

(** * Calls *)

Lemma classify_call_cases:
  forall fn,
  match classify_call (prog_defmap p) fn with
  | Call_default => True
  | Call_imm id => fn = Cminor.Econst (Cminor.Oaddrsymbol id Ptrofs.zero)
  | Call_builtin ef =>
      exists id, fn = Cminor.Econst (Cminor.Oaddrsymbol id Ptrofs.zero)
              /\ (prog_defmap p)!id = Some (Gfun (External ef))
              /\ ef_inline ef = true
  end.
Proof.
  intros. unfold classify_call.
  destruct (expr_is_addrof_ident fn) as [id|] eqn:E; auto.
  apply expr_is_addrof_ident_correct in E.
  match goal with
  | |- context [match ?x with Some _ => _ | None => _ end] =>
      destruct x as [[[fd|ef]|v]|] eqn:D
  end; auto.
  destruct (ef_inline ef) eqn:I; auto.
  exists id; auto.
Qed.

Lemma dest_good:
  forall optid ty,
  wt_opt_assign env optid ty ->
  match optid with
  | Some id => In id (Cminor.fn_params f ++ Cminor.fn_vars f)
  | None => True
  end ->
  match optid with
  | Some id => env id = proj_xtype ty /\ bound id
  | None => True
  end.
Proof.
  intros. destruct optid; auto. simpl in H. split. auto. apply in_app_or; auto.
Qed.

(** * Builtins *)

Lemma sel_builtin_args_good:
  forall al tl,
  list_forall2 (Cminortyping.wt_expr env) al tl ->
  Forall (sub_expr_wf p f) al ->
  forall cl, list_forall2 (good_builtin_arg p env f) (sel_builtin_args al cl) tl.
Proof.
  destruct (MISC nil) as (_ & _ & _ & _ & BARG & _).
  induction 1; intros SE cl; simpl.
- constructor.
- inv SE. constructor; auto.
  assert (G: good_expr p env f nil (sel_expr a1) b1) by auto.
  unfold sel_builtin_arg.
  destruct (builtin_arg_ok (builtin_arg (sel_expr a1)) (hd OK_default cl)).
  + apply BARG; auto.
  + destruct G as (A & B & C). red; simpl. split; [|split; [|split]].
    * split; auto. constructor; eauto.
    * constructor; auto.
    * apply gul_nil.
    * rewrite app_nil_r. auto.
Qed.

Lemma good_builtin_args_parts:
  forall bl tl,
  list_forall2 (good_builtin_arg p env f) bl tl ->
  list_forall2 (RTLgencomplete.wt_builtin_arg env) bl tl
  /\ Forall (fun e => exists t, RTLgencomplete.wt_expr env nil e t) (params_of_builtin_args bl)
  /\ Forall (all_expr (expr_clause p f)) (params_of_builtin_args bl)
  /\ globals_usable_list p (globals_of_builtin_args bl)
  /\ globals_usable_list p (flat_map globals_expr (params_of_builtin_args bl)).
Proof.
  induction 1; simpl.
- split. constructor. split. constructor. split. constructor.
  split; apply gul_nil.
- destruct IHlist_forall2 as (I1 & I2 & I3 & I4 & I5).
  destruct H as (A & B & C & D).
  split. constructor; auto.
  split. apply Forall_app; split; auto. apply A.
  split. apply Forall_app; split; auto.
  split. apply gul_app; auto.
  rewrite flat_map_app. apply gul_app; auto.
Qed.

Lemma sel_builtin_good:
  forall k optid ef args,
  list_forall2 (Cminortyping.wt_expr env) args (proj_sig_args (ef_sig ef)) ->
  wt_opt_assign env optid (sig_res (ef_sig ef)) ->
  Forall (sub_expr_wf p f) args ->
  match optid with
  | Some id => In id (Cminor.fn_params f ++ Cminor.fn_vars f)
  | None => True
  end ->
  good_stmt p env f k (sel_builtin optid ef args)
  /\ RTLgencomplete.labels_of (sel_builtin optid ef args) = nil.
Proof.
  intros k optid ef args WTL WTO SE DEST.
  assert (DFL: good_stmt p env f k (sel_builtin_default optid ef args)
               /\ RTLgencomplete.labels_of (sel_builtin_default optid ef args) = nil).
  { split; [|reflexivity]. unfold sel_builtin_default.
    destruct (good_builtin_args_parts _ _
                (sel_builtin_args_good args _ WTL SE (Machregs.builtin_constraints ef)))
      as (W & P1 & P2 & G1 & G2).
    generalize (dest_good _ _ WTO DEST); intros DG.
    split; [|split].
    - constructor.
      + destruct ef; auto.
      + destruct optid; simpl; auto; apply DG.
    - simpl. split; auto. split; simpl; auto. destruct optid; simpl; auto; apply DG.
    - simpl. apply gul_app; auto. }
  unfold sel_builtin. destruct ef; auto.
  destruct (lookup_builtin_function name sg) as [bf|] eqn:LK; auto.
  destruct optid as [id|].
- destruct (sel_known_builtin bf (sel_exprlist args)) as [a|] eqn:SK; auto.
  split; [|reflexivity].
  apply lookup_builtin_function_sig in LK.
  destruct (MISC nil) as (_ & _ & _ & _ & _ & KNOWN).
  simpl in WTO, WTL, DEST. apply good_Sassign.
  + rewrite <- WTO. change (proj_xtype (sig_res sg)) with (proj_sig_res sg).
    rewrite <- LK. eapply KNOWN; eauto. rewrite LK. apply sel_exprlist_good; auto.
  + apply in_app_or; auto.
- split; [|reflexivity]. unfold Sno_op. apply good_Sseq; apply good_Sskip.
Qed.

(** * If-conversion *)

Lemma sel_select_expr_good:
  forall ty a1 e2 e3,
  select_supported ty = true ->
  good_expr p env f nil (sel_expr a1) Tint ->
  good_expr p env f nil e2 ty -> good_expr p env f nil e3 ty ->
  good_expr p env f nil
    (let (cond, args) := condition_of_expr (sel_expr a1) in select ty cond args e2 e3) ty.
Proof.
  intros ty a1 e2 e3 SUP G1 G2 G3.
  destruct (MISC nil) as (_ & _ & CONDITION & SELECT & _).
  generalize (CONDITION _ G1).
  destruct (condition_of_expr (sel_expr a1)) as [cond args]; simpl; intros GA.
  apply SELECT; auto.
Qed.

Lemma if_conversion_base_good:
  forall k cond id ifso ifnot kont s,
  if_conversion_base (Selection.known_id f) env cond id ifso ifnot kont = Some s ->
  Cminortyping.wt_expr env cond Tint -> sub_expr_wf p f cond ->
  (bound id -> good_expr p env f nil (sel_expr ifso) (env id)) ->
  (bound id -> good_expr p env f nil (sel_expr ifnot) (env id)) ->
  good_stmt p env f k s /\ RTLgencomplete.labels_of s = nil.
Proof.
  intros k cond id ifso ifnot kont s IC WT SE G2 G3.
  unfold if_conversion_base in IC.
  destruct (select_supported (env id) && is_known (Selection.known_id f) id
            && safe_expr (Selection.known_id f) ifso
            && safe_expr (Selection.known_id f) ifnot
            && if_conversion_heuristic id cond ifso ifnot (env id) kont) eqn:C;
  inv IC.
  InvBooleans.
  assert (B: bound id) by (apply known_id_sound_2; auto).
  split; [|reflexivity].
  apply good_Sassign; auto.
  unfold sel_select_expr. apply sel_select_expr_good; auto.
Qed.

Lemma if_conversion_good:
  forall k a s1 s2 kont s,
  if_conversion (Selection.known_id f) env a s1 s2 kont = Some s ->
  Cminortyping.wt_expr env a Tint -> sub_expr_wf p f a ->
  Cminortyping.wt_stmt env tret s1 -> Cminortyping.wt_stmt env tret s2 ->
  stmt_exprs (sub_expr_wf p f) s1 -> stmt_exprs (sub_expr_wf p f) s2 ->
  good_stmt p env f k s
  /\ RTLgencomplete.labels_of s = nil
  /\ Selectioncomplete.labels_of s1 = nil
  /\ Selectioncomplete.labels_of s2 = nil.
Proof.
  intros k a s1 s2 kont s IC WT SE WT1 WT2 SE1 SE2.
  unfold if_conversion in IC.
  assert (V: forall id, bound id -> good_expr p env f nil (sel_expr (Cminor.Evar id)) (env id)).
  { intros. simpl. apply good_Evar; auto. }
  assert (L: forall s0, classify_stmt s0 <> SCother -> Selectioncomplete.labels_of s0 = nil).
  { intros s0 C. apply (classify_stmt_no_labels s0 C). }
  destruct (classify_stmt s1) as [ | id1 a1 | ] eqn:C1; try discriminate;
  destruct (classify_stmt s2) as [ | id2 a2 | ] eqn:C2; try discriminate.
- destruct (if_conversion_base_good k _ _ _ _ _ _ IC WT SE) as [A B].
  + intros; apply V; auto.
  + intros _. apply EXPR. eapply classify_stmt_wt; eauto. eapply classify_stmt_exprs; eauto.
  + split; auto. split; auto. split; apply L; congruence.
- destruct (if_conversion_base_good k _ _ _ _ _ _ IC WT SE) as [A B].
  + intros _. apply EXPR. eapply classify_stmt_wt; eauto. eapply classify_stmt_exprs; eauto.
  + intros; apply V; auto.
  + split; auto. split; auto. split; apply L; congruence.
- destruct (ident_eq id1 id2); try discriminate. subst id2.
  destruct (if_conversion_base_good k _ _ _ _ _ _ IC WT SE) as [A B].
  + intros _. apply EXPR. eapply classify_stmt_wt; eauto. eapply classify_stmt_exprs; eauto.
  + intros _. apply EXPR. eapply classify_stmt_wt; eauto. eapply classify_stmt_exprs; eauto.
  + split; auto. split; auto. split; apply L; congruence.
Qed.

(** * Statements *)

Theorem sel_stmt_good:
  forall s (d: nat),
  Cminortyping.wt_stmt env tret s ->
  sub_stmt_wf p f d s ->
  forall k, exists s',
     sel_stmt (prog_defmap p) (Selection.known_id f) env s k = OK s'
  /\ good_stmt p env f d s'
  /\ RTLgencomplete.labels_of s' = Selectioncomplete.labels_of s.
Proof.
  induction s; intros d WT SW k;
  generalize (sub_stmt_wf_exprs _ _ _ _ SW); intros SE; simpl in SE.
- (* Sskip *)
  exists Sskip. split; auto. split; auto. apply good_Sskip.
- (* Sassign *)
  inv WT. destruct SW as (_ & (D & _) & _). simpl in D.
  econstructor; split. reflexivity. split; auto.
  apply good_Sassign. auto. apply in_app_or; auto.
- (* Sstore *)
  inv WT. destruct SE as [SE1 SE2].
  destruct SW as (_ & _ & _ & _ & _ & _ & (_ & (C & _)) & _). simpl in C.
  econstructor; split. reflexivity.
  apply store_good; auto.
- (* Scall *)
  inv WT. destruct SE as [SE1 SE2].
  destruct SW as (_ & (D & _) & _ & _ & _ & _ & _ & _ & _ & (I & _)). simpl in D, I.
  generalize (dest_good _ _ H5 D); intros DG.
  econstructor; split. reflexivity.
  generalize (classify_call_cases e). destruct (classify_call (prog_defmap p) e).
  + intros _. split; auto. apply good_Scall; auto. apply sel_exprlist_good; auto.
  + intros E. subst e. split; auto. apply good_Scall; auto.
    destruct SE1 as (_ & _ & (U & _)). exact U.
    apply sel_exprlist_good; auto.
  + intros (id & E & DM & INL). subst e.
    assert (s = ef_sig ef) by (eapply I; eauto). subst s.
    apply sel_builtin_good; auto.
- (* Stailcall *)
  inv WT. destruct SE as [SE1 SE2].
  destruct SW as (_ & _ & _ & _ & _ & _ & _ & (T & _) & _). simpl in T.
  econstructor; split. reflexivity.
  assert (DFL: good_stmt p env f d (Stailcall s (inl (sel_expr e)) (sel_exprlist l))).
  { apply good_Stailcall; auto. apply sel_exprlist_good; auto. }
  generalize (classify_call_cases e). destruct (classify_call (prog_defmap p) e).
  + intros _. split; auto.
  + intros E. subst e. split; auto. apply good_Stailcall; auto.
    destruct SE1 as (_ & _ & (U & _)). exact U.
    apply sel_exprlist_good; auto.
  + intros _. split; auto.
- (* Sbuiltin *)
  inv WT. destruct SW as (_ & (D & _) & _). simpl in D.
  econstructor; split. reflexivity.
  apply sel_builtin_good; auto.
- (* Sseq *)
  inv WT. destruct (sub_stmt_wf_seq _ _ _ _ _ SW) as [SW1 SW2].
  destruct (IHs2 d H2 SW2 k) as (s2' & A2 & B2 & C2).
  destruct (IHs1 d H1 SW1 s2') as (s1' & A1 & B1 & C1).
  exists (Sseq s1' s2'). split. simpl. rewrite A2; simpl. rewrite A1; simpl. reflexivity.
  split. apply good_Sseq; auto.
  simpl. congruence.
- (* Sifthenelse *)
  inv WT. destruct (sub_stmt_wf_ifthenelse _ _ _ _ _ _ SW) as (SWE & SW1 & SW2).
  simpl. destruct (if_conversion (Selection.known_id f) env e s1 s2 k) as [s|] eqn:IC.
  + destruct SE as (SE0 & SE1 & SE2).
    destruct (if_conversion_good d _ _ _ _ _ IC H2 SE0 H3 H4 SE1 SE2) as (A & B & C & D).
    exists s. split; auto. split; auto. rewrite B, C, D. auto.
  + destruct (IHs1 d H3 SW1 k) as (s1' & A1 & B1 & C1).
    destruct (IHs2 d H4 SW2 k) as (s2' & A2 & B2 & C2).
    rewrite A1; simpl. rewrite A2; simpl.
    econstructor; split. reflexivity.
    split. apply good_Sifthenelse; auto.
    destruct (MISC nil) as (_ & CONDEXPR & _). apply CONDEXPR; auto.
    simpl. congruence.
- (* Sloop *)
  inv WT. destruct (IHs d H0 (sub_stmt_wf_loop _ _ _ _ SW) Sskip) as (s' & A & B & C).
  simpl. rewrite A; simpl. econstructor; split. reflexivity.
  split; auto. apply good_Sloop; auto.
- (* Sblock *)
  inv WT. destruct (IHs (S d) H0 (sub_stmt_wf_block _ _ _ _ SW) k) as (s' & A & B & C).
  simpl. rewrite A; simpl. econstructor; split. reflexivity.
  split; auto. apply good_Sblock; auto.
- (* Sexit *)
  destruct SW as (_ & _ & X & _). simpl in X.
  econstructor; split. reflexivity. split; auto. apply good_Sexit; auto.
- (* Sswitch *)
  inv WT. destruct SW as (_ & _ & (X1 & X2) & _ & _ & (K & _) & _). simpl in K.
  simpl. destruct b.
  + destruct (sel_switch_tree_defined Int64.modulus n l K) as [t ST]. rewrite ST.
    econstructor; split. reflexivity. split; auto.
    destruct (SWITCH d (sel_expr e) n l t X1 X2) as [_ SWL]. apply SWL; auto.
  + destruct (sel_switch_tree_defined Int.modulus n l K) as [t ST]. rewrite ST.
    econstructor; split. reflexivity. split; auto.
    destruct (SWITCH d (sel_expr e) n l t X1 X2) as [SWI' _]. apply SWI'; auto.
- (* Sreturn *)
  destruct o as [a|].
  + inv WT. destruct SW as (_ & _ & _ & R & _).
    econstructor; split. reflexivity. split; auto.
    apply good_Sreturn_some; auto.
    intros E. destruct (R E) as [[] _].
  + econstructor; split. reflexivity. split; auto. apply good_Sreturn_none.
- (* Slabel *)
  inv WT. destruct (IHs d H0 (sub_stmt_wf_label _ _ _ _ _ SW) k) as (s' & A & B & C).
  simpl. rewrite A; simpl. econstructor; split. reflexivity.
  split. apply good_Slabel; auto.
  simpl. congruence.
- (* Sgoto *)
  destruct SW as (_ & _ & _ & _ & G & _). simpl in G.
  econstructor; split. reflexivity. split; auto.
  apply good_Sgoto. apply G. simpl; auto.
Qed.

End STMT.
