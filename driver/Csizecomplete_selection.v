(** The clause of CompCert C on the size of a function: [Selection]
  keeps the weight, the debug variables and the test of the signatures
  of a function.

  [Csizecomplete_measures] defines, for Cminor and for CminorSel, the
  weight of a function, the list of its debug variables and the test
  that no signature has an argument of type [Xany32].  This file
  proves [Csizecomplete_passes.selection_keeps_csize]
  ([selection_keeps_csize_holds]): every internal function of the
  CminorSel program that [Selection.sel_program] returns is the
  translation of an internal function of the Cminor program of the
  same name, its weight is at most the weight of this function, its
  debug variables are among the debug variables of this function,
  which count those that the external functions of the program name,
  and its signatures pass the test if the signatures of this function
  pass it.  The proof holds for every Cminor program on which the
  pass succeeds and for every answer of
  [Selection.if_conversion_heuristic], [Selection.compile_switch],
  [SelectOp.symbol_is_relocatable] and [Compopts.optim_for_size].

  [Csizecomplete_selectop] and [Csizecomplete_selectlong] bound the
  weight of the expression that [Selection] builds for a constant,
  for an operator, for a load, for a store and for a condition, and
  prove that these expressions pass the test [sel_calls_ok]: they
  contain no builtin expression, and their calls of the run-time library
  have signatures without an argument of type [Xany32].  This file
  defines [sel_calls_ok_barg] and [sel_calls_ok_exit], the tests that
  every expression of a builtin argument and of an exit expression
  passes [sel_calls_ok], and it proves, for the other functions of
  [Selection]:
  - the selection between two expressions ([select_weight],
    [sel_select_weight], [sel_select_expr_weight]): a conditional move
    reads the two expressions and the arguments of the condition, and
    weighs at most 5 more than the condition and the two expressions;
    a conditional expression weighs at most 10 more;
  - the argument of a builtin ([builtin_arg_weight],
    [sel_builtin_arg_weight]): at most one more than the expression,
    for the register that the builtin reads;
  - a known builtin function ([sel_known_builtin_weight]) and a
    builtin ([sel_builtin_weight]): at most [cm_wcall] of the number
    of arguments more than the arguments.  The debug variables of the
    statement are those of the external function
    ([sel_builtin_debug]);
  - the translation of an expression ([sel_expr_weight],
    [sel_expr_calls_ok]) and of a list of expressions;
  - the if-conversion ([if_conversion_keeps]): the assignment of a
    selection weighs at most 10 more than the condition and the two
    statements, for every answer of [if_conversion_heuristic];
  - the exit expression of a decision tree ([sel_switch_weight]): at
    most ten times the size [Selection.comptree_size] of the tree.
    The size of the tree that [Selection.sel_switch_tree] returns is
    at most four times the number of cases plus five
    ([SelectSwitchproof.sel_switch_tree_small]), whatever
    [compile_switch] answers, so the statement of a switch weighs at
    most [cm_wswitch] of the number of cases more than its argument
    ([sel_stmt_switch_weight]);
  - the translation of a statement: its weight ([sel_stmt_weight]),
    its debug variables ([sel_stmt_debug]) and its signatures
    ([sel_stmt_sigs]).  A call of an external function that the pass
    turns into a builtin names the debug variable of this external
    function, which is a debug variable of the program
    ([Csizecomplete_support.debug_externals_defmap]);
  - the three facts for the translation of a function
    ([sel_function_keeps]). *)

From Coq Require Import FunInd.
Require Import Coqlib Maps AST Integers Floats Errors Switch Builtins.
Require Import Op CminorSel Cminortyping.
Require Import SelectOp SplitLong SelectLong SelectDiv Selection SelectSwitchproof.
Require Cminor Machregs.
Require Import Csizecomplete_measures Csizecomplete_support Csizecomplete_passes.
Require Import Csizecomplete_selectop Csizecomplete_selectlong.

Local Open Scope cminorsel_scope.
Local Open Scope Z_scope.

(** * The selection between two expressions *)

(** [select] builds one operation that reads the two expressions and
  the arguments of the condition. *)

Lemma select_weight:
  forall ty cond args e1 e2,
  sel_wexpr (select ty cond args e1 e2)
  = uses_weight (sel_len args + 2) + sel_wexpr e1 + sel_wexpr e2 + sel_wexprlist args.
Proof.
  intros. unfold select.
  destruct (select_swap cond); cbn [sel_wexpr sel_wexprlist sel_len];
  replace (1 + (1 + sel_len args)) with (sel_len args + 2) by lia; lia.
Qed.

Lemma select_calls_ok:
  forall ty cond args e1 e2,
  sel_calls_ok_list args = true -> sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (select ty cond args e1 e2) = true.
Proof.
  intros ty cond args e1 e2 H H1 H2. unfold select.
  destruct (select_swap cond); cbn [sel_calls_ok sel_calls_ok_list];
  rewrite H, H1, H2; reflexivity.
Qed.

(** The arguments of the condition of an expression: those of the
  expression when it is a comparison, and the expression otherwise.
  An operation that reads them and two more registers weighs at most
  5 more than the expression. *)

Lemma condition_of_expr_weight:
  forall e,
  uses_weight (sel_len (snd (condition_of_expr e)) + 2)
  + sel_wexprlist (snd (condition_of_expr e)) <= 5 + sel_wexpr e.
Proof.
  intros e. functional induction (condition_of_expr e);
  cbn [snd sel_wexpr sel_wexprlist sel_len].
- generalize (sel_len_pos el). unfold uses_weight. lia.
- unfold uses_weight. lia.
Qed.

Lemma condition_of_expr_calls_ok:
  forall e, sel_calls_ok e = true ->
  sel_calls_ok_list (snd (condition_of_expr e)) = true.
Proof.
  intros e. functional induction (condition_of_expr e);
  cbn [snd sel_calls_ok sel_calls_ok_list]; intros H.
- exact H.
- rewrite H. reflexivity.
Qed.

(** [sel_select] builds a conditional move when the type supports it,
  and a conditional expression otherwise. *)

Lemma sel_select_weight:
  forall ty cnd ifso ifnot,
  sel_wexpr (sel_select ty cnd ifso ifnot)
  <= 10 + sel_wexpr cnd + sel_wexpr ifso + sel_wexpr ifnot.
Proof.
  intros. unfold sel_select.
  generalize (condition_of_expr_weight cnd).
  destruct (condition_of_expr cnd) as [cond args]. cbn [snd]. intros W.
  destruct (select_supported ty).
- rewrite select_weight. lia.
- cbn [sel_wexpr]. generalize (condexpr_of_expr_weight cnd). lia.
Qed.

Lemma sel_select_calls_ok:
  forall ty cnd ifso ifnot,
  sel_calls_ok cnd = true -> sel_calls_ok ifso = true -> sel_calls_ok ifnot = true ->
  sel_calls_ok (sel_select ty cnd ifso ifnot) = true.
Proof.
  intros ty cnd ifso ifnot H H1 H2. unfold sel_select.
  generalize (condition_of_expr_calls_ok cnd H).
  destruct (condition_of_expr cnd) as [cond args]. cbn [snd]. intros A.
  destruct (select_supported ty).
- apply select_calls_ok; auto.
- cbn [sel_calls_ok]. rewrite (condexpr_of_expr_calls_ok cnd H), H1, H2. reflexivity.
Qed.

(** * Arguments of builtins *)

(** [sel_calls_ok_barg a] is true when every expression of the
  builtin argument [a] passes [sel_calls_ok].  Such an argument names
  no debug variable and passes the test of the signatures. *)

Fixpoint sel_calls_ok_barg (a: AST.builtin_arg expr) : bool :=
  match a with
  | BA e => sel_calls_ok e
  | BA_splitlong a1 a2 => sel_calls_ok_barg a1 && sel_calls_ok_barg a2
  | BA_addptr a1 a2 => sel_calls_ok_barg a1 && sel_calls_ok_barg a2
  | _ => true
  end.

Lemma sel_calls_ok_barg_debug_sigs:
  forall a, sel_calls_ok_barg a = true -> sel_dbarg a = nil /\ sel_sbarg a = true.
Proof.
  induction a; cbn [sel_calls_ok_barg sel_dbarg sel_sbarg]; intros H; auto.
- split; [apply sel_calls_ok_debug | apply sel_calls_ok_sigs]; auto.
- apply andb_prop in H. destruct H as [H1 H2].
  destruct (IHa1 H1) as [D1 S1]. destruct (IHa2 H2) as [D2 S2].
  rewrite D1, D2, S1, S2. auto.
- apply andb_prop in H. destruct H as [H1 H2].
  destruct (IHa1 H1) as [D1 S1]. destruct (IHa2 H2) as [D2 S2].
  rewrite D1, D2, S1, S2. auto.
Qed.

(** The builtin argument of an address: the sum of an expression and
  of a constant, the address of a symbol or of a stack slot, or the
  operation that computes the address.  The builtin argument of an
  expression: a constant, an address, the two halves of a 64-bit
  integer, a load from a symbol or from a stack slot, or the
  expression.  The argument weighs at most one more than the
  expression. *)

Lemma builtin_arg_addr_weight:
  forall addr el,
  sel_wbarg (builtin_arg_addr addr el) <= 1 + uses_weight (sel_len el) + sel_wexprlist el.
Proof.
  intros. unfold builtin_arg_addr.
  destruct (builtin_arg_addr_match addr el); Cases;
  cbn [sel_wbarg sel_wexpr sel_wexprlist sel_len]; wfin.
Qed.

Lemma builtin_arg_addr_calls_ok:
  forall addr el, sel_calls_ok_list el = true ->
  sel_calls_ok_barg (builtin_arg_addr addr el) = true.
Proof.
  intros addr el H. unfold builtin_arg_addr.
  destruct (builtin_arg_addr_match addr el); Cases;
  cbn [sel_calls_ok_barg sel_calls_ok sel_calls_ok_list] in *; auto.
Qed.

Lemma builtin_arg_weight:
  forall e, sel_wbarg (builtin_arg e) <= 1 + sel_wexpr e.
Proof.
  intros. unfold builtin_arg.
  destruct (builtin_arg_match e); Cases;
  try match goal with
      | |- context [builtin_arg_addr ?addr ?el] => generalize (builtin_arg_addr_weight addr el)
      end;
  cbn [sel_wbarg sel_wexpr sel_wexprlist sel_len]; wfin.
Qed.

Lemma builtin_arg_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok_barg (builtin_arg e) = true.
Proof.
  intros e H. unfold builtin_arg.
  destruct (builtin_arg_match e); Cases;
  cbn [sel_calls_ok_barg sel_calls_ok sel_calls_ok_list] in *; auto.
- apply builtin_arg_addr_calls_ok; auto.
- apply builtin_arg_addr_calls_ok; auto.
- rewrite andb_true_r in H. exact H.
Qed.

(** * Known builtin functions *)

(** A builtin function of the platform is one operation on the
  arguments. *)

Lemma platform_builtin_weight:
  forall b args a, platform_builtin b args = Some a ->
  sel_wexpr a <= uses_weight (sel_len args) + sel_wexprlist args.
Proof.
  intros b args a H. unfold platform_builtin in H.
  destruct b; destruct args as [|e1 [|e2 [|e3 args]]]; inv H;
  cbn [sel_wexpr]; apply Z.le_refl.
Qed.

Lemma platform_builtin_calls_ok:
  forall b args a, platform_builtin b args = Some a ->
  sel_calls_ok_list args = true -> sel_calls_ok a = true.
Proof.
  intros b args a H A. unfold platform_builtin in H.
  destruct b; destruct args as [|e1 [|e2 [|e3 args]]]; inv H; exact A.
Qed.

(** The expression of a known builtin function: an operation of the
  platform, a selection, or an absolute value.  It weighs at most 10
  more than the arguments and their number. *)

Lemma sel_known_builtin_weight:
  forall bf args a, sel_known_builtin bf args = Some a ->
  sel_wexpr a <= 10 + sel_len args + sel_wexprlist args.
Proof.
  intros bf args a. functional induction (sel_known_builtin bf args); intros H.
- generalize (platform_builtin_weight _ _ _ H) (sel_len_pos args). unfold uses_weight. lia.
- inv H. generalize (sel_select_weight ty a1 a2 a3). cbn [sel_len sel_wexprlist]. lia.
- inv H. generalize (absf_weight a1). cbn [sel_len sel_wexprlist]. lia.
- inv H. generalize (absfs_weight a1). cbn [sel_len sel_wexprlist]. lia.
- discriminate.
Qed.

Lemma sel_known_builtin_calls_ok:
  forall bf args a, sel_known_builtin bf args = Some a ->
  sel_calls_ok_list args = true -> sel_calls_ok a = true.
Proof.
  intros bf args a. functional induction (sel_known_builtin bf args); intros H A.
- eapply platform_builtin_calls_ok; eauto.
- inv H. cbn [sel_calls_ok_list] in A.
  apply andb_prop in A. destruct A as [A1 A]. apply andb_prop in A. destruct A as [A2 A].
  apply andb_prop in A. destruct A as [A3 _]. apply sel_select_calls_ok; auto.
- inv H. cbn [sel_calls_ok_list] in A. apply andb_prop in A. destruct A as [A1 _].
  apply absf_calls_ok; auto.
- inv H. cbn [sel_calls_ok_list] in A. apply andb_prop in A. destruct A as [A1 _].
  apply absfs_calls_ok; auto.
- discriminate.
Qed.

(** * Expressions *)

Section SELECTION.

Context {hf: helper_functions}.

(** The translation of an expression weighs at most the expression,
  and it passes [sel_calls_ok]. *)

Lemma sel_expr_weight:
  forall a, sel_wexpr (sel_expr a) <= cm_wexpr a.
Proof.
  induction a as [id|cst|op a1 IH1|op a1 IH1 a2 IH2|chunk a1 IH1]; cbn [sel_expr cm_wexpr].
- cbn [sel_wexpr]. lia.
- apply sel_constant_weight.
- generalize (sel_unop_weight op (sel_expr a1)). lia.
- generalize (sel_binop_weight op (sel_expr a1) (sel_expr a2)). lia.
- generalize (load_weight chunk (sel_expr a1)). lia.
Qed.

Lemma sel_expr_calls_ok:
  forall a, sel_calls_ok (sel_expr a) = true.
Proof.
  induction a as [id|cst|op a1 IH1|op a1 IH1 a2 IH2|chunk a1 IH1]; cbn [sel_expr].
- reflexivity.
- apply sel_constant_calls_ok.
- apply sel_unop_calls_ok; auto.
- apply sel_binop_calls_ok; auto.
- apply load_calls_ok; auto.
Qed.

Lemma sel_expr_debug:
  forall a, sel_dexpr (sel_expr a) = nil.
Proof.
  intros. apply sel_calls_ok_debug. apply sel_expr_calls_ok.
Qed.

Lemma sel_expr_sigs:
  forall a, sel_sexpr (sel_expr a) = true.
Proof.
  intros. apply sel_calls_ok_sigs. apply sel_expr_calls_ok.
Qed.

(** The translation of a list of expressions has the length of the
  list and at most its weight. *)

Lemma sel_exprlist_len:
  forall al, sel_len (sel_exprlist al) = list_length_z al.
Proof.
  induction al as [|a al IH]; cbn [sel_exprlist sel_len].
- reflexivity.
- rewrite list_length_z_cons, IH. lia.
Qed.

Lemma sel_exprlist_weight:
  forall al, sel_wexprlist (sel_exprlist al) <= cm_wexprlist al.
Proof.
  induction al as [|a al IH]; cbn [sel_exprlist sel_wexprlist].
- apply Z.le_refl.
- unfold cm_wexprlist in *. cbn [fold_right]. generalize (sel_expr_weight a). lia.
Qed.

Lemma sel_exprlist_calls_ok:
  forall al, sel_calls_ok_list (sel_exprlist al) = true.
Proof.
  induction al as [|a al IH]; cbn [sel_exprlist sel_calls_ok_list].
- reflexivity.
- rewrite sel_expr_calls_ok, IH. reflexivity.
Qed.

Lemma sel_exprlist_debug:
  forall al, sel_dexprlist (sel_exprlist al) = nil.
Proof.
  intros. apply sel_calls_ok_list_debug. apply sel_exprlist_calls_ok.
Qed.

Lemma sel_exprlist_sigs:
  forall al, sel_sexprlist (sel_exprlist al) = true.
Proof.
  intros. apply sel_calls_ok_list_sigs. apply sel_exprlist_calls_ok.
Qed.

(** The selection between the translations of two expressions is a
  conditional move: it weighs at most 5 more than the condition and
  the two expressions. *)

Lemma sel_select_expr_weight:
  forall ty a1 a2 a3,
  sel_wexpr (sel_select_expr ty a1 a2 a3) <= 5 + cm_wexpr a1 + cm_wexpr a2 + cm_wexpr a3.
Proof.
  intros. unfold sel_select_expr.
  generalize (condition_of_expr_weight (sel_expr a1)).
  destruct (condition_of_expr (sel_expr a1)) as [cond args]. cbn [snd]. intros W.
  rewrite select_weight.
  generalize (sel_expr_weight a1) (sel_expr_weight a2) (sel_expr_weight a3). lia.
Qed.

Lemma sel_select_expr_calls_ok:
  forall ty a1 a2 a3, sel_calls_ok (sel_select_expr ty a1 a2 a3) = true.
Proof.
  intros. unfold sel_select_expr.
  generalize (condition_of_expr_calls_ok (sel_expr a1) (sel_expr_calls_ok a1)).
  destruct (condition_of_expr (sel_expr a1)) as [cond args]. cbn [snd]. intros A.
  apply select_calls_ok; auto using sel_expr_calls_ok.
Qed.

(** * Builtins *)

(** The argument of a builtin is the builtin argument of the
  translation of an expression, or this translation. *)

Lemma sel_builtin_arg_weight:
  forall e c, sel_wbarg (sel_builtin_arg e c) <= 1 + cm_wexpr e.
Proof.
  intros. unfold sel_builtin_arg.
  generalize (builtin_arg_weight (sel_expr e)) (sel_expr_weight e).
  destruct (builtin_arg_ok (builtin_arg (sel_expr e)) c); cbn [sel_wbarg]; lia.
Qed.

Lemma sel_builtin_arg_calls_ok:
  forall e c, sel_calls_ok_barg (sel_builtin_arg e c) = true.
Proof.
  intros. unfold sel_builtin_arg.
  destruct (builtin_arg_ok (builtin_arg (sel_expr e)) c).
- apply builtin_arg_calls_ok. apply sel_expr_calls_ok.
- cbn [sel_calls_ok_barg]. apply sel_expr_calls_ok.
Qed.

Lemma sel_builtin_args_weight:
  forall el cl,
  sel_wbargs (sel_builtin_args el cl) <= list_length_z el + cm_wexprlist el.
Proof.
  induction el as [|e el IH]; intros cl; cbn [sel_builtin_args].
- apply Z.le_refl.
- rewrite list_length_z_cons. unfold sel_wbargs, cm_wexprlist in *. cbn [fold_right].
  generalize (IH (tl cl)) (sel_builtin_arg_weight e (hd OK_default cl)). lia.
Qed.

Lemma sel_builtin_args_debug:
  forall el cl, flat_map sel_dbarg (sel_builtin_args el cl) = nil.
Proof.
  induction el as [|e el IH]; intros cl; cbn [sel_builtin_args flat_map].
- reflexivity.
- rewrite IH.
  rewrite (proj1 (sel_calls_ok_barg_debug_sigs _ (sel_builtin_arg_calls_ok e (hd OK_default cl)))).
  reflexivity.
Qed.

Lemma sel_builtin_args_sigs:
  forall el cl, forallb sel_sbarg (sel_builtin_args el cl) = true.
Proof.
  induction el as [|e el IH]; intros cl; cbn [sel_builtin_args forallb].
- reflexivity.
- rewrite IH.
  rewrite (proj2 (sel_calls_ok_barg_debug_sigs _ (sel_builtin_arg_calls_ok e (hd OK_default cl)))).
  reflexivity.
Qed.

(** A builtin statement of [n] arguments reads at most one register
  per argument. *)

Lemma sel_builtin_default_weight:
  forall optid ef args,
  sel_wstmt (sel_builtin_default optid ef args)
  <= cm_wcall (list_length_z args) + cm_wexprlist args.
Proof.
  intros. unfold sel_builtin_default, cm_wcall. cbn [sel_wstmt].
  generalize (sel_builtin_args_weight args (Machregs.builtin_constraints ef)). lia.
Qed.

Lemma sel_builtin_default_debug:
  forall optid ef args,
  sel_dstmt (sel_builtin_default optid ef args) = ef_debug_ident ef.
Proof.
  intros. unfold sel_builtin_default. cbn [sel_dstmt].
  rewrite sel_builtin_args_debug. apply app_nil_r.
Qed.

Lemma sel_builtin_default_sigs:
  forall optid ef args, sel_sstmt (sel_builtin_default optid ef args) = true.
Proof.
  intros. unfold sel_builtin_default. cbn [sel_sstmt]. apply sel_builtin_args_sigs.
Qed.

(** The translation of a builtin: a builtin statement, the assignment
  of the expression of a known builtin function, or no operation.
  Its debug variables are among those of the external function. *)

Lemma sel_builtin_weight:
  forall optid ef args,
  sel_wstmt (sel_builtin optid ef args) <= cm_wcall (list_length_z args) + cm_wexprlist args.
Proof.
  intros. generalize (sel_builtin_default_weight optid ef args). intros DFL.
  unfold sel_builtin. destruct ef; try exact DFL.
  match goal with
  | |- context [lookup_builtin_function ?n ?s] =>
      destruct (lookup_builtin_function n s) as [bf|]; try exact DFL
  end.
  destruct optid as [id|].
- destruct (sel_known_builtin bf (sel_exprlist args)) as [a|] eqn:KB; try exact DFL.
  cbn [sel_wstmt].
  generalize (sel_known_builtin_weight _ _ _ KB) (sel_exprlist_weight args).
  rewrite sel_exprlist_len. unfold cm_wcall. lia.
- unfold Sno_op, cm_wcall. cbn [sel_wstmt].
  generalize (list_length_z_pos args) (cm_wexprlist_pos args). lia.
Qed.

Lemma sel_builtin_debug:
  forall optid ef args,
  incl (sel_dstmt (sel_builtin optid ef args)) (ef_debug_ident ef).
Proof.
  intros.
  assert (DFL: incl (sel_dstmt (sel_builtin_default optid ef args)) (ef_debug_ident ef)).
  { rewrite sel_builtin_default_debug. apply incl_refl. }
  unfold sel_builtin. destruct ef; try exact DFL.
  match goal with
  | |- context [lookup_builtin_function ?n ?s] =>
      destruct (lookup_builtin_function n s) as [bf|]; try exact DFL
  end.
  destruct optid as [id|].
- destruct (sel_known_builtin bf (sel_exprlist args)) as [a|] eqn:KB; try exact DFL.
  cbn [sel_dstmt]. rewrite (sel_calls_ok_debug a).
  + apply incl_nil_l.
  + eapply sel_known_builtin_calls_ok; eauto. apply sel_exprlist_calls_ok.
- unfold Sno_op. cbn [sel_dstmt app]. apply incl_nil_l.
Qed.

Lemma sel_builtin_sigs:
  forall optid ef args, sel_sstmt (sel_builtin optid ef args) = true.
Proof.
  intros. generalize (sel_builtin_default_sigs optid ef args). intros DFL.
  unfold sel_builtin. destruct ef; try exact DFL.
  match goal with
  | |- context [lookup_builtin_function ?n ?s] =>
      destruct (lookup_builtin_function n s) as [bf|]; try exact DFL
  end.
  destruct optid as [id|].
- destruct (sel_known_builtin bf (sel_exprlist args)) as [a|] eqn:KB; try exact DFL.
  cbn [sel_sstmt]. apply sel_calls_ok_sigs.
  eapply sel_known_builtin_calls_ok; eauto. apply sel_exprlist_calls_ok.
- reflexivity.
Qed.

(** A call that the pass turns into a builtin is a call of an
  external function of the program. *)

Lemma classify_call_builtin:
  forall (dm: PTree.t globdef) e ef,
  classify_call dm e = Call_builtin ef ->
  exists id, dm!id = Some (Gfun (External ef)).
Proof.
  unfold classify_call; intros dm e ef H.
  destruct (expr_is_addrof_ident e) as [id|]; try discriminate.
  destruct (dm!id) as [[[f|ef']|v]|] eqn:G; try discriminate.
  destruct (ef_inline ef'); inv H. exists id; auto.
Qed.

(** * If-conversion *)

(** The expression of a statement that the if-conversion reads as an
  assignment weighs at most the statement. *)

Lemma classify_stmt_assign_weight:
  forall s id a, classify_stmt s = SCassign id a -> cm_wexpr a <= cm_wstmt s.
Proof.
  induction s as [ | id e | chunk e1 e2 | optid sg e el | sg e el | optid ef el
                 | s1 IH1 s2 IH2 | e s1 IH1 s2 IH2 | s IH | s IH | n | long e cases dfl
                 | oe | lbl s IH | lbl ];
  intros id0 a0 C; cbn [classify_stmt] in C; try discriminate.
- (* Sassign *)
  assert (E: e = a0).
  { destruct e; try (destruct (ident_eq id i); try discriminate); congruence. }
  subst a0. cbn [cm_wstmt]. apply Z.le_refl.
- (* Sbuiltin *)
  destruct optid; try discriminate. destruct ef; discriminate.
- (* Sseq *)
  cbn [cm_wstmt]. generalize (cm_wstmt_pos s1) (cm_wstmt_pos s2). intros P1 P2.
  destruct (classify_stmt s1) as [|id1 a1|].
  + generalize (IH2 _ _ C). lia.
  + destruct (classify_stmt s2); inv C. generalize (IH1 _ _ eq_refl). lia.
  + destruct (classify_stmt s2); discriminate.
Qed.

(** The statement that the if-conversion returns is the assignment of
  a selection.  It names no debug variable and contains no call. *)

Lemma if_conversion_base_keeps:
  forall ki env cond id ifso ifnot kont s,
  if_conversion_base ki env cond id ifso ifnot kont = Some s ->
     sel_wstmt s <= 5 + cm_wexpr cond + cm_wexpr ifso + cm_wexpr ifnot
  /\ sel_dstmt s = nil
  /\ sel_sstmt s = true.
Proof.
  intros until s. unfold if_conversion_base.
  match goal with
  | |- (if ?c then _ else _) = _ -> _ => destruct c
  end; intros H; inv H.
  cbn [sel_wstmt sel_dstmt sel_sstmt].
  split; [apply sel_select_expr_weight|].
  split; [apply sel_calls_ok_debug | apply sel_calls_ok_sigs];
  apply sel_select_expr_calls_ok.
Qed.

(** The weight of a conditional statement counts 10 in addition to
  the condition and the two statements: 5 for the selection, and 5 for
  the variable that stands for a statement that does nothing. *)

Lemma if_conversion_keeps:
  forall ki env cond ifso ifnot kont s,
  if_conversion ki env cond ifso ifnot kont = Some s ->
     sel_wstmt s <= 10 + cm_wexpr cond + cm_wstmt ifso + cm_wstmt ifnot
  /\ sel_dstmt s = nil
  /\ sel_sstmt s = true.
Proof.
  intros until s. unfold if_conversion.
  generalize (classify_stmt_assign_weight ifso) (classify_stmt_assign_weight ifnot)
             (cm_wstmt_pos ifso) (cm_wstmt_pos ifnot).
  intros C1 C2 P1 P2.
  destruct (classify_stmt ifso) as [|id1 a1|]; destruct (classify_stmt ifnot) as [|id2 a2|];
  intros H; try discriminate.
- destruct (if_conversion_base_keeps _ _ _ _ _ _ _ _ H) as (W & D & S).
  cbn [cm_wexpr] in W. generalize (C2 _ _ eq_refl). intros. split; [lia|auto].
- destruct (if_conversion_base_keeps _ _ _ _ _ _ _ _ H) as (W & D & S).
  cbn [cm_wexpr] in W. generalize (C1 _ _ eq_refl). intros. split; [lia|auto].
- destruct (ident_eq id1 id2); try discriminate.
  destruct (if_conversion_base_keeps _ _ _ _ _ _ _ _ H) as (W & D & S).
  generalize (C1 _ _ eq_refl) (C2 _ _ eq_refl). intros. split; [lia|auto].
Qed.

End SELECTION.

(** * Switches *)

(** [sel_calls_ok_exit x] is true when every expression and every
  condition of the exit expression [x] passes [sel_calls_ok].  Such
  an exit expression names no debug variable and passes the test of
  the signatures. *)

Fixpoint sel_calls_ok_exit (x: exitexpr) : bool :=
  match x with
  | XEexit _ => true
  | XEjumptable a _ => sel_calls_ok a
  | XEcondition c x1 x2 => sel_calls_ok_cond c && sel_calls_ok_exit x1 && sel_calls_ok_exit x2
  | XElet a x1 => sel_calls_ok a && sel_calls_ok_exit x1
  end.

Lemma sel_calls_ok_exit_debug_sigs:
  forall x, sel_calls_ok_exit x = true -> sel_dexit x = nil /\ sel_sexit x = true.
Proof.
  induction x as [n|a tbl|c x1 IH1 x2 IH2|a x1 IH1];
  cbn [sel_calls_ok_exit sel_dexit sel_sexit]; intros H.
- auto.
- split; [apply sel_calls_ok_debug | apply sel_calls_ok_sigs]; auto.
- apply andb_prop in H. destruct H as [H H2]. apply andb_prop in H. destruct H as [H0 H1].
  destruct (IH1 H1) as [D1 S1]. destruct (IH2 H2) as [D2 S2].
  rewrite (sel_calls_ok_cond_debug _ H0), (sel_calls_ok_cond_sigs _ H0), D1, D2, S1, S2. auto.
- apply andb_prop in H. destruct H as [H0 H1]. destruct (IH1 H1) as [D1 S1].
  rewrite (sel_calls_ok_debug _ H0), (sel_calls_ok_sigs _ H0), D1, S1. auto.
Qed.

(** The exit expression of a decision tree, for the four functions
  that build the comparisons, the subtraction of the offset of a jump
  table and the index of the table: when a comparison and the
  subtraction weigh at most 10 more than their argument and the index
  at most 5 more, a comparison of the tree gives a condition of weight
  20 at most and a jump table gives code of weight 50 at most, so the
  exit expression weighs at most ten times the size of the tree. *)

Section SEL_SWITCH.

Variable make_cmp_eq: expr -> Z -> expr.
Variable make_cmp_ltu: expr -> Z -> expr.
Variable make_sub: expr -> Z -> expr.
Variable make_to_int: expr -> expr.

Hypothesis W_eq: forall e n, sel_wexpr (make_cmp_eq e n) <= 10 + sel_wexpr e.
Hypothesis W_ltu: forall e n, sel_wexpr (make_cmp_ltu e n) <= 10 + sel_wexpr e.
Hypothesis W_sub: forall e n, sel_wexpr (make_sub e n) <= 10 + sel_wexpr e.
Hypothesis W_int: forall e, sel_wexpr (make_to_int e) <= 5 + sel_wexpr e.

Lemma sel_switch_weight:
  forall t arg,
  sel_wexit (sel_switch make_cmp_eq make_cmp_ltu make_sub make_to_int arg t)
  <= 10 * comptree_size t.
Proof.
  induction t as [act|key act t IH|key t1 IH1 t2 IH2|ofs sz tbl t IH]; intros arg;
  cbn [sel_switch sel_wexit comptree_size].
- lia.
- generalize (IH arg) (condexpr_of_expr_weight (make_cmp_eq (Eletvar arg) key))
             (W_eq (Eletvar arg) key).
  cbn [sel_wexpr]. lia.
- generalize (IH1 arg) (IH2 arg) (condexpr_of_expr_weight (make_cmp_ltu (Eletvar arg) key))
             (W_ltu (Eletvar arg) key).
  cbn [sel_wexpr]. lia.
- generalize (IH (S arg)) (condexpr_of_expr_weight (make_cmp_ltu (Eletvar O) sz))
             (W_ltu (Eletvar O) sz) (W_sub (Eletvar arg) ofs) (W_int (Eletvar O)).
  cbn [sel_wexpr]. lia.
Qed.

Hypothesis C_eq: forall e n, sel_calls_ok e = true -> sel_calls_ok (make_cmp_eq e n) = true.
Hypothesis C_ltu: forall e n, sel_calls_ok e = true -> sel_calls_ok (make_cmp_ltu e n) = true.
Hypothesis C_sub: forall e n, sel_calls_ok e = true -> sel_calls_ok (make_sub e n) = true.
Hypothesis C_int: forall e, sel_calls_ok e = true -> sel_calls_ok (make_to_int e) = true.

Lemma sel_switch_calls_ok:
  forall t arg,
  sel_calls_ok_exit (sel_switch make_cmp_eq make_cmp_ltu make_sub make_to_int arg t) = true.
Proof.
  induction t as [act|key act t IH|key t1 IH1 t2 IH2|ofs sz tbl t IH]; intros arg;
  cbn [sel_switch sel_calls_ok_exit].
- reflexivity.
- rewrite condexpr_of_expr_calls_ok by (apply C_eq; reflexivity).
  rewrite IH. reflexivity.
- rewrite condexpr_of_expr_calls_ok by (apply C_ltu; reflexivity).
  rewrite IH1, IH2. reflexivity.
- rewrite C_sub by reflexivity.
  rewrite condexpr_of_expr_calls_ok by (apply C_ltu; reflexivity).
  rewrite C_int by reflexivity. rewrite IH. reflexivity.
Qed.

End SEL_SWITCH.

(** The exit expressions of a switch over 32-bit and over 64-bit
  integers. *)

Lemma sel_switch_int_weight:
  forall t arg, sel_wexit (sel_switch_int arg t) <= 10 * comptree_size t.
Proof.
  unfold sel_switch_int. apply sel_switch_weight.
- intros. generalize (comp_weight Ceq e (Eop (Ointconst (Int.repr n)) Enil)).
  cbn [sel_wexpr sel_wexprlist sel_len]. unfold uses_weight. lia.
- intros. generalize (compu_weight Clt e (Eop (Ointconst (Int.repr n)) Enil)).
  cbn [sel_wexpr sel_wexprlist sel_len]. unfold uses_weight. lia.
- intros. generalize (sub_weight e (Eop (Ointconst (Int.repr n)) Enil)).
  cbn [sel_wexpr sel_wexprlist sel_len]. unfold uses_weight. lia.
- intros. lia.
Qed.

Lemma sel_switch_int_calls_ok:
  forall t arg, sel_calls_ok_exit (sel_switch_int arg t) = true.
Proof.
  unfold sel_switch_int. apply sel_switch_calls_ok.
- intros. apply comp_calls_ok; [assumption | reflexivity].
- intros. apply compu_calls_ok; [assumption | reflexivity].
- intros. apply sub_calls_ok; [assumption | reflexivity].
- intros. assumption.
Qed.

Lemma sel_switch_long_weight:
  forall t arg, sel_wexit (sel_switch_long arg t) <= 10 * comptree_size t.
Proof.
  unfold sel_switch_long. apply sel_switch_weight.
- intros. generalize (cmpl_weight Ceq e (longconst (Int64.repr n)))
                     (longconst_weight (Int64.repr n)). lia.
- intros. generalize (cmplu_weight Clt e (longconst (Int64.repr n)))
                     (longconst_weight (Int64.repr n)). lia.
- intros. generalize (subl_weight e (longconst (Int64.repr n)))
                     (longconst_weight (Int64.repr n)). lia.
- intros. apply lowlong_weight.
Qed.

Lemma sel_switch_long_calls_ok:
  forall t arg, sel_calls_ok_exit (sel_switch_long arg t) = true.
Proof.
  unfold sel_switch_long. apply sel_switch_calls_ok.
- intros. apply cmpl_calls_ok; [assumption | apply longconst_calls_ok].
- intros. apply cmplu_calls_ok; [assumption | apply longconst_calls_ok].
- intros. apply subl_calls_ok; [assumption | apply longconst_calls_ok].
- intros. apply lowlong_calls_ok; assumption.
Qed.

(** The tree of a switch of [n] cases has a size of at most [4 n + 5]
  ([SelectSwitchproof.sel_switch_tree_small]): its exit expression
  weighs at most [cm_wswitch n]. *)

Lemma sel_switch_tree_weight:
  forall modulus dfl cases t,
  sel_switch_tree modulus dfl cases = Some t ->
  10 * comptree_size t <= cm_wswitch (list_length_z cases).
Proof.
  intros modulus dfl cases t H.
  generalize (sel_switch_tree_small _ _ _ _ H). unfold cm_wswitch. lia.
Qed.

(** * Statements *)

(** Two lists that are each included in a list followed by [e] are
  together included in the two lists followed by [e]. *)

Lemma incl_app_common:
  forall (A: Type) (l1 l2 m1 m2 e: list A),
  incl l1 (m1 ++ e) -> incl l2 (m2 ++ e) -> incl (l1 ++ l2) ((m1 ++ m2) ++ e).
Proof.
  intros A l1 l2 m1 m2 e H1 H2 x IN. apply in_app_iff in IN. destruct IN as [IN|IN].
- apply H1 in IN. rewrite !in_app_iff in *. tauto.
- apply H2 in IN. rewrite !in_app_iff in *. tauto.
Qed.

Section STATEMENTS.

Context {hf: helper_functions}.

(** The weight of the translation of a statement is at most the weight
  of the statement.  A call of [n] arguments is a call that reads at
  most [n + 1] registers, or a builtin.  A conditional statement is
  the assignment of a selection or a conditional statement over the
  condition of the expression.  A switch is the exit expression of the
  tree of [sel_switch_tree] under the translation of its argument. *)

Lemma sel_stmt_switch_weight:
  forall dm ki env long e cases dfl k ts,
  sel_stmt dm ki env (Cminor.Sswitch long e cases dfl) k = OK ts ->
  sel_wstmt ts <= cm_wexpr e + cm_wswitch (list_length_z cases).
Proof.
  intros until ts. intros SEL. cbn [sel_stmt] in SEL. destruct long.
- destruct (sel_switch_tree Int64.modulus dfl cases) as [t|] eqn:TREE; inv SEL.
  cbn [sel_wstmt sel_wexit].
  generalize (sel_switch_long_weight t O) (sel_switch_tree_weight _ _ _ _ TREE)
             (sel_expr_weight e). lia.
- destruct (sel_switch_tree Int.modulus dfl cases) as [t|] eqn:TREE; inv SEL.
  cbn [sel_wstmt sel_wexit].
  generalize (sel_switch_int_weight t O) (sel_switch_tree_weight _ _ _ _ TREE)
             (sel_expr_weight e). lia.
Qed.

Lemma sel_stmt_weight:
  forall dm ki env s k ts,
  sel_stmt dm ki env s k = OK ts -> sel_wstmt ts <= cm_wstmt s.
Proof.
  intros dm ki env.
  induction s as [ | id e | chunk e1 e2 | optid sg e el | sg e el | optid ef el
                 | s1 IH1 s2 IH2 | e s1 IH1 s2 IH2 | s IH | s IH | n | long e cases dfl
                 | oe | lbl s IH | lbl ];
  intros k ts SEL;
  try (eapply sel_stmt_switch_weight; eassumption);
  cbn [sel_stmt] in SEL; cbn [cm_wstmt].
- (* Sskip *)
  inv SEL. cbn [sel_wstmt]. lia.
- (* Sassign *)
  inv SEL. cbn [sel_wstmt]. apply sel_expr_weight.
- (* Sstore *)
  inv SEL. generalize (store_weight chunk (sel_expr e1) (sel_expr e2))
                      (sel_expr_weight e1) (sel_expr_weight e2). lia.
- (* Scall *)
  inv SEL.
  generalize (sel_exprlist_weight el) (sel_expr_weight e) (list_length_z_pos el)
             (cm_wexpr_least e) (sel_builtin_weight optid).
  intros W1 W2 P1 P2 W3.
  destruct (classify_call dm e) as [|id|ef]; cbn [sel_wstmt];
  rewrite ?sel_exprlist_len; try (generalize (W3 ef el)); unfold cm_wcall, uses_weight; lia.
- (* Stailcall *)
  inv SEL.
  generalize (sel_exprlist_weight el) (sel_expr_weight e) (list_length_z_pos el)
             (cm_wexpr_least e).
  intros W1 W2 P1 P2.
  destruct (classify_call dm e) as [|id|ef]; cbn [sel_wstmt];
  rewrite ?sel_exprlist_len; unfold cm_wcall, uses_weight; lia.
- (* Sbuiltin *)
  inv SEL. apply sel_builtin_weight.
- (* Sseq *)
  monadInv SEL. cbn [sel_wstmt]. generalize (IH1 _ _ EQ1) (IH2 _ _ EQ). lia.
- (* Sifthenelse *)
  destruct (if_conversion ki env e s1 s2 k) as [s|] eqn:IFC.
  + inv SEL. exact (proj1 (if_conversion_keeps _ _ _ _ _ _ _ IFC)).
  + monadInv SEL. cbn [sel_wstmt].
    generalize (IH1 _ _ EQ) (IH2 _ _ EQ1) (condexpr_of_expr_weight (sel_expr e))
               (sel_expr_weight e). lia.
- (* Sloop *)
  monadInv SEL. cbn [sel_wstmt]. generalize (IH _ _ EQ). lia.
- (* Sblock *)
  monadInv SEL. cbn [sel_wstmt]. eapply IH; eauto.
- (* Sexit *)
  inv SEL. cbn [sel_wstmt]. lia.
- (* Sreturn *)
  destruct oe as [e|]; inv SEL; cbn [sel_wstmt].
  + apply sel_expr_weight.
  + lia.
- (* Slabel *)
  monadInv SEL. cbn [sel_wstmt]. generalize (IH _ _ EQ). lia.
- (* Sgoto *)
  inv SEL. cbn [sel_wstmt]. lia.
Qed.

(** The debug variables of the translation of a statement are among
  those of the statement and of the external functions of the
  program.  The expressions of the translation name none.  A builtin
  statement names the variable of its external function, which is the
  external function of the Cminor builtin, or the external function
  of the program that the Cminor statement calls. *)

Lemma sel_stmt_debug:
  forall (p: Cminor.program) ki env s k ts,
  sel_stmt (prog_defmap p) ki env s k = OK ts ->
  incl (sel_dstmt ts) (cm_dstmt s ++ debug_externals (prog_defs p)).
Proof.
  intros p ki env.
  induction s as [ | id e | chunk e1 e2 | optid sg e el | sg e el | optid ef el
                 | s1 IH1 s2 IH2 | e s1 IH1 s2 IH2 | s IH | s IH | n | long e cases dfl
                 | oe | lbl s IH | lbl ];
  intros k ts SEL; cbn [sel_stmt] in SEL; cbn [cm_dstmt].
- (* Sskip *)
  inv SEL. apply incl_nil_l.
- (* Sassign *)
  inv SEL. cbn [sel_dstmt]. rewrite sel_expr_debug. apply incl_nil_l.
- (* Sstore *)
  inv SEL. rewrite store_debug by apply sel_expr_calls_ok. apply incl_nil_l.
- (* Scall *)
  inv SEL. destruct (classify_call (prog_defmap p) e) as [|id|ef] eqn:CC.
  + cbn [sel_dstmt]. rewrite sel_expr_debug, sel_exprlist_debug. apply incl_nil_l.
  + cbn [sel_dstmt]. rewrite sel_exprlist_debug. apply incl_nil_l.
  + destruct (classify_call_builtin _ _ _ CC) as (id & G).
    eapply incl_tran; [apply sel_builtin_debug|]. cbn [app].
    eapply debug_externals_defmap; eauto.
- (* Stailcall *)
  inv SEL. destruct (classify_call (prog_defmap p) e) as [|id|ef]; cbn [sel_dstmt];
  rewrite ?sel_expr_debug, sel_exprlist_debug; apply incl_nil_l.
- (* Sbuiltin *)
  inv SEL. eapply incl_tran; [apply sel_builtin_debug|]. apply incl_appl. apply incl_refl.
- (* Sseq *)
  monadInv SEL. cbn [sel_dstmt]. apply incl_app_common; eauto.
- (* Sifthenelse *)
  destruct (if_conversion ki env e s1 s2 k) as [s|] eqn:IFC.
  + inv SEL. rewrite (proj1 (proj2 (if_conversion_keeps _ _ _ _ _ _ _ IFC))). apply incl_nil_l.
  + monadInv SEL. cbn [sel_dstmt].
    rewrite (sel_calls_ok_cond_debug _ (condexpr_of_expr_calls_ok _ (sel_expr_calls_ok e))).
    cbn [app]. apply incl_app_common; eauto.
- (* Sloop *)
  monadInv SEL. cbn [sel_dstmt]. eauto.
- (* Sblock *)
  monadInv SEL. cbn [sel_dstmt]. eauto.
- (* Sexit *)
  inv SEL. apply incl_nil_l.
- (* Sswitch *)
  destruct long.
  + destruct (sel_switch_tree Int64.modulus dfl cases) as [t|]; inv SEL.
    cbn [sel_dstmt sel_dexit]. rewrite sel_expr_debug.
    rewrite (proj1 (sel_calls_ok_exit_debug_sigs _ (sel_switch_long_calls_ok t O))).
    apply incl_nil_l.
  + destruct (sel_switch_tree Int.modulus dfl cases) as [t|]; inv SEL.
    cbn [sel_dstmt sel_dexit]. rewrite sel_expr_debug.
    rewrite (proj1 (sel_calls_ok_exit_debug_sigs _ (sel_switch_int_calls_ok t O))).
    apply incl_nil_l.
- (* Sreturn *)
  destruct oe as [e|]; inv SEL; cbn [sel_dstmt]; rewrite ?sel_expr_debug; apply incl_nil_l.
- (* Slabel *)
  monadInv SEL. cbn [sel_dstmt]. eauto.
- (* Sgoto *)
  inv SEL. apply incl_nil_l.
Qed.

(** The signatures of the translation of a statement pass the test if
  those of the statement pass it: the translation keeps the signature
  of a call, and its expressions pass [sel_calls_ok]. *)

Lemma sel_stmt_sigs:
  forall dm ki env s k ts,
  sel_stmt dm ki env s k = OK ts -> cm_sstmt s = true -> sel_sstmt ts = true.
Proof.
  intros dm ki env.
  induction s as [ | id e | chunk e1 e2 | optid sg e el | sg e el | optid ef el
                 | s1 IH1 s2 IH2 | e s1 IH1 s2 IH2 | s IH | s IH | n | long e cases dfl
                 | oe | lbl s IH | lbl ];
  intros k ts SEL SG; cbn [sel_stmt] in SEL; cbn [cm_sstmt] in SG.
- (* Sskip *)
  inv SEL. reflexivity.
- (* Sassign *)
  inv SEL. cbn [sel_sstmt]. apply sel_expr_sigs.
- (* Sstore *)
  inv SEL. apply store_sigs; apply sel_expr_calls_ok.
- (* Scall *)
  inv SEL. destruct (classify_call dm e) as [|id|ef]; cbn [sel_sstmt].
  + rewrite SG, sel_expr_sigs, sel_exprlist_sigs. reflexivity.
  + rewrite SG, sel_exprlist_sigs. reflexivity.
  + apply sel_builtin_sigs.
- (* Stailcall *)
  inv SEL. destruct (classify_call dm e) as [|id|ef]; cbn [sel_sstmt];
  rewrite SG, ?sel_expr_sigs, sel_exprlist_sigs; reflexivity.
- (* Sbuiltin *)
  inv SEL. apply sel_builtin_sigs.
- (* Sseq *)
  monadInv SEL. apply andb_prop in SG. destruct SG as [SG1 SG2]. cbn [sel_sstmt].
  rewrite (IH1 _ _ EQ1 SG1), (IH2 _ _ EQ SG2). reflexivity.
- (* Sifthenelse *)
  apply andb_prop in SG. destruct SG as [SG1 SG2].
  destruct (if_conversion ki env e s1 s2 k) as [s|] eqn:IFC.
  + inv SEL. exact (proj2 (proj2 (if_conversion_keeps _ _ _ _ _ _ _ IFC))).
  + monadInv SEL. cbn [sel_sstmt].
    rewrite (sel_calls_ok_cond_sigs _ (condexpr_of_expr_calls_ok _ (sel_expr_calls_ok e))).
    rewrite (IH1 _ _ EQ SG1), (IH2 _ _ EQ1 SG2). reflexivity.
- (* Sloop *)
  monadInv SEL. cbn [sel_sstmt]. eauto.
- (* Sblock *)
  monadInv SEL. cbn [sel_sstmt]. eauto.
- (* Sexit *)
  inv SEL. reflexivity.
- (* Sswitch *)
  destruct long.
  + destruct (sel_switch_tree Int64.modulus dfl cases) as [t|]; inv SEL.
    cbn [sel_sstmt sel_sexit]. rewrite sel_expr_sigs.
    rewrite (proj2 (sel_calls_ok_exit_debug_sigs _ (sel_switch_long_calls_ok t O))).
    reflexivity.
  + destruct (sel_switch_tree Int.modulus dfl cases) as [t|]; inv SEL.
    cbn [sel_sstmt sel_sexit]. rewrite sel_expr_sigs.
    rewrite (proj2 (sel_calls_ok_exit_debug_sigs _ (sel_switch_int_calls_ok t O))).
    reflexivity.
- (* Sreturn *)
  destruct oe as [e|]; inv SEL; cbn [sel_sstmt].
  + apply sel_expr_sigs.
  + reflexivity.
- (* Slabel *)
  monadInv SEL. cbn [sel_sstmt]. eauto.
- (* Sgoto *)
  inv SEL. reflexivity.
Qed.

End STATEMENTS.

(** * Functions *)

(** The translation of a function keeps the parameters and the
  signature and translates the body: its weight is at most the weight
  of the function, its debug variables are among those of the
  function, and its signatures pass the test if those of the function
  pass it. *)

Lemma sel_function_keeps:
  forall (p: Cminor.program) hf f tf,
  sel_function (prog_defmap p) hf f = OK tf ->
     sel_weight tf <= cm_weight f
  /\ incl (sel_debug_idents tf) (cm_debug_idents p f)
  /\ (cm_sigs_ok f = true -> sel_sigs_ok tf = true).
Proof.
  intros p hf f tf SF. unfold sel_function in SF. monadInv SF.
  unfold sel_weight, cm_weight, sel_debug_idents, cm_debug_idents, sel_sigs_ok, cm_sigs_ok.
  cbn [fn_params fn_body fn_sig].
  split; [|split].
- generalize (sel_stmt_weight _ _ _ _ _ _ EQ1). lia.
- eapply sel_stmt_debug; eauto.
- intros SG. apply andb_prop in SG. destruct SG as [SG1 SG2]. rewrite SG1. cbn [andb].
  eapply sel_stmt_sigs; eauto.
Qed.

(** * Programs *)

(** An internal function of the CminorSel program is the translation
  of an internal function of the Cminor program of the same name
  ([Csizecomplete_support.transform_partial_program_internal_inv]). *)

Theorem selection_keeps_csize_holds:
  selection_keeps_csize.
Proof.
  intros p tp WF TR id tf IN.
  unfold sel_program in TR.
  destruct (get_helpers (prog_defmap p)) as [hf|msg] eqn:GH; cbn [bind] in TR; try discriminate.
  destruct (transform_partial_program_internal_inv _ _ _ _ _ _ _ _ TR IN) as (f & INF & SF).
  exists f. split; [exact INF|]. eapply sel_function_keeps; eauto.
Qed.
