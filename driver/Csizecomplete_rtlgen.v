(** The clause of CompCert C on the size of a function: the proof of
  the statement on [RTLgen].

  This file proves [Csizecomplete_passes.rtlgen_keeps_csize]
  ([rtlgen_keeps_csize_holds]).  When [RTLgen.transl_program] succeeds
  on a CminorSel program, every internal function of the RTL program
  is the translation of an internal function of the CminorSel program
  of the same name, and for a CminorSel function [f] that
  [RTLgen.transl_function] translates into the RTL function [tf]:
  - the size of [tf] ([RTLsize.function_size]) is at most the weight
    of [f] ([Csizecomplete_measures.sel_weight]):
    [transl_function_weight];
  - every variable that a builtin [EF_debug 2] of [tf] names is a
    debug variable of [f] ([Csizecomplete_measures.sel_debug_idents]):
    [transl_function_debug];
  - [tf] satisfies the clause of [RTLlimits] on the signatures
    ([RTLlimits.wf_sigs]) if the test
    [Csizecomplete_measures.sel_sigs_ok] accepts [f]:
    [transl_function_sigs].
  The three theorems hold of every function that the pass translates:
  their proofs do not use the hypothesis of the statement that the
  CminorSel program is well formed.

  The bound on the size follows the translation.  Each function of
  [RTLgen] adds to the code of the state instructions whose weights
  sum to at most the weight of the construct that it translates
  ([transl_expr_weight], [transl_exitexpr_weight],
  [transl_stmt_weight]).  [RTLgen.more_likely], which is declared
  without a definition, chooses which branch of a conditional
  statement is translated first; the bound holds for both answers.

  The two other properties are properties of each instruction, and
  follow from [RTLgencomplete_instrs.transl_function_instrs_holds].
  A builtin of [tf] has the external function of a builtin expression
  or of a builtin statement of [f].  A call or a tail call of [tf] has
  the signature of an external call, of a call or of a tail call of
  [f]. *)

Require Import Coqlib Maps AST.
Require Errors.
Require Import Op Registers CminorSel RTL RTLgen RTLgenspec.
Require Import RTLgencomplete RTLgencomplete_support RTLgencomplete_instrs.
Require Import Completeness_transform.
Require Import RTLsize RTLlimits RTLlimitscomplete_support.
Require Import Csizecomplete_measures Csizecomplete_support Csizecomplete_passes.

Local Open Scope Z_scope.

(** * The weight of the code of a state *)

(** The weight of a code that receives an instruction at a node that
  holds none grows by the weight of this instruction. *)

Lemma code_weight_set:
  forall (c: code) n i, c!n = None ->
  code_weight (PTree.set n i c) = code_weight c + instr_weight i.
Proof.
  intros c n i NONE. rewrite !code_weight_sumw.
  destruct (PTree.elements_remove n (PTree.set n i c) (PTree.gss n i c))
    as (l1 & l2 & P & Q).
  assert (E: PTree.elements c = PTree.elements (PTree.remove n (PTree.set n i c))).
  { apply PTree.elements_extensional. intros k.
    rewrite PTree.grspec, PTree.gsspec.
    destruct (PTree.elt_eq k n); [congruence | destruct (peq k n); congruence]. }
  rewrite P, E, Q, !sumw_app. cbn [sumw snd]. lia.
Qed.

(** The weight of the code that a state of the translation holds. *)

Definition state_weight (s: state) : Z := code_weight (st_code s).

(** The effect on this weight of each operation of the monad: an
  instruction that is added counts for its weight, and the operations
  that create registers or reserve a node add nothing. *)

Lemma same_nodes_weight:
  forall s s', same_nodes s s' -> state_weight s' = state_weight s.
Proof.
  intros s s' [A B]. unfold state_weight. rewrite A. auto.
Qed.

Lemma add_instr_weight:
  forall i s n s' incr, add_instr i s = OK n s' incr ->
  state_weight s' = state_weight s + instr_weight i.
Proof.
  intros. destruct (add_instr_inv _ _ _ _ _ H) as (A & B & C & D).
  unfold state_weight. rewrite D. apply code_weight_set.
  destruct (st_wf s (st_nextnode s)) as [LT | NONE]; auto. elim (Plt_strict _ LT).
Qed.

Lemma update_instr_weight:
  forall n i s u s' incr, update_instr n i s = OK u s' incr ->
  state_weight s' = state_weight s + instr_weight i.
Proof.
  intros. destruct (update_instr_inv _ _ _ _ _ _ H) as (A & B & C & D & E).
  unfold state_weight. rewrite E. apply code_weight_set; auto.
Qed.

Lemma reserve_instr_weight:
  forall s n s' incr, reserve_instr s = OK n s' incr ->
  state_weight s' = state_weight s.
Proof.
  intros. destruct (reserve_instr_inv _ _ _ _ H) as (A & B & C & D).
  unfold state_weight. rewrite D. auto.
Qed.

Lemma add_move_weight:
  forall rs rd nd s ns s' incr, add_move rs rd nd s = OK ns s' incr ->
  state_weight s' <= state_weight s + 5.
Proof.
  unfold add_move; intros. destruct (Reg.eq rs rd).
  - monadInv H. lia.
  - rewrite (add_instr_weight _ _ _ _ _ H).
    change (instr_weight (Iop Omove (rs :: nil) rd nd)) with 5. lia.
Qed.

(** * The registers that an instruction reads *)

(** [alloc_regs] returns one register per expression. *)

Lemma alloc_regs_length:
  forall map al s rl s' incr,
  alloc_regs map al s = OK rl s' incr -> list_length_z rl = sel_len al.
Proof.
  induction al; intros until incr; intros H; simpl in H; monadInv H.
  - reflexivity.
  - rewrite list_length_z_cons. rewrite (IHal _ _ _ _ EQ1). cbn [sel_len]. lia.
Qed.

(** A builtin whose arguments are registers reads these registers. *)

Lemma params_of_builtin_args_BA:
  forall (rl: list reg), params_of_builtin_args (List.map (@BA reg) rl) = rl.
Proof.
  induction rl; simpl; congruence.
Qed.

(** The conversion of the arguments of a builtin statement returns
  arguments that read at most one register per expression of the
  arguments. *)

Lemma convert_builtin_arg_params:
  forall (a: builtin_arg expr) (rl: list reg),
  list_length_z (params_of_builtin_arg (fst (convert_builtin_arg a rl)))
  <= list_length_z (params_of_builtin_arg a).
Proof.
  induction a; intros rl; cbn [convert_builtin_arg params_of_builtin_arg fst];
  try apply Z.le_refl.
  - destruct rl; cbn [params_of_builtin_arg fst]; rewrite ?list_length_z_cons;
    change (list_length_z (@nil reg)) with 0;
    change (list_length_z (@nil expr)) with 0; lia.
  - generalize (IHa1 rl). destruct (convert_builtin_arg a1 rl) as [hi' rl1].
    generalize (IHa2 rl1). destruct (convert_builtin_arg a2 rl1) as [lo' rl2].
    cbn [params_of_builtin_arg fst]. rewrite !list_length_z_app. lia.
  - generalize (IHa1 rl). destruct (convert_builtin_arg a1 rl) as [hi' rl1].
    generalize (IHa2 rl1). destruct (convert_builtin_arg a2 rl1) as [lo' rl2].
    cbn [params_of_builtin_arg fst]. rewrite !list_length_z_app. lia.
Qed.

Lemma convert_builtin_args_params:
  forall (al: list (builtin_arg expr)) (rl: list reg),
  list_length_z (params_of_builtin_args (convert_builtin_args al rl))
  <= list_length_z (params_of_builtin_args al).
Proof.
  induction al as [| a al IH]; intros rl; cbn [convert_builtin_args].
  - apply Z.le_refl.
  - generalize (convert_builtin_arg_params a rl).
    destruct (convert_builtin_arg a rl) as [a' rl1]. cbn [fst]. intros LE.
    change (params_of_builtin_args (a' :: convert_builtin_args al rl1))
      with (params_of_builtin_arg a'
            ++ params_of_builtin_args (convert_builtin_args al rl1)).
    change (params_of_builtin_args (a :: al))
      with (params_of_builtin_arg a ++ params_of_builtin_args al).
    rewrite !list_length_z_app. generalize (IH rl1). lia.
Qed.

(** The weight of the arguments of a builtin statement: one per
  expression, plus the weight of the list of these expressions. *)

Lemma sel_wexprlist_app:
  forall l1 l2,
  sel_wexprlist (exprlist_of_expr_list (l1 ++ l2))
  = sel_wexprlist (exprlist_of_expr_list l1)
    + sel_wexprlist (exprlist_of_expr_list l2).
Proof.
  unfold exprlist_of_expr_list.
  induction l1 as [| a l1 IH]; intros l2; cbn [app fold_right sel_wexprlist].
  - lia.
  - rewrite IH. lia.
Qed.

Lemma sel_wbarg_params:
  forall a,
  sel_wbarg a = list_length_z (params_of_builtin_arg a)
                + sel_wexprlist (exprlist_of_expr_list (params_of_builtin_arg a)).
Proof.
  induction a; cbn [sel_wbarg params_of_builtin_arg];
  rewrite ?list_length_z_app, ?sel_wexprlist_app; try reflexivity; try lia.
  rewrite list_length_z_cons. change (list_length_z (@nil expr)) with 0.
  cbn [exprlist_of_expr_list fold_right sel_wexprlist]. lia.
Qed.

Lemma sel_wbargs_params:
  forall al,
  sel_wbargs al = list_length_z (params_of_builtin_args al)
                  + sel_wexprlist (exprlist_of_expr_list (params_of_builtin_args al)).
Proof.
  unfold sel_wbargs. induction al as [| a al IH].
  - reflexivity.
  - change (params_of_builtin_args (a :: al))
      with (params_of_builtin_arg a ++ params_of_builtin_args al).
    cbn [fold_right].
    rewrite IH, sel_wbarg_params, list_length_z_app, sel_wexprlist_app. lia.
Qed.

(** * The weight that the translation adds to the code *)

(** The instructions that read no register or one register have the
  least weight. *)

Remark instr_weight_nop:
  forall n, instr_weight (Inop n) = 5.
Proof.
  reflexivity.
Qed.

Remark instr_weight_jumptable:
  forall r tbl, instr_weight (Ijumptable r tbl) = 5.
Proof.
  reflexivity.
Qed.

Remark instr_weight_return:
  forall orr, instr_weight (Ireturn orr) = 5.
Proof.
  destruct orr; reflexivity.
Qed.

(** [weight_facts] replaces each successful computation of the context
  by its effect on the weight of the state, as a premise of the goal.
  For a call of a function of the translation, the effect is the one
  that a hypothesis of the context states: an induction hypothesis, or
  the lemma on the function.  [weight_arith] then proves a goal that
  bounds the weight of a state: it writes the weight of each
  instruction as a function of the number of registers that the
  instruction reads. *)

Ltac weight_facts :=
  repeat match goal with
  | H: add_instr _ _ = OK _ _ _ |- _ =>
      apply add_instr_weight in H; revert H
  | H: update_instr _ _ _ = OK _ _ _ |- _ =>
      apply update_instr_weight in H; revert H
  | H: reserve_instr _ = OK _ _ _ |- _ =>
      apply reserve_instr_weight in H; revert H
  | H: add_move _ _ _ _ = OK _ _ _ |- _ =>
      apply add_move_weight in H; revert H
  | H: alloc_regs _ _ _ = OK _ _ _ |- _ =>
      generalize (alloc_regs_length _ _ _ _ _ _ H);
      apply alloc_regs_same_nodes in H; apply same_nodes_weight in H; revert H
  | H: alloc_reg _ _ _ = OK _ _ _ |- _ =>
      apply alloc_reg_same_nodes in H; apply same_nodes_weight in H; revert H
  | H: alloc_optreg _ _ _ = OK _ _ _ |- _ =>
      apply alloc_optreg_same_nodes in H; apply same_nodes_weight in H; revert H
  | H: new_reg _ = OK _ _ _ |- _ =>
      apply new_reg_same_nodes in H; apply same_nodes_weight in H; revert H
  | H: find_var _ _ _ = OK _ _ _ |- _ =>
      apply find_var_same_nodes in H; apply same_nodes_weight in H; revert H
  | H: find_letvar _ _ _ = OK _ _ _ |- _ =>
      apply find_letvar_same_nodes in H; apply same_nodes_weight in H; revert H
  | H: convert_builtin_res _ _ _ _ = OK _ _ _ |- _ =>
      apply convert_builtin_res_same_nodes in H; apply same_nodes_weight in H; revert H
  | H: transl_exit _ _ _ = OK _ _ _ |- _ =>
      apply transl_exit_same_nodes in H; apply same_nodes_weight in H; revert H
  | H: transl_jumptable _ _ _ = OK _ _ _ |- _ =>
      apply transl_jumptable_same_nodes in H; apply same_nodes_weight in H; revert H
  | H: _ = OK _ _ _, IH: _ |- _ =>
      apply IH in H; revert H
  end.

Ltac weight_arith :=
  rewrite ?instr_weight_nop, ?instr_weight_jumptable, ?instr_weight_return;
  rewrite ?instr_weight_uses; cbn [instr_uses];
  rewrite ?params_of_builtin_args_BA, ?list_length_z_cons;
  unfold uses_weight; intros; lia.

(** The translation of an expression, of a list of expressions or of
  a condition adds at most the weight of what it translates. *)

Lemma transl_expr_weight:
  (forall a map rd nd s ns s' i,
   transl_expr map a rd nd s = OK ns s' i ->
   state_weight s' <= state_weight s + sel_wexpr a)
  /\ (forall al map rl nd s ns s' i,
   transl_exprlist map al rl nd s = OK ns s' i ->
   state_weight s' <= state_weight s + sel_wexprlist al)
  /\ (forall c map nt nf s ns s' i,
   transl_condexpr map c nt nf s = OK ns s' i ->
   state_weight s' <= state_weight s + sel_wcond c).
Proof.
  apply expr_exprlist_condexpr_ind; intros;
  try (match goal with rl: list reg |- _ => destruct rl end);
  match goal with TR: _ = OK _ _ _ |- _ => simpl in TR; monadInv TR end;
  cbn [sel_wexpr sel_wexprlist sel_wcond];
  weight_facts; weight_arith.
Qed.

(** The same for an exit expression. *)

Lemma transl_exitexpr_weight:
  forall x map nexits s ns s' i,
  transl_exitexpr map x nexits s = OK ns s' i ->
  state_weight s' <= state_weight s + sel_wexit x.
Proof.
  destruct transl_expr_weight as (TE & TEL & TC).
  induction x; intros until i; intros TR; simpl in TR;
  try (monadInv TR); cbn [sel_wexit]; weight_facts; weight_arith.
Qed.

(** The translation of a statement adds at most the weight of the
  statement, whatever [more_likely] answers. *)

Lemma transl_stmt_weight:
  forall s map nd nexits ngoto nret rret st ns st' incr,
  transl_stmt map s nd nexits ngoto nret rret st = OK ns st' incr ->
  state_weight st' <= state_weight st + sel_wstmt s.
Proof.
  destruct transl_expr_weight as (TE & TEL & TC).
  generalize transl_exitexpr_weight; intro TX.
  induction s; intros until incr; intros TR; simpl in TR; cbn [sel_wstmt].
- (* Sskip *)
  monadInv TR. lia.
- (* Sassign *)
  monadInv TR. weight_facts; weight_arith.
- (* Sstore *)
  monadInv TR. weight_facts; weight_arith.
- (* Scall *)
  destruct s0; monadInv TR; weight_facts; weight_arith.
- (* Stailcall *)
  destruct s0; monadInv TR; weight_facts; weight_arith.
- (* Sbuiltin *)
  monadInv TR. rewrite sel_wbargs_params.
  match goal with
  | H: add_instr (Ibuiltin _ (convert_builtin_args ?args ?rl) _ _) _ = OK _ _ _
    |- _ =>
      generalize
        (convert_builtin_args_params args rl)
        (list_length_z_pos (params_of_builtin_args (convert_builtin_args args rl)))
  end.
  weight_facts; weight_arith.
- (* Sseq *)
  monadInv TR. weight_facts; weight_arith.
- (* Sifthenelse *)
  destruct (more_likely c s1 s2); monadInv TR; weight_facts; weight_arith.
- (* Sloop *)
  monadInv TR. weight_facts; weight_arith.
- (* Sblock *)
  eauto.
- (* Sexit *)
  weight_facts; weight_arith.
- (* Sswitch *)
  eauto.
- (* Sreturn *)
  destruct o; [destruct rret; [eauto | monadInv TR] | monadInv TR; lia].
- (* Slabel *)
  monadInv TR. destruct (ngoto!l); monadInv EQ0.
  match goal with
  | H: handle_error _ _ _ = OK _ _ _ |- _ =>
      destruct (handle_error_update_instr_inv _ _ _ _ _ _ _ H) as [incr' UPD];
      clear H
  end.
  weight_facts; weight_arith.
- (* Sgoto *)
  destruct (ngoto!l); monadInv TR. lia.
Qed.

(** * The size of a translated function *)

(** The size of the RTL function is at most the weight of the
  CminorSel function: the function has one register per parameter,
  and its code is one [Ireturn] and the code of the body. *)

Theorem transl_function_weight:
  forall f tf, RTLgen.transl_function f = Errors.OK tf ->
  function_size tf <= sel_weight f.
Proof.
  intros f tf TR.
  destruct (transl_function_shape f tf TR) as (nentry & rparams & s & inc & TF & E).
  destruct (transl_fun_shape _ _ _ _ _ _ TF)
    as (ngoto & s1 & i1 & map1 & s2 & i2 & rvars & map2 & s3 & i3 & rret & s4 & i4
        & nret & s5 & i5 & i6 & RL & AV1 & AV2 & NR & AI & TS).
  subst tf. unfold function_size, sel_weight. cbn [RTL.fn_params RTL.fn_code].
  destruct (reserve_labels_spec _ _ _ _ _ _ RL) as (C1 & _).
  destruct (add_vars_shape _ _ _ _ _ _ _ AV1) as (LEN & _ & _ & _ & _ & SN2 & _).
  destruct (add_vars_shape _ _ _ _ _ _ _ AV2) as (_ & _ & _ & _ & _ & SN3 & _).
  assert (W0: state_weight init_state = 0) by reflexivity.
  assert (W1: state_weight s1 = state_weight init_state).
  { unfold state_weight. rewrite C1. auto. }
  assert (LENZ: list_length_z rparams = list_length_z (CminorSel.fn_params f)).
  { rewrite !list_length_z_nat. congruence. }
  apply same_nodes_weight in SN2. apply same_nodes_weight in SN3.
  apply new_reg_same_nodes in NR. apply same_nodes_weight in NR.
  apply add_instr_weight in AI. rewrite instr_weight_return in AI.
  apply transl_stmt_weight in TS.
  change (code_weight (st_code s)) with (state_weight s). lia.
Qed.

(** * The debug variables of a translated function *)

(** The external function of a builtin expression or of a builtin
  statement names no variable outside the list [L]. *)

Definition expr_debug_in (L: list ident) (a: expr) : Prop :=
  match a with
  | Ebuiltin ef _ => incl (ef_debug_ident ef) L
  | _ => True
  end.

Definition stmt_debug_in (L: list ident) (k: nat) (s: stmt) : Prop :=
  match s with
  | Sbuiltin _ ef _ => incl (ef_debug_ident ef) L
  | _ => True
  end.

(** [split_incl] splits the hypotheses that a concatenation of lists is
  included in a list. *)

Ltac split_incl :=
  repeat match goal with
  | H: incl (_ ++ _) _ |- _ => apply incl_app_inv in H; destruct H
  end.

(** If the debug variables of an expression are in [L], the external
  function of every builtin expression inside it names no variable
  outside [L]. *)

Lemma all_expr_debug:
  forall L,
  (forall a, incl (sel_dexpr a) L -> all_expr (expr_debug_in L) a)
  /\ (forall al, incl (sel_dexprlist al) L -> all_exprlist (expr_debug_in L) al)
  /\ (forall c, incl (sel_dcond c) L -> all_condexpr (expr_debug_in L) c).
Proof.
  intros L. apply expr_exprlist_condexpr_ind; intros;
  cbn [sel_dexpr sel_dexprlist sel_dcond] in *; split_incl;
  cbn [all_expr all_exprlist all_condexpr expr_debug_in]; auto 10.
Qed.

Lemma all_exitexpr_debug:
  forall L k x, incl (sel_dexit x) L ->
  all_exitexpr (expr_debug_in L) (fun _ _ => True) k x.
Proof.
  intros L k. destruct (all_expr_debug L) as (DE & DEL & DC).
  induction x; intros; cbn [sel_dexit] in *; split_incl;
  cbn [all_exitexpr]; auto 10.
Qed.

(** The debug variables of the expressions of the arguments of a
  builtin statement are debug variables of these arguments. *)

Lemma sel_dbarg_params:
  forall a e, In e (params_of_builtin_arg a) -> incl (sel_dexpr e) (sel_dbarg a).
Proof.
  induction a; cbn [params_of_builtin_arg sel_dbarg]; intros e IN;
  try contradiction.
  - destruct IN as [E | []]. subst. apply incl_refl.
  - apply in_app_or in IN. destruct IN; [apply incl_appl | apply incl_appr]; auto.
  - apply in_app_or in IN. destruct IN; [apply incl_appl | apply incl_appr]; auto.
Qed.

Lemma sel_dbargs_params:
  forall al e, In e (params_of_builtin_args al) ->
  incl (sel_dexpr e) (flat_map sel_dbarg al).
Proof.
  induction al as [| a al IH]; intros e IN.
  - contradiction.
  - change (In e (params_of_builtin_arg a ++ params_of_builtin_args al)) in IN.
    cbn [flat_map]. apply in_app_or in IN.
    destruct IN; [apply incl_appl; apply sel_dbarg_params | apply incl_appr]; auto.
Qed.

Lemma all_stmt_debug:
  forall L s k, incl (sel_dstmt s) L ->
  all_stmt (expr_debug_in L) (fun _ _ => True) (stmt_debug_in L) k s.
Proof.
  intros L. destruct (all_expr_debug L) as (DE & DEL & DC).
  generalize (all_exitexpr_debug L); intro DX.
  induction s; intros k H;
  try (destruct s0); try (destruct o);
  cbn [sel_dstmt] in *; split_incl;
  cbn [all_stmt stmt_debug_in]; auto 10.
  (* Sbuiltin *)
  split; auto. apply Forall_forall. intros a IN. apply DE.
  eapply incl_tran; [ apply sel_dbargs_params; eauto | auto ].
Qed.

(** Every variable that a builtin [EF_debug 2] of the RTL function
  names is a debug variable of the CminorSel function. *)

Theorem transl_function_debug:
  forall f tf, RTLgen.transl_function f = Errors.OK tf ->
  forall pc i, (RTL.fn_code tf)!pc = Some i ->
  incl (debug_setvar_ident i) (sel_debug_idents f).
Proof.
  intros f tf TR.
  apply transl_function_instrs_holds
    with (P := fun i => incl (debug_setvar_ident i) (sel_debug_idents f))
         (Q := expr_debug_in (sel_debug_idents f))
         (Qx := fun _ _ => True)
         (Qs := stmt_debug_in (sel_debug_idents f))
         (f := f); auto;
  try (intros; apply incl_nil_l).
  - apply all_stmt_debug. apply incl_refl.
Qed.

(** * The signatures of a translated function *)

(** The signature of an external call, of a call or of a tail call has
  no argument of type [Xany32]. *)

Definition expr_sig_ok (a: expr) : Prop :=
  match a with
  | Eexternal _ sg _ => sig_no_any32 sg
  | _ => True
  end.

Definition stmt_sig_ok (k: nat) (s: stmt) : Prop :=
  match s with
  | Scall _ sg _ _ | Stailcall sg _ _ => sig_no_any32 sg
  | _ => True
  end.

(** [split_andb] splits the hypotheses that a conjunction of tests
  holds, and turns the test of a signature into the condition of
  [RTLlimits]. *)

Ltac split_andb :=
  repeat match goal with
  | H: _ && _ = true |- _ => apply andb_prop in H; destruct H
  | H: sig_ok _ = true |- _ => apply sig_ok_correct in H
  end.

(** If the test of the signatures accepts an expression, every
  external call inside it has such a signature. *)

Lemma all_expr_sigs:
  (forall a, sel_sexpr a = true -> all_expr expr_sig_ok a)
  /\ (forall al, sel_sexprlist al = true -> all_exprlist expr_sig_ok al)
  /\ (forall c, sel_scond c = true -> all_condexpr expr_sig_ok c).
Proof.
  apply expr_exprlist_condexpr_ind; intros;
  cbn [sel_sexpr sel_sexprlist sel_scond] in *; split_andb;
  cbn [all_expr all_exprlist all_condexpr expr_sig_ok]; auto 10.
Qed.

Lemma all_exitexpr_sigs:
  forall k x, sel_sexit x = true ->
  all_exitexpr expr_sig_ok (fun _ _ => True) k x.
Proof.
  intros k. destruct all_expr_sigs as (SE & SEL & SC).
  induction x; intros; cbn [sel_sexit] in *; split_andb;
  cbn [all_exitexpr]; auto 10.
Qed.

(** The test accepts the expressions of the arguments of a builtin
  statement if it accepts these arguments. *)

Lemma sel_sbarg_params:
  forall a e, In e (params_of_builtin_arg a) -> sel_sbarg a = true ->
  sel_sexpr e = true.
Proof.
  induction a; cbn [params_of_builtin_arg sel_sbarg]; intros e IN T;
  try contradiction.
  - destruct IN as [E | []]. subst. auto.
  - apply andb_prop in T. destruct T. apply in_app_or in IN. destruct IN; auto.
  - apply andb_prop in T. destruct T. apply in_app_or in IN. destruct IN; auto.
Qed.

Lemma sel_sbargs_params:
  forall al e, In e (params_of_builtin_args al) -> forallb sel_sbarg al = true ->
  sel_sexpr e = true.
Proof.
  induction al as [| a al IH]; intros e IN T.
  - contradiction.
  - change (In e (params_of_builtin_arg a ++ params_of_builtin_args al)) in IN.
    cbn [forallb] in T. apply andb_prop in T. destruct T.
    apply in_app_or in IN. destruct IN; eauto using sel_sbarg_params.
Qed.

Lemma all_stmt_sigs:
  forall s k, sel_sstmt s = true ->
  all_stmt expr_sig_ok (fun _ _ => True) stmt_sig_ok k s.
Proof.
  destruct all_expr_sigs as (SE & SEL & SC).
  generalize all_exitexpr_sigs; intro SX.
  induction s; intros k H;
  try (destruct s0); try (destruct o);
  cbn [sel_sstmt] in *; split_andb;
  cbn [all_stmt stmt_sig_ok]; auto 10.
  (* Sbuiltin *)
  split; auto. apply Forall_forall. intros a IN. apply SE.
  eapply sel_sbargs_params; eauto.
Qed.

(** The RTL function satisfies the clause of [RTLlimits] on the
  signatures if the test accepts the CminorSel function. *)

Theorem transl_function_sigs:
  forall f tf, RTLgen.transl_function f = Errors.OK tf ->
  sel_sigs_ok f = true -> wf_sigs tf.
Proof.
  intros f tf TR T. unfold sel_sigs_ok in T. split_andb. split.
  - destruct (transl_function_shape f tf TR) as (nentry & rparams & s & inc & TF & E).
    subst tf. auto.
  - apply transl_function_instrs_holds
      with (P := instr_sig_ok)
           (Q := expr_sig_ok)
           (Qx := fun _ _ => True)
           (Qs := stmt_sig_ok)
           (f := f); auto;
    try (intros; exact I).
    apply all_stmt_sigs; auto.
Qed.

(** * The statement on the pass *)

Theorem rtlgen_keeps_csize_holds:
  rtlgen_keeps_csize.
Proof.
  intros p tp WF TR id tf IN.
  destruct (transform_partial_program_internal_inv _ _ _ _ _ _ _ _ TR IN)
    as (f & INF & TF).
  exists f. split; [exact INF | split; [| split]].
  - apply transl_function_weight; auto.
  - intros pc i v AT INV. exact (transl_function_debug f tf TF pc i AT v INV).
  - apply transl_function_sigs; auto.
Qed.
