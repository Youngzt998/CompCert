(** The clause of CompCert C on the size of a function: [Cminorgen]
  keeps the weight, the debug variables and the test of the signatures
  of a function.

  [Csizecomplete_measures] defines, for Csharpminor and for Cminor,
  the weight of a function, the list of its debug variables and the
  test that no signature has an argument of type [Xany32].  This file
  proves [Csizecomplete_passes.cminorgen_keeps_csize]
  ([cminorgen_keeps_csize_holds]): every internal function of the
  Cminor program that [Cminorgen.transl_program] returns is the
  translation of an internal function of the Csharpminor program of
  the same name, its weight is at most the weight of this function,
  its debug variables are among the debug variables of this function,
  and its signatures pass the test if the signatures of this function
  pass it.  The proof holds for every Csharpminor program on which
  the pass succeeds.

  The file defines [csh_wls_stmts], the sum of the weights of the
  statements of the cases of a switch, and it proves, for the
  functions of [Cminorgen]:
  - the weight of the translation of an expression is at most the
    weight of the expression ([transl_expr_weight]): the address of a
    variable becomes the address of a stack slot or of a symbol, and
    every other construct becomes the same construct of Cminor;
  - the translation of a list of expressions has the length of the
    list and at most its weight ([transl_exprlist_weight]);
  - the weight of the translation of a statement is at most the weight
    of the statement ([transl_stmt_weight]).  For a switch, the table
    of the Cminor switch has at most one entry per case of the
    Csharpminor switch ([switch_table_length]), and the blocks that
    the translation writes around the switch add no weight;
  - the translation of a statement has the debug variables of the
    statement, in the same order ([transl_stmt_debug]), and its
    signatures pass the test exactly when those of the statement pass
    it ([transl_stmt_sigs]);
  - the three facts for the translation of a function
    ([transl_function_keeps]). *)

Require Import Coqlib Maps AST Errors.
Require Csharpminor Cminor.
Require Import Cminorgen.
Require Cminorgencomplete_support.
Require Import Csizecomplete_measures Csizecomplete_support Csizecomplete_passes.

Local Open Scope Z_scope.

(** * Expressions *)

(** The address of a variable is the address of a stack slot, of
  weight 5, or the address of a symbol, of weight 10. *)

Lemma var_addr_weight:
  forall cenv id, cm_wexpr (var_addr cenv id) <= 10.
Proof.
  intros. unfold var_addr. destruct (cenv!id); cbn [cm_wexpr cm_wconst]; lia.
Qed.

Lemma transl_constant_weight:
  forall c, cm_wconst (transl_constant c) = 5.
Proof.
  destruct c; reflexivity.
Qed.

Lemma transl_expr_weight:
  forall cenv e te, transl_expr cenv e = OK te -> cm_wexpr te <= csh_wexpr e.
Proof.
  induction e; intros te TR; cbn [csh_wexpr].
- inv TR. cbn [cm_wexpr]. lia.
- inv TR. apply var_addr_weight.
- inv TR. cbn [cm_wexpr]. rewrite transl_constant_weight. lia.
- monadInv TR. cbn [cm_wexpr]. generalize (IHe _ EQ). lia.
- monadInv TR. cbn [cm_wexpr]. generalize (IHe1 _ EQ) (IHe2 _ EQ1). lia.
- monadInv TR. cbn [cm_wexpr]. generalize (IHe _ EQ). lia.
Qed.

Lemma transl_exprlist_weight:
  forall cenv el tel, transl_exprlist cenv el = OK tel ->
  cm_wexprlist tel <= csh_wexprlist el /\ list_length_z tel = list_length_z el.
Proof.
  induction el as [|e el IH]; intros tel TR.
- inv TR. split; [apply Z.le_refl | reflexivity].
- monadInv TR. destruct (IH _ EQ1) as (W & L).
  rewrite !list_length_z_cons.
  unfold cm_wexprlist, csh_wexprlist in *. cbn [fold_right].
  generalize (transl_expr_weight _ _ _ EQ). lia.
Qed.

(** * Statements *)

(** [csh_wls_stmts ls] is the sum of the weights of the statements of
  the cases [ls] of a switch.  The weight [csh_wls ls] of the cases
  adds 40 for each case. *)

Fixpoint csh_wls_stmts (ls: Csharpminor.lbl_stmt) : Z :=
  match ls with
  | Csharpminor.LSnil => 0
  | Csharpminor.LScons _ s ls' => csh_wstmt s + csh_wls_stmts ls'
  end.

(** The table of the Cminor switch has at most one entry per case of
  the Csharpminor switch: [csh_wls ls] is at least 40 for each entry
  of the table plus the weights of the statements of the cases. *)

Lemma switch_table_length:
  forall ls k,
  40 * list_length_z (fst (switch_table ls k)) + csh_wls_stmts ls <= csh_wls ls.
Proof.
  induction ls as [|c s ls IH]; intros k; cbn [switch_table csh_wls csh_wls_stmts].
- cbn [fst]. change (list_length_z (@nil (Z * nat))) with 0. lia.
- generalize (IH (S k)). destruct (switch_table ls (S k)) as [tbl dfl].
  destruct c as [ni|]; cbn [fst]; try rewrite list_length_z_cons; lia.
Qed.

(** The weight of the translation of a statement is at most the weight
  of the statement.  The translation of the cases of a switch around
  the statement [body] weighs at most [body] and the statements of the
  cases. *)

Lemma transl_stmt_lblstmt_weight:
  (forall s cenv xenv ts,
   transl_stmt cenv xenv s = OK ts -> cm_wstmt ts <= csh_wstmt s)
  /\
  (forall ls cenv xenv body ts,
   transl_lblstmt cenv xenv ls body = OK ts ->
   cm_wstmt ts <= cm_wstmt body + csh_wls_stmts ls).
Proof.
  apply Cminorgencomplete_support.stmt_lbl_stmt_ind.
- (* Sskip *)
  intros cenv xenv ts TR. inv TR. cbn [cm_wstmt csh_wstmt]. lia.
- (* Sset *)
  intros id e cenv xenv ts TR. monadInv TR. cbn [cm_wstmt csh_wstmt].
  eapply transl_expr_weight; eauto.
- (* Sstore *)
  intros chunk e1 e2 cenv xenv ts TR. monadInv TR. cbn [cm_wstmt csh_wstmt].
  generalize (transl_expr_weight _ _ _ EQ) (transl_expr_weight _ _ _ EQ1). lia.
- (* Scall *)
  intros optid sg e el cenv xenv ts TR. monadInv TR. cbn [cm_wstmt csh_wstmt].
  destruct (transl_exprlist_weight _ _ _ EQ1) as (W & L). rewrite L.
  generalize (transl_expr_weight _ _ _ EQ). lia.
- (* Sbuiltin *)
  intros optid ef el cenv xenv ts TR. monadInv TR. cbn [cm_wstmt csh_wstmt].
  destruct (transl_exprlist_weight _ _ _ EQ) as (W & L). rewrite L. lia.
- (* Sseq *)
  intros s1 IH1 s2 IH2 cenv xenv ts TR. monadInv TR. cbn [cm_wstmt csh_wstmt].
  generalize (IH1 _ _ _ EQ) (IH2 _ _ _ EQ1). lia.
- (* Sifthenelse *)
  intros e s1 IH1 s2 IH2 cenv xenv ts TR. monadInv TR. cbn [cm_wstmt csh_wstmt].
  generalize (transl_expr_weight _ _ _ EQ) (IH1 _ _ _ EQ1) (IH2 _ _ _ EQ0). lia.
- (* Sloop *)
  intros s IH cenv xenv ts TR. monadInv TR. cbn [cm_wstmt csh_wstmt].
  generalize (IH _ _ _ EQ). lia.
- (* Sblock *)
  intros s IH cenv xenv ts TR. monadInv TR. cbn [cm_wstmt csh_wstmt].
  eapply IH; eauto.
- (* Sexit *)
  intros n cenv xenv ts TR. inv TR. cbn [cm_wstmt csh_wstmt]. lia.
- (* Sswitch *)
  intros long e ls IH cenv xenv ts TR. cbn [transl_stmt] in TR.
  generalize (switch_table_length ls O).
  destruct (switch_table ls O) as [tbl dfl]. cbn [fst]. intros LEN.
  monadInv TR. apply IH in EQ0.
  cbn [cm_wstmt csh_wstmt] in *. unfold cm_wswitch in EQ0.
  generalize (transl_expr_weight _ _ _ EQ). lia.
- (* Sreturn *)
  intros o cenv xenv ts TR. destruct o as [e|].
  + monadInv TR. cbn [cm_wstmt csh_wstmt]. eapply transl_expr_weight; eauto.
  + inv TR. cbn [cm_wstmt csh_wstmt]. lia.
- (* Slabel *)
  intros lbl s IH cenv xenv ts TR. monadInv TR. cbn [cm_wstmt csh_wstmt].
  generalize (IH _ _ _ EQ). lia.
- (* Sgoto *)
  intros lbl cenv xenv ts TR. inv TR. cbn [cm_wstmt csh_wstmt]. lia.
- (* LSnil *)
  intros cenv xenv body ts TR. inv TR. cbn [cm_wstmt csh_wls_stmts]. lia.
- (* LScons *)
  intros c s IH1 ls IH2 cenv xenv body ts TR. monadInv TR.
  apply IH2 in EQ0. cbn [cm_wstmt csh_wls_stmts] in *.
  generalize (IH1 _ _ _ EQ). lia.
Qed.

Lemma transl_stmt_weight:
  forall s cenv xenv ts,
  transl_stmt cenv xenv s = OK ts -> cm_wstmt ts <= csh_wstmt s.
Proof.
  exact (proj1 transl_stmt_lblstmt_weight).
Qed.

(** The debug variables of the translation of a statement are those
  of the statement, in the same order.  The translation of the cases
  of a switch around the statement [body] has the debug variables of
  [body], then those of the cases. *)

Lemma transl_stmt_lblstmt_debug:
  (forall s cenv xenv ts,
   transl_stmt cenv xenv s = OK ts -> cm_dstmt ts = csh_dstmt s)
  /\
  (forall ls cenv xenv body ts,
   transl_lblstmt cenv xenv ls body = OK ts ->
   cm_dstmt ts = cm_dstmt body ++ csh_dls ls).
Proof.
  apply Cminorgencomplete_support.stmt_lbl_stmt_ind.
- (* Sskip *)
  intros cenv xenv ts TR. inv TR. reflexivity.
- (* Sset *)
  intros id e cenv xenv ts TR. monadInv TR. reflexivity.
- (* Sstore *)
  intros chunk e1 e2 cenv xenv ts TR. monadInv TR. reflexivity.
- (* Scall *)
  intros optid sg e el cenv xenv ts TR. monadInv TR. reflexivity.
- (* Sbuiltin *)
  intros optid ef el cenv xenv ts TR. monadInv TR. reflexivity.
- (* Sseq *)
  intros s1 IH1 s2 IH2 cenv xenv ts TR. monadInv TR. cbn [cm_dstmt csh_dstmt].
  rewrite (IH1 _ _ _ EQ), (IH2 _ _ _ EQ1). reflexivity.
- (* Sifthenelse *)
  intros e s1 IH1 s2 IH2 cenv xenv ts TR. monadInv TR. cbn [cm_dstmt csh_dstmt].
  rewrite (IH1 _ _ _ EQ1), (IH2 _ _ _ EQ0). reflexivity.
- (* Sloop *)
  intros s IH cenv xenv ts TR. monadInv TR. cbn [cm_dstmt csh_dstmt].
  eapply IH; eauto.
- (* Sblock *)
  intros s IH cenv xenv ts TR. monadInv TR. cbn [cm_dstmt csh_dstmt].
  eapply IH; eauto.
- (* Sexit *)
  intros n cenv xenv ts TR. inv TR. reflexivity.
- (* Sswitch *)
  intros long e ls IH cenv xenv ts TR. cbn [transl_stmt] in TR.
  destruct (switch_table ls O) as [tbl dfl].
  monadInv TR. apply IH in EQ0. rewrite EQ0. reflexivity.
- (* Sreturn *)
  intros o cenv xenv ts TR. destruct o as [e|].
  + monadInv TR. reflexivity.
  + inv TR. reflexivity.
- (* Slabel *)
  intros lbl s IH cenv xenv ts TR. monadInv TR. cbn [cm_dstmt csh_dstmt].
  eapply IH; eauto.
- (* Sgoto *)
  intros lbl cenv xenv ts TR. inv TR. reflexivity.
- (* LSnil *)
  intros cenv xenv body ts TR. inv TR. reflexivity.
- (* LScons *)
  intros c s IH1 ls IH2 cenv xenv body ts TR. monadInv TR.
  apply IH2 in EQ0. rewrite EQ0. cbn [cm_dstmt csh_dls].
  rewrite (IH1 _ _ _ EQ). rewrite app_ass. reflexivity.
Qed.

Lemma transl_stmt_debug:
  forall s cenv xenv ts,
  transl_stmt cenv xenv s = OK ts -> cm_dstmt ts = csh_dstmt s.
Proof.
  exact (proj1 transl_stmt_lblstmt_debug).
Qed.

(** The signatures of the calls of the translation of a statement
  pass the test exactly when those of the statement pass it: the
  translation keeps the signature of a call and writes no other call. *)

Lemma transl_stmt_lblstmt_sigs:
  (forall s cenv xenv ts,
   transl_stmt cenv xenv s = OK ts -> cm_sstmt ts = csh_sstmt s)
  /\
  (forall ls cenv xenv body ts,
   transl_lblstmt cenv xenv ls body = OK ts ->
   cm_sstmt ts = cm_sstmt body && csh_sls ls).
Proof.
  apply Cminorgencomplete_support.stmt_lbl_stmt_ind.
- (* Sskip *)
  intros cenv xenv ts TR. inv TR. reflexivity.
- (* Sset *)
  intros id e cenv xenv ts TR. monadInv TR. reflexivity.
- (* Sstore *)
  intros chunk e1 e2 cenv xenv ts TR. monadInv TR. reflexivity.
- (* Scall *)
  intros optid sg e el cenv xenv ts TR. monadInv TR. reflexivity.
- (* Sbuiltin *)
  intros optid ef el cenv xenv ts TR. monadInv TR. reflexivity.
- (* Sseq *)
  intros s1 IH1 s2 IH2 cenv xenv ts TR. monadInv TR. cbn [cm_sstmt csh_sstmt].
  rewrite (IH1 _ _ _ EQ), (IH2 _ _ _ EQ1). reflexivity.
- (* Sifthenelse *)
  intros e s1 IH1 s2 IH2 cenv xenv ts TR. monadInv TR. cbn [cm_sstmt csh_sstmt].
  rewrite (IH1 _ _ _ EQ1), (IH2 _ _ _ EQ0). reflexivity.
- (* Sloop *)
  intros s IH cenv xenv ts TR. monadInv TR. cbn [cm_sstmt csh_sstmt].
  eapply IH; eauto.
- (* Sblock *)
  intros s IH cenv xenv ts TR. monadInv TR. cbn [cm_sstmt csh_sstmt].
  eapply IH; eauto.
- (* Sexit *)
  intros n cenv xenv ts TR. inv TR. reflexivity.
- (* Sswitch *)
  intros long e ls IH cenv xenv ts TR. cbn [transl_stmt] in TR.
  destruct (switch_table ls O) as [tbl dfl].
  monadInv TR. apply IH in EQ0. rewrite EQ0. reflexivity.
- (* Sreturn *)
  intros o cenv xenv ts TR. destruct o as [e|].
  + monadInv TR. reflexivity.
  + inv TR. reflexivity.
- (* Slabel *)
  intros lbl s IH cenv xenv ts TR. monadInv TR. cbn [cm_sstmt csh_sstmt].
  eapply IH; eauto.
- (* Sgoto *)
  intros lbl cenv xenv ts TR. inv TR. reflexivity.
- (* LSnil *)
  intros cenv xenv body ts TR. inv TR. reflexivity.
- (* LScons *)
  intros c s IH1 ls IH2 cenv xenv body ts TR. monadInv TR.
  apply IH2 in EQ0. rewrite EQ0. cbn [cm_sstmt csh_sls].
  rewrite (IH1 _ _ _ EQ). rewrite andb_assoc. reflexivity.
Qed.

Lemma transl_stmt_sigs:
  forall s cenv xenv ts,
  transl_stmt cenv xenv s = OK ts -> cm_sstmt ts = csh_sstmt s.
Proof.
  exact (proj1 transl_stmt_lblstmt_sigs).
Qed.

(** * Functions *)

(** The translation of a function keeps the parameters and the
  signature and translates the body: its weight is at most the weight
  of the function, its body has the debug variables of the body of the
  function, and its signatures pass the test exactly when those of the
  function pass it. *)

Lemma transl_function_keeps:
  forall f tf, transl_function f = OK tf ->
     cm_weight tf <= csh_weight f
  /\ cm_dstmt (Cminor.fn_body tf) = csh_dstmt (Csharpminor.fn_body f)
  /\ cm_sigs_ok tf = csh_sigs_ok f.
Proof.
  intros f tf TF.
  destruct (Cminorgencomplete_support.transl_function_inv _ _ TF)
    as (cenv & sz & BC & SZ & TB & SIG & PAR & VARS & STK).
  split; [|split].
- unfold cm_weight, csh_weight. rewrite PAR.
  generalize (transl_stmt_weight _ _ _ _ TB). lia.
- eapply transl_stmt_debug; eauto.
- unfold cm_sigs_ok, csh_sigs_ok. rewrite SIG.
  rewrite (transl_stmt_sigs _ _ _ _ TB). reflexivity.
Qed.

(** * Programs *)

(** An internal function of the Cminor program is the translation of
  an internal function of the Csharpminor program of the same name
  ([Csizecomplete_support.transform_partial_program_internal_inv]),
  and the external functions of the Cminor program are external
  functions of the Csharpminor program
  ([Csizecomplete_support.debug_externals_cminorgen]). *)

Theorem cminorgen_keeps_csize_holds:
  cminorgen_keeps_csize.
Proof.
  intros p tp WF TR id tf IN.
  destruct (transform_partial_program_internal_inv _ _ _ _ _ _ _ _ TR IN)
    as (f & INF & TF).
  destruct (transl_function_keeps _ _ TF) as (W & D & S).
  exists f. split; [exact INF|]. split; [exact W|]. split.
- unfold cm_debug_idents, csh_debug_idents. rewrite D. apply incl_app.
  + apply incl_appl. apply incl_refl.
  + apply incl_appr. apply debug_externals_cminorgen. exact TR.
- intros OKF. rewrite S. exact OKF.
Qed.
