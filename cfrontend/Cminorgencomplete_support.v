(** Completeness of the pass [Cminorgen]: shared definitions and lemmas.

  The lemmas of this file are about the functions of [Cminorgen]: the
  totality of the translation of statements, the shape of a translated
  function, the layout of the stack block, the exit environments and
  the tables of the switches, the traversals of a function body, and
  the global definitions of a translated program. *)

From Coq Require Import Permutation.
Require Import Coqlib Errors Maps Integers AST Linking Memdata Completeness.
Require Import Csharpminor Cminor Cminorgen.
Require Cminorgenproof.
Require Import Cminorgencomplete Selectioncomplete.

(** * Induction on statements and case lists *)

(** A statement of Csharpminor and the case list of a [Sswitch] are
  mutually recursive.  The combined scheme proves a property of the
  statements and a property of the case lists together. *)

Scheme stmt_ind2 := Induction for Csharpminor.stmt Sort Prop
  with lbl_stmt_ind2 := Induction for Csharpminor.lbl_stmt Sort Prop.
Combined Scheme stmt_lbl_stmt_ind from stmt_ind2, lbl_stmt_ind2.

(** * Totality of the translation of expressions and statements *)

Lemma transl_expr_total:
  forall cenv e, exists te, transl_expr cenv e = OK te.
Proof.
  induction e; simpl; eauto.
  - destruct IHe as [te E]; rewrite E; simpl; eauto.
  - destruct IHe1 as [t1 E1]; destruct IHe2 as [t2 E2]; rewrite E1, E2; simpl; eauto.
  - destruct IHe as [te E]; rewrite E; simpl; eauto.
Qed.

Lemma transl_exprlist_total:
  forall cenv el, exists tel, transl_exprlist cenv el = OK tel.
Proof.
  induction el as [| e el IH]; simpl.
  - eauto.
  - destruct (transl_expr_total cenv e) as [te E]; destruct IH as [tel El];
    rewrite E, El; simpl; eauto.
Qed.

Ltac transl_total :=
  repeat match goal with
  | [ |- context [match ?o with Some _ => _ | None => _ end] ] => destruct o
  | [ |- context [let (_, _) := switch_table ?l ?k in _] ] => destruct (switch_table l k)
  | [ |- context [transl_expr ?cenv ?e] ] =>
      let E := fresh "E" in
      destruct (transl_expr_total cenv e) as [? E]; rewrite E; simpl
  | [ |- context [transl_exprlist ?cenv ?el] ] =>
      let E := fresh "E" in
      destruct (transl_exprlist_total cenv el) as [? E]; rewrite E; simpl
  | [ H: forall cenv xenv, exists ts, transl_stmt cenv xenv ?s = OK ts
      |- context [transl_stmt ?cenv ?xenv ?s] ] =>
      let E := fresh "E" in
      destruct (H cenv xenv) as [? E]; rewrite E; simpl
  | [ H: forall cenv xenv body, exists ts, transl_lblstmt cenv xenv ?l body = OK ts
      |- context [transl_lblstmt ?cenv ?xenv ?l ?body] ] =>
      let E := fresh "E" in
      destruct (H cenv xenv body) as [? E]; rewrite E; simpl
  end; eauto.

Lemma transl_stmt_total:
  (forall s cenv xenv, exists ts, transl_stmt cenv xenv s = OK ts)
  /\ (forall ls cenv xenv body, exists ts, transl_lblstmt cenv xenv ls body = OK ts).
Proof.
  apply stmt_lbl_stmt_ind; simpl; intros; transl_total.
Qed.

(** * The shape of a translated function *)

Lemma transl_function_inv:
  forall f tf, transl_function f = OK tf ->
  exists cenv sz,
     build_compilenv f = (cenv, sz)
  /\ sz <= Ptrofs.max_unsigned
  /\ transl_stmt cenv nil (Csharpminor.fn_body f) = OK (Cminor.fn_body tf)
  /\ Cminor.fn_sig tf = Csharpminor.fn_sig f
  /\ Cminor.fn_params tf = Csharpminor.fn_params f
  /\ Cminor.fn_vars tf = Csharpminor.fn_temps f
  /\ Cminor.fn_stackspace tf = sz.
Proof.
  intros f tf TF. unfold transl_function in TF.
  destruct (build_compilenv f) as [cenv sz] eqn:BC.
  destruct (zle sz Ptrofs.max_unsigned) as [LE | GT]; try discriminate.
  unfold transl_funbody in TF. monadInv TF.
  exists cenv, sz. simpl. intuition auto.
Qed.

(** A function is translated as soon as its stack block is small enough. *)

Lemma transl_function_succeeds_from_bound:
  forall f, snd (build_compilenv f) <= Ptrofs.max_unsigned ->
  exists tf, transl_function f = OK tf
          /\ Cminor.fn_stackspace tf = snd (build_compilenv f).
Proof.
  intros f B. unfold transl_function.
  destruct (build_compilenv f) as [cenv sz] eqn:BC. simpl in B.
  destruct (zle sz Ptrofs.max_unsigned); [| lia].
  unfold transl_funbody.
  destruct (proj1 transl_stmt_total (Csharpminor.fn_body f) cenv nil) as [ts T].
  rewrite T. simpl. eauto.
Qed.

(** * The layout of the stack block *)

(** [padded vars] is the sum of [Cminorgencomplete.stack_bounded]: the
  size of each variable, taken as 0 if it is negative, plus 7 bytes. *)

Definition padded (vars: list (ident * Z)) : Z :=
  fold_right (fun (v: ident * Z) (n: Z) => Z.max 0 (snd v) + 7 + n) 0 vars.

Lemma block_alignment_range:
  forall sz, 1 <= min_safe_alignment sz <= 8.
Proof.
  unfold min_safe_alignment; intros.
  destruct (zlt sz 2); destruct (zlt sz 4); destruct (zlt sz 8); lia.
Qed.

Lemma assign_variables_bound:
  forall vars cenv sz, snd (assign_variables (cenv, sz) vars) <= sz + padded vars.
Proof.
  induction vars as [| [id s] vars IH]; intros.
  - simpl. lia.
  - replace (assign_variables (cenv, sz) ((id, s) :: vars))
       with (assign_variables (PTree.set id (align sz (min_safe_alignment s)) cenv,
                               align sz (min_safe_alignment s) + Z.max 0 s) vars)
       by reflexivity.
    change (padded ((id, s) :: vars)) with (Z.max 0 s + 7 + padded vars).
    generalize (block_alignment_range s). intro R.
    assert (L: align sz (min_safe_alignment s) < sz + min_safe_alignment s)
      by (apply align_lt; lia).
    eapply Z.le_trans.
    eexact (IH (PTree.set id (align sz (min_safe_alignment s)) cenv)
               (align sz (min_safe_alignment s) + Z.max 0 s)).
    generalize L R. generalize (align sz (min_safe_alignment s)) (min_safe_alignment s).
    intros a ba L' R'. lia.
Qed.

Lemma padded_perm:
  forall l1 l2, Permutation l1 l2 -> padded l1 = padded l2.
Proof.
  induction 1; unfold padded in *; simpl in *; lia.
Qed.

Lemma build_compilenv_bound:
  forall f, snd (build_compilenv f) <= padded (Csharpminor.fn_vars f).
Proof.
  intros. unfold build_compilenv.
  rewrite (padded_perm _ _ (VarSort.Permuted_sort (Csharpminor.fn_vars f))).
  eapply Z.le_trans.
  eexact (assign_variables_bound (VarSort.sort (Csharpminor.fn_vars f)) (PTree.empty Z) 0).
  lia.
Qed.

Lemma stack_bounded_layout:
  forall f, Cminorgencomplete.stack_bounded f ->
  snd (build_compilenv f) <= Ptrofs.max_signed
  /\ snd (build_compilenv f) <= Ptrofs.max_unsigned.
Proof.
  intros f SB.
  assert (P: padded (Csharpminor.fn_vars f) <= Ptrofs.max_signed) by exact SB.
  generalize (build_compilenv_bound f). generalize Ptrofs.max_signed_unsigned. lia.
Qed.

(** Every variable of the function has an offset in the compilation
  environment.  The converse is [Cminorgenproof.build_compilenv_domain]. *)

Lemma assign_variables_covers:
  forall vars cenv sz id,
  In id (map fst vars) \/ cenv!id <> None ->
  (fst (assign_variables (cenv, sz) vars))!id <> None.
Proof.
  induction vars as [| [id' s] vars IH]; intros cenv sz id H.
  - simpl in *. destruct H. contradiction. auto.
  - replace (assign_variables (cenv, sz) ((id', s) :: vars))
       with (assign_variables (PTree.set id' (align sz (min_safe_alignment s)) cenv,
                               align sz (min_safe_alignment s) + Z.max 0 s) vars)
       by reflexivity.
    apply IH. rewrite PTree.gsspec. simpl in H.
    destruct (peq id id').
    + right. congruence.
    + destruct H as [[E|I]|N]. congruence. left; auto. right; auto.
Qed.

Lemma build_compilenv_covers:
  forall f id, In id (map fst (Csharpminor.fn_vars f)) ->
  exists ofs, (fst (build_compilenv f))!id = Some ofs.
Proof.
  intros f id I.
  assert (I': In id (map fst (VarSort.sort (Csharpminor.fn_vars f)))).
  { eapply Permutation_in. apply Permutation_map. apply VarSort.Permuted_sort. auto. }
  assert (N: (fst (build_compilenv f))!id <> None)
    by exact (assign_variables_covers (VarSort.sort (Csharpminor.fn_vars f))
                                      (PTree.empty Z) 0 id (or_introl I')).
  destruct ((fst (build_compilenv f))!id) as [z|].
  - exists z; auto.
  - elim N; auto.
Qed.

(** * Exit environments and the tables of the switches *)

Lemma shift_exit_bound:
  forall xenv n,
  (n < length (filter (fun b: bool => b) xenv))%nat ->
  (shift_exit xenv n < length xenv)%nat.
Proof.
  induction xenv as [| b xenv IH]; simpl; intros n H.
  - lia.
  - destruct b; simpl in *.
    + destruct n as [| m]. lia.
      assert (shift_exit xenv m < length xenv)%nat by (apply IH; lia). lia.
    + assert (shift_exit xenv n < length xenv)%nat by (apply IH; lia). lia.
Qed.

(** [ncases ls] is the number of cases of the case list [ls]. *)

Fixpoint ncases (ls: Csharpminor.lbl_stmt) : nat :=
  match ls with
  | Csharpminor.LSnil => O
  | Csharpminor.LScons _ _ ls' => S (ncases ls')
  end.

Lemma switch_env_length:
  forall ls xenv, length (switch_env ls xenv) = (ncases ls + length xenv)%nat.
Proof.
  induction ls; simpl; intros; auto.
Qed.

Lemma switch_env_filter:
  forall ls xenv,
  filter (fun b: bool => b) (switch_env ls xenv) = filter (fun b: bool => b) xenv.
Proof.
  induction ls; simpl; intros; auto.
Qed.

(** The default and the actions of the table of a switch are exits to
  the blocks that the translation inserts around the switch. *)

Lemma switch_table_bounds:
  forall ls k,
  (snd (switch_table ls k) <= k + ncases ls)%nat
  /\ (forall key act, In (key, act) (fst (switch_table ls k)) -> (act < k + ncases ls)%nat).
Proof.
  induction ls as [| c s ls IH]; simpl; intros k.
  - split. lia. intros; contradiction.
  - destruct (IH (S k)) as [A B].
    destruct c as [ni|]; destruct (switch_table ls (S k)) as [tbl dfl]; simpl in *.
    + split. lia. intros key act [E|I]. inv E. lia. apply B in I. lia.
    + split. lia. intros key act I. apply B in I. lia.
Qed.

(** The keys of the table of a switch are keys of its cases. *)

Lemma switch_table_keys_in_range:
  forall m ls k key act,
  Cminorgencomplete.keys_in_range m ls ->
  In (key, act) (fst (switch_table ls k)) ->
  0 <= key < m.
Proof.
  induction ls as [| c s ls IH]; simpl; intros k key act KR I.
  - contradiction.
  - destruct c as [ni|]; destruct (switch_table ls (S k)) as [tbl dfl] eqn:ST; simpl in *.
    + destruct KR as [R KR]. generalize (IH (S k) key act KR). rewrite ST. simpl. intro IH'.
      destruct I as [E|I]. inv E. auto. auto.
    + generalize (IH (S k) key act KR). rewrite ST. simpl. auto.
Qed.

(** * The address of a global symbol *)

(** If the translation of an expression is the address of a symbol,
  the expression is the address of an identifier that has no offset in
  the compilation environment. *)

Lemma transl_expr_symbol_inv:
  forall cenv e id ofs,
  transl_expr cenv e = OK (Econst (Oaddrsymbol id ofs)) ->
  e = Csharpminor.Eaddrof id /\ cenv!id = None /\ ofs = Ptrofs.zero.
Proof.
  intros cenv e id ofs T.
  destruct e as [i | i | c | op e1 | op e1 e2 | ch e1]; simpl in T.
  - inv T.
  - unfold var_addr in T. destruct (cenv!i) as [z|] eqn:C; inv T. auto.
  - destruct c; inv T.
  - monadInv T.
  - monadInv T.
  - monadInv T.
Qed.

(** * Traversals of a function body *)

(** A property of every node of an expression passes to every node of
  its translation, if it passes from each node to its translation. *)

Lemma transl_expr_nodes:
  forall (P: Csharpminor.expr -> Prop) (P': Cminor.expr -> Prop) cenv,
  (forall e te, transl_expr cenv e = OK te -> P e -> P' te) ->
  forall e te,
  Cminorgencomplete.expr_nodes P e -> transl_expr cenv e = OK te ->
  Selectioncomplete.expr_nodes P' te.
Proof.
  intros P P' cenv HP.
  induction e as [id | id | c | op e1 IH1 | op e1 IH1 e2 IH2 | ch e1 IH1];
  intros te N T; generalize (HP _ _ T (proj1 N)); intro HD;
  simpl in N; destruct N as [_ N]; simpl in T.
  - inv T. simpl. auto.
  - inv T. unfold var_addr in *. destruct (cenv!id); simpl; auto.
  - inv T. simpl. auto.
  - monadInv T. simpl. auto.
  - monadInv T. destruct N. simpl. auto.
  - monadInv T. simpl. auto.
Qed.

Lemma transl_exprlist_forall:
  forall (P: Csharpminor.expr -> Prop) (P': Cminor.expr -> Prop) cenv,
  (forall e te, transl_expr cenv e = OK te -> P e -> P' te) ->
  forall el tel,
  Forall P el -> transl_exprlist cenv el = OK tel -> Forall P' tel.
Proof.
  intros P P' cenv HP. induction el as [| e el IH]; simpl; intros tel F T.
  - inv T. constructor.
  - monadInv T. inv F. constructor; eauto.
Qed.

(** A property of every expression that a statement carries passes to
  every expression of its translation, if it passes from each
  expression to its translation.  The second part is the same fact for
  the translation of a case list around the statement [body]. *)

Lemma transl_stmt_exprs_both:
  forall (P: Csharpminor.expr -> Prop) (P': Cminor.expr -> Prop) cenv,
  (forall e te, transl_expr cenv e = OK te -> P e -> P' te) ->
  (forall s xenv ts,
     Cminorgencomplete.stmt_exprs P s ->
     transl_stmt cenv xenv s = OK ts ->
     Selectioncomplete.stmt_exprs P' ts)
  /\ (forall ls xenv body ts,
     Cminorgencomplete.lbl_stmt_exprs P ls ->
     Selectioncomplete.stmt_exprs P' body ->
     transl_lblstmt cenv xenv ls body = OK ts ->
     Selectioncomplete.stmt_exprs P' ts).
Proof.
  intros P P' cenv HP. apply stmt_lbl_stmt_ind; simpl.
  - intros xenv ts _ T. inv T. exact I.
  - intros id e xenv ts N T. monadInv T. simpl. eauto.
  - intros ch e1 e2 xenv ts [N1 N2] T. monadInv T. simpl. eauto.
  - intros optid sg e el xenv ts [N1 N2] T. monadInv T. simpl.
    split. eauto. eapply transl_exprlist_forall; eauto.
  - intros optid ef el xenv ts N T. monadInv T. simpl.
    eapply transl_exprlist_forall; eauto.
  - intros s1 IH1 s2 IH2 xenv ts [N1 N2] T. monadInv T. simpl. eauto.
  - intros e s1 IH1 s2 IH2 xenv ts [N0 [N1 N2]] T. monadInv T. simpl. eauto 10.
  - intros s IH xenv ts N T. monadInv T. simpl. eauto.
  - intros s IH xenv ts N T. monadInv T. simpl. eauto.
  - intros n xenv ts _ T. inv T. exact I.
  - intros long e ls IH xenv ts [N1 N2] T.
    destruct (switch_table ls O) as [tbl dfl]. monadInv T.
    eapply IH; [exact N2 | | eexact EQ0]. simpl. eauto.
  - intros o xenv ts N T. destruct o; monadInv T; simpl; eauto.
  - intros lbl s IH xenv ts N T. monadInv T. simpl. eauto.
  - intros lbl xenv ts _ T. inv T. exact I.
  - intros xenv body ts _ B T. inv T. simpl. auto.
  - intros c s IHs ls IHls xenv body ts [N1 N2] B T. monadInv T.
    eapply IHls; [exact N2 | | eexact EQ0]. simpl. eauto.
Qed.

Lemma transl_stmt_exprs:
  forall (P: Csharpminor.expr -> Prop) (P': Cminor.expr -> Prop) cenv,
  (forall e te, transl_expr cenv e = OK te -> P e -> P' te) ->
  forall s xenv ts,
  Cminorgencomplete.stmt_exprs P s ->
  transl_stmt cenv xenv s = OK ts ->
  Selectioncomplete.stmt_exprs P' ts.
Proof.
  intros P P' cenv HP. exact (proj1 (transl_stmt_exprs_both P P' cenv HP)).
Qed.

(** The two traversals together: a property of every node of every
  expression that a statement carries. *)

Lemma transl_stmt_expr_nodes:
  forall (P: Csharpminor.expr -> Prop) (P': Cminor.expr -> Prop) cenv,
  (forall e te, transl_expr cenv e = OK te -> P e -> P' te) ->
  forall s xenv ts,
  Cminorgencomplete.stmt_exprs (Cminorgencomplete.expr_nodes P) s ->
  transl_stmt cenv xenv s = OK ts ->
  Selectioncomplete.stmt_exprs (Selectioncomplete.expr_nodes P') ts.
Proof.
  intros P P' cenv HP. apply transl_stmt_exprs.
  intros e te T N. eapply transl_expr_nodes; eauto.
Qed.

(** [is_switch s]: the statement [s] is a [Sswitch]. *)

Definition is_switch (s: Csharpminor.stmt) : Prop :=
  match s with Csharpminor.Sswitch _ _ _ => True | _ => False end.

(** A property [Q] of every node of a statement gives a property [Q']
  of every node of its translation, if [Q'] holds of the statements
  that the translation of a switch inserts ([Sskip], [Sseq], [Sblock]),
  of the Cminor switch that translates a switch with [Q], and of the
  translation of every other statement with [Q].  The second part is
  the same fact for the translation of a case list around the
  statement [body]. *)

Lemma transl_stmt_nodes_both:
  forall (Q: Csharpminor.stmt -> Prop) (Q': Cminor.stmt -> Prop) cenv,
  Q' Cminor.Sskip ->
  (forall s1 s2, Q' (Cminor.Sseq s1 s2)) ->
  (forall s1, Q' (Cminor.Sblock s1)) ->
  (forall long e ls te,
     Q (Csharpminor.Sswitch long e ls) -> transl_expr cenv e = OK te ->
     Q' (Cminor.Sswitch long te (fst (switch_table ls O)) (snd (switch_table ls O)))) ->
  (forall s xenv ts,
     ~ is_switch s -> transl_stmt cenv xenv s = OK ts -> Q s -> Q' ts) ->
  (forall s xenv ts,
     Cminorgencomplete.stmt_nodes Q s ->
     transl_stmt cenv xenv s = OK ts ->
     Selectioncomplete.stmt_nodes Q' ts)
  /\ (forall ls xenv body ts,
     Cminorgencomplete.lbl_stmt_nodes Q ls ->
     Selectioncomplete.stmt_nodes Q' body ->
     transl_lblstmt cenv xenv ls body = OK ts ->
     Selectioncomplete.stmt_nodes Q' ts).
Proof.
  intros Q Q' cenv QSKIP QSEQ QBLOCK QSWITCH QOTHER.
  assert (HEAD: forall s xenv ts,
            transl_stmt cenv xenv s = OK ts ->
            Cminorgencomplete.stmt_nodes Q s -> ~ is_switch s -> Q' ts).
  { intros s xenv ts T N NS. apply (QOTHER s xenv ts NS T).
    destruct s; exact (proj1 N). }
  apply stmt_lbl_stmt_ind.
  - intros xenv ts N T. generalize (HEAD _ _ _ T N (fun x => x)); intro HD.
    simpl in T. inv T. simpl. auto.
  - intros id e xenv ts N T. generalize (HEAD _ _ _ T N (fun x => x)); intro HD.
    monadInv T. simpl. auto.
  - intros ch e1 e2 xenv ts N T. generalize (HEAD _ _ _ T N (fun x => x)); intro HD.
    monadInv T. simpl. auto.
  - intros optid sg e el xenv ts N T. generalize (HEAD _ _ _ T N (fun x => x)); intro HD.
    monadInv T. simpl. auto.
  - intros optid ef el xenv ts N T. generalize (HEAD _ _ _ T N (fun x => x)); intro HD.
    monadInv T. simpl. auto.
  - intros s1 IH1 s2 IH2 xenv ts N T. generalize (HEAD _ _ _ T N (fun x => x)); intro HD.
    simpl in N. destruct N as [_ [N1 N2]]. monadInv T. simpl. eauto.
  - intros e s1 IH1 s2 IH2 xenv ts N T. generalize (HEAD _ _ _ T N (fun x => x)); intro HD.
    simpl in N. destruct N as [_ [N1 N2]]. monadInv T. simpl. eauto.
  - intros s IH xenv ts N T. generalize (HEAD _ _ _ T N (fun x => x)); intro HD.
    simpl in N. destruct N as [_ N1]. monadInv T. simpl. eauto.
  - intros s IH xenv ts N T. generalize (HEAD _ _ _ T N (fun x => x)); intro HD.
    simpl in N. destruct N as [_ N1]. monadInv T. simpl. eauto.
  - intros n xenv ts N T. generalize (HEAD _ _ _ T N (fun x => x)); intro HD.
    simpl in T. inv T. simpl. auto.
  - intros long e ls IH xenv ts N T. simpl in N. destruct N as [N0 N1]. simpl in T.
    destruct (switch_table ls O) as [tbl dfl] eqn:ST. monadInv T.
    eapply IH; [exact N1 | | eexact EQ0].
    simpl. split; auto.
    generalize (QSWITCH long e ls x N0 EQ). rewrite ST. simpl. auto.
  - intros o xenv ts N T. generalize (HEAD _ _ _ T N (fun x => x)); intro HD.
    simpl in T. destruct o; monadInv T; simpl; auto.
  - intros lbl s IH xenv ts N T. generalize (HEAD _ _ _ T N (fun x => x)); intro HD.
    simpl in N. destruct N as [_ N1]. monadInv T. simpl. eauto.
  - intros lbl xenv ts N T. generalize (HEAD _ _ _ T N (fun x => x)); intro HD.
    simpl in T. inv T. simpl. auto.
  - intros xenv body ts _ B T. simpl in T. inv T. simpl. auto.
  - intros c s IHs ls IHls xenv body ts N B T. simpl in N. destruct N as [N1 N2].
    monadInv T. eapply IHls; [exact N2 | | eexact EQ0]. simpl. eauto.
Qed.

Lemma transl_stmt_nodes:
  forall (Q: Csharpminor.stmt -> Prop) (Q': Cminor.stmt -> Prop) cenv,
  Q' Cminor.Sskip ->
  (forall s1 s2, Q' (Cminor.Sseq s1 s2)) ->
  (forall s1, Q' (Cminor.Sblock s1)) ->
  (forall long e ls te,
     Q (Csharpminor.Sswitch long e ls) -> transl_expr cenv e = OK te ->
     Q' (Cminor.Sswitch long te (fst (switch_table ls O)) (snd (switch_table ls O)))) ->
  (forall s xenv ts,
     ~ is_switch s -> transl_stmt cenv xenv s = OK ts -> Q s -> Q' ts) ->
  forall s xenv ts,
  Cminorgencomplete.stmt_nodes Q s ->
  transl_stmt cenv xenv s = OK ts ->
  Selectioncomplete.stmt_nodes Q' ts.
Proof.
  intros Q Q' cenv QSKIP QSEQ QBLOCK QSWITCH QOTHER.
  exact (proj1 (transl_stmt_nodes_both Q Q' cenv QSKIP QSEQ QBLOCK QSWITCH QOTHER)).
Qed.

(** The case analysis behind the last hypothesis of [transl_stmt_nodes]:
  [T] is the translation of a statement and [NS] says that this
  statement is no switch.  One goal remains for each other statement,
  with [T] replaced by the translations of its components. *)

Ltac transl_stmt_cases NS T :=
  match type of T with
  | transl_stmt _ _ ?s = OK _ =>
      destruct s; simpl in T; try (elim NS; exact I);
      try match type of T with
          | match ?o with Some _ => _ | None => _ end = OK _ => destruct o
          end;
      monadInv T
  end.

(** Every node of every statement satisfies the property that is true
  of every statement. *)

Lemma stmt_nodes_true:
  (forall s, Cminorgencomplete.stmt_nodes (fun _ => True) s)
  /\ (forall ls, Cminorgencomplete.lbl_stmt_nodes (fun _ => True) ls).
Proof.
  apply stmt_lbl_stmt_ind; simpl; auto.
Qed.

(** * The global definitions of a translated program *)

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

(** The translation keeps the names of the definitions, the entry
  point, the public identifiers and the number of definitions. *)

Lemma program_names:
  forall p tp, transl_program p = OK tp ->
     prog_defs_names tp = prog_defs_names p
  /\ prog_main tp = prog_main p
  /\ prog_public tp = prog_public p
  /\ length (prog_defs tp) = length (prog_defs p).
Proof.
  intros p tp T. apply Cminorgenproof.transf_program_match in T.
  destruct T as [D [M PU]].
  destruct (forall2_map_fst _ _ _ _ _ D) as [E L]. { intros x y [E _]. auto. }
  split; [| split; [auto | split; [auto |]]].
  - unfold prog_defs_names. symmetry. exact E.
  - symmetry. exact L.
Qed.

(** An identifier names the same external function, if any, in the
  two programs. *)

Lemma defmap_external:
  forall p tp id ef, transl_program p = OK tp ->
  ((prog_defmap tp)!id = Some (Gfun (External ef))
   <-> (prog_defmap p)!id = Some (Gfun (External ef))).
Proof.
  intros p tp id ef T. apply Cminorgenproof.transf_program_match in T.
  generalize (Linking.match_program_defmap _ _ _ _ _ T id). intro R.
  split; intro E; rewrite E in R; inversion R as [| x y M]; subst;
  inversion M as [ctx' f1 f2 LO MF | v1 v2 MV]; subst; simpl in MF.
  - destruct f1 as [f|e]; simpl in MF. monadInv MF. inv MF. auto.
  - inv MF. auto.
Qed.

(** Every internal function of the translated program is the
  translation of an internal function of the source program, defined
  under the same identifier. *)

Lemma internal_function_source:
  forall p tp id tf, transl_program p = OK tp ->
  In (id, Gfun (Internal tf)) (prog_defs tp) ->
  exists f, In (id, Gfun (Internal f)) (prog_defs p) /\ transl_function f = OK tf.
Proof.
  intros p tp id tf T I. apply Cminorgenproof.transf_program_match in T.
  destruct T as [D _].
  exploit list_forall2_in_right; eauto. intros [[id' g] [I' [E M]]].
  simpl in E, M. subst id'.
  inversion M as [ctx' f1 f2 LO MF | v1 v2 MV]; subst; simpl in MF.
  destruct f1 as [f|e]; simpl in MF; monadInv MF. exists f; split; auto.
Qed.

(** Every variable of the translated program is a variable of the
  source program, defined under the same identifier. *)

Lemma variable_source:
  forall p tp id v, transl_program p = OK tp ->
  In (id, Gvar v) (prog_defs tp) -> In (id, Gvar v) (prog_defs p).
Proof.
  intros p tp id v T I. apply Cminorgenproof.transf_program_match in T.
  destruct T as [D _].
  exploit list_forall2_in_right; eauto. intros [[id' g] [I' [E M]]].
  simpl in E, M. subst id'.
  inversion M as [ctx' f1 f2 LO MF | v1 v2 MV]; subst.
  inversion MV; subst. exact I'.
Qed.

(** The clauses of [Completeness] on the global identifiers pass from
  the source program to the translated program. *)

Lemma global_defined_preserved:
  forall p tp id, transl_program p = OK tp ->
  global_defined p id -> global_defined tp id.
Proof.
  intros p tp id T D. destruct (program_names _ _ T) as [N [M _]].
  unfold global_defined in *. destruct D as [D|D].
  - left. change (In id (prog_defs_names tp)). rewrite N. exact D.
  - right. change (id = prog_main tp). rewrite M. exact D.
Qed.

Lemma global_usable_preserved:
  forall p tp id, transl_program p = OK tp ->
  global_usable p id -> global_usable tp id.
Proof.
  intros p tp id T [D K]. split.
  - eapply global_defined_preserved; eauto.
  - intro K'. apply K. destruct K' as [name [sg [bf [E B]]]].
    exists name, sg, bf. split; auto.
    apply (defmap_external _ _ _ _ T). exact E.
Qed.

(** The translation of a program succeeds as soon as the translation
  of each of its internal functions succeeds. *)

Lemma transf_globdefs_succeeds:
  forall (l: list (ident * globdef Csharpminor.fundef unit)),
  (forall id f, In (id, Gfun (Internal f)) l -> exists tf, transl_function f = OK tf) ->
  exists l', transf_globdefs (fun (i: ident) (f: Csharpminor.fundef) => transl_fundef f)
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

Lemma transl_program_succeeds:
  forall p: Csharpminor.program,
  (forall id f, In (id, Gfun (Internal f)) (prog_defs p) ->
   exists tf, transl_function f = OK tf) ->
  exists tp, transl_program p = OK tp.
Proof.
  intros p H. unfold transl_program, transform_partial_program, transform_partial_program2.
  destruct (transf_globdefs_succeeds (prog_defs p) H) as [l' E]. rewrite E. simpl. eauto.
Qed.

Lemma list_length_z_length:
  forall (A: Type) (l: list A), list_length_z l = Z.of_nat (length l).
Proof.
  induction l; simpl. reflexivity. rewrite list_length_z_cons. lia.
Qed.
