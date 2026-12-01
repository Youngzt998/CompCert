(** Completeness of the pass [Cminorgen]: proof of the statement.

  [Cminorgen.transl_program] succeeds on every well-formed Csharpminor
  program, and the Cminor program that it returns is well formed.  The
  pass fails at one place: the test of the size of the stack block of a
  function.  The clause [stack_bounded] bounds this size. *)

Require Import Coqlib Errors Maps Integers AST Iteration Completeness.
Require Import Csharpminor Cminor Cminorgen.
Require Cminortyping.
Require Import Cminorgencomplete Selectioncomplete.
Require Import Cminorgencomplete_support.

(** * Typing *)

(** The translation of a well-typed expression has the same type under
  the same assignment of types to the temporaries. *)

Lemma transl_constant_type:
  forall c,
  Cminortyping.type_constant (transl_constant c) = Cminorgencomplete.type_constant c.
Proof.
  destruct c; auto.
Qed.

Lemma transl_expr_wt:
  forall env cenv e t, Cminorgencomplete.wt_expr env e t ->
  forall te, transl_expr cenv e = OK te -> Cminortyping.wt_expr env te t.
Proof.
  induction 1; simpl; intros te T; try monadInv T.
  - constructor.
  - unfold var_addr. destruct (cenv!id) as [z|].
    exact (Cminortyping.wt_Econst env (Oaddrstack (Ptrofs.repr z))).
    exact (Cminortyping.wt_Econst env (Oaddrsymbol id Ptrofs.zero)).
  - rewrite <- transl_constant_type. constructor.
  - econstructor; eauto.
  - econstructor; eauto.
  - constructor; eauto.
Qed.

Lemma transl_exprlist_wt:
  forall env cenv el tl, list_forall2 (Cminorgencomplete.wt_expr env) el tl ->
  forall tel, transl_exprlist cenv el = OK tel ->
  list_forall2 (Cminortyping.wt_expr env) tel tl.
Proof.
  induction 1; simpl; intros tel T; monadInv T; constructor; eauto using transl_expr_wt.
Qed.

(** The translation of a well-typed statement is well typed.  The
  second part is the same fact for the translation of a case list
  around the statement [body]. *)

Lemma typing_preserved_both:
  (forall s env tret cenv xenv ts,
     Cminorgencomplete.wt_stmt env tret s ->
     transl_stmt cenv xenv s = OK ts ->
     Cminortyping.wt_stmt env tret ts)
  /\ (forall ls env tret cenv xenv body ts,
     Cminorgencomplete.wt_lbl_stmt env tret ls ->
     Cminortyping.wt_stmt env tret body ->
     transl_lblstmt cenv xenv ls body = OK ts ->
     Cminortyping.wt_stmt env tret ts).
Proof.
  apply stmt_lbl_stmt_ind; simpl.
  - intros env tret cenv xenv ts WT T. inv T. constructor.
  - intros id e env tret cenv xenv ts WT T. monadInv T. inv WT.
    constructor. eapply transl_expr_wt; eauto.
  - intros ch e1 e2 env tret cenv xenv ts WT T. monadInv T. inv WT.
    constructor; eapply transl_expr_wt; eauto.
  - intros optid sg e el env tret cenv xenv ts WT T. monadInv T. inv WT. constructor.
    eapply transl_expr_wt; eauto. eapply transl_exprlist_wt; eauto.
    unfold Cminortyping.wt_opt_assign, Cminorgencomplete.wt_opt_assign in *; auto.
  - intros optid ef el env tret cenv xenv ts WT T. monadInv T. inv WT. constructor.
    eapply transl_exprlist_wt; eauto.
    unfold Cminortyping.wt_opt_assign, Cminorgencomplete.wt_opt_assign in *; auto.
  - intros s1 IH1 s2 IH2 env tret cenv xenv ts WT T. monadInv T. inv WT.
    constructor; eauto.
  - intros e s1 IH1 s2 IH2 env tret cenv xenv ts WT T. monadInv T. inv WT.
    constructor; eauto. eapply transl_expr_wt; eauto.
  - intros s IH env tret cenv xenv ts WT T. monadInv T. inv WT. constructor; eauto.
  - intros s IH env tret cenv xenv ts WT T. monadInv T. inv WT. constructor; eauto.
  - intros n env tret cenv xenv ts WT T. inv T. constructor.
  - intros long e ls IH env tret cenv xenv ts WT T.
    destruct (switch_table ls O) as [tbl dfl] eqn:ST. simpl in T. monadInv T. inv WT.
    eapply IH; [eauto | | eexact EQ0]. constructor. eapply transl_expr_wt; eauto.
  - intros o env tret cenv xenv ts WT T. destruct o; monadInv T; inv WT; constructor.
    eapply transl_expr_wt; eauto.
  - intros lbl s IH env tret cenv xenv ts WT T. monadInv T. inv WT. constructor; eauto.
  - intros lbl env tret cenv xenv ts WT T. inv T. constructor.
  - intros env tret cenv xenv body ts WT WB T. inv T.
    constructor. constructor. auto. constructor.
  - intros c s IHs ls IHls env tret cenv xenv body ts WT WB T. monadInv T. inv WT.
    eapply IHls; [eauto | | eexact EQ0].
    constructor. constructor; auto. eapply IHs; eauto.
Qed.

Lemma typing_preserved:
  forall (env: ident -> typ) (tret: xtype) cenv xenv s ts,
  Cminorgencomplete.wt_stmt env tret s ->
  transl_stmt cenv xenv s = OK ts ->
  Cminortyping.wt_stmt env tret ts.
Proof.
  intros. eapply (proj1 typing_preserved_both); eauto.
Qed.

(** * Exits *)

(** [xenv] has one entry [true] for each block of the source that
  encloses the statement, and its length is the number of blocks that
  enclose the translation.  If every exit of the statement designates a
  block of the source, every exit of the translation, every action and
  every default of its switches designate a block.  In the second part,
  [body] is the statement that the translation of the case list [ls]
  puts under one block per case and one more block. *)

Lemma exits_preserved_both:
  (forall s cenv xenv ts,
     Cminorgencomplete.exits_below (length (filter (fun b: bool => b) xenv)) s ->
     transl_stmt cenv xenv s = OK ts ->
     Selectioncomplete.exits_bounded (length xenv) ts)
  /\ (forall ls cenv xenv body ts,
     Cminorgencomplete.exits_below_ls (length (filter (fun b: bool => b) xenv)) ls ->
     Selectioncomplete.exits_bounded (S (length xenv + ncases ls)) body ->
     transl_lblstmt cenv (switch_env ls xenv) ls body = OK ts ->
     Selectioncomplete.exits_bounded (length xenv) ts).
Proof.
  apply stmt_lbl_stmt_ind; simpl.
  - intros cenv xenv ts EB T. inv T. exact I.
  - intros id e cenv xenv ts EB T. monadInv T. exact I.
  - intros ch e1 e2 cenv xenv ts EB T. monadInv T. exact I.
  - intros optid sg e el cenv xenv ts EB T. monadInv T. exact I.
  - intros optid ef el cenv xenv ts EB T. monadInv T. exact I.
  - intros s1 IH1 s2 IH2 cenv xenv ts [EB1 EB2] T. monadInv T. split; eauto.
  - intros e s1 IH1 s2 IH2 cenv xenv ts [EB1 EB2] T. monadInv T. split; eauto.
  - intros s IH cenv xenv ts EB T. monadInv T. simpl. eauto.
  - intros s IH cenv xenv ts EB T. monadInv T. simpl.
    generalize (IH cenv (true :: xenv) x). simpl. intro IH'. apply IH'; auto.
  - intros n cenv xenv ts EB T. inv T. simpl. apply shift_exit_bound; auto.
  - intros long e ls IH cenv xenv ts EB T.
    destruct (switch_table ls O) as [tbl dfl] eqn:ST. simpl in T. monadInv T.
    eapply IH; [exact EB | | eexact EQ0]. simpl.
    generalize (switch_table_bounds ls O). rewrite ST. simpl. intros [A B].
    split. lia. intros key act IN. apply B in IN. lia.
  - intros o cenv xenv ts EB T. destruct o; monadInv T; exact I.
  - intros lbl s IH cenv xenv ts EB T. monadInv T. simpl. eauto.
  - intros lbl cenv xenv ts EB T. inv T. exact I.
  - intros cenv xenv body ts EB BD T. inv T. simpl. split; auto.
    replace (length xenv + 0)%nat with (length xenv) in BD by lia. auto.
  - intros c s IHs ls IHls cenv xenv body ts [EB EBL] BD T. monadInv T.
    simpl tl in EQ0.
    eapply IHls; [exact EBL | | eexact EQ0]. simpl. split.
    + replace (S (S (length xenv + ncases ls)))
         with (S (length xenv + S (ncases ls))) by lia. auto.
    + generalize (IHs cenv (false :: switch_env ls xenv) x). simpl.
      rewrite switch_env_filter, switch_env_length. intro IH'.
      replace (S (length xenv + ncases ls))
         with (S (ncases ls + length xenv)) by lia. auto.
Qed.

Lemma exits_preserved:
  forall cenv xenv s ts,
  Cminorgencomplete.exits_below (length (filter (fun b: bool => b) xenv)) s ->
  transl_stmt cenv xenv s = OK ts ->
  Selectioncomplete.exits_bounded (length xenv) ts.
Proof.
  intros. eapply (proj1 exits_preserved_both); eauto.
Qed.

(** * Labels *)

(** The translation of a statement has the labels and the targets of
  [Sgoto] of the statement, in the same order. *)

Lemma labels_preserved_both:
  (forall s cenv xenv ts,
     transl_stmt cenv xenv s = OK ts ->
     Selectioncomplete.labels_of ts = Cminorgencomplete.labels_of s
     /\ Selectioncomplete.gotos_of ts = Cminorgencomplete.gotos_of s)
  /\ (forall ls cenv xenv body ts,
     transl_lblstmt cenv xenv ls body = OK ts ->
     Selectioncomplete.labels_of ts
       = Selectioncomplete.labels_of body ++ Cminorgencomplete.labels_of_ls ls
     /\ Selectioncomplete.gotos_of ts
       = Selectioncomplete.gotos_of body ++ Cminorgencomplete.gotos_of_ls ls).
Proof.
  apply stmt_lbl_stmt_ind; simpl.
  - intros cenv xenv ts T. inv T. auto.
  - intros id e cenv xenv ts T. monadInv T. auto.
  - intros ch e1 e2 cenv xenv ts T. monadInv T. auto.
  - intros optid sg e el cenv xenv ts T. monadInv T. auto.
  - intros optid ef el cenv xenv ts T. monadInv T. auto.
  - intros s1 IH1 s2 IH2 cenv xenv ts T. monadInv T.
    destruct (IH1 _ _ _ EQ) as [A B]. destruct (IH2 _ _ _ EQ1) as [C D].
    simpl. rewrite A, B, C, D. auto.
  - intros e s1 IH1 s2 IH2 cenv xenv ts T. monadInv T.
    destruct (IH1 _ _ _ EQ1) as [A B]. destruct (IH2 _ _ _ EQ0) as [C D].
    simpl. rewrite A, B, C, D. auto.
  - intros s IH cenv xenv ts T. monadInv T. simpl. eauto.
  - intros s IH cenv xenv ts T. monadInv T. simpl. eauto.
  - intros n cenv xenv ts T. inv T. auto.
  - intros long e ls IH cenv xenv ts T.
    destruct (switch_table ls O) as [tbl dfl] eqn:ST. simpl in T. monadInv T.
    destruct (IH _ _ _ _ EQ0) as [A B]. simpl in A, B. auto.
  - intros o cenv xenv ts T. destruct o; monadInv T; auto.
  - intros lbl s IH cenv xenv ts T. monadInv T.
    destruct (IH _ _ _ EQ) as [A B]. simpl. rewrite A, B. auto.
  - intros lbl cenv xenv ts T. inv T. auto.
  - intros cenv xenv body ts T. inv T. simpl. rewrite ! app_nil_r. auto.
  - intros c s IHs ls IHls cenv xenv body ts T. monadInv T.
    destruct (IHls _ _ _ _ EQ0) as [A B]. destruct (IHs _ _ _ EQ) as [C D].
    simpl in A, B. rewrite A, B, C, D. rewrite ! app_ass. auto.
Qed.

Lemma labels_preserved:
  forall cenv xenv s ts,
  transl_stmt cenv xenv s = OK ts ->
  Selectioncomplete.labels_of ts = Cminorgencomplete.labels_of s
  /\ Selectioncomplete.gotos_of ts = Cminorgencomplete.gotos_of s.
Proof.
  intros. eapply (proj1 labels_preserved_both); eauto.
Qed.

(** * The clauses on the objects that the translation copies *)

(** ** Declared variables *)

Lemma var_declared_node:
  forall f tf cenv,
  Cminor.fn_params tf = Csharpminor.fn_params f ->
  Cminor.fn_vars tf = Csharpminor.fn_temps f ->
  forall e te, transl_expr cenv e = OK te ->
  Cminorgencomplete.temp_read_declared f e -> Selectioncomplete.var_declared tf te.
Proof.
  intros f tf cenv PA VA e te T D.
  destruct e; simpl in T; monadInv T; try exact I.
  - simpl in *. unfold temp_declared in D. rewrite PA, VA. exact D.
  - unfold var_addr. destruct (cenv!i); exact I.
Qed.

Lemma dest_declared_node:
  forall f tf cenv,
  Cminor.fn_params tf = Csharpminor.fn_params f ->
  Cminor.fn_vars tf = Csharpminor.fn_temps f ->
  forall s xenv ts, ~ is_switch s -> transl_stmt cenv xenv s = OK ts ->
  Cminorgencomplete.temp_assigned_declared f s -> Selectioncomplete.dest_declared tf ts.
Proof.
  intros f tf cenv PA VA s xenv ts NS T D.
  transl_stmt_cases NS T; try exact I;
  simpl in *; unfold temp_declared in D; rewrite PA, VA; exact D.
Qed.

Lemma vars_declared_preserved:
  forall f tf cenv xenv,
  Cminor.fn_params tf = Csharpminor.fn_params f ->
  Cminor.fn_vars tf = Csharpminor.fn_temps f ->
  transl_stmt cenv xenv (Csharpminor.fn_body f) = OK (Cminor.fn_body tf) ->
  Cminorgencomplete.temps_declared f -> Selectioncomplete.vars_declared tf.
Proof.
  intros f tf cenv xenv PA VA TB [A B]. split.
  - eapply transl_stmt_expr_nodes; [ | eexact A | eexact TB].
    intros e te T D. eapply var_declared_node; eauto.
  - eapply transl_stmt_nodes
      with (Q := Cminorgencomplete.temp_assigned_declared f)
           (Q' := Selectioncomplete.dest_declared tf);
    [ exact I | intros; exact I | intros; exact I | intros; exact I
    | | eexact B | eexact TB ].
    intros s xenv' ts NS T D. eapply dest_declared_node; eauto.
Qed.

(** ** Returns *)

Lemma returns_nothing_node:
  forall cenv s xenv ts, ~ is_switch s -> transl_stmt cenv xenv s = OK ts ->
  Cminorgencomplete.returns_nothing s -> Selectioncomplete.returns_nothing ts.
Proof.
  intros cenv s xenv ts NS T D.
  transl_stmt_cases NS T; try exact I. exact D.
Qed.

Lemma no_return_value_preserved:
  forall cenv xenv s ts,
  transl_stmt cenv xenv s = OK ts ->
  Cminorgencomplete.no_return_value s -> Selectioncomplete.no_return_value ts.
Proof.
  intros cenv xenv s ts T N.
  eapply transl_stmt_nodes
    with (Q := Cminorgencomplete.returns_nothing)
         (Q' := Selectioncomplete.returns_nothing);
  [ exact I | intros; exact I | intros; exact I | intros; exact I
  | | eexact N | eexact T ].
  intros s0 xenv' ts0 NS T0 D. eapply returns_nothing_node; eauto.
Qed.

(** ** Memory chunks *)

Lemma load_chunk_ok_node:
  forall cenv e te, transl_expr cenv e = OK te ->
  Cminorgencomplete.load_chunk_ok e -> Selectioncomplete.load_chunk_ok te.
Proof.
  intros cenv e te T D.
  destruct e; simpl in T; monadInv T; try exact I.
  - unfold var_addr. destruct (cenv!i); exact I.
  - exact D.
Qed.

Lemma store_chunk_ok_node:
  forall cenv s xenv ts, ~ is_switch s -> transl_stmt cenv xenv s = OK ts ->
  Cminorgencomplete.store_chunk_ok s -> Selectioncomplete.store_chunk_ok ts.
Proof.
  intros cenv s xenv ts NS T D.
  transl_stmt_cases NS T; try exact I. exact D.
Qed.

Lemma chunks_wf_preserved:
  forall cenv xenv s ts,
  transl_stmt cenv xenv s = OK ts ->
  Cminorgencomplete.chunks_wf s -> Selectioncomplete.chunks_wf ts.
Proof.
  intros cenv xenv s ts T [A B]. split.
  - eapply transl_stmt_expr_nodes; [ | eexact A | eexact T].
    intros e te T0 D. eapply load_chunk_ok_node; eauto.
  - eapply transl_stmt_nodes
      with (Q := Cminorgencomplete.store_chunk_ok)
           (Q' := Selectioncomplete.store_chunk_ok);
    [ exact I | intros; exact I | intros; exact I | intros; exact I
    | | eexact B | eexact T ].
    intros s0 xenv' ts0 NS T0 D. eapply store_chunk_ok_node; eauto.
Qed.

(** ** Tail calls *)

(** The translation builds no tail call. *)

Lemma tailcall_ok_node:
  forall cenv s xenv ts, ~ is_switch s -> transl_stmt cenv xenv s = OK ts ->
  Selectioncomplete.tailcall_ok ts.
Proof.
  intros cenv s xenv ts NS T.
  transl_stmt_cases NS T; exact I.
Qed.

Lemma tailcalls_possible_translation:
  forall cenv xenv s ts,
  transl_stmt cenv xenv s = OK ts -> Selectioncomplete.tailcalls_possible ts.
Proof.
  intros cenv xenv s ts T.
  eapply transl_stmt_nodes
    with (Q := fun _: Csharpminor.stmt => True)
         (Q' := Selectioncomplete.tailcall_ok);
  [ exact I | intros; exact I | intros; exact I | intros; exact I
  | | eexact (proj1 stmt_nodes_true s) | eexact T ].
  intros s0 xenv' ts0 NS T0 _. eapply tailcall_ok_node; eauto.
Qed.

(** ** The keys of the switches *)

Lemma switch_keys_ok_node:
  forall cenv s xenv ts, ~ is_switch s -> transl_stmt cenv xenv s = OK ts ->
  Selectioncomplete.switch_keys_ok ts.
Proof.
  intros cenv s xenv ts NS T.
  transl_stmt_cases NS T; exact I.
Qed.

Lemma switch_keys_in_range_preserved:
  forall cenv xenv s ts,
  transl_stmt cenv xenv s = OK ts ->
  Cminorgencomplete.switch_keys_in_range s -> Selectioncomplete.switch_keys_in_range ts.
Proof.
  intros cenv xenv s ts T N.
  eapply transl_stmt_nodes
    with (Q := Cminorgencomplete.switch_keys_ok)
         (Q' := Selectioncomplete.switch_keys_ok);
  [ exact I | intros; exact I | intros; exact I | | | eexact N | eexact T ].
  - intros long e ls te K TE. simpl in *. intros key act IN.
    eapply switch_table_keys_in_range; eauto.
  - intros s0 xenv' ts0 NS T0 _. eapply switch_keys_ok_node; eauto.
Qed.

(** * The clauses that name the program *)

(** [cenv] is a compilation environment that gives an offset to every
  variable of the function [f], as [build_compilenv f] does.  The
  address of a symbol in the translation then comes from the address of
  an identifier that is no variable of [f]. *)

Lemma symbol_usable_node:
  forall p tp f cenv,
  transl_program p = OK tp ->
  (forall id, In id (map fst (Csharpminor.fn_vars f)) -> cenv!id <> None) ->
  forall e te, transl_expr cenv e = OK te ->
  Cminorgencomplete.addrof_usable p f e -> Selectioncomplete.symbol_usable tp te.
Proof.
  intros p tp f cenv TP COV e te T D.
  destruct te as [id | c | op a | op a1 a2 | ch a]; try exact I.
  destruct c as [n | n | n | n | id ofs | ofs]; try exact I.
  destruct (transl_expr_symbol_inv _ _ _ _ T) as (E & C & O). subst e.
  simpl in D. simpl.
  eapply global_usable_preserved; eauto.
  apply D. intro IN. elim (COV id IN). exact C.
Qed.

Lemma globals_usable_preserved:
  forall p tp f cenv xenv ts,
  transl_program p = OK tp ->
  (forall id, In id (map fst (Csharpminor.fn_vars f)) -> cenv!id <> None) ->
  transl_stmt cenv xenv (Csharpminor.fn_body f) = OK ts ->
  Cminorgencomplete.globals_usable p f -> Selectioncomplete.globals_usable tp ts.
Proof.
  intros p tp f cenv xenv ts TP COV T G.
  eapply transl_stmt_expr_nodes; [ | eexact G | eexact T].
  intros e te T0 D. eapply symbol_usable_node; eauto.
Qed.

Lemma inline_call_ok_node:
  forall p tp f cenv,
  transl_program p = OK tp ->
  (forall id, In id (map fst (Csharpminor.fn_vars f)) -> cenv!id <> None) ->
  forall s xenv ts, ~ is_switch s -> transl_stmt cenv xenv s = OK ts ->
  Cminorgencomplete.inline_call_ok p f s -> Selectioncomplete.inline_call_ok tp ts.
Proof.
  intros p tp f cenv TP COV s xenv ts NS T D.
  transl_stmt_cases NS T; try exact I.
  destruct x as [id | c | op a | op a1 a2 | ch a]; try exact I.
  destruct c as [n | n | n | n | id ofs | ofs]; try exact I.
  destruct (transl_expr_symbol_inv _ _ _ _ EQ) as (E & C & O). subst e.
  simpl in D. simpl. intros _ ef DM IL.
  apply D; auto.
  - intro IN. elim (COV id IN). exact C.
  - apply (defmap_external _ _ _ _ TP). exact DM.
Qed.

Lemma inline_external_calls_preserved:
  forall p tp f cenv xenv ts,
  transl_program p = OK tp ->
  (forall id, In id (map fst (Csharpminor.fn_vars f)) -> cenv!id <> None) ->
  transl_stmt cenv xenv (Csharpminor.fn_body f) = OK ts ->
  Cminorgencomplete.inline_external_calls p f ->
  Selectioncomplete.inline_external_calls tp ts.
Proof.
  intros p tp f cenv xenv ts TP COV T N.
  eapply transl_stmt_nodes
    with (Q := Cminorgencomplete.inline_call_ok p f)
         (Q' := Selectioncomplete.inline_call_ok tp);
  [ exact I | intros; exact I | intros; exact I | intros; exact I
  | | eexact N | eexact T ].
  intros s0 xenv' ts0 NS T0 D. eapply inline_call_ok_node; eauto.
Qed.

(** * Functions *)

(** The translation of a well-formed function of the program [p] is a
  well-formed function of the translation [tp] of [p]. *)

Theorem transl_function_wf:
  forall p tp f tf,
  transl_program p = OK tp ->
  transl_function f = OK tf ->
  Cminorgencomplete.wf_function p f ->
  Selectioncomplete.wf_function tp tf.
Proof.
  intros p tp f tf TP TF WF.
  destruct (transl_function_inv _ _ TF) as (cenv & sz & BC & SZ & TB & SG & PA & VA & SS).
  assert (COV: forall id, In id (map fst (Csharpminor.fn_vars f)) -> cenv!id <> None).
  { intros id IN. destruct (build_compilenv_covers f id IN) as [ofs C].
    rewrite BC in C. simpl in C. congruence. }
  destruct WF as [WT TD EX RT LB SB SK CH GL IC].
  constructor.
  - destruct WT as (env & A & B). exists env. split.
    + rewrite PA, SG. exact A.
    + rewrite SG. eapply typing_preserved; eauto.
  - eapply vars_declared_preserved; eauto.
  - exact (exits_preserved cenv nil _ _ EX TB).
  - red. rewrite SG. intro V.
    eapply no_return_value_preserved; [eexact TB | exact (RT V)].
  - destruct (labels_preserved _ _ _ _ TB) as [A B]. red. rewrite A, B. exact LB.
  - eapply switch_keys_in_range_preserved; eauto.
  - eapply chunks_wf_preserved; eauto.
  - eapply tailcalls_possible_translation; eauto.
  - rewrite SS. generalize (stack_bounded_layout f SB). rewrite BC. simpl. tauto.
  - eapply globals_usable_preserved; eauto.
  - eapply inline_external_calls_preserved; eauto.
Qed.

(** * Programs *)

(** The statement of [Cminorgencomplete]. *)

Theorem transl_program_complete:
  Cminorgencomplete.transf_program_complete.
Proof.
  intros p (WF & HD & PD & IR & DC).
  destruct (transl_program_succeeds p) as [tp TP].
  { intros id f IN.
    destruct (stack_bounded_layout f (Cminorgencomplete.wf_stack p f (WF id f IN))) as [_ B].
    destruct (transl_function_succeeds_from_bound f B) as (tf & TF & _).
    exists tf; auto. }
  exists tp. split. exact TP.
  destruct (program_names _ _ TP) as (NA & MA & PU & LEN).
  split; [| split; [| split; [| split]]].
  - intros id tf IN.
    destruct (internal_function_source _ _ _ _ TP IN) as (f & INF & TF).
    eapply transl_function_wf; eauto.
  - intros name sg IN. destruct (HD name sg IN) as [id E]. exists id.
    apply (defmap_external _ _ _ _ TP). exact E.
  - intros id IN. change (In id (prog_public tp)) in IN. rewrite PU in IN.
    eapply global_defined_preserved; eauto.
  - intros id v id' ofs IN IN'.
    eapply global_usable_preserved. eexact TP.
    eapply IR. eapply variable_source; eauto. exact IN'.
  - unfold defs_count_bounded in *.
    change (list_length_z (prog_defs tp) + 3 <= Zpos PrimIter.num_iterations).
    change (list_length_z (prog_defs p) + 3 <= Zpos PrimIter.num_iterations) in DC.
    rewrite list_length_z_length in *. rewrite LEN. exact DC.
Qed.
