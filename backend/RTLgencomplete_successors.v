(** Completeness of the pass [RTLgen]: the successors of the
  instructions of a translated function are nodes of its code. *)

Require Import Coqlib Maps Integers AST.
Require Errors.
Require Import Op Registers CminorSel RTL RTLgen RTLgenspec RTLtyping.
Require Import Completeness Asmgencomplete RTLgencomplete.
Require Import RTLgencomplete_support.

(** The nodes of a jump table are exit nodes. *)

Lemma transl_jumptable_in:
  forall nexits tbl s tbl' s' i,
  transl_jumptable nexits tbl s = OK tbl' s' i ->
  forall n, In n tbl' -> In n nexits.
Proof.
  induction tbl; simpl; intros; monadInv H.
  - contradiction.
  - destruct H0 as [E | IN].
    + subst. exploit transl_exit_charact; eauto. intros [A B].
      eapply nth_error_in; eauto.
    + eauto.
Qed.

(** The node of every label of a translated statement holds an
  instruction. *)

Lemma tr_stmt_labels_filled:
  forall c map s ns nd nexits ngoto nret rret,
  tr_stmt c map s ns nd nexits ngoto nret rret ->
  forall lbl, In lbl (labels_of s) ->
  exists n i, ngoto!lbl = Some n /\ c!n = Some i.
Proof.
  induction 1; simpl; intros; try contradiction; eauto.
  - apply in_app_or in H1. destruct H1; eauto.
  - apply in_app_or in H2. destruct H2; eauto.
  - destruct H2; eauto. subst. eauto.
Qed.

Section SUCCESSORS.

(** [cf] is the code of the translated function.  A node is filled
  if it holds an instruction in [cf]. *)

Variable cf: code.

Definition filled (n: node) : Prop := exists i, cf!n = Some i.

Definition succs_filled (i: instruction) : Prop :=
  forall n, In n (successors_instr i) -> filled n.

(** The code of the state is part of [cf]. *)

Definition within (s: state) : Prop :=
  forall pc i, (st_code s)!pc = Some i -> cf!pc = Some i.

Lemma within_incr:
  forall s1 s2, state_incr s1 s2 -> within s2 -> within s1.
Proof.
  unfold within; intros. eauto with rtlg.
Qed.

Lemma add_instr_filled:
  forall i s n s1 incr s',
  add_instr i s = OK n s1 incr -> state_incr s1 s' -> within s' -> filled n.
Proof.
  intros. exists i. apply H1. eapply instr_at_incr; eauto. eapply add_instr_at; eauto.
Qed.

Lemma update_instr_filled:
  forall n i s u s1 incr s',
  update_instr n i s = OK u s1 incr -> state_incr s1 s' -> within s' -> filled n.
Proof.
  intros. exists i. apply H1. eapply instr_at_incr; eauto. eapply update_instr_at; eauto.
Qed.

Lemma add_move_filled:
  forall rs rd nd s ns s1 incr s',
  add_move rs rd nd s = OK ns s1 incr -> state_incr s1 s' -> within s' ->
  filled nd -> filled ns.
Proof.
  unfold add_move; intros. destruct (Reg.eq rs rd).
  - monadInv H. auto.
  - eapply add_instr_filled; eauto.
Qed.

Lemma transl_exit_filled:
  forall nexits n s ne s' incr,
  transl_exit nexits n s = OK ne s' incr ->
  (forall x, In x nexits -> filled x) -> filled ne.
Proof.
  intros. exploit transl_exit_charact; eauto. intros [A B].
  apply H0. eapply nth_error_in; eauto.
Qed.

Local Hint Resolve within_incr add_instr_filled update_instr_filled
  add_move_filled transl_exit_filled transl_jumptable_in: rtlgs.

(** The successors of an instruction are filled. *)

Ltac succs_tac :=
  let n := fresh "n" in let IN := fresh "IN" in
  red; simpl; intros n IN;
  repeat (destruct IN as [IN | IN]); try contradiction; subst;
  eauto 8 with rtlg rtlgc rtlgs.

(** One step of a chain of computations adds instructions whose
  successors are filled. *)

Ltac delta_solve :=
  first
  [ apply code_delta_refl
  | eapply code_delta_add_instr; [eassumption | succs_tac]
  | eapply code_delta_update_instr; [eassumption | succs_tac]
  | eapply code_delta_add_move; [eassumption | succs_tac]
  | solve [eauto 8 with rtlg rtlgc rtlgs] ].

(** [split_IH] turns an induction hypothesis with a conjunction as
  conclusion into one hypothesis per conjunct. *)

Ltac split_IH :=
  repeat match goal with
  | IH: (forall a b c d e f g, _ -> _ -> _ -> _ /\ _) |- _ =>
      generalize (fun a b c d e f g h1 h2 h3 => proj1 (IH a b c d e f g h1 h2 h3));
      generalize (fun a b c d e f g h1 h2 h3 => proj2 (IH a b c d e f g h1 h2 h3));
      clear IH; intros
  | IH: (forall a b c d e f g, _ -> _ -> _ -> _ -> _ /\ _) |- _ =>
      generalize (fun a b c d e f g h1 h2 h3 h4 => proj1 (IH a b c d e f g h1 h2 h3 h4));
      generalize (fun a b c d e f g h1 h2 h3 h4 => proj2 (IH a b c d e f g h1 h2 h3 h4));
      clear IH; intros
  end.

(** The translation of an expression returns a filled node and adds
  instructions whose successors are filled, when the continuation
  nodes are filled. *)

Lemma transl_expr_succs:
  (forall a map rd nd s ns s' i,
   transl_expr map a rd nd s = OK ns s' i -> within s' -> filled nd ->
   filled ns /\ code_delta succs_filled s s')
  /\ (forall al map rl nd s ns s' i,
   transl_exprlist map al rl nd s = OK ns s' i -> within s' -> filled nd ->
   filled ns /\ code_delta succs_filled s s')
  /\ (forall c map nt nf s ns s' i,
   transl_condexpr map c nt nf s = OK ns s' i -> within s' -> filled nt -> filled nf ->
   filled ns /\ code_delta succs_filled s s').
Proof.
  apply expr_exprlist_condexpr_ind; intros;
  try (match goal with rl: list reg |- _ => destruct rl end);
  match goal with TR: _ = OK _ _ _ |- _ => simpl in TR; monadInv TR end;
  split_IH;
  (split; [eauto 10 with rtlg rtlgc rtlgs | delta_chain; delta_solve]).
Qed.

Lemma transl_exitexpr_succs:
  forall x map nexits s ns s' i,
  transl_exitexpr map x nexits s = OK ns s' i -> within s' ->
  (forall n, In n nexits -> filled n) ->
  filled ns /\ code_delta succs_filled s s'.
Proof.
  destruct transl_expr_succs as (TE & TEL & TC).
  generalize (fun a b c d e f g h h1 h2 h3 => proj1 (TE a b c d e f g h h1 h2 h3));
  generalize (fun a b c d e f g h h1 h2 h3 => proj2 (TE a b c d e f g h h1 h2 h3));
  generalize (fun a b c d e f g h h1 h2 h3 h4 => proj1 (TC a b c d e f g h h1 h2 h3 h4));
  generalize (fun a b c d e f g h h1 h2 h3 h4 => proj2 (TC a b c d e f g h h1 h2 h3 h4));
  intros TC2 TC1 TE2 TE1. clear TE TEL TC.
  induction x; intros until i; intros TR W EX; simpl in TR; try (monadInv TR);
  repeat match goal with
  | IH: (forall a b c d e f, _ -> _ -> _ -> _ /\ _) |- _ =>
      generalize (fun a b c d e f h1 h2 h3 => proj1 (IH a b c d e f h1 h2 h3));
      generalize (fun a b c d e f h1 h2 h3 => proj2 (IH a b c d e f h1 h2 h3));
      clear IH; intros
  end;
  (split; [eauto 10 with rtlg rtlgc rtlgs | delta_chain; delta_solve]).
Qed.

Lemma transl_stmt_succs:
  forall s map nd nexits ngoto nret rret st ns st' incr,
  transl_stmt map s nd nexits ngoto nret rret st = OK ns st' incr ->
  within st' -> filled nd -> (forall n, In n nexits -> filled n) -> filled nret ->
  (forall lbl n, ngoto!lbl = Some n -> filled n) ->
  filled ns /\ code_delta succs_filled st st'.
Proof.
  destruct transl_expr_succs as (TE & TEL & TC).
  generalize (fun a b c d e f g h h1 h2 h3 => proj1 (TE a b c d e f g h h1 h2 h3));
  generalize (fun a b c d e f g h h1 h2 h3 => proj2 (TE a b c d e f g h h1 h2 h3));
  generalize (fun a b c d e f g h h1 h2 h3 => proj1 (TEL a b c d e f g h h1 h2 h3));
  generalize (fun a b c d e f g h h1 h2 h3 => proj2 (TEL a b c d e f g h h1 h2 h3));
  generalize (fun a b c d e f g h h1 h2 h3 h4 => proj1 (TC a b c d e f g h h1 h2 h3 h4));
  generalize (fun a b c d e f g h h1 h2 h3 h4 => proj2 (TC a b c d e f g h h1 h2 h3 h4));
  generalize (fun a b c d e f g h1 h2 h3 =>
                proj1 (transl_exitexpr_succs a b c d e f g h1 h2 h3));
  generalize (fun a b c d e f g h1 h2 h3 =>
                proj2 (transl_exitexpr_succs a b c d e f g h1 h2 h3));
  intros TX2 TX1 TC2 TC1 TEL2 TEL1 TE2 TE1. clear TE TEL TC.
  induction s; intros until incr; intros TR W ND EX NR NG; simpl in TR;
  repeat match goal with
  | IH: (forall a b c d e f g h i j, _ -> _ -> _ -> _ -> _ -> _ -> _ /\ _) |- _ =>
      generalize (fun a b c d e f g h i j h1 h2 h3 h4 h5 h6 =>
                    proj1 (IH a b c d e f g h i j h1 h2 h3 h4 h5 h6));
      generalize (fun a b c d e f g h i j h1 h2 h3 h4 h5 h6 =>
                    proj2 (IH a b c d e f g h i j h1 h2 h3 h4 h5 h6));
      clear IH; intros
  end.
- (* Sskip *)
  monadInv TR. split; [auto | apply code_delta_refl].
- (* Sassign *)
  monadInv TR. split; [eauto 10 with rtlg rtlgc rtlgs | delta_chain; delta_solve].
- (* Sstore *)
  monadInv TR. split; [eauto 10 with rtlg rtlgc rtlgs | delta_chain; delta_solve].
- (* Scall *)
  destruct s0; monadInv TR;
  (split; [eauto 10 with rtlg rtlgc rtlgs | delta_chain; delta_solve]).
- (* Stailcall *)
  destruct s0; monadInv TR;
  (split; [eauto 10 with rtlg rtlgc rtlgs | delta_chain; delta_solve]).
- (* Sbuiltin *)
  monadInv TR. split; [eauto 10 with rtlg rtlgc rtlgs | delta_chain; delta_solve].
- (* Sseq *)
  monadInv TR. split; [eauto 10 with rtlg rtlgc rtlgs | delta_chain; delta_solve].
- (* Sifthenelse *)
  destruct (more_likely c s1 s2); monadInv TR;
  (split; [eauto 10 with rtlg rtlgc rtlgs | delta_chain; delta_solve]).
- (* Sloop *)
  monadInv TR. split; [eauto 10 with rtlg rtlgc rtlgs | delta_chain; delta_solve].
- (* Sblock *)
  assert (EX': forall n, In n (nd :: nexits) -> filled n).
  { intros n [E | IN]; subst; auto. }
  split; eauto.
- (* Sexit *)
  split; [eauto with rtlgs | eauto with rtlgc].
- (* Sswitch *)
  split; eauto.
- (* Sreturn *)
  destruct o; [destruct rret; [split; eauto | monadInv TR] |].
  monadInv TR. split; [auto | apply code_delta_refl].
- (* Slabel *)
  monadInv TR. destruct (ngoto!l); monadInv EQ0.
  match goal with
  | H: handle_error _ _ _ = OK _ _ _ |- _ =>
      destruct (handle_error_update_instr_inv _ _ _ _ _ _ _ H) as [incr' UPD]; clear H
  end.
  split; [eauto 10 with rtlg rtlgc rtlgs | delta_chain; delta_solve].
- (* Sgoto *)
  destruct (ngoto!l) eqn:G; monadInv TR. split; [eauto | apply code_delta_refl].
Qed.

End SUCCESSORS.

(** In a translated function, every successor of every instruction
  and the entry point are nodes of the code. *)

Theorem transl_function_successors_holds:
  forall (f: CminorSel.function) (tf: RTL.function),
  RTLgen.transl_function f = Errors.OK tf ->
  (forall pc i, tf.(RTL.fn_code)!pc = Some i ->
     forall s, In s (RTL.successors_instr i) -> RTLtyping.valid_successor tf s)
  /\ RTLtyping.valid_successor tf tf.(RTL.fn_entrypoint).
Proof.
  intros f tf TR.
  destruct (transl_function_shape f tf TR) as (nentry & rparams & s & inc & TF & E).
  destruct (transl_fun_shape _ _ _ _ _ _ TF)
    as (ngoto & s1 & i1 & map1 & s2 & i2 & rvars & map2 & s3 & i3 & rret & s4 & i4
        & nret & s5 & i5 & i6 & RL & AV1 & AV2 & NR & AI & TS).
  set (cf := st_code s).
  assert (W: within cf s) by (red; auto).
  (* the node of every label is filled *)
  assert (TRS: tr_stmt (st_code s) map2 (fn_body f) nentry nret nil ngoto nret
                       (ret_reg (CminorSel.fn_sig f) rret)).
  { exploit add_vars_valid. eexact AV1. apply init_mapping_valid. intros [A B].
    exploit add_vars_valid. eexact AV2. auto. intros [C D].
    eapply transl_stmt_charact; eauto with rtlg.
    eapply return_reg_ok_incr. eapply new_reg_return_ok; eauto. auto. }
  assert (NG: forall lbl n, ngoto!lbl = Some n -> filled cf n).
  { intros lbl n G.
    assert (IN: In lbl (labels_of (fn_body f))).
    { destruct (reserve_labels_domain _ _ _ _ _ _ RL lbl) as [X _].
      destruct X as [X | X]; auto. congruence.
      rewrite PTree.gempty in X. congruence. }
    destruct (tr_stmt_labels_filled _ _ _ _ _ _ _ _ _ TRS lbl IN) as (n' & ins & G' & AT).
    rewrite G in G'; inv G'. exists ins; auto. }
  assert (NRET: filled cf nret) by (eapply add_instr_filled; eauto).
  destruct (transl_stmt_succs cf _ _ _ _ _ _ _ _ _ _ _ TS W NRET) as [ENTRY DELTA]; auto.
  { intros n [].  }
  assert (D: code_delta (succs_filled cf) init_state s).
  { apply code_delta_trans with s1.
    { destruct (reserve_labels_spec _ _ _ _ _ _ RL) as (C & _).
      red; intros. rewrite C in H. auto. }
    apply code_delta_trans with s2.
    { apply code_delta_same_nodes. eapply add_vars_shape; eauto. }
    apply code_delta_trans with s3.
    { apply code_delta_same_nodes. eapply add_vars_shape; eauto. }
    apply code_delta_trans with s4. eauto with rtlgc.
    apply code_delta_trans with s5.
    { eapply code_delta_add_instr; eauto. red; simpl; intros; contradiction. }
    exact DELTA. }
  subst tf; simpl. split.
  - intros pc i AT n IN.
    destruct (D pc i AT) as [X | X].
    + simpl in X. rewrite PTree.gempty in X. discriminate.
    + exact (X n IN).
  - exact ENTRY.
Qed.
