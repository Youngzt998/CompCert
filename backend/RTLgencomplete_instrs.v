(** Completeness of the pass [RTLgen]: the instructions of a
  translated function. *)

Require Import Coqlib Maps Integers AST.
Require Errors.
Require Import Op Registers CminorSel RTL RTLgen RTLgenspec.
Require Import Completeness Asmgencomplete RTLgencomplete.
Require Import RTLgencomplete_support.

Section INSTRS.

(** [P] is a property of instructions; [Q], [Qx] and [Qs] are the
  properties of the expressions, exit expressions and statements of
  the body.  The hypotheses say that [P] holds of every instruction
  that the pass builds: of the instructions it adds on its own, and
  of the instruction built from an expression that satisfies [Q] or
  from a statement that satisfies [Qs]. *)

Variable P: instruction -> Prop.
Variable Q: expr -> Prop.
Variable Qx: nat -> exitexpr -> Prop.
Variable Qs: nat -> stmt -> Prop.

Hypothesis P_nop: forall n, P (Inop n).
Hypothesis P_move: forall r1 r n, P (Iop Omove (r1 :: nil) r n).
Hypothesis P_op: forall op al rl rd n, Q (Eop op al) -> P (Iop op rl rd n).
Hypothesis P_load: forall chunk addr al rl rd n,
  Q (Eload chunk addr al) -> P (Iload chunk addr rl rd n).
Hypothesis P_builtin: forall ef al rl rd n,
  Q (Ebuiltin ef al) -> P (Ibuiltin ef (List.map (@BA reg) rl) (BR rd) n).
Hypothesis P_external: forall id sg al rl rd n,
  Q (Eexternal id sg al) -> P (Icall sg (inr id) rl rd n).
Hypothesis P_cond: forall c rl n1 n2, P (Icond c rl n1 n2).
Hypothesis P_jumptable: forall r tbl, P (Ijumptable r tbl).
Hypothesis P_return: forall orr, P (Ireturn orr).
Hypothesis P_store: forall k chunk addr al b rl r n,
  Qs k (Sstore chunk addr al b) -> P (Istore chunk addr rl r n).
Hypothesis P_call_reg: forall k optid sg b cl rf rargs r n,
  Qs k (Scall optid sg (inl b) cl) -> P (Icall sg (inl rf) rargs r n).
Hypothesis P_call_id: forall k optid sg id cl rargs r n,
  Qs k (Scall optid sg (inr id) cl) -> P (Icall sg (inr id) rargs r n).
Hypothesis P_tailcall_reg: forall k sg b cl rf rargs,
  Qs k (Stailcall sg (inl b) cl) -> P (Itailcall sg (inl rf) rargs).
Hypothesis P_tailcall_id: forall k sg id cl rargs,
  Qs k (Stailcall sg (inr id) cl) -> P (Itailcall sg (inr id) rargs).
Hypothesis P_sbuiltin: forall k res ef args rargs res' n,
  Qs k (Sbuiltin res ef args) ->
  (res' = BR_none \/ exists r, res' = BR r) ->
  P (Ibuiltin ef (convert_builtin_args args rargs) res' n).

(** Every instruction that the translation of an expression adds
  satisfies [P]. *)

Lemma transl_expr_instrs:
  (forall a map rd nd s ns s' i,
   transl_expr map a rd nd s = OK ns s' i -> all_expr Q a -> code_delta P s s')
  /\ (forall al map rl nd s ns s' i,
   transl_exprlist map al rl nd s = OK ns s' i -> all_exprlist Q al -> code_delta P s s')
  /\ (forall c map nt nf s ns s' i,
   transl_condexpr map c nt nf s = OK ns s' i -> all_condexpr Q c -> code_delta P s s').
Proof.
  apply expr_exprlist_condexpr_ind; intros;
  try (match goal with rl: list reg |- _ => destruct rl end);
  match goal with TR: _ = OK _ _ _ |- _ => simpl in TR; monadInv TR end;
  cbn [all_expr all_exprlist all_condexpr] in *; split_hyps;
  delta_chain; eauto with rtlgc.
Qed.

Lemma transl_exitexpr_instrs:
  forall x map nexits s ns s' i k,
  transl_exitexpr map x nexits s = OK ns s' i -> all_exitexpr Q Qx k x ->
  code_delta P s s'.
Proof.
  destruct transl_expr_instrs as (TE & TEL & TC).
  induction x; intros until k; intros TR A; simpl in TR; cbn [all_exitexpr] in A;
  split_hyps; try (monadInv TR); delta_chain; eauto with rtlgc.
Qed.

Lemma transl_stmt_instrs:
  forall s map nd nexits ngoto nret rret st ns st' i k,
  transl_stmt map s nd nexits ngoto nret rret st = OK ns st' i ->
  all_stmt Q Qx Qs k s -> code_delta P st st'.
Proof.
  destruct transl_expr_instrs as (TE & TEL & TC).
  generalize transl_exitexpr_instrs; intro TX.
  induction s; intros until k; intros TR A; simpl in TR; cbn [all_stmt] in A; split_hyps.
- (* Sskip *)
  monadInv TR. apply code_delta_refl.
- (* Sassign *)
  monadInv TR. delta_chain; eauto with rtlgc.
- (* Sstore *)
  monadInv TR. delta_chain; eauto with rtlgc.
- (* Scall *)
  destruct s0; monadInv TR; split_hyps; delta_chain; eauto with rtlgc.
- (* Stailcall *)
  destruct s0; monadInv TR; split_hyps; delta_chain; eauto with rtlgc.
- (* Sbuiltin *)
  monadInv TR.
  match goal with
  | H: convert_builtin_res _ _ _ _ = OK _ _ _ |- _ =>
      destruct (convert_builtin_res_inv _ _ _ _ _ _ _ H) as [_ SHAPE]
  end.
  match goal with
  | H: Forall (all_expr Q) _ |- _ => apply exprlist_of_expr_list_all in H
  end.
  delta_chain; eauto with rtlgc.
- (* Sseq *)
  monadInv TR. delta_chain; eauto with rtlgc.
- (* Sifthenelse *)
  destruct (more_likely c s1 s2); monadInv TR; delta_chain; eauto with rtlgc.
- (* Sloop *)
  monadInv TR. delta_chain; eauto with rtlgc.
- (* Sblock *)
  eauto.
- (* Sexit *)
  eauto with rtlgc.
- (* Sswitch *)
  eauto.
- (* Sreturn *)
  destruct o; [destruct rret; [eauto | monadInv TR] | monadInv TR; apply code_delta_refl].
- (* Slabel *)
  monadInv TR. destruct (ngoto!l); monadInv EQ0.
  match goal with
  | H: handle_error _ _ _ = OK _ _ _ |- _ =>
      destruct (handle_error_update_instr_inv _ _ _ _ _ _ _ H) as [incr' UPD]; clear H
  end.
  delta_chain; eauto with rtlgc.
- (* Sgoto *)
  destruct (ngoto!l); monadInv TR. apply code_delta_refl.
Qed.

(** Every instruction of a translated function satisfies [P]. *)

Theorem transl_function_instrs_gen:
  forall (f: CminorSel.function) (tf: RTL.function),
  all_stmt Q Qx Qs O f.(CminorSel.fn_body) ->
  RTLgen.transl_function f = Errors.OK tf ->
  forall pc i, tf.(RTL.fn_code)!pc = Some i -> P i.
Proof.
  intros f tf BODY TR pc i AT.
  destruct (transl_function_shape f tf TR) as (nentry & rparams & s & inc & TF & E).
  subst tf; simpl in AT.
  destruct (transl_fun_shape _ _ _ _ _ _ TF)
    as (ngoto & s1 & i1 & map1 & s2 & i2 & rvars & map2 & s3 & i3 & rret & s4 & i4
        & nret & s5 & i5 & i6 & RL & AV1 & AV2 & NR & AI & TS).
  assert (D: code_delta P init_state s).
  { apply code_delta_trans with s1.
    { destruct (reserve_labels_spec _ _ _ _ _ _ RL) as (C & _).
      red; intros. rewrite C in H. auto. }
    apply code_delta_trans with s2.
    { apply code_delta_same_nodes. eapply add_vars_shape; eauto. }
    apply code_delta_trans with s3.
    { apply code_delta_same_nodes. eapply add_vars_shape; eauto. }
    apply code_delta_trans with s4. eauto with rtlgc.
    apply code_delta_trans with s5. eauto with rtlgc.
    eapply transl_stmt_instrs; eauto. }
  destruct (D pc i AT) as [X | X]; auto.
  simpl in X. rewrite PTree.gempty in X. discriminate.
Qed.

End INSTRS.

(** The property, for every choice of [P], [Q], [Qx] and [Qs]. *)

Theorem transl_function_instrs_holds:
  forall (P: RTL.instruction -> Prop) (Q: expr -> Prop)
         (Qx: nat -> exitexpr -> Prop) (Qs: nat -> stmt -> Prop),
  (forall n, P (Inop n)) ->
  (forall r1 r n, P (Iop Omove (r1 :: nil) r n)) ->
  (forall op al rl rd n, Q (Eop op al) -> P (Iop op rl rd n)) ->
  (forall chunk addr al rl rd n,
     Q (Eload chunk addr al) -> P (Iload chunk addr rl rd n)) ->
  (forall ef al rl rd n,
     Q (Ebuiltin ef al) -> P (Ibuiltin ef (List.map (@BA reg) rl) (BR rd) n)) ->
  (forall id sg al rl rd n,
     Q (Eexternal id sg al) -> P (Icall sg (inr id) rl rd n)) ->
  (forall c rl n1 n2, P (Icond c rl n1 n2)) ->
  (forall r tbl, P (Ijumptable r tbl)) ->
  (forall orr, P (Ireturn orr)) ->
  (forall k chunk addr al b rl r n,
     Qs k (Sstore chunk addr al b) -> P (Istore chunk addr rl r n)) ->
  (forall k optid sg b cl rf rargs r n,
     Qs k (Scall optid sg (inl b) cl) -> P (Icall sg (inl rf) rargs r n)) ->
  (forall k optid sg id cl rargs r n,
     Qs k (Scall optid sg (inr id) cl) -> P (Icall sg (inr id) rargs r n)) ->
  (forall k sg b cl rf rargs,
     Qs k (Stailcall sg (inl b) cl) -> P (Itailcall sg (inl rf) rargs)) ->
  (forall k sg id cl rargs,
     Qs k (Stailcall sg (inr id) cl) -> P (Itailcall sg (inr id) rargs)) ->
  (forall k res ef args rargs res' n,
     Qs k (Sbuiltin res ef args) ->
     (res' = BR_none \/ exists r, res' = BR r) ->
     P (Ibuiltin ef (RTLgen.convert_builtin_args args rargs) res' n)) ->
  forall (f: CminorSel.function) (tf: RTL.function),
  all_stmt Q Qx Qs O f.(CminorSel.fn_body) ->
  RTLgen.transl_function f = Errors.OK tf ->
  forall pc i, tf.(RTL.fn_code)!pc = Some i -> P i.
Proof.
  intros. eapply transl_function_instrs_gen with (P := P) (Q := Q) (Qs := Qs); eauto.
Qed.
