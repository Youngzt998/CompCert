(** The clause of CompCert C on the size of a function: the lemmas
  that the proofs of the statements on the six passes from CompCert C
  to RTL share.

  [Csizecomplete_measures] defines the weight of a function, the list
  of its debug variables and the test of its signatures in each
  language from CompCert C to CminorSel.  This file proves:
  - the sum of the weights of the elements of a list distributes over
    the concatenation of two lists, is not negative when no weight
    is, and is at least the sum over the image of the list under a
    function that increases no weight ([weight_sum_app],
    [weight_sum_pos], [weight_sum_map_le]);
  - the arithmetic of [uses_weight], the weight of an RTL
    instruction that reads [n] registers;
  - no weight is negative, and the weight of an expression of
    CminorSel, Cminor, Csharpminor or Clight is at least 5, the least
    weight of an RTL instruction;
  - [c_wexpr k a], the weight of a CompCert C expression under a
    chain of [k] temporaries, grows with [k] ([c_wexpr_mono]);
  - [cl_wassign a], the weight of an assignment to the Clight
    expression [a] without the weight of the value, is between
    [55 + cl_wexpr a] and [70 + 2 * cl_wexpr a];
  - the debug variable that an external function names
    ([ef_debug_ident_charact]), and the one that an RTL builtin
    names ([debug_setvar_ident_builtin]);
  - the debug variables that the external functions of a program
    name ([debug_externals], [debug_externals_c]): they are those of
    each of its external functions, and a program whose external
    functions are external functions of another program names no
    other variable.  This is the case of the output of [SimplExpr],
    of [SimplLocals], of [Cshmgen] and of a pass that transforms a
    program function by function ([Completeness_transform.program_rel]),
    such as [Cminorgen];
  - an internal function of the image of a program under
    [transform_partial_program] comes from an internal function of
    the program of the same name
    ([transform_partial_program_internal_inv]);
  - [sig_ok] decides [RTLlimits.sig_no_any32], the condition of the
    limits of the back end on a signature ([sig_ok_correct]). *)

Require Import Coqlib Maps AST Errors.
Require Import Ctypes Cop.
Require Csyntax Clight Csharpminor Cminor CminorSel RTL.
Require SimplExpr SimplLocals Cshmgen Cminorgen.
Require Import Completeness_transform.
Require SimplExprspec SimplExprcomplete_support SimplLocalscomplete_support.
Require Cshmgencomplete_support Cshmgencomplete_program Cminorgencomplete_support.
Require RTLgencomplete_support.
Require Import RTLsize RTLlimits.
Require RTLlimitscomplete_checker.
Require Import Csizecomplete_measures.

Local Open Scope Z_scope.

(** * Sums of weights over a list *)

(** The weight of a list of Cminor, Csharpminor or Clight expressions
  and of a list of builtin arguments of CminorSel is the sum of the
  weights of its elements, written with [fold_right]. *)

Section WEIGHT_SUM.

Variable A: Type.
Variable w: A -> Z.

Lemma weight_sum_app:
  forall l1 l2,
  fold_right (fun a n => w a + n) 0 (l1 ++ l2)
  = fold_right (fun a n => w a + n) 0 l1 + fold_right (fun a n => w a + n) 0 l2.
Proof.
  induction l1 as [|a l1 IH]; simpl; intros l2.
- lia.
- rewrite IH. lia.
Qed.

Lemma weight_sum_pos:
  (forall a, 0 <= w a) ->
  forall l, 0 <= fold_right (fun a n => w a + n) 0 l.
Proof.
  intros POS. induction l as [|a l IH]; simpl.
- lia.
- generalize (POS a). lia.
Qed.

End WEIGHT_SUM.

Lemma weight_sum_map_le:
  forall (A B: Type) (w: A -> Z) (w': B -> Z) (f: A -> B),
  (forall a, w' (f a) <= w a) ->
  forall l,
  fold_right (fun b n => w' b + n) 0 (map f l) <= fold_right (fun a n => w a + n) 0 l.
Proof.
  intros A B w w' f LE. induction l as [|a l IH]; simpl.
- lia.
- generalize (LE a). lia.
Qed.

Lemma list_length_z_app:
  forall (A: Type) (l1 l2: list A),
  list_length_z (l1 ++ l2) = list_length_z l1 + list_length_z l2.
Proof.
  intros. rewrite !list_length_z_nat. rewrite app_length. lia.
Qed.

(** * The weight of an instruction that reads [n] registers *)

Lemma uses_weight_least:
  forall n, 5 <= uses_weight n.
Proof.
  intros. unfold uses_weight. lia.
Qed.

Lemma uses_weight_le:
  forall n, 0 <= n -> uses_weight n <= 5 + n.
Proof.
  intros. unfold uses_weight. lia.
Qed.

Lemma uses_weight_small:
  forall n, n <= 4 -> uses_weight n = 5.
Proof.
  intros. unfold uses_weight. lia.
Qed.

Lemma uses_weight_mono:
  forall n m, n <= m -> uses_weight n <= uses_weight m.
Proof.
  intros. unfold uses_weight. lia.
Qed.

Lemma uses_weight_add:
  forall n m, 0 <= m -> uses_weight (n + m) <= uses_weight n + m.
Proof.
  intros. unfold uses_weight. lia.
Qed.

(** [uses_weight] is the weight that [RTLsize] gives to an
  instruction. *)

Lemma instr_weight_uses:
  forall i, instr_weight i = uses_weight (list_length_z (RTL.instr_uses i)).
Proof.
  reflexivity.
Qed.

(** * No weight is negative *)

(** ** CminorSel *)

Lemma sel_len_pos:
  forall al, 0 <= sel_len al.
Proof.
  induction al; cbn [sel_len]; lia.
Qed.

Lemma sel_wexpr_wexprlist_wcond_least:
  (forall a, 5 <= sel_wexpr a)
  /\ (forall al, 0 <= sel_wexprlist al)
  /\ (forall c, 5 <= sel_wcond c).
Proof.
  apply RTLgencomplete_support.expr_exprlist_condexpr_ind; intros;
  cbn [sel_wexpr sel_wexprlist sel_wcond];
  try match goal with
      | |- context [uses_weight ?n] => generalize (uses_weight_least n)
      end;
  lia.
Qed.

Lemma sel_wexpr_least:
  forall a, 5 <= sel_wexpr a.
Proof.
  exact (proj1 sel_wexpr_wexprlist_wcond_least).
Qed.

Lemma sel_wexprlist_pos:
  forall al, 0 <= sel_wexprlist al.
Proof.
  exact (proj1 (proj2 sel_wexpr_wexprlist_wcond_least)).
Qed.

Lemma sel_wcond_least:
  forall c, 5 <= sel_wcond c.
Proof.
  exact (proj2 (proj2 sel_wexpr_wexprlist_wcond_least)).
Qed.

Lemma sel_wexit_pos:
  forall x, 0 <= sel_wexit x.
Proof.
  induction x; cbn [sel_wexit];
  try match goal with
      | e: CminorSel.expr |- _ => generalize (sel_wexpr_least e)
      end;
  try match goal with
      | c: CminorSel.condexpr |- _ => generalize (sel_wcond_least c)
      end;
  lia.
Qed.

Lemma sel_wbarg_pos:
  forall a, 0 <= sel_wbarg a.
Proof.
  induction a; cbn [sel_wbarg];
  try match goal with
      | e: CminorSel.expr |- _ => generalize (sel_wexpr_least e)
      end;
  lia.
Qed.

Lemma sel_wbargs_pos:
  forall al, 0 <= sel_wbargs al.
Proof.
  intros. unfold sel_wbargs. apply weight_sum_pos. exact sel_wbarg_pos.
Qed.

Lemma sel_wbargs_app:
  forall al1 al2, sel_wbargs (al1 ++ al2) = sel_wbargs al1 + sel_wbargs al2.
Proof.
  intros. unfold sel_wbargs. apply weight_sum_app.
Qed.

Lemma sel_wstmt_pos:
  forall s, 0 <= sel_wstmt s.
Proof.
  induction s; cbn [sel_wstmt];
  repeat match goal with
         | |- context [match ?x with inl _ => _ | inr _ => _ end] => destruct x
         | |- context [match ?x with Some _ => _ | None => _ end] => destruct x
         end;
  cbn beta iota;
  repeat match goal with
         | |- context [uses_weight ?n] =>
             generalize (uses_weight_least n); generalize (uses_weight n); intros
         end;
  repeat match goal with
         | e: CminorSel.expr |- _ =>
             generalize (sel_wexpr_least e); generalize (sel_wexpr e); clear e; intros
         | e: CminorSel.exprlist |- _ =>
             generalize (sel_wexprlist_pos e); generalize (sel_wexprlist e); clear e; intros
         | e: CminorSel.condexpr |- _ =>
             generalize (sel_wcond_least e); generalize (sel_wcond e); clear e; intros
         | e: CminorSel.exitexpr |- _ =>
             generalize (sel_wexit_pos e); generalize (sel_wexit e); clear e; intros
         | e: list (builtin_arg CminorSel.expr) |- _ =>
             generalize (sel_wbargs_pos e); generalize (sel_wbargs e); clear e; intros
         end;
  lia.
Qed.

Lemma sel_weight_least:
  forall f, 5 <= sel_weight f.
Proof.
  intros. unfold sel_weight.
  generalize (list_length_z_pos (CminorSel.fn_params f)) (sel_wstmt_pos (CminorSel.fn_body f)).
  lia.
Qed.

(** ** Cminor *)

Lemma cm_wconst_least:
  forall c, 5 <= cm_wconst c.
Proof.
  destruct c; simpl; lia.
Qed.

Lemma cm_wunop_least:
  forall op, 5 <= cm_wunop op.
Proof.
  destruct op; simpl; lia.
Qed.

Lemma cm_wbinop_least:
  forall op, 5 <= cm_wbinop op.
Proof.
  destruct op; simpl; lia.
Qed.

Lemma cm_wexpr_least:
  forall a, 5 <= cm_wexpr a.
Proof.
  induction a; cbn [cm_wexpr].
- lia.
- apply cm_wconst_least.
- generalize (cm_wunop_least u). lia.
- generalize (cm_wbinop_least b). lia.
- lia.
Qed.

Lemma cm_wexprlist_pos:
  forall al, 0 <= cm_wexprlist al.
Proof.
  intros. unfold cm_wexprlist. apply weight_sum_pos.
  intros a. generalize (cm_wexpr_least a). lia.
Qed.

Lemma cm_wexprlist_app:
  forall al1 al2, cm_wexprlist (al1 ++ al2) = cm_wexprlist al1 + cm_wexprlist al2.
Proof.
  intros. unfold cm_wexprlist. apply weight_sum_app.
Qed.

Lemma cm_wcall_least:
  forall n, 0 <= n -> 10 <= cm_wcall n.
Proof.
  intros. unfold cm_wcall. lia.
Qed.

Lemma cm_wswitch_least:
  forall n, 0 <= n -> 50 <= cm_wswitch n.
Proof.
  intros. unfold cm_wswitch. lia.
Qed.

Lemma cm_wstmt_pos:
  forall s, 0 <= cm_wstmt s.
Proof.
  induction s; cbn [cm_wstmt];
  repeat match goal with
         | |- context [match ?x with Some _ => _ | None => _ end] => destruct x
         end;
  cbn beta iota;
  unfold cm_wcall, cm_wswitch;
  repeat match goal with
         | |- context [list_length_z ?l] =>
             generalize (list_length_z_pos l); generalize (list_length_z l); intros
         end;
  repeat match goal with
         | e: Cminor.expr |- _ =>
             generalize (cm_wexpr_least e); generalize (cm_wexpr e); clear e; intros
         | e: list Cminor.expr |- _ =>
             generalize (cm_wexprlist_pos e); generalize (cm_wexprlist e); clear e; intros
         end;
  lia.
Qed.

Lemma cm_weight_least:
  forall f, 5 <= cm_weight f.
Proof.
  intros. unfold cm_weight.
  generalize (list_length_z_pos (Cminor.fn_params f)) (cm_wstmt_pos (Cminor.fn_body f)).
  lia.
Qed.

(** ** Csharpminor *)

Lemma csh_wexpr_least:
  forall a, 5 <= csh_wexpr a.
Proof.
  induction a; cbn [csh_wexpr]; try lia.
- generalize (cm_wunop_least u). lia.
- generalize (cm_wbinop_least b). lia.
Qed.

Lemma csh_wexprlist_pos:
  forall al, 0 <= csh_wexprlist al.
Proof.
  intros. unfold csh_wexprlist. apply weight_sum_pos.
  intros a. generalize (csh_wexpr_least a). lia.
Qed.

Lemma csh_wexprlist_app:
  forall al1 al2, csh_wexprlist (al1 ++ al2) = csh_wexprlist al1 + csh_wexprlist al2.
Proof.
  intros. unfold csh_wexprlist. apply weight_sum_app.
Qed.

Lemma csh_wstmt_wls_pos:
  (forall s, 0 <= csh_wstmt s) /\ (forall ls, 0 <= csh_wls ls).
Proof.
  apply Cminorgencomplete_support.stmt_lbl_stmt_ind; intros;
  cbn [csh_wstmt csh_wls];
  repeat match goal with
         | |- context [match ?x with Some _ => _ | None => _ end] => destruct x
         end;
  cbn beta iota;
  unfold cm_wcall;
  repeat match goal with
         | |- context [list_length_z ?l] =>
             generalize (list_length_z_pos l); generalize (list_length_z l); intros
         end;
  repeat match goal with
         | e: Csharpminor.expr |- _ =>
             generalize (csh_wexpr_least e); generalize (csh_wexpr e); clear e; intros
         | e: list Csharpminor.expr |- _ =>
             generalize (csh_wexprlist_pos e); generalize (csh_wexprlist e); clear e; intros
         end;
  lia.
Qed.

Lemma csh_wstmt_pos:
  forall s, 0 <= csh_wstmt s.
Proof.
  exact (proj1 csh_wstmt_wls_pos).
Qed.

Lemma csh_wls_pos:
  forall ls, 0 <= csh_wls ls.
Proof.
  exact (proj2 csh_wstmt_wls_pos).
Qed.

Lemma csh_weight_least:
  forall f, 5 <= csh_weight f.
Proof.
  intros. unfold csh_weight.
  generalize (list_length_z_pos (Csharpminor.fn_params f)) (csh_wstmt_pos (Csharpminor.fn_body f)).
  lia.
Qed.

(** ** Clight *)

Lemma cl_wunop_least:
  forall op, 5 <= cl_wunop op.
Proof.
  destruct op; simpl; lia.
Qed.

Lemma cl_wbinop_least:
  forall op, 10 <= cl_wbinop op.
Proof.
  destruct op; simpl; lia.
Qed.

Lemma cl_wexpr_least:
  forall a, 5 <= cl_wexpr a.
Proof.
  induction a; cbn [cl_wexpr]; unfold cl_wcast; try lia.
- generalize (cl_wunop_least u). lia.
- generalize (cl_wbinop_least b). lia.
Qed.

Lemma cl_wexprlist_pos:
  forall al, 0 <= cl_wexprlist al.
Proof.
  intros. unfold cl_wexprlist. apply weight_sum_pos.
  intros a. generalize (cl_wexpr_least a). lia.
Qed.

Lemma cl_wexprlist_app:
  forall al1 al2, cl_wexprlist (al1 ++ al2) = cl_wexprlist al1 + cl_wexprlist al2.
Proof.
  intros. unfold cl_wexprlist. apply weight_sum_app.
Qed.

(** The weight of an assignment without the weight of its value. *)

Lemma cl_wassign_lower:
  forall a, 55 + cl_wexpr a <= cl_wassign a.
Proof.
  intros. generalize (cl_wexpr_least a). destruct a; cbn [cl_wassign]; lia.
Qed.

Lemma cl_wassign_upper:
  forall a, cl_wassign a <= 70 + 2 * cl_wexpr a.
Proof.
  intros. generalize (cl_wexpr_least a). destruct a; cbn [cl_wassign]; lia.
Qed.

Lemma cl_wstmt_wls_pos:
  (forall s, 0 <= cl_wstmt s) /\ (forall ls, 0 <= cl_wls ls).
Proof.
  apply Cshmgencomplete_support.cl_statement_lblstmt_ind; intros;
  cbn [cl_wstmt cl_wls]; unfold cl_wcast;
  repeat match goal with
         | |- context [match ?x with Some _ => _ | None => _ end] => destruct x
         end;
  cbn beta iota;
  repeat match goal with
         | |- context [cl_wassign ?a] =>
             generalize (cl_wassign_lower a) (cl_wexpr_least a);
             generalize (cl_wassign a) (cl_wexpr a); intros
         end;
  repeat match goal with
         | |- context [list_length_z ?l] =>
             generalize (list_length_z_pos l); generalize (list_length_z l); intros
         end;
  repeat match goal with
         | e: Clight.expr |- _ =>
             generalize (cl_wexpr_least e); generalize (cl_wexpr e); clear e; intros
         | e: list Clight.expr |- _ =>
             generalize (cl_wexprlist_pos e); generalize (cl_wexprlist e); clear e; intros
         end;
  lia.
Qed.

Lemma cl_wstmt_pos:
  forall s, 0 <= cl_wstmt s.
Proof.
  exact (proj1 cl_wstmt_wls_pos).
Qed.

Lemma cl_wls_pos:
  forall ls, 0 <= cl_wls ls.
Proof.
  exact (proj2 cl_wstmt_wls_pos).
Qed.

Lemma cl_weight_least:
  forall f, 5 <= cl_weight f.
Proof.
  intros. unfold cl_weight.
  generalize (list_length_z_pos (Clight.fn_params f)) (cl_wstmt_pos (Clight.fn_body f)).
  lia.
Qed.

Lemma cl_weight_locals_least:
  forall f, 5 <= cl_weight_locals f.
Proof.
  intros. unfold cl_weight_locals.
  generalize (list_length_z_pos (Clight.fn_params f)) (list_length_z_pos (Clight.fn_vars f))
             (cl_wstmt_pos (Clight.fn_body f)).
  lia.
Qed.

(** ** CompCert C *)

(** The cases of the weight of an expression on the type and on the
  form of a left-hand side. *)

Ltac destruct_c_wexpr_tests :=
  repeat match goal with
         | |- context [if type_is_volatile ?t then _ else _] => destruct (type_is_volatile t)
         | |- context [if c_is_var ?l then _ else _] => destruct (c_is_var l)
         end.

Lemma c_wexpr_wexprlist_pos:
  (forall a k, 0 <= k -> 0 <= c_wexpr k a)
  /\ (forall rl, 0 <= c_wexprlist rl).
Proof.
  apply SimplExprspec.expr_exprlist_ind; intros;
  cbn [c_wexpr c_wexprlist]; unfold c_wset, cl_wcast;
  destruct_c_wexpr_tests;
  repeat match goal with
         | H: forall k, 0 <= k -> 0 <= c_wexpr k ?a |- context [c_wexpr ?j ?a] =>
             let P := fresh "P" in
             assert (P: 0 <= c_wexpr j a) by (apply H; lia);
             generalize P; clear P; generalize (c_wexpr j a); intros
         end;
  try match goal with
      | |- context [cl_wunop ?op] => generalize (cl_wunop_least op)
      end;
  try match goal with
      | |- context [cl_wbinop ?op] => generalize (cl_wbinop_least op)
      end;
  lia.
Qed.

Lemma c_wexpr_pos:
  forall a k, 0 <= k -> 0 <= c_wexpr k a.
Proof.
  exact (proj1 c_wexpr_wexprlist_pos).
Qed.

Lemma c_wexprlist_pos:
  forall rl, 0 <= c_wexprlist rl.
Proof.
  exact (proj2 c_wexpr_wexprlist_pos).
Qed.

(** The weight of an expression grows with the length of the chain of
  temporaries that receive its value. *)

Lemma c_wexpr_mono:
  forall a k k', k <= k' -> c_wexpr k a <= c_wexpr k' a.
Proof.
  assert (M: (forall a k k', k <= k' -> c_wexpr k a <= c_wexpr k' a)
             /\ (forall rl: Csyntax.exprlist, True)).
  { apply SimplExprspec.expr_exprlist_ind; intros; auto;
    cbn [c_wexpr]; unfold c_wset;
    destruct_c_wexpr_tests;
    repeat match goal with
           | H: forall k k', k <= k' -> c_wexpr k ?a <= c_wexpr k' ?a,
             L: ?k <= ?k' |- context [c_wexpr (?k + 1) ?a] =>
               generalize (H (k + 1) (k' + 1) ltac:(lia)); clear H; intro
           | H: forall k k', k <= k' -> c_wexpr k ?a <= c_wexpr k' ?a,
             L: ?k <= ?k' |- context [c_wexpr ?k ?a] =>
               generalize (H k k' L); clear H; intro
           end;
    lia. }
  exact (proj1 M).
Qed.

Lemma c_wstmt_wls_pos:
  (forall s, 0 <= c_wstmt s) /\ (forall ls, 0 <= c_wls ls).
Proof.
  apply SimplExprcomplete_support.statement_lblstmts_ind; intros;
  cbn [c_wstmt c_wls]; unfold cl_wcast;
  repeat match goal with
         | |- context [match ?x with Some _ => _ | None => _ end] => destruct x
         end;
  cbn beta iota;
  repeat match goal with
         | e: Csyntax.expr |- _ =>
             generalize (c_wexpr_pos e 0 ltac:(lia)); generalize (c_wexpr 0 e); clear e; intros
         end;
  lia.
Qed.

Lemma c_wstmt_pos:
  forall s, 0 <= c_wstmt s.
Proof.
  exact (proj1 c_wstmt_wls_pos).
Qed.

Lemma c_wls_pos:
  forall ls, 0 <= c_wls ls.
Proof.
  exact (proj2 c_wstmt_wls_pos).
Qed.

Lemma c_weight_least:
  forall f, 5 <= c_weight f.
Proof.
  intros. unfold c_weight.
  generalize (list_length_z_pos (Csyntax.fn_params f)) (list_length_z_pos (Csyntax.fn_vars f))
             (c_wstmt_pos (Csyntax.fn_body f)).
  lia.
Qed.

(** * The functions of the image of a program *)

(** An internal function of the image of a program under
  [transform_partial_program (transf_partial_fundef f)] is the result
  of [f] on an internal function of the program of the same name.
  [Cminorgen], [Selection] and [RTLgen] build their output in this
  way. *)

Lemma transform_partial_program_internal_inv:
  forall (F1 F2 V: Type) (f: F1 -> res F2)
         (p: AST.program (AST.fundef F1) V) (tp: AST.program (AST.fundef F2) V) id tf,
  transform_partial_program (transf_partial_fundef f) p = OK tp ->
  In (id, Gfun (AST.Internal tf)) (AST.prog_defs tp) ->
  exists x, In (id, Gfun (AST.Internal x)) (AST.prog_defs p) /\ f x = OK tf.
Proof.
  intros F1 F2 V f p tp id tf TR IN.
  exact (program_rel_internal_inv (transform_partial_program_rel f p tp TR) id tf IN).
Qed.

(** * The debug variables *)

(** The debug variable that an external function names. *)

Lemma ef_debug_ident_charact:
  forall ef v,
  In v (ef_debug_ident ef) <-> exists targs, ef = EF_debug 2%positive v targs.
Proof.
  intros ef v. split.
- destruct ef; simpl; try contradiction.
  destruct kind as [k|k|]; try contradiction. destruct k; try contradiction.
  intros [E | []]. subst. eauto.
- intros (targs & E). subst ef. simpl. auto.
Qed.

(** The debug variable that an RTL builtin names is the one of its
  external function, and the other instructions name none. *)

Lemma debug_setvar_ident_builtin:
  forall ef args res s,
  debug_setvar_ident (RTL.Ibuiltin ef args res s) = ef_debug_ident ef.
Proof.
  reflexivity.
Qed.

Lemma debug_setvar_ident_other:
  forall i,
  match i with RTL.Ibuiltin _ _ _ _ => False | _ => True end ->
  debug_setvar_ident i = nil.
Proof.
  destruct i; simpl; intros; auto; contradiction.
Qed.

(** The debug variables that the external functions of a program
  name, for the languages from Csharpminor on. *)

Lemma debug_externals_charact:
  forall (F V: Type) (defs: list (ident * globdef (AST.fundef F) V)) v,
  In v (debug_externals defs) <->
  exists id ef, In (id, Gfun (AST.External ef)) defs /\ In v (ef_debug_ident ef).
Proof.
  intros. unfold debug_externals. rewrite in_flat_map. split.
- intros ((id & g) & IN & INV).
  destruct g as [[f|ef]|gv]; simpl in INV; try contradiction.
  exists id, ef; auto.
- intros (id & ef & IN & INV). exists (id, Gfun (AST.External ef)); auto.
Qed.

Lemma debug_externals_in:
  forall (F V: Type) (defs: list (ident * globdef (AST.fundef F) V)) id ef,
  In (id, Gfun (AST.External ef)) defs ->
  incl (ef_debug_ident ef) (debug_externals defs).
Proof.
  intros F V defs id ef IN v INV. apply debug_externals_charact. eauto.
Qed.

(** The same for the definition that the map of the definitions of a
  program binds to an identifier.  [Selection] reads this map to turn
  the call of an external function into a builtin. *)

Lemma debug_externals_defmap:
  forall (F V: Type) (p: AST.program (AST.fundef F) V) id ef,
  (prog_defmap p)!id = Some (Gfun (AST.External ef)) ->
  incl (ef_debug_ident ef) (debug_externals (AST.prog_defs p)).
Proof.
  intros F V p id ef GET. apply debug_externals_in with id.
  apply in_prog_defmap; auto.
Qed.

(** A list of definitions whose external functions are external
  functions of another list names no other variable. *)

Lemma debug_externals_incl:
  forall (F1 F2 V1 V2: Type)
         (defs: list (ident * globdef (AST.fundef F1) V1))
         (tdefs: list (ident * globdef (AST.fundef F2) V2)),
  (forall id ef, In (id, Gfun (AST.External ef)) tdefs ->
                 exists id', In (id', Gfun (AST.External ef)) defs) ->
  incl (debug_externals tdefs) (debug_externals defs).
Proof.
  intros F1 F2 V1 V2 defs tdefs EXT v IN.
  apply debug_externals_charact in IN. destruct IN as (id & ef & IN & INV).
  destruct (EXT _ _ IN) as (id' & IN').
  apply debug_externals_charact. eauto.
Qed.

(** The case of a program and of its image under a pass that
  transforms it function by function. *)

Lemma debug_externals_program_rel:
  forall (F1 F2 V: Type) (R: F1 -> F2 -> Prop)
         (p: AST.program (AST.fundef F1) V) (tp: AST.program (AST.fundef F2) V),
  program_rel R p tp ->
  incl (debug_externals (AST.prog_defs tp)) (debug_externals (AST.prog_defs p)).
Proof.
  intros F1 F2 V R p tp REL. apply debug_externals_incl.
  intros id ef IN. exists id. exact (program_rel_external_inv REL id ef IN).
Qed.

Lemma debug_externals_cminorgen:
  forall p tp, Cminorgen.transl_program p = OK tp ->
  incl (debug_externals (AST.prog_defs tp)) (debug_externals (AST.prog_defs p)).
Proof.
  intros p tp TR.
  apply debug_externals_program_rel
    with (R := fun f tf => Cminorgen.transl_function f = OK tf).
  apply transform_partial_program_rel. exact TR.
Qed.

(** The debug variables that the external functions of a CompCert C
  or Clight program name. *)

Lemma debug_externals_c_charact:
  forall (F: Type) (defs: list (ident * globdef (Ctypes.fundef F) type)) v,
  In v (debug_externals_c defs) <->
  exists id ef targs tres cc,
    In (id, Gfun (Ctypes.External ef targs tres cc)) defs /\ In v (ef_debug_ident ef).
Proof.
  intros. unfold debug_externals_c. rewrite in_flat_map. split.
- intros ((id & g) & IN & INV).
  destruct g as [[f|ef targs tres cc]|gv]; simpl in INV; try contradiction.
  exists id, ef, targs, tres, cc; auto.
- intros (id & ef & targs & tres & cc & IN & INV).
  exists (id, Gfun (Ctypes.External ef targs tres cc)); auto.
Qed.

Lemma debug_externals_c_in:
  forall (F: Type) (defs: list (ident * globdef (Ctypes.fundef F) type)) id ef targs tres cc,
  In (id, Gfun (Ctypes.External ef targs tres cc)) defs ->
  incl (ef_debug_ident ef) (debug_externals_c defs).
Proof.
  intros F defs id ef targs tres cc IN v INV. apply debug_externals_c_charact.
  exists id, ef, targs, tres, cc; auto.
Qed.

Lemma debug_externals_c_incl:
  forall (F1 F2: Type)
         (defs: list (ident * globdef (Ctypes.fundef F1) type))
         (tdefs: list (ident * globdef (Ctypes.fundef F2) type)),
  (forall id ef targs tres cc,
   In (id, Gfun (Ctypes.External ef targs tres cc)) tdefs ->
   exists id' targs' tres' cc',
     In (id', Gfun (Ctypes.External ef targs' tres' cc')) defs) ->
  incl (debug_externals_c tdefs) (debug_externals_c defs).
Proof.
  intros F1 F2 defs tdefs EXT v IN.
  apply debug_externals_c_charact in IN.
  destruct IN as (id & ef & targs & tres & cc & IN & INV).
  destruct (EXT _ _ _ _ _ IN) as (id' & targs' & tres' & cc' & IN').
  apply debug_externals_c_charact. exists id', ef, targs', tres', cc'; auto.
Qed.

(** The external functions of the output of [SimplExpr] and of
  [SimplLocals] are external functions of the input. *)

Lemma debug_externals_simplexpr:
  forall p tp, SimplExpr.transl_program p = OK tp ->
  incl (debug_externals_c (Ctypes.prog_defs tp)) (debug_externals_c (Ctypes.prog_defs p)).
Proof.
  intros p tp TR. apply debug_externals_c_incl.
  intros id ef targs tres cc IN. exists id, targs, tres, cc.
  eapply SimplExprcomplete_support.transl_program_external_inv; eauto.
Qed.

Lemma debug_externals_simpllocals:
  forall p tp, SimplLocals.transf_program p = OK tp ->
  incl (debug_externals_c (Ctypes.prog_defs tp)) (debug_externals_c (Ctypes.prog_defs p)).
Proof.
  intros p tp TR. apply debug_externals_c_incl.
  intros id ef targs tres cc IN. exists id, targs, tres, cc.
  eapply SimplLocalscomplete_support.transf_program_external_inv; eauto.
Qed.

(** The external functions of the output of [Cshmgen] are external
  functions of the input. *)

Lemma debug_externals_cshmgen:
  forall p tp, Cshmgen.transl_program p = OK tp ->
  incl (debug_externals (AST.prog_defs tp)) (debug_externals_c (Ctypes.prog_defs p)).
Proof.
  intros p tp TR v IN.
  apply debug_externals_charact in IN. destruct IN as (id & ef & IN & INV).
  destruct (list_forall2_in_right _ (Cshmgencomplete_program.transl_program_defs _ _ TR) IN)
    as ([id1 g1] & IN1 & A & B).
  simpl in A, B. subst id1. destruct g1 as [fd | gv].
- destruct B as (fd' & E & T). inv E.
  destruct fd as [f | ef1 targs tres cc]; simpl in T.
  + monadInv T.
  + destruct (signature_eq (ef_sig ef1) (signature_of_type targs tres cc)); inv T.
    apply debug_externals_c_charact. exists id, ef, targs, tres, cc; auto.
- destruct B as (gv' & E & _). discriminate.
Qed.

(** * The signatures *)

(** [sig_ok] decides the condition of [RTLlimits] on a signature. *)

Lemma sig_ok_correct:
  forall sg, sig_ok sg = true <-> sig_no_any32 sg.
Proof.
  exact RTLlimitscomplete_checker.sig_no_any32_dec_correct.
Qed.

Lemma sig_ok_intro:
  forall sg, ~ In Xany32 (sig_args sg) -> sig_ok sg = true.
Proof.
  intros. apply sig_ok_correct. exact H.
Qed.

(** A signature whose arguments are the images of a list under a
  function that does not return [Xany32]. *)

Lemma sig_ok_map:
  forall (A: Type) (f: A -> xtype) (l: list A) res cc,
  (forall a, f a <> Xany32) ->
  sig_ok {| sig_args := map f l; sig_res := res; sig_cc := cc |} = true.
Proof.
  intros A f l res cc NE. apply sig_ok_intro. simpl. intros IN.
  apply list_in_map_inv in IN. destruct IN as (a & E & _).
  exact (NE a (eq_sym E)).
Qed.
