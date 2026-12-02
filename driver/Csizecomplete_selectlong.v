(** The clause of CompCert C on the size of a function: the weight of
  the CminorSel expressions that the constructors of [SelectLong] and
  of [SelectDiv] build, and the weight of the CminorSel expression
  that [Selection] builds for a Cminor operator.

  [Csizecomplete_selectop] defines the test [sel_calls_ok] and
  proves, for each constructor of [SelectOp] that the translation of
  an expression calls, a bound on the weight of its result
  ([Csizecomplete_measures.sel_wexpr]) and that its result passes
  [sel_calls_ok] if its arguments pass it.  This file proves the same
  two lemmas, [c_weight] and [c_calls_ok], for each constructor [c]
  of [SelectLong] and of [SelectDiv].  The constant of [c_weight],
  the weight of the result minus the weights of the arguments, is 5
  except in these cases.
  - An immediate shift ([shllimm], [shrluimm], [shrlimm]): 10.
  - The high part of a product by a constant ([mullhu], [mullhs]):
    10.
  - A multiplication by a constant ([mullimm_base], [mullimm]): 35,
    and for [mull] 30 more than the two arguments.
  - A division by a constant.  [divu_mul], [divlu_mull]: at most 25
    in all.  [divs_mul], [divls_mull]: at most 55 in all.
    [divuimm]: 25.  [divsimm]: 55.  [divu], [divlu]: 20 more than the
    two arguments.  [divs], [divls]: 50 more.
  - A modulus by a constant.  [mod_from_div], [modl_from_divl]: 45.
    [moduimm]: 70.  [modsimm]: 100.  [modu], [modlu]: 65 more than
    the two arguments.  [mods], [modls]: 95 more.
  - A floating-point division by a constant ([divfimm], [divfsimm]):
    10.
  The lemmas on the divisions and on the moduli hold for both
  answers of [Compopts.optim_for_size]: the division operation, or
  the multiplication by a pseudo-inverse of the divisor.

  The file then proves the lemmas on the functions of [Selection]
  that translate the operators of Cminor.
  - [sel_constant_weight], [sel_unop_weight], [sel_binop_weight]: the
    expression of a constant, of a unary operator and of a binary
    operator weighs at most the constant that
    [Csizecomplete_measures.cm_wconst], [cm_wunop] and [cm_wbinop]
    give the operator, plus the weights of the arguments.
  - [load_weight], [store_weight]: a load and a store weigh at most 5
    more than their arguments.
  - [condexpr_of_expr_weight]: the condition of an expression weighs
    at most 5 more than the expression.
  - [sel_constant_calls_ok], [sel_unop_calls_ok],
    [sel_binop_calls_ok], [load_calls_ok],
    [condexpr_of_expr_calls_ok]: the results pass [sel_calls_ok] if
    the arguments pass it; [store_debug], [store_sigs]: a store whose
    arguments pass [sel_calls_ok] names no debug variable and passes
    the test of the signatures.
  These lemmas hold for both answers of
  [SelectOp.symbol_is_relocatable] and of [Compopts.optim_for_size]. *)

From Coq Require Import FunInd.
Require Import Coqlib AST Integers Floats.
Require Import Op CminorSel.
Require Import SelectOp SplitLong SelectLong SelectDiv Selection.
Require Cminor.
Require Import Csizecomplete_measures Csizecomplete_support Csizecomplete_selectop.

Local Open Scope cminorsel_scope.
Local Open Scope Z_scope.

Section SELECT.

Context {hf: helper_functions}.

(** * 64-bit integers: constants and conversions *)

Lemma longconst_weight:
  forall n, sel_wexpr (longconst n) <= 5.
Proof.
  intros. unfold longconst. splitlong_false. wfin.
Qed.

Lemma longconst_calls_ok:
  forall n, sel_calls_ok (longconst n) = true.
Proof.
  reflexivity.
Qed.

Local Hint Resolve longconst_calls_ok: selcalls.

Lemma intoflong_weight:
  forall e, sel_wexpr (intoflong e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold intoflong. splitlong_false. Cases; wfin.
Qed.

Lemma intoflong_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (intoflong e) = true.
Proof.
  intros. unfold intoflong. splitlong_false. Cases; cfin.
Qed.

Lemma longofint_weight:
  forall e, sel_wexpr (longofint e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold longofint. splitlong_false.
  Cases; wuse1 longconst longconst_weight; wfin.
Qed.

Lemma longofint_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (longofint e) = true.
Proof.
  intros. unfold longofint. splitlong_false. Cases; cfin.
Qed.

Lemma longofintu_weight:
  forall e, sel_wexpr (longofintu e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold longofintu. splitlong_false.
  Cases; wuse1 longconst longconst_weight; wfin.
Qed.

Lemma longofintu_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (longofintu e) = true.
Proof.
  intros. unfold longofintu. splitlong_false. Cases; cfin.
Qed.

Lemma longoffloat_weight:
  forall e, sel_wexpr (longoffloat e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold longoffloat. splitlong_false. wfin.
Qed.

Lemma longoffloat_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (longoffloat e) = true.
Proof.
  intros. unfold longoffloat. splitlong_false. cfin.
Qed.

Lemma floatoflong_weight:
  forall e, sel_wexpr (floatoflong e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold floatoflong. splitlong_false. wfin.
Qed.

Lemma floatoflong_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (floatoflong e) = true.
Proof.
  intros. unfold floatoflong. splitlong_false. cfin.
Qed.

Lemma longofsingle_weight:
  forall e, sel_wexpr (longofsingle e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold longofsingle. splitlong_false. wfin.
Qed.

Lemma longofsingle_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (longofsingle e) = true.
Proof.
  intros. unfold longofsingle. splitlong_false. cfin.
Qed.

Lemma singleoflong_weight:
  forall e, sel_wexpr (singleoflong e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold singleoflong. splitlong_false. wfin.
Qed.

Lemma singleoflong_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (singleoflong e) = true.
Proof.
  intros. unfold singleoflong. splitlong_false. cfin.
Qed.

Local Hint Resolve intoflong_calls_ok longofint_calls_ok longofintu_calls_ok
                   longoffloat_calls_ok floatoflong_calls_ok longofsingle_calls_ok
                   singleoflong_calls_ok: selcalls.

(** * 64-bit integers: bitwise operations *)

Lemma notl_weight:
  forall e, sel_wexpr (notl e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold notl. splitlong_false.
  Cases; wuse1 longconst longconst_weight; wfin.
Qed.

Lemma notl_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (notl e) = true.
Proof.
  intros. unfold notl. splitlong_false. Cases; cfin.
Qed.

Local Hint Resolve notl_calls_ok: selcalls.

Lemma andlimm_weight:
  forall n e, sel_wexpr (andlimm n e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold andlimm. Cases; wuse1 longconst longconst_weight; wfin.
Qed.

Lemma andlimm_calls_ok:
  forall n e, sel_calls_ok e = true -> sel_calls_ok (andlimm n e) = true.
Proof.
  intros. unfold andlimm. Cases; cfin.
Qed.

Local Hint Resolve andlimm_calls_ok: selcalls.

Lemma andl_weight:
  forall e1 e2, sel_wexpr (andl e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold andl. splitlong_false.
  Cases; wuse2 andlimm andlimm_weight; wfin.
Qed.

Lemma andl_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (andl e1 e2) = true.
Proof.
  intros. unfold andl. splitlong_false. Cases; cfin.
Qed.

Lemma orlimm_weight:
  forall n e, sel_wexpr (orlimm n e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold orlimm. Cases; wuse1 longconst longconst_weight; wfin.
Qed.

Lemma orlimm_calls_ok:
  forall n e, sel_calls_ok e = true -> sel_calls_ok (orlimm n e) = true.
Proof.
  intros. unfold orlimm. Cases; cfin.
Qed.

Local Hint Resolve orlimm_calls_ok: selcalls.

Lemma orl_weight:
  forall e1 e2, sel_wexpr (orl e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold orl. splitlong_false.
  Cases; wuse2 orlimm orlimm_weight; wfin.
Qed.

Lemma orl_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (orl e1 e2) = true.
Proof.
  intros. unfold orl. splitlong_false. Cases; cfin.
Qed.

Lemma xorlimm_weight:
  forall n e, sel_wexpr (xorlimm n e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold xorlimm.
  Cases; wuse1 longconst longconst_weight; wuse1 notl notl_weight; wfin.
Qed.

Lemma xorlimm_calls_ok:
  forall n e, sel_calls_ok e = true -> sel_calls_ok (xorlimm n e) = true.
Proof.
  intros. unfold xorlimm. Cases; cfin.
Qed.

Local Hint Resolve xorlimm_calls_ok: selcalls.

Lemma xorl_weight:
  forall e1 e2, sel_wexpr (xorl e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold xorl. splitlong_false.
  Cases; wuse2 xorlimm xorlimm_weight; wfin.
Qed.

Lemma xorl_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (xorl e1 e2) = true.
Proof.
  intros. unfold xorl. splitlong_false. Cases; cfin.
Qed.

Local Hint Resolve andl_calls_ok orl_calls_ok xorl_calls_ok: selcalls.

(** * 64-bit integers: shifts *)

(** An immediate shift whose amount is out of range is the shift
  operation applied to the amount as a constant: 10 more than the
  argument. *)

Lemma shllimm_weight:
  forall e n, sel_wexpr (shllimm e n) <= 10 + sel_wexpr e.
Proof.
  intros. unfold shllimm. splitlong_false. Cases; wfin.
Qed.

Lemma shllimm_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (shllimm e n) = true.
Proof.
  intros. unfold shllimm. splitlong_false. Cases; cfin.
Qed.

Lemma shrluimm_weight:
  forall e n, sel_wexpr (shrluimm e n) <= 10 + sel_wexpr e.
Proof.
  intros. unfold shrluimm. splitlong_false. Cases; wfin.
Qed.

Lemma shrluimm_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (shrluimm e n) = true.
Proof.
  intros. unfold shrluimm. splitlong_false. Cases; cfin.
Qed.

Lemma shrlimm_weight:
  forall e n, sel_wexpr (shrlimm e n) <= 10 + sel_wexpr e.
Proof.
  intros. unfold shrlimm. splitlong_false. Cases; wfin.
Qed.

Lemma shrlimm_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (shrlimm e n) = true.
Proof.
  intros. unfold shrlimm. splitlong_false. Cases; cfin.
Qed.

Local Hint Resolve shllimm_calls_ok shrluimm_calls_ok shrlimm_calls_ok: selcalls.

Lemma shll_weight:
  forall e1 e2, sel_wexpr (shll e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold shll. splitlong_false.
  Cases; wuse2 shllimm shllimm_weight; wfin.
Qed.

Lemma shll_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (shll e1 e2) = true.
Proof.
  intros. unfold shll. splitlong_false. Cases; cfin.
Qed.

Lemma shrl_weight:
  forall e1 e2, sel_wexpr (shrl e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold shrl. splitlong_false.
  Cases; wuse2 shrlimm shrlimm_weight; wfin.
Qed.

Lemma shrl_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (shrl e1 e2) = true.
Proof.
  intros. unfold shrl. splitlong_false. Cases; cfin.
Qed.

Lemma shrlu_weight:
  forall e1 e2, sel_wexpr (shrlu e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold shrlu. splitlong_false.
  Cases; wuse2 shrluimm shrluimm_weight; wfin.
Qed.

Lemma shrlu_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (shrlu e1 e2) = true.
Proof.
  intros. unfold shrlu. splitlong_false. Cases; cfin.
Qed.

Lemma shrxlimm_weight:
  forall e n, sel_wexpr (shrxlimm e n) <= 5 + sel_wexpr e.
Proof.
  intros. unfold shrxlimm. splitlong_false. Cases; wfin.
Qed.

Lemma shrxlimm_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (shrxlimm e n) = true.
Proof.
  intros. unfold shrxlimm. splitlong_false. Cases; cfin.
Qed.

Local Hint Resolve shll_calls_ok shrl_calls_ok shrlu_calls_ok shrxlimm_calls_ok: selcalls.

(** * 64-bit integers: addition, subtraction, multiplication *)

Lemma addlimm_weight:
  forall n e, sel_wexpr (addlimm n e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold addlimm. Cases; wuse1 longconst longconst_weight; wfin.
Qed.

Lemma addlimm_calls_ok:
  forall n e, sel_calls_ok e = true -> sel_calls_ok (addlimm n e) = true.
Proof.
  intros. unfold addlimm. Cases; cfin.
Qed.

Local Hint Resolve addlimm_calls_ok: selcalls.

Lemma addl_weight:
  forall e1 e2, sel_wexpr (addl e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold addl. splitlong_false.
  Cases; wuse2 addlimm addlimm_weight; wfin.
Qed.

Lemma addl_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (addl e1 e2) = true.
Proof.
  intros. unfold addl. splitlong_false. Cases; cfin.
Qed.

Lemma negl_weight:
  forall e, sel_wexpr (negl e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold negl. splitlong_false.
  Cases; wuse1 longconst longconst_weight; wfin.
Qed.

Lemma negl_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (negl e) = true.
Proof.
  intros. unfold negl. splitlong_false. Cases; cfin.
Qed.

Lemma subl_weight:
  forall e1 e2, sel_wexpr (subl e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold subl. splitlong_false.
  Cases; wuse2 addlimm addlimm_weight; wfin.
Qed.

Lemma subl_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (subl e1 e2) = true.
Proof.
  intros. unfold subl. splitlong_false. Cases; cfin.
Qed.

Local Hint Resolve addl_calls_ok negl_calls_ok subl_calls_ok: selcalls.

(** A multiplication by a constant that has two bits set is the sum
  of two shifts of the argument, which a [Elet] binds: 35 more than
  the argument. *)

Lemma mullimm_base_weight:
  forall n e, sel_wexpr (mullimm_base n e) <= 35 + sel_wexpr e.
Proof.
  intros. unfold mullimm_base.
  Cases; wuse2 addl addl_weight; wuse2 shllimm shllimm_weight; wfin.
Qed.

Lemma mullimm_base_calls_ok:
  forall n e, sel_calls_ok e = true -> sel_calls_ok (mullimm_base n e) = true.
Proof.
  intros. unfold mullimm_base. Cases; cfin.
Qed.

Local Hint Resolve mullimm_base_calls_ok: selcalls.

Lemma mullimm_weight:
  forall n e, sel_wexpr (mullimm n e) <= 35 + sel_wexpr e.
Proof.
  intros. unfold mullimm. splitlong_false.
  Cases; wuse1 longconst longconst_weight; wuse2 addlimm addlimm_weight;
  wuse2 mullimm_base mullimm_base_weight; wfin.
Qed.

Lemma mullimm_calls_ok:
  forall n e, sel_calls_ok e = true -> sel_calls_ok (mullimm n e) = true.
Proof.
  intros. unfold mullimm. splitlong_false. Cases; cfin.
Qed.

Local Hint Resolve mullimm_calls_ok: selcalls.

(** A multiplication of which one argument is a constant, of weight
  5, weighs at most 35 more than the other argument. *)

Lemma mull_weight:
  forall e1 e2, sel_wexpr (mull e1 e2) <= 30 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold mull. splitlong_false.
  Cases; wuse2 mullimm mullimm_weight; wfin.
Qed.

Lemma mull_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (mull e1 e2) = true.
Proof.
  intros. unfold mull. splitlong_false. Cases; cfin.
Qed.

(** The high part of the product of an expression by a constant: the
  operation and the constant. *)

Lemma mullhu_weight:
  forall e n, sel_wexpr (mullhu e n) <= 10 + sel_wexpr e.
Proof.
  intros. unfold mullhu. splitlong_false.
  wuse1 longconst longconst_weight; wfin.
Qed.

Lemma mullhu_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (mullhu e n) = true.
Proof.
  intros. unfold mullhu. splitlong_false. cfin.
Qed.

Lemma mullhs_weight:
  forall e n, sel_wexpr (mullhs e n) <= 10 + sel_wexpr e.
Proof.
  intros. unfold mullhs. splitlong_false.
  wuse1 longconst longconst_weight; wfin.
Qed.

Lemma mullhs_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (mullhs e n) = true.
Proof.
  intros. unfold mullhs. splitlong_false. cfin.
Qed.

Local Hint Resolve mull_calls_ok mullhu_calls_ok mullhs_calls_ok: selcalls.

(** * 64-bit integers: division operations and comparisons *)

Lemma divlu_base_weight:
  forall e1 e2, sel_wexpr (divlu_base e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold divlu_base. splitlong_false. wfin.
Qed.

Lemma divlu_base_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (divlu_base e1 e2) = true.
Proof.
  intros. unfold divlu_base. splitlong_false. cfin.
Qed.

Lemma modlu_base_weight:
  forall e1 e2, sel_wexpr (modlu_base e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold modlu_base. splitlong_false. wfin.
Qed.

Lemma modlu_base_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (modlu_base e1 e2) = true.
Proof.
  intros. unfold modlu_base. splitlong_false. cfin.
Qed.

Lemma divls_base_weight:
  forall e1 e2, sel_wexpr (divls_base e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold divls_base. splitlong_false. wfin.
Qed.

Lemma divls_base_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (divls_base e1 e2) = true.
Proof.
  intros. unfold divls_base. splitlong_false. cfin.
Qed.

Lemma modls_base_weight:
  forall e1 e2, sel_wexpr (modls_base e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold modls_base. splitlong_false. wfin.
Qed.

Lemma modls_base_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (modls_base e1 e2) = true.
Proof.
  intros. unfold modls_base. splitlong_false. cfin.
Qed.

Lemma cmplu_weight:
  forall c e1 e2, sel_wexpr (cmplu c e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold cmplu. splitlong_false. Cases; wfin.
Qed.

Lemma cmplu_calls_ok:
  forall c e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (cmplu c e1 e2) = true.
Proof.
  intros. unfold cmplu. splitlong_false. Cases; cfin.
Qed.

Lemma cmpl_weight:
  forall c e1 e2, sel_wexpr (cmpl c e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold cmpl. splitlong_false. Cases; wfin.
Qed.

Lemma cmpl_calls_ok:
  forall c e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (cmpl c e1 e2) = true.
Proof.
  intros. unfold cmpl. splitlong_false. Cases; cfin.
Qed.

Local Hint Resolve divlu_base_calls_ok modlu_base_calls_ok divls_base_calls_ok
                   modls_base_calls_ok cmplu_calls_ok cmpl_calls_ok: selcalls.

(** * Divisions and moduli of 32-bit integers by a constant *)

(** The quotient of the variable that a [Elet] binds by a constant
  divisor: the high part of the product of the variable by a
  constant, under an immediate shift. *)

Lemma divu_mul_weight:
  forall p m, sel_wexpr (divu_mul p m) <= 25.
Proof.
  intros. unfold divu_mul.
  wuse2 shruimm shruimm_weight; wuse2 mulhu mulhu_weight; wfin.
Qed.

Lemma divu_mul_calls_ok:
  forall p m, sel_calls_ok (divu_mul p m) = true.
Proof.
  intros. unfold divu_mul. cfin.
Qed.

Local Hint Resolve divu_mul_calls_ok: selcalls.

(** An unsigned division by a constant: a shift, the division
  operation, or the product under a [Elet].  The bound holds for
  both answers of [Compopts.optim_for_size]. *)

Lemma divuimm_weight:
  forall e n, sel_wexpr (divuimm e n) <= 25 + sel_wexpr e.
Proof.
  intros. unfold divuimm.
  Cases; wuse2 shruimm shruimm_weight; wuse2 divu_base divu_base_weight;
  wuse2 divu_mul divu_mul_weight; wfin.
Qed.

Lemma divuimm_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (divuimm e n) = true.
Proof.
  intros. unfold divuimm. Cases; cfin.
Qed.

Local Hint Resolve divuimm_calls_ok: selcalls.

Lemma divu_weight:
  forall e1 e2, sel_wexpr (divu e1 e2) <= 20 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold divu.
  Cases; wuse2 divuimm divuimm_weight; wuse2 divu_base divu_base_weight; wfin.
Qed.

Lemma divu_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (divu e1 e2) = true.
Proof.
  intros. unfold divu. Cases; cfin.
Qed.

(** The remainder of the variable that a [Elet] binds, from its
  quotient [equo] by the constant [n]: a subtraction, the variable,
  and the product of [equo] by [n]. *)

Lemma mod_from_div_weight:
  forall equo n, sel_wexpr (mod_from_div equo n) <= 45 + sel_wexpr equo.
Proof.
  intros. unfold mod_from_div. wuse2 mulimm mulimm_weight; wfin.
Qed.

Lemma mod_from_div_calls_ok:
  forall equo n, sel_calls_ok equo = true -> sel_calls_ok (mod_from_div equo n) = true.
Proof.
  intros. unfold mod_from_div. cfin.
Qed.

Local Hint Resolve mod_from_div_calls_ok: selcalls.

Lemma moduimm_weight:
  forall e n, sel_wexpr (moduimm e n) <= 70 + sel_wexpr e.
Proof.
  intros. unfold moduimm.
  Cases; wuse2 andimm andimm_weight; wuse2 modu_base modu_base_weight;
  wuse2 mod_from_div mod_from_div_weight; wuse2 divu_mul divu_mul_weight; wfin.
Qed.

Lemma moduimm_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (moduimm e n) = true.
Proof.
  intros. unfold moduimm. Cases; cfin.
Qed.

Local Hint Resolve moduimm_calls_ok: selcalls.

Lemma modu_weight:
  forall e1 e2, sel_wexpr (modu e1 e2) <= 65 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold modu.
  Cases; wuse2 moduimm moduimm_weight; wuse2 modu_base modu_base_weight; wfin.
Qed.

Lemma modu_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (modu e1 e2) = true.
Proof.
  intros. unfold modu. Cases; cfin.
Qed.

(** The signed quotient of the variable that a [Elet] binds by a
  constant divisor: the high part of a product, an addition of the
  variable, a shift, and the addition of the sign bit of the
  variable. *)

Lemma divs_mul_weight:
  forall p m, sel_wexpr (divs_mul p m) <= 55.
Proof.
  intros. unfold divs_mul. cbv zeta.
  Cases; wuse2 add add_weight; wuse2 shrimm shrimm_weight; wuse2 add add_weight;
  wuse2 mulhs mulhs_weight; wuse2 shruimm shruimm_weight; wfin.
Qed.

Lemma divs_mul_calls_ok:
  forall p m, sel_calls_ok (divs_mul p m) = true.
Proof.
  intros. unfold divs_mul. cbv zeta. Cases; cfin.
Qed.

Local Hint Resolve divs_mul_calls_ok: selcalls.

Lemma divsimm_weight:
  forall e n, sel_wexpr (divsimm e n) <= 55 + sel_wexpr e.
Proof.
  intros. unfold divsimm.
  Cases; wuse2 shrximm shrximm_weight; wuse2 divs_base divs_base_weight;
  wuse2 divs_mul divs_mul_weight; wfin.
Qed.

Lemma divsimm_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (divsimm e n) = true.
Proof.
  intros. unfold divsimm. Cases; cfin.
Qed.

Local Hint Resolve divsimm_calls_ok: selcalls.

Lemma divs_weight:
  forall e1 e2, sel_wexpr (divs e1 e2) <= 50 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold divs.
  Cases; wuse2 divsimm divsimm_weight; wuse2 divs_base divs_base_weight; wfin.
Qed.

Lemma divs_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (divs e1 e2) = true.
Proof.
  intros. unfold divs. Cases; cfin.
Qed.

Lemma modsimm_weight:
  forall e n, sel_wexpr (modsimm e n) <= 100 + sel_wexpr e.
Proof.
  intros. unfold modsimm.
  Cases; wuse2 mod_from_div mod_from_div_weight; wuse2 shrximm shrximm_weight;
  wuse2 mods_base mods_base_weight; wuse2 divs_mul divs_mul_weight; wfin.
Qed.

Lemma modsimm_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (modsimm e n) = true.
Proof.
  intros. unfold modsimm. Cases; cfin.
Qed.

Local Hint Resolve modsimm_calls_ok: selcalls.

Lemma mods_weight:
  forall e1 e2, sel_wexpr (mods e1 e2) <= 95 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold mods.
  Cases; wuse2 modsimm modsimm_weight; wuse2 mods_base mods_base_weight; wfin.
Qed.

Lemma mods_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (mods e1 e2) = true.
Proof.
  intros. unfold mods. Cases; cfin.
Qed.

Local Hint Resolve divu_calls_ok modu_calls_ok divs_calls_ok mods_calls_ok: selcalls.

(** * Divisions and moduli of 64-bit integers by a constant *)

Lemma modl_from_divl_weight:
  forall equo n, sel_wexpr (modl_from_divl equo n) <= 45 + sel_wexpr equo.
Proof.
  intros. unfold modl_from_divl.
  wuse2 subl subl_weight; wuse2 mullimm mullimm_weight; wfin.
Qed.

Lemma modl_from_divl_calls_ok:
  forall equo n, sel_calls_ok equo = true -> sel_calls_ok (modl_from_divl equo n) = true.
Proof.
  intros. unfold modl_from_divl. cfin.
Qed.

Lemma divlu_mull_weight:
  forall p m, sel_wexpr (divlu_mull p m) <= 25.
Proof.
  intros. unfold divlu_mull.
  wuse2 shrluimm shrluimm_weight; wuse2 mullhu mullhu_weight; wfin.
Qed.

Lemma divlu_mull_calls_ok:
  forall p m, sel_calls_ok (divlu_mull p m) = true.
Proof.
  intros. unfold divlu_mull. cfin.
Qed.

Local Hint Resolve modl_from_divl_calls_ok divlu_mull_calls_ok: selcalls.

Lemma divlu_weight:
  forall e1 e2, sel_wexpr (divlu e1 e2) <= 20 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold divlu.
  Cases; wuse1 longconst longconst_weight; wuse2 shrluimm shrluimm_weight;
  wuse2 divlu_base divlu_base_weight; wuse2 divlu_mull divlu_mull_weight; wfin.
Qed.

Lemma divlu_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (divlu e1 e2) = true.
Proof.
  intros. unfold divlu. Cases; cfin.
Qed.

Lemma modlu_weight:
  forall e1 e2, sel_wexpr (modlu e1 e2) <= 65 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold modlu.
  Cases; wuse2 andl andl_weight; wuse1 longconst longconst_weight;
  wuse2 modlu_base modlu_base_weight; wuse2 modl_from_divl modl_from_divl_weight;
  wuse2 divlu_mull divlu_mull_weight; wfin.
Qed.

Lemma modlu_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (modlu e1 e2) = true.
Proof.
  intros. unfold modlu. Cases; cfin.
Qed.

Lemma divls_mull_weight:
  forall p m, sel_wexpr (divls_mull p m) <= 55.
Proof.
  intros. unfold divls_mull. cbv zeta.
  Cases; wuse2 addl addl_weight; wuse2 shrlimm shrlimm_weight; wuse2 addl addl_weight;
  wuse2 mullhs mullhs_weight; wuse2 shrluimm shrluimm_weight; wfin.
Qed.

Lemma divls_mull_calls_ok:
  forall p m, sel_calls_ok (divls_mull p m) = true.
Proof.
  intros. unfold divls_mull. cbv zeta. Cases; cfin.
Qed.

Local Hint Resolve divls_mull_calls_ok: selcalls.

Lemma divls_weight:
  forall e1 e2, sel_wexpr (divls e1 e2) <= 50 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold divls.
  Cases; wuse1 longconst longconst_weight; wuse2 shrxlimm shrxlimm_weight;
  wuse2 divls_base divls_base_weight; wuse2 divls_mull divls_mull_weight; wfin.
Qed.

Lemma divls_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (divls e1 e2) = true.
Proof.
  intros. unfold divls. Cases; cfin.
Qed.

Lemma modls_weight:
  forall e1 e2, sel_wexpr (modls e1 e2) <= 95 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold modls.
  Cases; wuse1 longconst longconst_weight; wuse2 modl_from_divl modl_from_divl_weight;
  wuse2 shrxlimm shrxlimm_weight; wuse2 modls_base modls_base_weight;
  wuse2 divls_mull divls_mull_weight; wfin.
Qed.

Lemma modls_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (modls e1 e2) = true.
Proof.
  intros. unfold modls. Cases; cfin.
Qed.

Local Hint Resolve divlu_calls_ok modlu_calls_ok divls_calls_ok modls_calls_ok: selcalls.

(** * Floating-point divisions *)

(** A division by a constant is the division or the multiplication
  by the inverse of the constant: the operation and the constant. *)

Lemma divfimm_weight:
  forall e n, sel_wexpr (divfimm e n) <= 10 + sel_wexpr e.
Proof.
  intros. unfold divfimm. Cases; wfin.
Qed.

Lemma divfimm_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (divfimm e n) = true.
Proof.
  intros. unfold divfimm. Cases; cfin.
Qed.

Local Hint Resolve divfimm_calls_ok: selcalls.

Lemma divf_weight:
  forall e1 e2, sel_wexpr (divf e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold divf. Cases; wuse2 divfimm divfimm_weight; wfin.
Qed.

Lemma divf_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (divf e1 e2) = true.
Proof.
  intros. unfold divf. Cases; cfin.
Qed.

Lemma divfsimm_weight:
  forall e n, sel_wexpr (divfsimm e n) <= 10 + sel_wexpr e.
Proof.
  intros. unfold divfsimm. Cases; wfin.
Qed.

Lemma divfsimm_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (divfsimm e n) = true.
Proof.
  intros. unfold divfsimm. Cases; cfin.
Qed.

Local Hint Resolve divfsimm_calls_ok: selcalls.

Lemma divfs_weight:
  forall e1 e2, sel_wexpr (divfs e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold divfs. Cases; wuse2 divfsimm divfsimm_weight; wfin.
Qed.

Lemma divfs_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (divfs e1 e2) = true.
Proof.
  intros. unfold divfs. Cases; cfin.
Qed.

Local Hint Resolve divf_calls_ok divfs_calls_ok: selcalls.

(** * The operators of Cminor *)

(** The expression that [Selection] builds for a constant weighs at
  most [cm_wconst]: 10 for the address of a symbol, for both answers
  of [symbol_is_relocatable], and 5 for every other constant. *)

Lemma sel_constant_weight:
  forall cst, sel_wexpr (sel_constant cst) <= cm_wconst cst.
Proof.
  intros. destruct cst; cbn [sel_constant cm_wconst].
- wfin.
- wfin.
- wfin.
- apply longconst_weight.
- apply addrsymbol_weight.
- apply addrstack_weight.
Qed.

Lemma sel_constant_calls_ok:
  forall cst, sel_calls_ok (sel_constant cst) = true.
Proof.
  intros. destruct cst; cbn [sel_constant]; try reflexivity.
- apply addrsymbol_calls_ok.
Qed.

(** The expression of a unary operator weighs at most [cm_wunop]
  more than its argument. *)

Lemma sel_unop_weight:
  forall op e, sel_wexpr (sel_unop op e) <= cm_wunop op + sel_wexpr e.
Proof.
  intros. destruct op; cbn [sel_unop cm_wunop].
- apply cast8unsigned_weight.
- apply cast8signed_weight.
- apply cast16unsigned_weight.
- apply cast16signed_weight.
- apply negint_weight.
- apply notint_weight.
- apply negf_weight.
- apply absf_weight.
- apply negfs_weight.
- apply absfs_weight.
- apply singleoffloat_weight.
- apply floatofsingle_weight.
- apply intoffloat_weight.
- apply intuoffloat_weight.
- apply floatofint_weight.
- apply floatofintu_weight.
- apply intofsingle_weight.
- apply intuofsingle_weight.
- apply singleofint_weight.
- apply singleofintu_weight.
- apply negl_weight.
- apply notl_weight.
- apply intoflong_weight.
- apply longofint_weight.
- apply longofintu_weight.
- apply longoffloat_weight.
- apply longuoffloat_weight.
- apply floatoflong_weight.
- apply floatoflongu_weight.
- apply longofsingle_weight.
- apply longuofsingle_weight.
- apply singleoflong_weight.
- apply singleoflongu_weight.
Qed.

Lemma sel_unop_calls_ok:
  forall op e, sel_calls_ok e = true -> sel_calls_ok (sel_unop op e) = true.
Proof.
  intros. destruct op; cbn [sel_unop]; auto with selcalls.
Qed.

(** The expression of a binary operator weighs at most [cm_wbinop]
  more than its two arguments: 30 for a multiplication, 50 and 20
  for a signed and an unsigned division, 95 and 65 for a signed and
  an unsigned modulus, 5 for every other operator.  The bound holds
  for both answers of [Compopts.optim_for_size]. *)

Lemma sel_binop_weight:
  forall op e1 e2,
  sel_wexpr (sel_binop op e1 e2) <= cm_wbinop op + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. destruct op; cbn [sel_binop cm_wbinop].
- apply add_weight.
- apply sub_weight.
- apply mul_weight.
- apply divs_weight.
- apply divu_weight.
- apply mods_weight.
- apply modu_weight.
- apply and_weight.
- apply or_weight.
- apply xor_weight.
- apply shl_weight.
- apply shr_weight.
- apply shru_weight.
- apply addf_weight.
- apply subf_weight.
- apply mulf_weight.
- apply divf_weight.
- apply addfs_weight.
- apply subfs_weight.
- apply mulfs_weight.
- apply divfs_weight.
- apply addl_weight.
- apply subl_weight.
- apply mull_weight.
- apply divls_weight.
- apply divlu_weight.
- apply modls_weight.
- apply modlu_weight.
- apply andl_weight.
- apply orl_weight.
- apply xorl_weight.
- apply shll_weight.
- apply shrl_weight.
- apply shrlu_weight.
- apply comp_weight.
- apply compu_weight.
- apply compf_weight.
- apply compfs_weight.
- apply cmpl_weight.
- apply cmplu_weight.
Qed.

Lemma sel_binop_calls_ok:
  forall op e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (sel_binop op e1 e2) = true.
Proof.
  intros. destruct op; cbn [sel_binop]; auto with selcalls.
Qed.

(** * Loads, stores and conditions *)

(** A load weighs at most 5 more than the expression of its address,
  and so does a store, in addition to the expression of the value
  stored:
  when the address fits an addressing mode, the load or the store
  takes the place of the operation that computes the address. *)

Lemma load_weight:
  forall chunk e, sel_wexpr (load chunk e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold load. generalize (addressing_weight_load chunk e).
  destruct (addressing chunk e) as [mode args]. cbn [snd sel_wexpr]. auto.
Qed.

Lemma load_calls_ok:
  forall chunk e, sel_calls_ok e = true -> sel_calls_ok (load chunk e) = true.
Proof.
  intros chunk e H. unfold load. generalize (addressing_calls_ok chunk e H).
  destruct (addressing chunk e) as [mode args]. cbn [snd sel_calls_ok]. auto.
Qed.

Lemma store_weight:
  forall chunk e1 e2,
  sel_wstmt (store chunk e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold store. generalize (addressing_weight_store chunk e1).
  destruct (addressing chunk e1) as [mode args]. cbn [snd sel_wstmt]. lia.
Qed.

(** A store whose two arguments pass [sel_calls_ok] names no debug
  variable and passes the test of the signatures. *)

Lemma store_debug:
  forall chunk e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_dstmt (store chunk e1 e2) = nil.
Proof.
  intros chunk e1 e2 H1 H2. unfold store.
  generalize (addressing_calls_ok chunk e1 H1).
  destruct (addressing chunk e1) as [mode args]. cbn [snd sel_dstmt]. intros A.
  rewrite (sel_calls_ok_list_debug _ A), (sel_calls_ok_debug _ H2). reflexivity.
Qed.

Lemma store_sigs:
  forall chunk e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_sstmt (store chunk e1 e2) = true.
Proof.
  intros chunk e1 e2 H1 H2. unfold store.
  generalize (addressing_calls_ok chunk e1 H1).
  destruct (addressing chunk e1) as [mode args]. cbn [snd sel_sstmt]. intros A.
  rewrite (sel_calls_ok_list_sigs _ A), (sel_calls_ok_sigs _ H2). reflexivity.
Qed.

(** The condition of an expression: a comparison becomes the
  condition, of the same weight; a conditional expression and a
  [Elet] become the same construct over the conditions of their
  arms; every other expression becomes its comparison with zero, one
  more node. *)

Lemma condexpr_of_expr_weight:
  forall e, sel_wcond (condexpr_of_expr e) <= 5 + sel_wexpr e.
Proof.
  intros e. functional induction (condexpr_of_expr e);
  cbn [sel_wcond sel_wexpr sel_wexprlist sel_len].
- unfold uses_weight. lia.
- lia.
- lia.
- unfold uses_weight. lia.
Qed.

Lemma condexpr_of_expr_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok_cond (condexpr_of_expr e) = true.
Proof.
  intros e. functional induction (condexpr_of_expr e);
  cbn [sel_calls_ok sel_calls_ok_list sel_calls_ok_cond]; intros H.
- exact H.
- apply andb_prop in H. destruct H as [H H3]. apply andb_prop in H. destruct H as [H1 H2].
  rewrite H1, (IHc H2), (IHc0 H3). reflexivity.
- apply andb_prop in H. destruct H as [H1 H2]. rewrite H1, (IHc H2). reflexivity.
- rewrite H. reflexivity.
Qed.

End SELECT.

Global Hint Resolve
  longconst_calls_ok intoflong_calls_ok longofint_calls_ok longofintu_calls_ok
  longoffloat_calls_ok floatoflong_calls_ok longofsingle_calls_ok singleoflong_calls_ok
  notl_calls_ok andlimm_calls_ok andl_calls_ok orlimm_calls_ok orl_calls_ok
  xorlimm_calls_ok xorl_calls_ok shllimm_calls_ok shrluimm_calls_ok shrlimm_calls_ok
  shll_calls_ok shrl_calls_ok shrlu_calls_ok shrxlimm_calls_ok addlimm_calls_ok
  addl_calls_ok negl_calls_ok subl_calls_ok mullimm_base_calls_ok mullimm_calls_ok
  mull_calls_ok mullhu_calls_ok mullhs_calls_ok divlu_base_calls_ok modlu_base_calls_ok
  divls_base_calls_ok modls_base_calls_ok cmplu_calls_ok cmpl_calls_ok
  divu_mul_calls_ok divuimm_calls_ok divu_calls_ok mod_from_div_calls_ok
  moduimm_calls_ok modu_calls_ok divs_mul_calls_ok divsimm_calls_ok divs_calls_ok
  modsimm_calls_ok mods_calls_ok modl_from_divl_calls_ok divlu_mull_calls_ok
  divlu_calls_ok modlu_calls_ok divls_mull_calls_ok divls_calls_ok modls_calls_ok
  divfimm_calls_ok divf_calls_ok divfsimm_calls_ok divfs_calls_ok
  sel_constant_calls_ok sel_unop_calls_ok sel_binop_calls_ok load_calls_ok: selcalls.
