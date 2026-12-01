(** Completeness of the pass [Selection]: the constructors of 64-bit
  integer operations preserve the invariant of
  [Selectioncomplete_support], and so do [sel_binop] on the Cminor
  operators whose first operand is a 64-bit integer and [sel_unop]. *)

Require Import Coqlib Maps Errors AST Linking Integers Floats Builtins.
Require Import Cminor Cminortyping.
Require Import Op CminorSel.
Require Import SelectOp SplitLong SelectLong SelectDiv Selection.
Require Import SplitLongproof.
Require Import Completeness Asmgencomplete Selectioncomplete RTLgencomplete.
Require Import Selectioncomplete_support Selectioncomplete_switch Selectioncomplete_ops.

Local Open Scope cminorsel_scope.

(** On x86-64, a 64-bit integer is not split into two 32-bit halves. *)

Lemma if_splitlong:
  forall (A: Type) (a b: A), (if Archi.splitlong then a else b) = b.
Proof. reflexivity. Qed.

Section LONG.

Variable p: Cminor.program.
Variable hf: helper_functions.
Variable env: ident -> typ.
Variable f: Cminor.function.

Notation good := (good_expr p env f).

Local Hint Resolve addlimm_good: good.

(** ** Constants and conversions *)

Lemma longconst_good:
  forall le n, good le (longconst n) Tlong.
Proof.
  intros. change (longconst n) with (Eop (Olongconst n) Enil). Fin.
Qed.

Local Hint Resolve longconst_good: good.

Lemma intoflong_good:
  forall le a, good le a Tlong -> good le (intoflong a) Tint.
Proof.
  intros. unfold intoflong. rewrite if_splitlong. destruct (is_longconst a); Fin.
Qed.

Lemma longofint_good:
  forall le a, good le a Tint -> good le (longofint a) Tlong.
Proof.
  intros. unfold longofint. rewrite if_splitlong. destruct (SplitLong.is_intconst a); Fin.
Qed.

Lemma longofintu_good:
  forall le a, good le a Tint -> good le (longofintu a) Tlong.
Proof.
  intros. unfold longofintu. rewrite if_splitlong. destruct (SplitLong.is_intconst a); Fin.
Qed.

Lemma longoffloat_good:
  forall le a, good le a Tfloat -> good le (longoffloat a) Tlong.
Proof.
  intros. unfold longoffloat. rewrite if_splitlong. Fin.
Qed.

Lemma floatoflong_good:
  forall le a, good le a Tlong -> good le (floatoflong a) Tfloat.
Proof.
  intros. unfold floatoflong. rewrite if_splitlong. Fin.
Qed.

Lemma longofsingle_good:
  forall le a, good le a Tsingle -> good le (longofsingle a) Tlong.
Proof.
  intros. unfold longofsingle. rewrite if_splitlong. Fin.
Qed.

Lemma singleoflong_good:
  forall le a, good le a Tlong -> good le (singleoflong a) Tsingle.
Proof.
  intros. unfold singleoflong. rewrite if_splitlong. Fin.
Qed.

(** ** Logical operations *)

Lemma notl_good:
  forall le a, good le a Tlong -> good le (notl a) Tlong.
Proof.
  intros. unfold notl. rewrite if_splitlong. destruct (notl_match a); Ctor.
Qed.

Local Hint Resolve notl_good: good.

Lemma andlimm_good:
  forall le n a, good le a Tlong -> good le (andlimm n a) Tlong.
Proof.
  intros. unfold andlimm.
  destruct (Int64.eq n Int64.zero). Fin.
  destruct (Int64.eq n Int64.mone). auto.
  destruct (andlimm_match a); Ctor.
Qed.

Local Hint Resolve andlimm_good: good.

Lemma andl_good:
  forall le a b, good le a Tlong -> good le b Tlong -> good le (andl a b) Tlong.
Proof.
  intros. unfold andl. rewrite if_splitlong. destruct (andl_match a b); Ctor.
Qed.

Lemma orlimm_good:
  forall le n a, good le a Tlong -> good le (orlimm n a) Tlong.
Proof.
  intros. unfold orlimm.
  destruct (Int64.eq n Int64.zero). auto.
  destruct (Int64.eq n Int64.mone). Fin.
  destruct (orlimm_match a); Ctor.
Qed.

Local Hint Resolve orlimm_good: good.

Lemma orl_good:
  forall le a b, good le a Tlong -> good le b Tlong -> good le (orl a b) Tlong.
Proof.
  intros. unfold orl. rewrite if_splitlong. destruct (orl_match a b); Ctor.
Qed.

Lemma xorlimm_good:
  forall le n a, good le a Tlong -> good le (xorlimm n a) Tlong.
Proof.
  intros. unfold xorlimm.
  destruct (Int64.eq n Int64.zero). auto.
  destruct (Int64.eq n Int64.mone). Fin.
  destruct (xorlimm_match a); Ctor.
Qed.

Local Hint Resolve xorlimm_good: good.

Lemma xorl_good:
  forall le a b, good le a Tlong -> good le b Tlong -> good le (xorl a b) Tlong.
Proof.
  intros. unfold xorl. rewrite if_splitlong. destruct (xorl_match a b); Ctor.
Qed.

Local Hint Resolve andl_good orl_good xorl_good: good.

(** ** Shifts *)

Lemma shllimm_good:
  forall le a n, good le a Tlong -> good le (shllimm a n) Tlong.
Proof.
  intros. unfold shllimm. rewrite if_splitlong.
  destruct (Int.eq n Int.zero); auto.
  destruct (negb (Int.ltu n Int64.iwordsize')). Fin.
  destruct (shllimm_match a); Ctor.
Qed.

Lemma shrluimm_good:
  forall le a n, good le a Tlong -> good le (shrluimm a n) Tlong.
Proof.
  intros. unfold shrluimm. rewrite if_splitlong.
  destruct (Int.eq n Int.zero); auto.
  destruct (negb (Int.ltu n Int64.iwordsize')). Fin.
  destruct (shrluimm_match a); Ctor.
Qed.

Lemma shrlimm_good:
  forall le a n, good le a Tlong -> good le (shrlimm a n) Tlong.
Proof.
  intros. unfold shrlimm. rewrite if_splitlong.
  destruct (Int.eq n Int.zero); auto.
  destruct (negb (Int.ltu n Int64.iwordsize')). Fin.
  destruct (shrlimm_match a); Ctor.
Qed.

Local Hint Resolve shllimm_good shrluimm_good shrlimm_good: good.

Lemma shll_good:
  forall le a b, good le a Tlong -> good le b Tint -> good le (shll a b) Tlong.
Proof.
  intros. unfold shll. rewrite if_splitlong. destruct (SplitLong.is_intconst b); Fin.
Qed.

Lemma shrl_good:
  forall le a b, good le a Tlong -> good le b Tint -> good le (shrl a b) Tlong.
Proof.
  intros. unfold shrl. rewrite if_splitlong. destruct (SplitLong.is_intconst b); Fin.
Qed.

Lemma shrlu_good:
  forall le a b, good le a Tlong -> good le b Tint -> good le (shrlu a b) Tlong.
Proof.
  intros. unfold shrlu. rewrite if_splitlong. destruct (SplitLong.is_intconst b); Fin.
Qed.

(** ** Additions, subtractions and multiplications *)

Lemma addl_good:
  forall le a b, good le a Tlong -> good le b Tlong -> good le (addl a b) Tlong.
Proof.
  intros. unfold addl. rewrite if_splitlong. destruct (addl_match a b); Ctor.
Qed.

Lemma negl_good:
  forall le a, good le a Tlong -> good le (negl a) Tlong.
Proof.
  intros. unfold negl. rewrite if_splitlong. destruct (is_longconst a); Fin.
Qed.

Lemma subl_good:
  forall le a b, good le a Tlong -> good le b Tlong -> good le (subl a b) Tlong.
Proof.
  intros. unfold subl. rewrite if_splitlong. destruct (subl_match a b); Ctor.
Qed.

Local Hint Resolve addl_good negl_good subl_good: good.

Lemma mullimm_base_good:
  forall le n a, good le a Tlong -> good le (mullimm_base n a) Tlong.
Proof.
  intros. unfold mullimm_base.
  destruct (Int64.one_bits' n) as [ | i [ | j [ | ? ? ]]]; Fin.
  eapply good_Elet; eauto. Fin.
Qed.

Local Hint Resolve mullimm_base_good: good.

Lemma mullimm_good:
  forall le n a, good le a Tlong -> good le (mullimm n a) Tlong.
Proof.
  intros. unfold mullimm. rewrite if_splitlong.
  destruct (Int64.eq n Int64.zero). Fin.
  destruct (Int64.eq n Int64.one). auto.
  destruct (mullimm_match a); Ctor.
Qed.

Local Hint Resolve mullimm_good: good.

Lemma mull_good:
  forall le a b, good le a Tlong -> good le b Tlong -> good le (mull a b) Tlong.
Proof.
  intros. unfold mull. rewrite if_splitlong. destruct (mull_match a b); Ctor.
Qed.

Lemma mullhu_good:
  forall le a n, good le a Tlong -> good le (mullhu a n) Tlong.
Proof.
  intros. unfold mullhu. rewrite if_splitlong.
  assert (good le (longconst n) Tlong) by Fin. Fin.
Qed.

Lemma mullhs_good:
  forall le a n, good le a Tlong -> good le (mullhs a n) Tlong.
Proof.
  intros. unfold mullhs. rewrite if_splitlong.
  assert (good le (longconst n) Tlong) by Fin. Fin.
Qed.

Lemma shrxlimm_good:
  forall le a n, good le a Tlong -> good le (shrxlimm a n) Tlong.
Proof.
  intros. unfold shrxlimm. rewrite if_splitlong. destruct (Int.eq n Int.zero); Fin.
Qed.

Local Hint Resolve mull_good mullhu_good mullhs_good shrxlimm_good: good.

(** ** Comparisons *)

Lemma cmplu_good:
  forall le c a b, good le a Tlong -> good le b Tlong -> good le (cmplu c a b) Tint.
Proof.
  intros. unfold cmplu. rewrite if_splitlong.
  destruct (is_longconst a); destruct (is_longconst b); Fin.
Qed.

Lemma cmpl_good:
  forall le c a b, good le a Tlong -> good le b Tlong -> good le (cmpl c a b) Tint.
Proof.
  intros. unfold cmpl. rewrite if_splitlong.
  destruct (is_longconst a); destruct (is_longconst b); Fin.
Qed.

(** ** Divisions and moduli *)

Lemma divlu_base_good:
  forall le a b, good le a Tlong -> good le b Tlong -> good le (divlu_base a b) Tlong.
Proof. intros. unfold divlu_base. rewrite if_splitlong. Fin. Qed.

Lemma modlu_base_good:
  forall le a b, good le a Tlong -> good le b Tlong -> good le (modlu_base a b) Tlong.
Proof. intros. unfold modlu_base. rewrite if_splitlong. Fin. Qed.

Lemma divls_base_good:
  forall le a b, good le a Tlong -> good le b Tlong -> good le (divls_base a b) Tlong.
Proof. intros. unfold divls_base. rewrite if_splitlong. Fin. Qed.

Lemma modls_base_good:
  forall le a b, good le a Tlong -> good le b Tlong -> good le (modls_base a b) Tlong.
Proof. intros. unfold modls_base. rewrite if_splitlong. Fin. Qed.

Local Hint Resolve divlu_base_good modlu_base_good divls_base_good modls_base_good: good.

Lemma divlu_mull_good:
  forall le pp m, good (Tlong :: le) (divlu_mull pp m) Tlong.
Proof.
  intros. unfold divlu_mull. Fin.
Qed.

Lemma modl_from_divl_good:
  forall le equo n,
  good (Tlong :: le) equo Tlong -> good (Tlong :: le) (modl_from_divl equo n) Tlong.
Proof.
  intros. unfold modl_from_divl. Fin.
Qed.

Lemma divlu_good:
  forall le a b, good le a Tlong -> good le b Tlong -> good le (divlu a b) Tlong.
Proof.
  intros. unfold divlu.
  destruct (is_longconst b); [|Fin].
  destruct (is_longconst a). Fin.
  destruct (Int64.is_power2' i). Fin.
  destruct (Compopts.optim_for_size tt). Fin.
  destruct (divlu_mul_params (Int64.unsigned i)) as [[pp m]|]; [|Fin].
  eapply good_Elet; eauto. apply divlu_mull_good.
Qed.

Lemma modlu_good:
  forall le a b, good le a Tlong -> good le b Tlong -> good le (modlu a b) Tlong.
Proof.
  intros. unfold modlu.
  destruct (is_longconst b); [|Fin].
  destruct (is_longconst a). Fin.
  destruct (Int64.is_power2 i). Fin.
  destruct (Compopts.optim_for_size tt). Fin.
  destruct (divlu_mul_params (Int64.unsigned i)) as [[pp m]|]; [|Fin].
  eapply good_Elet; eauto. apply modl_from_divl_good. apply divlu_mull_good.
Qed.

Lemma divls_mull_good:
  forall le pp m, good (Tlong :: le) (divls_mull pp m) Tlong.
Proof.
  intros. unfold divls_mull.
  assert (G0: good (Tlong :: le) (Eletvar O) Tlong) by Fin.
  assert (G1: good (Tlong :: le) (mullhs (Eletvar O) (Int64.repr m)) Tlong) by Fin.
  destruct (zlt m Int64.half_modulus); Fin.
Qed.

Lemma divls_good:
  forall le a b, good le a Tlong -> good le b Tlong -> good le (divls a b) Tlong.
Proof.
  intros. unfold divls.
  destruct (is_longconst b); [|Fin].
  destruct (is_longconst a). Fin.
  destruct (Int64.is_power2' i).
  destruct (Int.ltu i0 (Int.repr 63)); Fin.
  destruct (Compopts.optim_for_size tt). Fin.
  destruct (divls_mul_params (Int64.signed i)) as [[pp m]|]; [|Fin].
  eapply good_Elet; eauto. apply divls_mull_good.
Qed.

Lemma modls_good:
  forall le a b, good le a Tlong -> good le b Tlong -> good le (modls a b) Tlong.
Proof.
  intros. unfold modls.
  destruct (is_longconst b); [|Fin].
  destruct (is_longconst a). Fin.
  destruct (Int64.is_power2' i).
  destruct (Int.ltu i0 (Int.repr 63)); [|Fin].
  eapply good_Elet; eauto. apply modl_from_divl_good. Fin.
  destruct (Compopts.optim_for_size tt). Fin.
  destruct (divls_mul_params (Int64.signed i)) as [[pp m]|]; [|Fin].
  eapply good_Elet; eauto. apply modl_from_divl_good. apply divls_mull_good.
Qed.

Local Hint Resolve shll_good shrl_good shrlu_good cmplu_good cmpl_good
                   divlu_good modlu_good divls_good modls_good: good.

(** ** The Cminor operators whose first operand is a 64-bit integer *)

Theorem sel_binop_long_good:
  forall le op a1 a2 targ2 tres,
  type_binop op = (Tlong, targ2, tres) ->
  good le a1 Tlong -> good le a2 targ2 ->
  good le (sel_binop op a1 a2) tres.
Proof.
  intros le op a1 a2 targ2 tres TY G1 G2.
  destruct op; simpl in TY; inv TY; simpl; Fin.
Qed.

(** ** The unary operators *)

Local Hint Resolve intoflong_good longofint_good longofintu_good longoffloat_good
                   floatoflong_good longofsingle_good singleoflong_good: good.

Theorem sel_unop_good:
  forall le op a targ tres,
  helper_functions_declared p hf ->
  type_unop op = (targ, tres) ->
  good le a targ ->
  good le (sel_unop op a) tres.
Proof.
  intros le op a targ tres HF TY G.
  destruct HF as (H1 & H2 & H3 & H4 & H5 & H6 & _).
  destruct op; simpl in TY; inv TY; simpl;
  unfold negf, absf, negfs, absfs, singleoffloat, floatofsingle, intoffloat, intofsingle,
         floatoflongu, longuofsingle, singleoflongu, longuoffloat;
  Fin.
- eapply good_Eexternal with (name := "__compcert_i64_dtou"%string); eauto.
  unfold proj_sig_args; simpl. Fin.
- eapply good_Eexternal with (name := "__compcert_i64_utod"%string); eauto.
  unfold proj_sig_args; simpl. Fin.
- eapply good_Eexternal with (name := "__compcert_i64_dtou"%string); eauto.
  unfold proj_sig_args, floatofsingle; simpl. Fin.
- eapply good_Eexternal with (name := "__compcert_i64_utof"%string); eauto.
  unfold proj_sig_args; simpl. Fin.
Qed.

End LONG.
