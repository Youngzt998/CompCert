(** Completeness of the pass [Selection]: the constructors of 32-bit
  integer and floating-point operations preserve the invariant of
  [Selectioncomplete_support], and so does [sel_binop] on the Cminor
  operators whose first operand is not a 64-bit integer. *)

Require Import Coqlib Maps Errors AST Linking Integers Floats Builtins.
Require Import Cminor Cminortyping.
Require Import Op CminorSel.
Require Import SelectOp SplitLong SelectLong SelectDiv Selection.
Require Import Completeness Asmgencomplete Selectioncomplete RTLgencomplete.
Require Import Selectioncomplete_support.

Local Open Scope cminorsel_scope.

Ltac Inv := InvGood; try contradiction.

Ltac Fin := auto with good.

Ltac Ifs :=
  repeat match goal with
  | [ |- context [if ?c then _ else _] ] => destruct c
  end.

Ltac Ctor := Inv; Ifs; Fin.

Section OPS.

Variable p: Cminor.program.
Variable env: ident -> typ.
Variable f: Cminor.function.

Notation good := (good_expr p env f).

Local Hint Resolve andimm_good addimm_good: good.

(** ** Comparisons as operations *)

Lemma good_Ocmp:
  forall le c el,
  good_exprlist p env f le el (type_of_condition c) -> good le (Eop (Ocmp c) el) Tint.
Proof.
  intros. eapply good_Eop_gen.
  discriminate. exact I. simpl; apply gul_nil. exact H. reflexivity.
Qed.

Lemma good_Ocmp_neg:
  forall le c el,
  good_exprlist p env f le el (type_of_condition c) ->
  good le (Eop (Ocmp (negate_condition c)) el) Tint.
Proof.
  intros. apply good_Ocmp. rewrite type_negate_condition. auto.
Qed.

Local Hint Resolve good_Ocmp good_Ocmp_neg: good.

(** ** Integer operations *)

Lemma notint_good:
  forall le a, good le a Tint -> good le (notint a) Tint.
Proof.
  intros. unfold notint. destruct (notint_match a); Ctor.
Qed.

Lemma add_good:
  forall le a b, good le a Tint -> good le b Tint -> good le (add a b) Tint.
Proof.
  intros. unfold add. destruct (add_match a b); Ctor.
Qed.

Lemma negint_good:
  forall le a, good le a Tint -> good le (negint a) Tint.
Proof.
  intros. unfold negint. destruct (negint_match a); Ctor.
Qed.

Lemma sub_good:
  forall le a b, good le a Tint -> good le b Tint -> good le (sub a b) Tint.
Proof.
  intros. unfold sub. destruct (sub_match a b); Ctor.
Qed.

Lemma shlimm_good:
  forall le a n, good le a Tint -> good le (shlimm a n) Tint.
Proof.
  intros. unfold shlimm.
  destruct (Int.eq n Int.zero); auto.
  destruct (negb (Int.ltu n Int.iwordsize)). Fin.
  destruct (shlimm_match a); Ctor.
Qed.

Lemma shruimm_good:
  forall le a n, good le a Tint -> good le (shruimm a n) Tint.
Proof.
  intros. unfold shruimm.
  destruct (Int.eq n Int.zero); auto.
  destruct (negb (Int.ltu n Int.iwordsize)). Fin.
  destruct (shruimm_match a); Ctor.
Qed.

Lemma shrimm_good:
  forall le a n, good le a Tint -> good le (shrimm a n) Tint.
Proof.
  intros. unfold shrimm.
  destruct (Int.eq n Int.zero); auto.
  destruct (negb (Int.ltu n Int.iwordsize)). Fin.
  destruct (shrimm_match a); Ctor.
Qed.

Local Hint Resolve notint_good add_good negint_good sub_good
                   shlimm_good shruimm_good shrimm_good: good.

Lemma mulimm_base_good:
  forall le n a, good le a Tint -> good le (mulimm_base n a) Tint.
Proof.
  intros. unfold mulimm_base.
  destruct (Int.one_bits n) as [ | i [ | j [ | ? ? ]]]; Fin.
  eapply good_Elet; eauto. Fin.
Qed.

Local Hint Resolve mulimm_base_good: good.

Lemma mulimm_good:
  forall le n a, good le a Tint -> good le (mulimm n a) Tint.
Proof.
  intros. unfold mulimm.
  destruct (Int.eq n Int.zero). Fin.
  destruct (Int.eq n Int.one). auto.
  destruct (mulimm_match a); Ctor.
Qed.

Local Hint Resolve mulimm_good: good.

Lemma mul_good:
  forall le a b, good le a Tint -> good le b Tint -> good le (mul a b) Tint.
Proof.
  intros. unfold mul. destruct (mul_match a b); Ctor.
Qed.

Lemma and_good:
  forall le a b, good le a Tint -> good le b Tint -> good le (and a b) Tint.
Proof.
  intros. unfold and. destruct (and_match a b); Ctor.
Qed.

Lemma orimm_good:
  forall le n a, good le a Tint -> good le (orimm n a) Tint.
Proof.
  intros. unfold orimm.
  destruct (Int.eq n Int.zero). auto.
  destruct (Int.eq n Int.mone). Fin.
  destruct (orimm_match a); Ctor.
Qed.

Local Hint Resolve orimm_good: good.

Lemma or_good:
  forall le a b, good le a Tint -> good le b Tint -> good le (or a b) Tint.
Proof.
  intros. unfold or. destruct (or_match a b); Ctor.
Qed.

Lemma xorimm_good:
  forall le n a, good le a Tint -> good le (xorimm n a) Tint.
Proof.
  intros. unfold xorimm.
  destruct (Int.eq n Int.zero). auto.
  destruct (xorimm_match a); Ctor.
Qed.

Local Hint Resolve xorimm_good: good.

Lemma xor_good:
  forall le a b, good le a Tint -> good le b Tint -> good le (xor a b) Tint.
Proof.
  intros. unfold xor. destruct (xor_match a b); Ctor.
Qed.

Lemma shrximm_good:
  forall le a n, good le a Tint -> good le (shrximm a n) Tint.
Proof.
  intros. unfold shrximm. destruct (Int.eq n Int.zero); Fin.
Qed.

Lemma shl_good:
  forall le a b, good le a Tint -> good le b Tint -> good le (shl a b) Tint.
Proof.
  intros. unfold shl. destruct (shl_match b); Ctor.
Qed.

Lemma shr_good:
  forall le a b, good le a Tint -> good le b Tint -> good le (shr a b) Tint.
Proof.
  intros. unfold shr. destruct (shr_match b); Ctor.
Qed.

Lemma shru_good:
  forall le a b, good le a Tint -> good le b Tint -> good le (shru a b) Tint.
Proof.
  intros. unfold shru. destruct (shru_match b); Ctor.
Qed.

Local Hint Resolve mul_good and_good or_good xor_good shrximm_good
                   shl_good shr_good shru_good: good.

(** ** Comparisons *)

Lemma compimm_good:
  forall le (default: comparison -> int -> condition) sem c a n,
  (forall c n, type_of_condition (default c n) = Tint :: nil) ->
  good le a Tint -> good le (compimm default sem c a n) Tint.
Proof.
  intros le default sem c a n DEF G.
  assert (D: forall c e, good le e Tint -> good le (Eop (Ocmp (default c n)) (e ::: Enil)) Tint).
  { intros. apply good_Ocmp. rewrite DEF. Fin. }
  unfold compimm. destruct (compimm_match c a); Inv; Ifs; Fin; apply D; Fin.
Qed.

Lemma comp_good:
  forall le c a b, good le a Tint -> good le b Tint -> good le (comp c a b) Tint.
Proof.
  intros. unfold comp.
  destruct (comp_match a b); Inv; try (apply compimm_good; auto; fail); Fin.
Qed.

Lemma compu_good:
  forall le c a b, good le a Tint -> good le b Tint -> good le (compu c a b) Tint.
Proof.
  intros. unfold compu.
  destruct (compu_match a b); Inv; try (apply compimm_good; auto; fail); Fin.
Qed.

Local Hint Resolve comp_good compu_good: good.

(** ** Conversions *)

Lemma cast8unsigned_good:
  forall le a, good le a Tint -> good le (cast8unsigned a) Tint.
Proof.
  intros. unfold cast8unsigned. destruct (cast8unsigned_match a); Ctor.
Qed.

Lemma cast8signed_good:
  forall le a, good le a Tint -> good le (cast8signed a) Tint.
Proof.
  intros. unfold cast8signed. destruct (cast8signed_match a); Ctor.
Qed.

Lemma cast16unsigned_good:
  forall le a, good le a Tint -> good le (cast16unsigned a) Tint.
Proof.
  intros. unfold cast16unsigned. destruct (cast16unsigned_match a); Ctor.
Qed.

Lemma cast16signed_good:
  forall le a, good le a Tint -> good le (cast16signed a) Tint.
Proof.
  intros. unfold cast16signed. destruct (cast16signed_match a); Ctor.
Qed.

Lemma floatofint_good:
  forall le a, good le a Tint -> good le (floatofint a) Tfloat.
Proof.
  intros. unfold floatofint. destruct (floatofint_match a); Ctor.
Qed.

Lemma intuoffloat_good:
  forall le a, good le a Tfloat -> good le (intuoffloat a) Tint.
Proof.
  intros.
  change (intuoffloat a) with (Eop Olowlong (Eop Olongoffloat (a ::: Enil) ::: Enil)).
  Fin.
Qed.

Lemma floatofintu_good:
  forall le a, good le a Tint -> good le (floatofintu a) Tfloat.
Proof.
  intros. unfold floatofintu. destruct (floatofintu_match a).
- Ctor.
- change (if Archi.splitlong then _ else ?x) with x. Fin.
Qed.

Lemma singleofint_good:
  forall le a, good le a Tint -> good le (singleofint a) Tsingle.
Proof.
  intros. unfold singleofint. destruct (singleofint_match a); Ctor.
Qed.

Lemma intuofsingle_good:
  forall le a, good le a Tsingle -> good le (intuofsingle a) Tint.
Proof.
  intros. unfold intuofsingle, floatofsingle. apply intuoffloat_good. Fin.
Qed.

Lemma singleofintu_good:
  forall le a, good le a Tint -> good le (singleofintu a) Tsingle.
Proof.
  intros. unfold singleofintu. destruct (singleofintu_match a).
- Ctor.
- unfold singleoffloat. assert (good le (floatofintu e) Tfloat) by (apply floatofintu_good; auto).
  Fin.
Qed.

(** ** Divisions and moduli *)

Lemma divu_mul_good:
  forall le pp m, good (Tint :: le) (divu_mul pp m) Tint.
Proof.
  intros. unfold divu_mul, mulhu. Fin.
Qed.

Lemma divuimm_good:
  forall le a n, good le a Tint -> good le (divuimm a n) Tint.
Proof.
  intros. unfold divuimm, divu_base.
  destruct (Int.is_power2 n). Fin.
  destruct (Compopts.optim_for_size tt). Fin.
  destruct (divu_mul_params (Int.unsigned n)) as [[pp m]|]; [|Fin].
  eapply good_Elet; eauto. apply divu_mul_good.
Qed.

Lemma divu_good:
  forall le a b, good le a Tint -> good le b Tint -> good le (divu a b) Tint.
Proof.
  intros. unfold divu, divu_base.
  destruct (is_intconst b); [|Fin].
  destruct (is_intconst a).
  destruct (Int.eq i Int.zero); Fin.
  apply divuimm_good; auto.
Qed.

Lemma mod_from_div_good:
  forall le equo n,
  good (Tint :: le) equo Tint -> good (Tint :: le) (mod_from_div equo n) Tint.
Proof.
  intros. unfold mod_from_div.
  assert (good (Tint :: le) (mulimm n equo) Tint) by Fin.
  Fin.
Qed.

Lemma moduimm_good:
  forall le a n, good le a Tint -> good le (moduimm a n) Tint.
Proof.
  intros. unfold moduimm, modu_base.
  destruct (Int.is_power2 n). Fin.
  destruct (Compopts.optim_for_size tt). Fin.
  destruct (divu_mul_params (Int.unsigned n)) as [[pp m]|]; [|Fin].
  eapply good_Elet; eauto. apply mod_from_div_good. apply divu_mul_good.
Qed.

Lemma modu_good:
  forall le a b, good le a Tint -> good le b Tint -> good le (modu a b) Tint.
Proof.
  intros. unfold modu, modu_base.
  destruct (is_intconst b); [|Fin].
  destruct (is_intconst a).
  destruct (Int.eq i Int.zero); Fin.
  apply moduimm_good; auto.
Qed.

Lemma divs_mul_good:
  forall le pp m, good (Tint :: le) (divs_mul pp m) Tint.
Proof.
  intros. unfold divs_mul, mulhs.
  assert (G0: good (Tint :: le) (Eletvar O) Tint) by Fin.
  assert (G1: good (Tint :: le) (Eop Omulhs (Eletvar O ::: Eop (Ointconst (Int.repr m)) Enil ::: Enil)) Tint)
    by Fin.
  destruct (zlt m Int.half_modulus); Fin.
Qed.

Lemma divsimm_good:
  forall le a n, good le a Tint -> good le (divsimm a n) Tint.
Proof.
  intros. unfold divsimm, divs_base.
  destruct (Int.is_power2 n).
  destruct (Int.ltu i (Int.repr 31)); Fin.
  destruct (Compopts.optim_for_size tt). Fin.
  destruct (divs_mul_params (Int.signed n)) as [[pp m]|]; [|Fin].
  eapply good_Elet; eauto. apply divs_mul_good.
Qed.

Lemma divs_good:
  forall le a b, good le a Tint -> good le b Tint -> good le (divs a b) Tint.
Proof.
  intros. unfold divs, divs_base.
  destruct (is_intconst b); [|Fin].
  destruct (is_intconst a).
  destruct (Int.eq i Int.zero); Fin.
  apply divsimm_good; auto.
Qed.

Lemma modsimm_good:
  forall le a n, good le a Tint -> good le (modsimm a n) Tint.
Proof.
  intros. unfold modsimm, mods_base.
  destruct (Int.is_power2 n).
  destruct (Int.ltu i (Int.repr 31)); [|Fin].
  eapply good_Elet; eauto. apply mod_from_div_good. Fin.
  destruct (Compopts.optim_for_size tt). Fin.
  destruct (divs_mul_params (Int.signed n)) as [[pp m]|]; [|Fin].
  eapply good_Elet; eauto. apply mod_from_div_good. apply divs_mul_good.
Qed.

Lemma mods_good:
  forall le a b, good le a Tint -> good le b Tint -> good le (mods a b) Tint.
Proof.
  intros. unfold mods, mods_base.
  destruct (is_intconst b); [|Fin].
  destruct (is_intconst a).
  destruct (Int.eq i Int.zero); Fin.
  apply modsimm_good; auto.
Qed.

Lemma divf_good:
  forall le a b, good le a Tfloat -> good le b Tfloat -> good le (divf a b) Tfloat.
Proof.
  intros. unfold divf. destruct (divf_match b); Inv; Fin.
  unfold divfimm. destruct (Float.exact_inverse n2); Fin.
Qed.

Lemma divfs_good:
  forall le a b, good le a Tsingle -> good le b Tsingle -> good le (divfs a b) Tsingle.
Proof.
  intros. unfold divfs. destruct (divfs_match b); Inv; Fin.
  unfold divfsimm. destruct (Float32.exact_inverse n2); Fin.
Qed.

Local Hint Resolve divu_good modu_good divs_good mods_good divf_good divfs_good: good.

(** ** The Cminor operators whose first operand is not a 64-bit integer *)

Theorem sel_binop_int_good:
  forall (hf: helper_functions) le op a1 a2 targ1 targ2 tres,
  type_binop op = (targ1, targ2, tres) -> targ1 <> Tlong ->
  good le a1 targ1 -> good le a2 targ2 ->
  good le (sel_binop op a1 a2) tres.
Proof.
  intros hf le op a1 a2 targ1 targ2 tres TY NL G1 G2.
  destruct op; simpl in TY; inv TY; try congruence; simpl;
  unfold addf, subf, mulf, addfs, subfs, mulfs, compf, compfs; Fin.
Qed.

End OPS.

Global Hint Resolve
  notint_good add_good negint_good sub_good shlimm_good shruimm_good shrimm_good
  mulimm_base_good mulimm_good mul_good and_good orimm_good or_good xorimm_good xor_good
  shrximm_good shl_good shr_good shru_good good_Ocmp good_Ocmp_neg comp_good compu_good
  cast8unsigned_good cast8signed_good cast16unsigned_good cast16signed_good
  floatofint_good intuoffloat_good floatofintu_good singleofint_good
  intuofsingle_good singleofintu_good andimm_good addimm_good: good.
