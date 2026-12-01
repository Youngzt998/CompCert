(** Completeness of the pass [Constprop]: the abstract value of an
  operation.

  This file proves the two invariants of [Constpropcomplete_support]
  for the abstract evaluation of the operations and of the addressing
  modes:
  - kinds ([eval_static_operation_type]): an operation that satisfies
    [wf_operation], applied to abstract values that have the types of
    its arguments, gives an abstract value that has its result type;
  - identifiers ([eval_static_operation_ids],
    [eval_static_addressing_ids]): the abstract value of an operation,
    or of an addressing mode, holds no identifier beyond those of its
    arguments and those that the operation, or the addressing mode,
    names.

  Each statement is proved first for every operator of [ValueDomain]
  that [ValueAOp] uses, by cases on the abstract values. *)

Require Import Coqlib Maps Integers Floats Lattice Kildall.
Require Import AST Linking Values Builtins.
Require Compopts Machregs.
Require Import Op Registers RTL RTLtyping.
Require Import Liveness ValueDomain ValueAOp ValueAnalysis.
Require Import ConstpropOp Constprop.
Require Import Completeness Asmgencomplete Tailcallcomplete.
Require Import Constpropcomplete_support.

(** * Kinds *)

(** [ktac] proves a statement on kinds by cases as [khammer] does, and
  leaves [uns] and [sgn] folded: it concludes on them by [uns_type]
  and [sgn_type]. *)

Ltac ktac :=
  repeat (first
    [ exact Logic.I
    | exact (eq_refl Tint) | exact (eq_refl Tlong)
    | exact (eq_refl Tfloat) | exact (eq_refl Tsingle)
    | apply uns_type | apply sgn_type
    | match goal with
      | |- context [match ?x with _ => _ end] =>
          lazymatch x with
          | match _ with _ => _ end => fail
          | _ => destruct x eqn:?; cbv beta iota
          end
      end ]).

(** [ksolve] proves a statement on the kind of the result of an
  operator, by cases on its arguments. *)

Ltac ksolve :=
  repeat rewrite ptr64_true;
  repeat match goal with x: aval |- _ => destruct x end;
  ktac; khammer.

(** ** Integer results *)

Lemma unop_int_type: forall sem x, aval_has_type (unop_int sem x) Tint.
Proof. intros; unfold unop_int; ksolve. Qed.

Lemma binop_int_type: forall sem x y, aval_has_type (binop_int sem x y) Tint.
Proof. intros; unfold binop_int; ksolve. Qed.

Lemma neg_type: forall x, aval_has_type (neg x) Tint.
Proof. intros; unfold neg; ksolve. Qed.

Lemma add_type: forall x y, aval_has_type (add x y) Tint.
Proof. intros; unfold add; ksolve. Qed.

Lemma sub_type: forall x y, aval_has_type (sub x y) Tint.
Proof. intros; unfold sub; ksolve. Qed.

Lemma mul_type: forall x y, aval_has_type (mul x y) Tint.
Proof. intros; unfold mul, mul_base; ksolve. Qed.

Lemma mulhs_type: forall x y, aval_has_type (mulhs x y) Tint.
Proof. intros; unfold mulhs, mulhs_base; ksolve. Qed.

Lemma mulhu_type: forall x y, aval_has_type (mulhu x y) Tint.
Proof. intros; unfold mulhu, mulhu_base; ksolve. Qed.

Lemma divs_type: forall x y, aval_has_type (divs x y) Tint.
Proof. intros; unfold divs; ksolve. Qed.

Lemma divu_type: forall x y, aval_has_type (divu x y) Tint.
Proof. intros; unfold divu; ksolve. Qed.

Lemma mods_type: forall x y, aval_has_type (mods x y) Tint.
Proof. intros; unfold mods; ksolve. Qed.

Lemma modu_type: forall x y, aval_has_type (modu x y) Tint.
Proof. intros; unfold modu; ksolve. Qed.

Lemma and_type: forall x y, aval_has_type (and x y) Tint.
Proof. intros; unfold and; ksolve. Qed.

Lemma or_type: forall x y, aval_has_type (or x y) Tint.
Proof. intros; unfold or; ksolve. Qed.

Lemma xor_type: forall x y, aval_has_type (xor x y) Tint.
Proof. intros; unfold xor; ksolve. Qed.

Lemma notint_type: forall x, aval_has_type (notint x) Tint.
Proof. intros; unfold notint; ksolve. Qed.

Lemma shl_type: forall x y, aval_has_type (shl x y) Tint.
Proof. intros; unfold shl; ksolve. Qed.

Lemma shr_type: forall x y, aval_has_type (shr x y) Tint.
Proof. intros; unfold shr; ksolve. Qed.

Lemma shru_type: forall x y, aval_has_type (shru x y) Tint.
Proof. intros; unfold shru; ksolve. Qed.

Lemma shrx_type: forall x y, aval_has_type (shrx x y) Tint.
Proof. intros; unfold shrx; ksolve. Qed.

Lemma ror_type: forall x y, aval_has_type (ror x y) Tint.
Proof. intros; unfold ror; ksolve. Qed.

Lemma zero_ext_type: forall n x, aval_has_type (zero_ext n x) Tint.
Proof. intros; unfold zero_ext; ksolve. Qed.

Lemma sign_ext_type: forall n x, aval_has_type (sign_ext n x) Tint.
Proof. intros; unfold sign_ext; ksolve. Qed.

Lemma loword_type: forall x, aval_has_type (loword x) Tint.
Proof. intros; unfold loword; ksolve. Qed.

Lemma hiword_type: forall x, aval_has_type (hiword x) Tint.
Proof. intros; unfold hiword; ksolve. Qed.

Lemma intoffloat_type: forall x, aval_has_type (intoffloat x) Tint.
Proof. intros; unfold intoffloat; ksolve. Qed.

Lemma intofsingle_type: forall x, aval_has_type (intofsingle x) Tint.
Proof. intros; unfold intofsingle; ksolve. Qed.

Lemma of_optbool_type: forall ab, aval_has_type (of_optbool ab) Tint.
Proof. intros; destruct ab; khammer. Qed.

(** ** Long integer results *)

Lemma unop_long_type: forall sem x, aval_has_type (unop_long sem x) Tlong.
Proof. intros; unfold unop_long; ksolve. Qed.

Lemma binop_long_type: forall sem x y, aval_has_type (binop_long sem x y) Tlong.
Proof. intros; unfold binop_long; ksolve. Qed.

Lemma shift_long_type: forall sem x y, aval_has_type (shift_long sem x y) Tlong.
Proof. intros; unfold shift_long; ksolve. Qed.

Lemma rotate_long_type: forall sem x y, aval_has_type (rotate_long sem x y) Tlong.
Proof. intros; unfold rotate_long; ksolve. Qed.

Lemma addl_type: forall x y, aval_has_type (addl x y) Tlong.
Proof. intros; unfold addl; ksolve. Qed.

Lemma subl_type: forall x y, aval_has_type (subl x y) Tlong.
Proof. intros; unfold subl; ksolve. Qed.

Lemma divls_type: forall x y, aval_has_type (divls x y) Tlong.
Proof. intros; unfold divls; ksolve. Qed.

Lemma divlu_type: forall x y, aval_has_type (divlu x y) Tlong.
Proof. intros; unfold divlu; ksolve. Qed.

Lemma modls_type: forall x y, aval_has_type (modls x y) Tlong.
Proof. intros; unfold modls; ksolve. Qed.

Lemma modlu_type: forall x y, aval_has_type (modlu x y) Tlong.
Proof. intros; unfold modlu; ksolve. Qed.

Lemma shrxl_type: forall x y, aval_has_type (shrxl x y) Tlong.
Proof. intros; unfold shrxl; ksolve. Qed.

Lemma longofwords_type: forall x y, aval_has_type (longofwords x y) Tlong.
Proof. intros; unfold longofwords; ksolve. Qed.

Lemma longofint_type: forall x, aval_has_type (longofint x) Tlong.
Proof. intros; unfold longofint; ksolve. Qed.

Lemma longofintu_type: forall x, aval_has_type (longofintu x) Tlong.
Proof. intros; unfold longofintu; ksolve. Qed.

Lemma longoffloat_type: forall x, aval_has_type (longoffloat x) Tlong.
Proof. intros; unfold longoffloat; ksolve. Qed.

Lemma longofsingle_type: forall x, aval_has_type (longofsingle x) Tlong.
Proof. intros; unfold longofsingle; ksolve. Qed.

(** ** Floating-point results *)

Lemma unop_float_type: forall sem x, aval_has_type (unop_float sem x) Tfloat.
Proof. intros; unfold unop_float; ksolve. Qed.

Lemma binop_float_type: forall sem x y, aval_has_type (binop_float sem x y) Tfloat.
Proof. intros; unfold binop_float; ksolve. Qed.

Lemma floatofsingle_type: forall x, aval_has_type (floatofsingle x) Tfloat.
Proof. intros; unfold floatofsingle; ksolve. Qed.

Lemma floatofint_type: forall x, aval_has_type (floatofint x) Tfloat.
Proof. intros; unfold floatofint; ksolve. Qed.

Lemma floatoflong_type: forall x, aval_has_type (floatoflong x) Tfloat.
Proof. intros; unfold floatoflong; ksolve. Qed.

Lemma unop_single_type: forall sem x, aval_has_type (unop_single sem x) Tsingle.
Proof. intros; unfold unop_single; ksolve. Qed.

Lemma binop_single_type: forall sem x y, aval_has_type (binop_single sem x y) Tsingle.
Proof. intros; unfold binop_single; ksolve. Qed.

Lemma singleoffloat_type: forall x, aval_has_type (singleoffloat x) Tsingle.
Proof. intros; unfold singleoffloat; ksolve. Qed.

Lemma singleofint_type: forall x, aval_has_type (singleofint x) Tsingle.
Proof. intros; unfold singleofint; ksolve. Qed.

Lemma singleoflong_type: forall x, aval_has_type (singleoflong x) Tsingle.
Proof. intros; unfold singleoflong; ksolve. Qed.

(** ** Addressing modes *)

(** A 32-bit address computation gives an integer or an inexact value,
  except for the two addressing modes that [wf_operation] excludes
  under [Olea]. *)

Lemma eval_static_addressing_32_type:
  forall addr vl,
  match addr with Aglobal _ _ | Ainstack _ => False | _ => True end ->
  aval_has_type (eval_static_addressing_32 addr vl) Tint.
Proof.
  intros. destruct addr; simpl; try contradiction;
  destruct vl as [ | v1 [ | v2 [ | v3 vl]]]; simpl; auto using add_type; khammer.
Qed.

Lemma eval_static_addressing_64_type:
  forall addr vl, aval_has_type (eval_static_addressing_64 addr vl) Tlong.
Proof.
  intros. destruct addr; simpl;
  destruct vl as [ | v1 [ | v2 [ | v3 vl]]]; simpl; auto using addl_type; khammer.
Qed.

Lemma eval_static_addressing_type:
  forall addr vl, aval_has_type (eval_static_addressing addr vl) Tptr.
Proof.
  intros. unfold eval_static_addressing, Tptr. rewrite ptr64_true.
  apply eval_static_addressing_64_type.
Qed.

(** ** Operations *)

Ltac inv_args :=
  repeat match goal with
  | H: list_forall2 _ _ (_ :: _) |- _ => inv H
  | H: list_forall2 _ _ nil |- _ => inv H
  end.

Theorem eval_static_operation_type:
  forall op vl,
  op <> Omove -> wf_operation op ->
  list_forall2 aval_has_type vl (fst (type_of_operation op)) ->
  aval_has_type (eval_static_operation op vl) (snd (type_of_operation op)).
Proof.
  intros op vl NM WF TY.
  destruct op; simpl in NM, WF, TY; try congruence; inv_args;
  cbn [eval_static_operation type_of_operation fst snd];
  unfold negl, mull, mullhs, mullhu, andl, orl, xorl, notl, shll, shrl, shrlu, rorl,
         negf, absf, addf, subf, mulf, divf, negfs, absfs, addfs, subfs, mulfs, divfs;
  auto using unop_int_type, binop_int_type, neg_type, sub_type, mul_type, mulhs_type,
             mulhu_type, divs_type, divu_type, mods_type, modu_type, and_type, or_type,
             xor_type, notint_type, shl_type, shr_type, shru_type, shrx_type, ror_type,
             zero_ext_type, sign_ext_type, loword_type, hiword_type, intoffloat_type,
             intofsingle_type, of_optbool_type,
             unop_long_type, binop_long_type, shift_long_type, rotate_long_type,
             addl_type, subl_type, divls_type, divlu_type, modls_type, modlu_type,
             shrxl_type, longofwords_type, longofint_type, longofintu_type,
             longoffloat_type, longofsingle_type,
             unop_float_type, binop_float_type, floatofsingle_type, floatofint_type,
             floatoflong_type,
             unop_single_type, binop_single_type, singleoffloat_type, singleofint_type,
             singleoflong_type,
             select_type, eval_static_addressing_32_type, eval_static_addressing_64_type;
  khammer.
Qed.

(** The abstract values of registers that have the types of an
  operation have these types. *)

Lemma aregs_typed:
  forall env ae args,
  aenv_typed env ae -> list_forall2 aval_has_type (aregs ae args) (map env args).
Proof.
  intros env ae args TY. induction args as [ | r args IH]; simpl; constructor; auto.
  apply TY.
Qed.

(** The abstract value of the operation of a well-typed instruction
  has the type of the result register. *)

Lemma eval_static_operation_areg_type:
  forall f env ae op args res s,
  wt_instr f env (Iop op args res s) -> wf_operation op -> aenv_typed env ae ->
  aval_has_type (eval_static_operation op (aregs ae args)) (env res).
Proof.
  intros f env ae op args res s WT WF TY. inv WT.
- simpl. match goal with H: env res = env _ |- _ => rewrite H end. apply TY.
- match goal with H: env res = snd _ |- _ => rewrite H end.
  apply eval_static_operation_type; auto.
  match goal with H: map env args = fst _ |- _ => rewrite <- H end.
  apply aregs_typed; auto.
Qed.

(** * Identifiers *)

Lemma padd_ids: forall P p n, aptr_ids P p -> aptr_ids P (padd p n).
Proof. intros; destruct p; simpl in *; auto. Qed.

Lemma psub_ids: forall P p n, aptr_ids P p -> aptr_ids P (psub p n).
Proof. intros; destruct p; simpl in *; auto. Qed.

Lemma int_provenance_ids: forall P i, aptr_ids P (int_provenance i).
Proof.
  intros; unfold int_provenance.
  destruct (Compopts.va_strict tt || Int.eq i Int.zero); exact Logic.I.
Qed.

Lemma long_provenance_ids: forall P i, aptr_ids P (long_provenance i).
Proof.
  intros; unfold long_provenance.
  destruct (Compopts.va_strict tt || Int64.eq i Int64.zero); exact Logic.I.
Qed.

Lemma ntop_ids: forall P, aval_ids P ntop.
Proof. intros; exact Logic.I. Qed.

Lemma ntop1_ids: forall P x, aval_ids P x -> aval_ids P (ntop1 x).
Proof. intros; unfold ntop1; simpl. apply provenance_ids; auto. Qed.

Lemma ntop2_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (ntop2 x y).
Proof. intros; unfold ntop2; simpl. apply plub_ids; apply provenance_ids; auto. Qed.

Lemma uns_ids: forall P p n, aptr_ids P p -> aval_ids P (uns p n).
Proof. intros; unfold uns; repeat (destruct zle; simpl; auto). Qed.

Lemma sgn_ids: forall P p n, aptr_ids P p -> aval_ids P (sgn p n).
Proof. intros; unfold sgn; repeat (destruct zle; simpl; auto). Qed.

(** [itac] proves a statement on identifiers by cases as [ihammer]
  does, and leaves the functions on abstract pointers folded: it
  concludes on them by the lemmas above. *)

Ltac itac :=
  repeat (first
    [ exact Logic.I
    | assumption
    | apply uns_ids | apply sgn_ids | apply ntop1_ids | apply ntop2_ids
    | apply plub_ids | apply provenance_ids | apply poffset_ids
    | apply padd_ids | apply psub_ids
    | apply int_provenance_ids | apply long_provenance_ids
    | progress (cbn [aval_ids aptr_ids] in * )
    | match goal with
      | |- context [match ?x with _ => _ end] =>
          lazymatch x with
          | match _ with _ => _ end => fail
          | _ => destruct x eqn:?; cbv beta iota
          end
      end ]).

(** [isolve] proves a statement on the identifiers of the result of
  an operator, by cases on its arguments. *)

Ltac isolve :=
  repeat match goal with x: aval |- _ => destruct x end;
  itac; ihammer.

(** ** Integer results *)

Lemma unop_int_ids: forall P sem x, aval_ids P x -> aval_ids P (unop_int sem x).
Proof. intros; unfold unop_int; isolve. Qed.

Lemma binop_int_ids:
  forall P sem x y, aval_ids P x -> aval_ids P y -> aval_ids P (binop_int sem x y).
Proof. intros; unfold binop_int; isolve. Qed.

Lemma neg_ids: forall P x, aval_ids P x -> aval_ids P (neg x).
Proof. intros; unfold neg; isolve. Qed.

Lemma add_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (add x y).
Proof. intros; unfold add; isolve. Qed.

Lemma sub_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (sub x y).
Proof. intros; unfold sub; isolve. Qed.

Lemma mul_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (mul x y).
Proof. intros; unfold mul, mul_base; isolve. Qed.

Lemma mulhs_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (mulhs x y).
Proof. intros; unfold mulhs, mulhs_base; isolve. Qed.

Lemma mulhu_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (mulhu x y).
Proof. intros; unfold mulhu, mulhu_base; isolve. Qed.

Lemma divs_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (divs x y).
Proof. intros; unfold divs; isolve. Qed.

Lemma divu_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (divu x y).
Proof. intros; unfold divu; isolve. Qed.

Lemma mods_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (mods x y).
Proof. intros; unfold mods; isolve. Qed.

Lemma modu_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (modu x y).
Proof. intros; unfold modu; isolve. Qed.

Lemma and_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (and x y).
Proof. intros; unfold and; isolve. Qed.

Lemma or_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (or x y).
Proof. intros; unfold or; isolve. Qed.

Lemma xor_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (xor x y).
Proof. intros; unfold xor; isolve. Qed.

Lemma notint_ids: forall P x, aval_ids P x -> aval_ids P (notint x).
Proof. intros; unfold notint; isolve. Qed.

Lemma shl_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (shl x y).
Proof. intros; unfold shl; isolve. Qed.

Lemma shr_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (shr x y).
Proof. intros; unfold shr; isolve. Qed.

Lemma shru_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (shru x y).
Proof. intros; unfold shru; isolve. Qed.

Lemma shrx_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (shrx x y).
Proof. intros; unfold shrx; isolve. Qed.

Lemma ror_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (ror x y).
Proof. intros; unfold ror; isolve. Qed.

Lemma zero_ext_ids: forall P n x, aval_ids P x -> aval_ids P (zero_ext n x).
Proof. intros; unfold zero_ext; isolve. Qed.

Lemma sign_ext_ids: forall P n x, aval_ids P x -> aval_ids P (sign_ext n x).
Proof. intros; unfold sign_ext; isolve. Qed.

Lemma loword_ids: forall P x, aval_ids P x -> aval_ids P (loword x).
Proof. intros; unfold loword; isolve. Qed.

Lemma hiword_ids: forall P x, aval_ids P x -> aval_ids P (hiword x).
Proof. intros; unfold hiword; isolve. Qed.

Lemma intoffloat_ids: forall P x, aval_ids P x -> aval_ids P (intoffloat x).
Proof. intros; unfold intoffloat; isolve. Qed.

Lemma intofsingle_ids: forall P x, aval_ids P x -> aval_ids P (intofsingle x).
Proof. intros; unfold intofsingle; isolve. Qed.

Lemma of_optbool_ids: forall P ab, aval_ids P (of_optbool ab).
Proof. intros; destruct ab; ihammer. Qed.

(** ** Long integer results *)

Lemma unop_long_ids: forall P sem x, aval_ids P x -> aval_ids P (unop_long sem x).
Proof. intros; unfold unop_long; isolve. Qed.

Lemma binop_long_ids:
  forall P sem x y, aval_ids P x -> aval_ids P y -> aval_ids P (binop_long sem x y).
Proof. intros; unfold binop_long; isolve. Qed.

Lemma shift_long_ids:
  forall P sem x y, aval_ids P x -> aval_ids P y -> aval_ids P (shift_long sem x y).
Proof. intros; unfold shift_long; isolve. Qed.

Lemma rotate_long_ids:
  forall P sem x y, aval_ids P x -> aval_ids P y -> aval_ids P (rotate_long sem x y).
Proof. intros; unfold rotate_long; isolve. Qed.

Lemma addl_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (addl x y).
Proof. intros; unfold addl; isolve. Qed.

Lemma subl_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (subl x y).
Proof. intros; unfold subl; isolve. Qed.

Lemma divls_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (divls x y).
Proof. intros; unfold divls; isolve. Qed.

Lemma divlu_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (divlu x y).
Proof. intros; unfold divlu; isolve. Qed.

Lemma modls_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (modls x y).
Proof. intros; unfold modls; isolve. Qed.

Lemma modlu_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (modlu x y).
Proof. intros; unfold modlu; isolve. Qed.

Lemma shrxl_ids: forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (shrxl x y).
Proof. intros; unfold shrxl; isolve. Qed.

Lemma longofwords_ids:
  forall P x y, aval_ids P x -> aval_ids P y -> aval_ids P (longofwords x y).
Proof. intros; unfold longofwords; isolve. Qed.

Lemma longofint_ids: forall P x, aval_ids P x -> aval_ids P (longofint x).
Proof. intros; unfold longofint; isolve. Qed.

Lemma longofintu_ids: forall P x, aval_ids P x -> aval_ids P (longofintu x).
Proof. intros; unfold longofintu; isolve. Qed.

Lemma longoffloat_ids: forall P x, aval_ids P x -> aval_ids P (longoffloat x).
Proof. intros; unfold longoffloat; isolve. Qed.

Lemma longofsingle_ids: forall P x, aval_ids P x -> aval_ids P (longofsingle x).
Proof. intros; unfold longofsingle; isolve. Qed.

(** ** Floating-point results *)

Lemma unop_float_ids: forall P sem x, aval_ids P x -> aval_ids P (unop_float sem x).
Proof. intros; unfold unop_float; isolve. Qed.

Lemma binop_float_ids:
  forall P sem x y, aval_ids P x -> aval_ids P y -> aval_ids P (binop_float sem x y).
Proof. intros; unfold binop_float; isolve. Qed.

Lemma floatofsingle_ids: forall P x, aval_ids P x -> aval_ids P (floatofsingle x).
Proof. intros; unfold floatofsingle; isolve. Qed.

Lemma floatofint_ids: forall P x, aval_ids P x -> aval_ids P (floatofint x).
Proof. intros; unfold floatofint; isolve. Qed.

Lemma floatoflong_ids: forall P x, aval_ids P x -> aval_ids P (floatoflong x).
Proof. intros; unfold floatoflong; isolve. Qed.

Lemma unop_single_ids: forall P sem x, aval_ids P x -> aval_ids P (unop_single sem x).
Proof. intros; unfold unop_single; isolve. Qed.

Lemma binop_single_ids:
  forall P sem x y, aval_ids P x -> aval_ids P y -> aval_ids P (binop_single sem x y).
Proof. intros; unfold binop_single; isolve. Qed.

Lemma singleoffloat_ids: forall P x, aval_ids P x -> aval_ids P (singleoffloat x).
Proof. intros; unfold singleoffloat; isolve. Qed.

Lemma singleofint_ids: forall P x, aval_ids P x -> aval_ids P (singleofint x).
Proof. intros; unfold singleofint; isolve. Qed.

Lemma singleoflong_ids: forall P x, aval_ids P x -> aval_ids P (singleoflong x).
Proof. intros; unfold singleoflong; isolve. Qed.

(** ** Selection *)

Lemma add_undef_ids: forall P x, aval_ids P x -> aval_ids P (add_undef x).
Proof. intros; unfold add_undef; destruct x; simpl in *; auto. Qed.

Lemma vnormalize_type_ids: forall P ty x, aval_ids P x -> aval_ids P (vnormalize_type ty x).
Proof.
  intros. unfold vnormalize_type. destruct x; destruct ty; simpl in *; ihammer.
Qed.

Lemma select_ids:
  forall P ab x y ty, aval_ids P x -> aval_ids P y -> aval_ids P (select ab x y ty).
Proof.
  intros. unfold select. destruct ab.
- exact Logic.I.
- destruct b; apply vnormalize_type_ids; auto.
- destruct b; apply add_undef_ids; apply vnormalize_type_ids; auto.
- apply add_undef_ids; apply vnormalize_type_ids; apply vlub_ids; auto.
Qed.

(** ** Addressing modes *)

Lemma eval_static_addressing_32_ids:
  forall P addr vl,
  (forall id, In id (globals_addressing addr) -> P id) ->
  (forall v, In v vl -> aval_ids P v) ->
  aval_ids P (eval_static_addressing_32 addr vl).
Proof.
  intros P addr vl HG HV.
  destruct addr; destruct vl as [ | v1 [ | v2 [ | v3 vl]]]; simpl in HG, HV;
  cbn [eval_static_addressing_32];
  repeat (apply add_ids || apply mul_ids); simpl; auto;
  try (apply HG; auto; fail); try (apply HV; auto; fail).
Qed.

Lemma eval_static_addressing_64_ids:
  forall P addr vl,
  (forall id, In id (globals_addressing addr) -> P id) ->
  (forall v, In v vl -> aval_ids P v) ->
  aval_ids P (eval_static_addressing_64 addr vl).
Proof.
  intros P addr vl HG HV.
  destruct addr; destruct vl as [ | v1 [ | v2 [ | v3 vl]]]; simpl in HG, HV;
  cbn [eval_static_addressing_64]; unfold mull;
  repeat (apply addl_ids || apply binop_long_ids); simpl; auto;
  try (apply HG; auto; fail); try (apply HV; auto; fail).
Qed.

Theorem eval_static_addressing_ids:
  forall (P: ident -> Prop) addr vl,
  (forall id, In id (globals_addressing addr) -> P id) ->
  (forall v, In v vl -> aval_ids P v) ->
  aval_ids P (eval_static_addressing addr vl).
Proof.
  intros. unfold eval_static_addressing. rewrite ptr64_true.
  apply eval_static_addressing_64_ids; auto.
Qed.

(** ** Operations *)

Lemma aval_ids_I: forall P n, aval_ids P (I n).
Proof. intros; exact Logic.I. Qed.

Lemma aval_ids_L: forall P n, aval_ids P (L n).
Proof. intros; exact Logic.I. Qed.

Theorem eval_static_operation_ids:
  forall (P: ident -> Prop) op vl,
  (forall id, In id (globals_operation op) -> P id) ->
  (forall v, In v vl -> aval_ids P v) ->
  aval_ids P (eval_static_operation op vl).
Proof.
  intros P op vl HG HV.
  destruct op; simpl in HG;
  try (apply eval_static_addressing_32_ids; auto; fail);
  try (apply eval_static_addressing_64_ids; auto; fail);
  destruct vl as [ | v1 [ | v2 [ | v3 vl]]];
  cbn [eval_static_operation];
  try exact Logic.I;
  try (assert (A1: aval_ids P v1) by (apply HV; simpl; auto));
  try (assert (A2: aval_ids P v2) by (apply HV; simpl; auto));
  unfold negl, mull, mullhs, mullhu, andl, orl, xorl, notl, shll, shrl, shrlu, rorl,
         negf, absf, addf, subf, mulf, divf, negfs, absfs, addfs, subfs, mulfs, divfs;
  auto 6 using aval_ids_I, aval_ids_L,
             unop_int_ids, binop_int_ids, neg_ids, sub_ids, mul_ids, mulhs_ids,
             mulhu_ids, divs_ids, divu_ids, mods_ids, modu_ids, and_ids, or_ids,
             xor_ids, notint_ids, shl_ids, shr_ids, shru_ids, shrx_ids, ror_ids,
             zero_ext_ids, sign_ext_ids, loword_ids, hiword_ids, intoffloat_ids,
             intofsingle_ids, of_optbool_ids,
             unop_long_ids, binop_long_ids, shift_long_ids, rotate_long_ids,
             addl_ids, subl_ids, divls_ids, divlu_ids, modls_ids, modlu_ids,
             shrxl_ids, longofwords_ids, longofint_ids, longofintu_ids,
             longoffloat_ids, longofsingle_ids,
             unop_float_ids, binop_float_ids, floatofsingle_ids, floatofint_ids,
             floatoflong_ids,
             unop_single_ids, binop_single_ids, singleoffloat_ids, singleofint_ids,
             singleoflong_ids, select_ids;
  try (destruct (Compopts.propagate_float_constants tt); exact Logic.I).
  (* Oindirectsymbol *)
  simpl. apply HG; auto.
Qed.

(** The identifiers of the abstract values of registers. *)

Lemma aregs_ids:
  forall P ae args,
  aenv_ids P ae -> forall v, In v (aregs ae args) -> aval_ids P v.
Proof.
  intros P ae args A v IN. unfold aregs in IN. apply list_in_map_inv in IN.
  destruct IN as (r & E & IN). subst v. apply A.
Qed.
