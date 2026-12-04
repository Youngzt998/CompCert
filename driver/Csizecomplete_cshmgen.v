(** The clause of CompCert C on the size of a function: [Cshmgen]
  keeps the weight and the debug variables of a function, and the
  signatures that it writes pass the test.

  [Csizecomplete_measures] defines, for Clight and for Csharpminor,
  the weight of a function and the list of its debug variables, and
  for Csharpminor the test that no signature has an argument of type
  [Xany32].  This file proves [Csizecomplete_passes.cshmgen_keeps_csize]
  ([cshmgen_keeps_csize_holds]): every internal function of the
  Csharpminor program that [Cshmgen.transl_program] returns is the
  translation of an internal function of the Clight program of the
  same name, its weight is at most the weight of this function, its
  debug variables are among the debug variables of this function, and
  its signatures pass the test.  The proof holds for every Clight
  program on which the pass succeeds.

  The file proves, for the functions of [Cshmgen]:
  - the weight of the code of a conversion: a cast adds at most
    [cl_wcast] to the weight of its argument ([make_cast_weight]), the
    test of a condition at most 10 ([make_boolean_weight]), the
    normalization of the result of a call at most 5
    ([make_normalization_weight]);
  - the weight of the code of an operator is at most the weight of the
    operator and of its arguments ([transl_unop_weight],
    [transl_binop_weight]).  An arithmetic operator has one cast for
    each argument ([make_binarith_weight], [make_binarith_int_weight]);
    an addition or a subtraction of a pointer has a multiplication or
    a division by the size of the type pointed to;
  - the weight of a load and of the address of a member
    ([make_load_weight], [make_field_access_weight]): the load of a
    bit-field has two shifts;
  - the weight of the translation of an expression, as a value or as
    the address of a left-hand side, is at most the weight of the
    expression ([transl_expr_weight], [transl_lvalue_weight]), and a
    left-hand side that is translated into a bit-field is a member
    ([transl_lvalue_bits]);
  - the translation of the arguments of a call has one expression for
    each argument and weighs at most the arguments and one cast for
    each ([transl_arglist_weight]);
  - no signature that the pass writes has an argument of type
    [Xany32] ([typlist_of_arglist_no_any32],
    [signature_of_function_ok]);
  - the weight of the translation of a statement is at most the weight
    of the statement ([transl_statement_weight]), the translation has
    the debug variables of the statement, in the same order
    ([transl_statement_debug]), and its signatures pass the test
    ([transl_statement_sigs]).  The three proofs are by induction on
    [Cshmgencomplete_support.tr_stmt], the relation between a
    statement and its translation;
  - the three facts for the translation of a function
    ([transl_function_keeps]). *)

Require Import Coqlib Maps Errors Integers Floats AST.
Require Import Ctypes Cop Clight Cminor Csharpminor.
Require Import Cshmgen.
Require Cshmgencomplete_support Cshmgencomplete_program.
Require Import Csizecomplete_measures Csizecomplete_support Csizecomplete_passes.

Local Open Scope Z_scope.

(** * Constants and conversions *)

(** [weigh] proves a bound on the weight of an expression that is
  built from constants, conversions and operators over expressions
  whose weights the context bounds. *)

Ltac weigh :=
  unfold make_singleoffloat, make_floatofsingle, make_floatofint, make_singleofint,
         make_intoffloat, make_intofsingle, make_longofint, make_floatoflong,
         make_singleoflong, make_longoffloat, make_longofsingle,
         make_intconst, make_longconst, make_floatconst, make_singleconst in *;
  repeat match goal with s: signedness |- _ => destruct s end;
  cbn [csh_wexpr cm_wunop cm_wbinop] in *;
  lia.

Lemma make_ptrofsconst_weight:
  forall n, csh_wexpr (make_ptrofsconst n) = 5.
Proof.
  intros. unfold make_ptrofsconst. destruct Archi.ptr64; reflexivity.
Qed.

(** The test that an integer is not zero is the expression itself when
  it is a comparison, and a comparison with a constant otherwise. *)

Lemma make_cmpu_ne_zero_weight:
  forall e, csh_wexpr (make_cmpu_ne_zero e) <= 10 + csh_wexpr e.
Proof.
  intros. unfold make_cmpu_ne_zero.
  destruct e; try weigh.
  destruct b; weigh.
Qed.

Lemma make_cast_int_weight:
  forall e sz si, csh_wexpr (make_cast_int e sz si) <= 10 + csh_wexpr e.
Proof.
  intros. unfold make_cast_int.
  destruct sz; destruct si; try apply make_cmpu_ne_zero_weight; weigh.
Qed.

(** The heaviest cast is the conversion of a single-precision number
  to an unsigned integer, of weight 15, followed by the conversion of
  this integer to a smaller integer type, of weight 10 at most. *)

Lemma make_cast_weight:
  forall from to e e', make_cast from to e = OK e' ->
  csh_wexpr e' <= cl_wcast + csh_wexpr e.
Proof.
  unfold make_cast, cl_wcast; intros from to e e' H.
  destruct (classify_cast from to); inv H;
  repeat match goal with
         | |- context [make_cast_int ?a ?sz ?si] =>
             generalize (make_cast_int_weight a sz si); generalize (make_cast_int a sz si); intros
         | |- context [make_cmpu_ne_zero ?a] =>
             generalize (make_cmpu_ne_zero_weight a); generalize (make_cmpu_ne_zero a); intros
         end;
  weigh.
Qed.

Lemma make_boolean_weight:
  forall e ty, csh_wexpr (make_boolean e ty) <= 10 + csh_wexpr e.
Proof.
  intros. unfold make_boolean.
  destruct (classify_bool ty); try apply make_cmpu_ne_zero_weight; weigh.
Qed.

Lemma make_normalization_weight:
  forall t a, csh_wexpr (make_normalization t a) <= 5 + csh_wexpr a.
Proof.
  intros. unfold make_normalization.
  destruct t as [ | sz si attr | | | | | | | ]; try lia.
  destruct sz; destruct si; weigh.
Qed.

(** * Operators *)

Lemma transl_unop_weight:
  forall op a ta b, transl_unop op a ta = OK b ->
  csh_wexpr b <= cl_wunop op + csh_wexpr a.
Proof.
  unfold transl_unop, make_notbool, make_notint, make_neg, make_absfloat; intros op a ta b H.
  destruct op; cbn [cl_wunop].
- destruct (classify_bool ta); inv H; weigh.
- destruct (classify_notint ta); inv H; weigh.
- destruct (classify_neg ta); inv H; weigh.
- destruct (classify_neg ta); inv H; weigh.
Qed.

(** An arithmetic operator: one cast for each argument, and one of
  the operators of Cminor that the types select, of weight [m] at
  most. *)

Lemma make_binarith_weight:
  forall m iop iopu fop sop lop lopu e1 ty1 e2 ty2 e,
  cm_wbinop iop <= m -> cm_wbinop iopu <= m -> cm_wbinop fop <= m ->
  cm_wbinop sop <= m -> cm_wbinop lop <= m -> cm_wbinop lopu <= m ->
  make_binarith iop iopu fop sop lop lopu e1 ty1 e2 ty2 = OK e ->
  csh_wexpr e <= m + 50 + csh_wexpr e1 + csh_wexpr e2.
Proof.
  unfold make_binarith; intros until e; intros M1 M2 M3 M4 M5 M6 H.
  cbv zeta in H. monadInv H.
  generalize (make_cast_weight _ _ _ _ EQ) (make_cast_weight _ _ _ _ EQ1).
  unfold cl_wcast; intros C1 C2.
  destruct (classify_binarith ty1 ty2) as [s|s| | |]; try destruct s; inv EQ2;
  cbn [csh_wexpr]; lia.
Qed.

Lemma make_binarith_int_weight:
  forall m iop iopu lop lopu e1 ty1 e2 ty2 e,
  cm_wbinop iop <= m -> cm_wbinop iopu <= m ->
  cm_wbinop lop <= m -> cm_wbinop lopu <= m ->
  make_binarith_int iop iopu lop lopu e1 ty1 e2 ty2 = OK e ->
  csh_wexpr e <= m + 50 + csh_wexpr e1 + csh_wexpr e2.
Proof.
  unfold make_binarith_int; intros until e; intros M1 M2 M3 M4 H.
  cbv zeta in H. monadInv H.
  generalize (make_cast_weight _ _ _ _ EQ) (make_cast_weight _ _ _ _ EQ1).
  unfold cl_wcast; intros C1 C2.
  destruct (classify_binarith ty1 ty2) as [s|s| | |]; try destruct s; inv EQ2;
  cbn [csh_wexpr]; lia.
Qed.

(** [binop_bound] computes the weights of the operators of Cminor that
  the goal names and proves the inequality that results. *)

Ltac binop_bound := cbn [cm_wbinop]; lia.

(** The addition of an integer to a pointer: the multiplication by the
  size of the type pointed to, and the conversion of the integer. *)

Lemma make_add_ptr_int_weight:
  forall ce ty si e1 e2 e, make_add_ptr_int ce ty si e1 e2 = OK e ->
  csh_wexpr e <= 45 + csh_wexpr e1 + csh_wexpr e2.
Proof.
  unfold make_add_ptr_int; intros. monadInv H.
  destruct Archi.ptr64; inv EQ0; weigh.
Qed.

Lemma make_add_ptr_long_weight:
  forall ce ty e1 e2 e, make_add_ptr_long ce ty e1 e2 = OK e ->
  csh_wexpr e <= 45 + csh_wexpr e1 + csh_wexpr e2.
Proof.
  unfold make_add_ptr_long; intros. monadInv H.
  destruct Archi.ptr64; inv EQ0; weigh.
Qed.

Lemma make_add_weight:
  forall ce e1 ty1 e2 ty2 e, make_add ce e1 ty1 e2 ty2 = OK e ->
  csh_wexpr e <= 55 + csh_wexpr e1 + csh_wexpr e2.
Proof.
  unfold make_add; intros. destruct (classify_add ty1 ty2).
- generalize (make_add_ptr_int_weight _ _ _ _ _ _ H). lia.
- generalize (make_add_ptr_long_weight _ _ _ _ _ H). lia.
- generalize (make_add_ptr_int_weight _ _ _ _ _ _ H). lia.
- generalize (make_add_ptr_long_weight _ _ _ _ _ H). lia.
- eapply make_binarith_weight with (m := 5) in H; binop_bound.
Qed.

(** The difference of two pointers has a division by the size of the
  type pointed to. *)

Lemma make_sub_weight:
  forall ce e1 ty1 e2 ty2 e, make_sub ce e1 ty1 e2 ty2 = OK e ->
  csh_wexpr e <= 60 + csh_wexpr e1 + csh_wexpr e2.
Proof.
  unfold make_sub; intros. destruct (classify_sub ty1 ty2).
- monadInv H. destruct Archi.ptr64; inv EQ0; weigh.
- monadInv H. destruct Archi.ptr64; inv EQ0; weigh.
- monadInv H. destruct Archi.ptr64; inv EQ0; weigh.
- eapply make_binarith_weight with (m := 5) in H; binop_bound.
Qed.

Lemma make_shl_weight:
  forall e1 ty1 e2 ty2 e, make_shl e1 ty1 e2 ty2 = OK e ->
  csh_wexpr e <= 10 + csh_wexpr e1 + csh_wexpr e2.
Proof.
  unfold make_shl; intros. destruct (classify_shift ty1 ty2); inv H; weigh.
Qed.

Lemma make_shr_weight:
  forall e1 ty1 e2 ty2 e, make_shr e1 ty1 e2 ty2 = OK e ->
  csh_wexpr e <= 10 + csh_wexpr e1 + csh_wexpr e2.
Proof.
  unfold make_shr; intros.
  destruct (classify_shift ty1 ty2) as [s|s|s|s|]; try destruct s; inv H; weigh.
Qed.

(** A comparison with a pointer has at most the conversion of an
  integer. *)

Lemma make_cmp_weight:
  forall c e1 ty1 e2 ty2 e, make_cmp c e1 ty1 e2 ty2 = OK e ->
  csh_wexpr e <= 55 + csh_wexpr e1 + csh_wexpr e2.
Proof.
  unfold make_cmp, make_cmp_ptr; intros.
  destruct (classify_cmp ty1 ty2); try (inv H; destruct Archi.ptr64; weigh).
  eapply make_binarith_weight with (m := 5) in H; binop_bound.
Qed.

Lemma transl_binop_weight:
  forall ce op a ta b tb c, transl_binop ce op a ta b tb = OK c ->
  csh_wexpr c <= cl_wbinop op + csh_wexpr a + csh_wexpr b.
Proof.
  unfold transl_binop; intros ce op a ta b tb c H. destruct op; cbn [cl_wbinop].
- (* Oadd *)
  eapply make_add_weight; eauto.
- (* Osub *)
  eapply make_sub_weight; eauto.
- (* Omul *)
  eapply make_binarith_weight with (m := 30) in H; binop_bound.
- (* Odiv *)
  eapply make_binarith_weight with (m := 50) in H; binop_bound.
- (* Omod *)
  eapply make_binarith_int_weight with (m := 95) in H; binop_bound.
- (* Oand *)
  eapply make_binarith_int_weight with (m := 5) in H; binop_bound.
- (* Oor *)
  eapply make_binarith_int_weight with (m := 5) in H; binop_bound.
- (* Oxor *)
  eapply make_binarith_int_weight with (m := 5) in H; binop_bound.
- (* Oshl *)
  eapply make_shl_weight; eauto.
- (* Oshr *)
  eapply make_shr_weight; eauto.
- (* Oeq *)
  eapply make_cmp_weight; eauto.
- (* One *)
  eapply make_cmp_weight; eauto.
- (* Olt *)
  eapply make_cmp_weight; eauto.
- (* Ogt *)
  eapply make_cmp_weight; eauto.
- (* Ole *)
  eapply make_cmp_weight; eauto.
- (* Oge *)
  eapply make_cmp_weight; eauto.
Qed.

(** * Loads and members *)

(** The weight that a load adds to the weight of the address: one
  load, and for a bit-field two shifts by a constant. *)

Definition load_weight (bf: bitfield) : Z :=
  match bf with
  | Full => 5
  | Bits _ _ _ _ => 25
  end.

Lemma make_load_weight:
  forall addr ty bf e, make_load addr ty bf = OK e ->
  csh_wexpr e <= load_weight bf + csh_wexpr addr.
Proof.
  unfold make_load, make_extract_bitfield, load_weight; intros. destruct bf.
- destruct (access_mode ty); inv H; weigh.
- destruct (zle 0 pos && zlt 0 width && zle (pos + width) (bitsize_carrier sz)); inv H.
  destruct (intsize_eq sz IBool || signedness_eq sg Unsigned); weigh.
Qed.

(** The address of a member: an addition of a constant. *)

Lemma make_field_access_weight:
  forall ce ty i a a' bf, make_field_access ce ty i a = OK (a', bf) ->
  csh_wexpr a' = 10 + csh_wexpr a.
Proof.
  unfold make_field_access; intros. monadInv H.
  destruct Archi.ptr64; weigh.
Qed.

(** * Expressions *)

(** The weight of the translation of an expression, as a value and as
  the address of a left-hand side, is at most the weight of the
  expression. *)

Lemma transl_expr_lvalue_weight:
  forall ce a,
     (forall ta, transl_expr ce a = OK ta -> csh_wexpr ta <= cl_wexpr a)
  /\ (forall ta bf, transl_lvalue ce a = OK (ta, bf) -> csh_wexpr ta <= cl_wexpr a).
Proof.
  intros ce.
  induction a; (split; [intros ta TR | intros ta bf TR]); cbn [cl_wexpr];
  cbn [transl_expr transl_lvalue] in TR; try discriminate.
- (* Econst_int *)
  inv TR. weigh.
- (* Econst_float *)
  inv TR. weigh.
- (* Econst_single *)
  inv TR. weigh.
- (* Econst_long *)
  inv TR. weigh.
- (* Evar, value *)
  generalize (make_load_weight _ _ _ _ TR). cbn [load_weight csh_wexpr]. lia.
- (* Evar, address *)
  inv TR. cbn [csh_wexpr]. lia.
- (* Etempvar *)
  inv TR. cbn [csh_wexpr]. lia.
- (* Ederef, value *)
  monadInv TR.
  generalize (proj1 IHa _ EQ) (make_load_weight _ _ _ _ EQ0). cbn [load_weight]. lia.
- (* Ederef, address *)
  monadInv TR. generalize (proj1 IHa _ EQ). lia.
- (* Eaddrof *)
  monadInv TR. destruct x0; inv EQ0. exact (proj2 IHa _ _ EQ).
- (* Eunop *)
  monadInv TR.
  generalize (proj1 IHa _ EQ) (transl_unop_weight _ _ _ _ EQ0). lia.
- (* Ebinop *)
  monadInv TR.
  generalize (proj1 IHa1 _ EQ) (proj1 IHa2 _ EQ1) (transl_binop_weight _ _ _ _ _ _ _ EQ2). lia.
- (* Ecast *)
  monadInv TR.
  generalize (proj1 IHa _ EQ) (make_cast_weight _ _ _ _ EQ0). lia.
- (* Efield, value *)
  monadInv TR.
  generalize (proj1 IHa _ EQ) (make_field_access_weight _ _ _ _ _ _ EQ1)
             (make_load_weight _ _ _ _ EQ2).
  unfold load_weight. destruct x1; lia.
- (* Efield, address *)
  monadInv TR.
  generalize (proj1 IHa _ EQ) (make_field_access_weight _ _ _ _ _ _ EQ0). lia.
- (* Esizeof *)
  monadInv TR. rewrite make_ptrofsconst_weight. lia.
- (* Ealignof *)
  monadInv TR. rewrite make_ptrofsconst_weight. lia.
Qed.

Lemma transl_expr_weight:
  forall ce a ta, transl_expr ce a = OK ta -> csh_wexpr ta <= cl_wexpr a.
Proof.
  intros ce a. exact (proj1 (transl_expr_lvalue_weight ce a)).
Qed.

Lemma transl_lvalue_weight:
  forall ce a ta bf, transl_lvalue ce a = OK (ta, bf) -> csh_wexpr ta <= cl_wexpr a.
Proof.
  intros ce a. exact (proj2 (transl_expr_lvalue_weight ce a)).
Qed.

(** A left-hand side that is translated into a bit-field is a member:
  the weight of an assignment to it counts its address twice. *)

Lemma transl_lvalue_bits:
  forall ce a ta sz sg pos width,
  transl_lvalue ce a = OK (ta, Bits sz sg pos width) ->
  cl_wassign a = 70 + 2 * cl_wexpr a.
Proof.
  intros ce a ta sz sg pos width TR. destruct a; simpl in TR; try discriminate.
- monadInv TR.
- reflexivity.
Qed.

(** The translation of the arguments of a call: one expression for
  each argument, with a cast. *)

Lemma transl_arglist_weight:
  forall ce al tyl tal, transl_arglist ce al tyl = OK tal ->
     csh_wexprlist tal <= cl_wcast * list_length_z al + cl_wexprlist al
  /\ list_length_z tal = list_length_z al.
Proof.
  induction al as [|a al IH]; intros tyl tal TR; destruct tyl as [|ty tyl];
  simpl in TR; try discriminate.
- inv TR. split; [|reflexivity].
  change (list_length_z (@nil Clight.expr)) with 0.
  unfold csh_wexprlist, cl_wexprlist; cbn [fold_right]. lia.
- monadInv TR. destruct (IH _ _ EQ0) as (W & L).
  rewrite !list_length_z_cons.
  unfold csh_wexprlist, cl_wexprlist in *; cbn [fold_right].
  generalize (transl_expr_weight _ _ _ EQ) (make_cast_weight _ _ _ _ EQ1). lia.
- monadInv TR. destruct (IH _ _ EQ0) as (W & L).
  rewrite !list_length_z_cons.
  unfold csh_wexprlist, cl_wexprlist in *; cbn [fold_right].
  generalize (transl_expr_weight _ _ _ EQ) (make_cast_weight _ _ _ _ EQ1). lia.
Qed.

(** * The signatures *)

Lemma argtype_of_type_not_any32:
  forall t, argtype_of_type t <> Xany32.
Proof.
  destruct t; simpl; try discriminate.
- destruct i; try destruct s; discriminate.
- destruct f; discriminate.
Qed.

(** The signature of a call. *)

Lemma typlist_of_arglist_no_any32:
  forall al tyl, ~ In Xany32 (typlist_of_arglist al tyl).
Proof.
  induction al as [|a al IH]; intros tyl; destruct tyl as [|ty tyl]; simpl; auto;
  intros [E | IN]; try (eapply argtype_of_type_not_any32; eassumption);
  eapply IH; eassumption.
Qed.

(** The signature of a function. *)

Lemma signature_of_function_ok:
  forall f, sig_ok (signature_of_function f) = true.
Proof.
  intros. unfold signature_of_function. apply sig_ok_map.
  exact argtype_of_type_not_any32.
Qed.

(** * Statements *)

(** The weight of the translation of a statement is at most the weight
  of the statement. *)

Lemma tr_stmt_lbl_stmt_weight:
  forall ce rt,
     (forall nbrk ncnt s ts,
      Cshmgencomplete_support.tr_stmt ce rt nbrk ncnt s ts -> csh_wstmt ts <= cl_wstmt s)
  /\ (forall nbrk ncnt sl tsl,
      Cshmgencomplete_support.tr_lbl_stmt ce rt nbrk ncnt sl tsl -> csh_wls tsl <= cl_wls sl).
Proof.
  intros ce rt. apply Cshmgencomplete_support.tr_stmt_lbl_stmt_ind.
- (* Sskip *)
  intros. cbn [csh_wstmt cl_wstmt]. lia.
- (* Sassign, a store *)
  intros nbrk ncnt b c tb tc tc' chunk TB TC CAST AM. cbn [csh_wstmt cl_wstmt].
  generalize (transl_lvalue_weight _ _ _ _ TB) (transl_expr_weight _ _ _ TC)
             (make_cast_weight _ _ _ _ CAST) (cl_wassign_lower b).
  unfold cl_wcast. lia.
- (* Sassign, a copy *)
  intros nbrk ncnt b c tb tc tc' TB TC CAST AM. cbn [csh_wstmt cl_wstmt].
  change (list_length_z (tb :: tc' :: nil)) with 2.
  unfold cm_wcall, csh_wexprlist; cbn [fold_right].
  generalize (transl_lvalue_weight _ _ _ _ TB) (transl_expr_weight _ _ _ TC)
             (make_cast_weight _ _ _ _ CAST) (cl_wassign_lower b).
  unfold cl_wcast. lia.
- (* Sassign, a bit-field *)
  intros nbrk ncnt b c tb tc tc' sz sg pos width TB TC CAST. cbn [csh_wstmt cl_wstmt].
  rewrite (transl_lvalue_bits _ _ _ _ _ _ _ TB).
  generalize (transl_lvalue_weight _ _ _ _ TB) (transl_expr_weight _ _ _ TC)
             (make_cast_weight _ _ _ _ CAST).
  unfold cl_wcast, Cshmgencomplete_support.bitfield_store_value. weigh.
- (* Sset *)
  intros nbrk ncnt x b tb TB. cbn [csh_wstmt cl_wstmt].
  eapply transl_expr_weight; eauto.
- (* Scall *)
  intros nbrk ncnt x b cl args res cconv tb tcl CF TB TCL.
  destruct (transl_arglist_weight _ _ _ _ TCL) as (W & L).
  generalize (transl_expr_weight _ _ _ TB); intros WB.
  unfold cl_wcast in W.
  apply Cshmgencomplete_support.make_funcall_cases.
  + cbn [csh_wstmt cl_wstmt]. unfold cm_wcall. rewrite L. lia.
  + intros id EQ. cbn [csh_wstmt cl_wstmt]. unfold cm_wcall. rewrite L.
    generalize (make_normalization_weight res (Evar id)). cbn [csh_wexpr]. lia.
- (* Sbuiltin *)
  intros nbrk ncnt x ef tyargs bl tbl TBL. cbn [csh_wstmt cl_wstmt].
  destruct (transl_arglist_weight _ _ _ _ TBL) as (W & L).
  unfold cl_wcast in W. unfold cm_wcall. rewrite L. lia.
- (* Ssequence *)
  intros nbrk ncnt s1 s2 ts1 ts2 T1 IH1 T2 IH2. cbn [csh_wstmt cl_wstmt]. lia.
- (* Sifthenelse *)
  intros nbrk ncnt e s1 s2 te ts1 ts2 TE T1 IH1 T2 IH2. cbn [csh_wstmt cl_wstmt].
  generalize (transl_expr_weight _ _ _ TE) (make_boolean_weight te (typeof e)). lia.
- (* Sloop *)
  intros nbrk ncnt s1 s2 ts1 ts2 T1 IH1 T2 IH2. cbn [csh_wstmt cl_wstmt]. lia.
- (* Sbreak *)
  intros. cbn [csh_wstmt cl_wstmt]. lia.
- (* Scontinue *)
  intros. cbn [csh_wstmt cl_wstmt]. lia.
- (* Sreturn, a value *)
  intros nbrk ncnt e te te' TE CAST. cbn [csh_wstmt cl_wstmt].
  generalize (transl_expr_weight _ _ _ TE) (make_cast_weight _ _ _ _ CAST). lia.
- (* Sreturn, no value *)
  intros. cbn [csh_wstmt cl_wstmt]. lia.
- (* Sswitch *)
  intros nbrk ncnt a sl ta tsl long TA TSL IH CS. cbn [csh_wstmt cl_wstmt].
  generalize (transl_expr_weight _ _ _ TA). lia.
- (* Slabel *)
  intros nbrk ncnt lbl s ts T IH. cbn [csh_wstmt cl_wstmt]. lia.
- (* Sgoto *)
  intros. cbn [csh_wstmt cl_wstmt]. lia.
- (* LSnil *)
  intros. cbn [csh_wls cl_wls]. lia.
- (* LScons *)
  intros nbrk ncnt c s sl ts tsl T IH1 TSL IH2. cbn [csh_wls cl_wls]. lia.
Qed.

Lemma transl_statement_weight:
  forall ce rt nbrk ncnt s ts,
  transl_statement ce rt nbrk ncnt s = OK ts -> csh_wstmt ts <= cl_wstmt s.
Proof.
  intros. eapply (proj1 (tr_stmt_lbl_stmt_weight ce rt)).
  apply Cshmgencomplete_support.tr_stmt_of. eassumption.
Qed.

(** The debug variables of the translation of a statement are those
  of the statement, in the same order: the translation keeps the
  external function of a builtin, and the builtin that it writes for
  the copy of a structure names no variable. *)

Lemma tr_stmt_lbl_stmt_debug:
  forall ce rt,
     (forall nbrk ncnt s ts,
      Cshmgencomplete_support.tr_stmt ce rt nbrk ncnt s ts -> csh_dstmt ts = cl_dstmt s)
  /\ (forall nbrk ncnt sl tsl,
      Cshmgencomplete_support.tr_lbl_stmt ce rt nbrk ncnt sl tsl -> csh_dls tsl = cl_dls sl).
Proof.
  intros ce rt. apply Cshmgencomplete_support.tr_stmt_lbl_stmt_ind;
  intros; try reflexivity.
- (* Scall *)
  apply Cshmgencomplete_support.make_funcall_cases; intros; reflexivity.
- (* Ssequence *)
  cbn [csh_dstmt cl_dstmt]. congruence.
- (* Sifthenelse *)
  cbn [csh_dstmt cl_dstmt]. congruence.
- (* Sloop *)
  cbn [csh_dstmt cl_dstmt]. congruence.
- (* Sswitch *)
  cbn [csh_dstmt cl_dstmt]. assumption.
- (* Slabel *)
  cbn [csh_dstmt cl_dstmt]. assumption.
- (* LScons *)
  cbn [csh_dls cl_dls]. congruence.
Qed.

Lemma transl_statement_debug:
  forall ce rt nbrk ncnt s ts,
  transl_statement ce rt nbrk ncnt s = OK ts -> csh_dstmt ts = cl_dstmt s.
Proof.
  intros. eapply (proj1 (tr_stmt_lbl_stmt_debug ce rt)).
  apply Cshmgencomplete_support.tr_stmt_of. eassumption.
Qed.

(** The signatures of the calls of the translation of a statement pass
  the test: the arguments of the signature of a call are the images of
  types under [argtype_of_type]. *)

Lemma tr_stmt_lbl_stmt_sigs:
  forall ce rt,
     (forall nbrk ncnt s ts,
      Cshmgencomplete_support.tr_stmt ce rt nbrk ncnt s ts -> csh_sstmt ts = true)
  /\ (forall nbrk ncnt sl tsl,
      Cshmgencomplete_support.tr_lbl_stmt ce rt nbrk ncnt sl tsl -> csh_sls tsl = true).
Proof.
  intros ce rt. apply Cshmgencomplete_support.tr_stmt_lbl_stmt_ind;
  intros; try reflexivity.
- (* Scall *)
  assert (S: sig_ok (mksignature (typlist_of_arglist cl args) (rettype_of_type res) cconv) = true).
  { apply sig_ok_intro. apply typlist_of_arglist_no_any32. }
  apply Cshmgencomplete_support.make_funcall_cases; intros; cbn [csh_sstmt]; rewrite S; reflexivity.
- (* Ssequence *)
  cbn [csh_sstmt]. apply andb_true_intro; auto.
- (* Sifthenelse *)
  cbn [csh_sstmt]. apply andb_true_intro; auto.
- (* Sloop *)
  cbn [csh_sstmt]. apply andb_true_intro; auto.
- (* Sswitch *)
  cbn [csh_sstmt]. assumption.
- (* Slabel *)
  cbn [csh_sstmt]. assumption.
- (* LScons *)
  cbn [csh_sls]. apply andb_true_intro; auto.
Qed.

Lemma transl_statement_sigs:
  forall ce rt nbrk ncnt s ts,
  transl_statement ce rt nbrk ncnt s = OK ts -> csh_sstmt ts = true.
Proof.
  intros. eapply (proj1 (tr_stmt_lbl_stmt_sigs ce rt)).
  apply Cshmgencomplete_support.tr_stmt_of. eassumption.
Qed.

(** * Functions *)

(** The translation of a function keeps the names of the parameters
  and translates the body: its weight is at most the weight of the
  function, its body has the debug variables of the body of the
  function, and its signatures pass the test. *)

Lemma transl_function_keeps:
  forall ce f tf, transl_function ce f = OK tf ->
     csh_weight tf <= cl_weight f
  /\ csh_dstmt (fn_body tf) = cl_dstmt (Clight.fn_body f)
  /\ csh_sigs_ok tf = true.
Proof.
  intros ce f tf TF.
  destruct (Cshmgencomplete_support.transl_function_inv _ _ _ TF)
    as (TB & VARS & SIG & PAR & TEMPS).
  split; [|split].
- unfold csh_weight, cl_weight. rewrite PAR, list_length_z_map.
  generalize (transl_statement_weight _ _ _ _ _ _ TB). lia.
- eapply transl_statement_debug; eauto.
- unfold csh_sigs_ok. rewrite SIG, signature_of_function_ok.
  rewrite (transl_statement_sigs _ _ _ _ _ _ TB). reflexivity.
Qed.

(** * Programs *)

(** An internal function of the Csharpminor program is the translation
  of an internal function of the Clight program of the same name
  ([Cshmgencomplete_program.transl_program_internal_inv]), and the
  external functions of the Csharpminor program are external functions
  of the Clight program
  ([Csizecomplete_support.debug_externals_cshmgen]). *)

Theorem cshmgen_keeps_csize_holds:
  cshmgen_keeps_csize.
Proof.
  intros p tp WF TR id tf IN.
  destruct (Cshmgencomplete_program.transl_program_internal_inv _ _ _ _ TR IN)
    as (f & INF & TF).
  destruct (transl_function_keeps _ _ _ TF) as (W & D & S).
  exists f. split; [exact INF|]. split; [exact W|]. split; [|exact S].
  unfold csh_debug_idents, cl_debug_idents. rewrite D. apply incl_app.
- apply incl_appl. apply incl_refl.
- apply incl_appr. apply debug_externals_cshmgen. exact TR.
Qed.
