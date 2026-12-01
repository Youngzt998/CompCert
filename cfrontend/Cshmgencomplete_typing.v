(** Completeness of the pass [Cshmgen]: translation and typing of the
  expressions.

  Every expression that is well typed for [Cshmgencomplete.wt_rvalue]
  translates to a Csharpminor expression of the Cminor type of its
  Clight type, and every expression that is well typed for
  [Cshmgencomplete.wt_lvalue] translates to a Csharpminor expression of
  type [Tptr] with the bit-field designator of the judgment.  The
  operators are treated first: the classification that selects the
  code of an operator fixes the Cminor types of its arguments. *)

Require Import Coqlib Errors Maps Integers Floats.
Require Import AST Linking Builtins.
Require Import Ctypes Cop Clight Cminor Csharpminor.
Require Import Cshmgen.
Require Ctyping Cminortyping.
Require Import Completeness.
Require Asmgencomplete.
Require Import Cshmgencomplete Cminorgencomplete.
Require Import Cshmgencomplete_support.

Local Open Scope error_monad_scope.

(** * The Cminor types that the classifications of operators fix *)

Remark classify_add_typ:
  forall ty1 ty2,
  match classify_add ty1 ty2 with
  | add_case_pi _ _ => typ_of_type ty1 = AST.Tptr /\ typ_of_type ty2 = AST.Tint
  | add_case_pl _ => typ_of_type ty1 = AST.Tptr /\ typ_of_type ty2 = AST.Tlong
  | add_case_ip _ _ => typ_of_type ty1 = AST.Tint /\ typ_of_type ty2 = AST.Tptr
  | add_case_lp _ => typ_of_type ty1 = AST.Tlong /\ typ_of_type ty2 = AST.Tptr
  | add_default => True
  end.
Proof.
  intros. unfold classify_add.
  rewrite <- (typeconv_typ ty1), <- (typeconv_typ ty2).
  destruct (typeconv ty1); destruct (typeconv ty2); simpl; auto.
Qed.

Remark classify_sub_typ:
  forall ty1 ty2,
  match classify_sub ty1 ty2 with
  | sub_case_pi _ _ => typ_of_type ty1 = AST.Tptr /\ typ_of_type ty2 = AST.Tint
  | sub_case_pp _ => typ_of_type ty1 = AST.Tptr /\ typ_of_type ty2 = AST.Tptr
  | sub_case_pl _ => typ_of_type ty1 = AST.Tptr /\ typ_of_type ty2 = AST.Tlong
  | sub_default => True
  end.
Proof.
  intros. unfold classify_sub.
  rewrite <- (typeconv_typ ty1), <- (typeconv_typ ty2).
  destruct (typeconv ty1); destruct (typeconv ty2); simpl; auto.
Qed.

Remark classify_cmp_typ:
  forall ty1 ty2,
  match classify_cmp ty1 ty2 with
  | cmp_case_pp => typ_of_type ty1 = AST.Tptr /\ typ_of_type ty2 = AST.Tptr
  | cmp_case_pi _ => typ_of_type ty1 = AST.Tptr /\ typ_of_type ty2 = AST.Tint
  | cmp_case_ip _ => typ_of_type ty1 = AST.Tint /\ typ_of_type ty2 = AST.Tptr
  | cmp_case_pl => typ_of_type ty1 = AST.Tptr /\ typ_of_type ty2 = AST.Tlong
  | cmp_case_lp => typ_of_type ty1 = AST.Tlong /\ typ_of_type ty2 = AST.Tptr
  | cmp_default => True
  end.
Proof.
  intros. unfold classify_cmp.
  rewrite <- (typeconv_typ ty1), <- (typeconv_typ ty2).
  destruct (typeconv ty1); destruct (typeconv ty2); simpl; auto.
Qed.

Remark classify_shift_typ:
  forall ty1 ty2,
  match classify_shift ty1 ty2 with
  | shift_case_ii _ => typ_of_type ty1 = AST.Tint /\ typ_of_type ty2 = AST.Tint
  | shift_case_ll _ => typ_of_type ty1 = AST.Tlong /\ typ_of_type ty2 = AST.Tlong
  | shift_case_il _ => typ_of_type ty1 = AST.Tint /\ typ_of_type ty2 = AST.Tlong
  | shift_case_li _ => typ_of_type ty1 = AST.Tlong /\ typ_of_type ty2 = AST.Tint
  | shift_default => True
  end.
Proof.
  intros. unfold classify_shift.
  rewrite <- (typeconv_typ ty1), <- (typeconv_typ ty2).
  destruct (typeconv ty1); destruct (typeconv ty2); simpl; auto;
  destruct i; try destruct s; simpl; auto.
Qed.

Section EXPRESSIONS.

Variable ce: composite_env.
Variable te: ident -> AST.typ.

(** * Unary operators *)

Lemma transl_unop_wt:
  forall op e ty ty',
  Ctyping.type_unop op ty = OK ty' -> wt_expr te e (typ_of_type ty) ->
  exists e', transl_unop op e ty = OK e' /\ wt_expr te e' (typ_of_type ty').
Proof.
  intros op e ty ty' TY WT.
  unfold Ctyping.type_unop in TY.
  unfold transl_unop, make_notbool, make_notint, make_neg, make_absfloat.
  unfold classify_bool in *.
  destruct op; destruct ty; simpl in *;
  try (destruct i); try (destruct s); try (destruct f); simpl in *;
  try rewrite ptr64_true in *; simpl in *; try rewrite Tptr_Tlong in *;
  try discriminate; inv TY;
  (eexists; split; [reflexivity | ]); simpl; wt_ops.
Qed.

(** * Binary operators *)

Lemma make_binarith_wt:
  forall iop iopu fop sop lop lopu ri rf rs rl e1 ty1 e2 ty2,
  Cminortyping.type_binop iop = (AST.Tint, AST.Tint, ri) ->
  Cminortyping.type_binop iopu = (AST.Tint, AST.Tint, ri) ->
  Cminortyping.type_binop fop = (AST.Tfloat, AST.Tfloat, rf) ->
  Cminortyping.type_binop sop = (AST.Tsingle, AST.Tsingle, rs) ->
  Cminortyping.type_binop lop = (AST.Tlong, AST.Tlong, rl) ->
  Cminortyping.type_binop lopu = (AST.Tlong, AST.Tlong, rl) ->
  classify_binarith ty1 ty2 <> bin_default ->
  wt_expr te e1 (typ_of_type ty1) -> wt_expr te e2 (typ_of_type ty2) ->
  exists e', make_binarith iop iopu fop sop lop lopu e1 ty1 e2 ty2 = OK e'
          /\ wt_expr te e'
               (match classify_binarith ty1 ty2 with
                | bin_case_i _ => ri
                | bin_case_f => rf
                | bin_case_s => rs
                | bin_case_l _ => rl
                | bin_default => AST.Tint
                end).
Proof.
  intros until ty2; intros TI TIU TF TS TL TLU ND W1 W2.
  unfold make_binarith.
  destruct (binarith_cast ty1 ty2 ND) as [C1 C2].
  assert (NV: binarith_type (classify_binarith ty1 ty2) = Tvoid -> False).
  { destruct (classify_binarith ty1 ty2); simpl; congruence. }
  destruct (make_cast_wt te ty1 (binarith_type (classify_binarith ty1 ty2)) e1 C1)
    as (e1' & E1 & W1'); auto. { intros; contradiction. }
  destruct (make_cast_wt te ty2 (binarith_type (classify_binarith ty1 ty2)) e2 C2)
    as (e2' & E2 & W2'); auto. { intros; contradiction. }
  rewrite E1; simpl. rewrite E2; simpl.
  destruct (classify_binarith ty1 ty2) as [s | s | | | ]; try congruence; simpl in *;
  try destruct s; (eexists; split; [reflexivity | eapply wt_Ebinop; eauto]).
Qed.

Lemma make_binarith_int_wt:
  forall iop iopu lop lopu e1 ty1 e2 ty2,
  Cminortyping.type_binop iop = (AST.Tint, AST.Tint, AST.Tint) ->
  Cminortyping.type_binop iopu = (AST.Tint, AST.Tint, AST.Tint) ->
  Cminortyping.type_binop lop = (AST.Tlong, AST.Tlong, AST.Tlong) ->
  Cminortyping.type_binop lopu = (AST.Tlong, AST.Tlong, AST.Tlong) ->
  match classify_binarith ty1 ty2 with
  | bin_case_i _ | bin_case_l _ => True
  | _ => False
  end ->
  wt_expr te e1 (typ_of_type ty1) -> wt_expr te e2 (typ_of_type ty2) ->
  exists e', make_binarith_int iop iopu lop lopu e1 ty1 e2 ty2 = OK e'
          /\ wt_expr te e'
               (match classify_binarith ty1 ty2 with
                | bin_case_l _ => AST.Tlong
                | _ => AST.Tint
                end).
Proof.
  intros until ty2; intros TI TIU TL TLU INT W1 W2.
  unfold make_binarith_int.
  assert (ND: classify_binarith ty1 ty2 <> bin_default).
  { intro E; rewrite E in INT; auto. }
  destruct (binarith_cast ty1 ty2 ND) as [C1 C2].
  assert (NV: binarith_type (classify_binarith ty1 ty2) = Tvoid -> False).
  { destruct (classify_binarith ty1 ty2); simpl; congruence. }
  destruct (make_cast_wt te ty1 (binarith_type (classify_binarith ty1 ty2)) e1 C1)
    as (e1' & E1 & W1'); auto. { intros; contradiction. }
  destruct (make_cast_wt te ty2 (binarith_type (classify_binarith ty1 ty2)) e2 C2)
    as (e2' & E2 & W2'); auto. { intros; contradiction. }
  rewrite E1; simpl. rewrite E2; simpl.
  destruct (classify_binarith ty1 ty2) as [s | s | | | ]; try contradiction; simpl in *;
  destruct s; (eexists; split; [reflexivity | eapply wt_Ebinop; eauto]).
Qed.

(** [binarith_case] proves the goal for an operator that
  [make_binarith] translates, from the hypothesis [TY] on the type of
  the result. *)

Ltac binarith_case TY W1 W2 :=
  match goal with
  | |- exists e', make_binarith ?iop ?iopu ?fop ?sop ?lop ?lopu ?e1 ?ty1 ?e2 ?ty2 = OK e' /\ _ =>
      let e' := fresh "e'" in
      let E := fresh "E" in
      let W := fresh "W" in
      let C := fresh "C" in
      destruct (make_binarith_wt iop iopu fop sop lop lopu _ _ _ _ e1 ty1 e2 ty2
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as (e' & E & W);
      [ intro C; rewrite C in TY; discriminate | exact W1 | exact W2 | ];
      exists e'; split; [exact E | ];
      destruct (classify_binarith ty1 ty2); inv TY; exact W
  end.

Ltac binarith_int_case TY W1 W2 :=
  match goal with
  | |- exists e', make_binarith_int ?iop ?iopu ?lop ?lopu ?e1 ?ty1 ?e2 ?ty2 = OK e' /\ _ =>
      let e' := fresh "e'" in
      let E := fresh "E" in
      let W := fresh "W" in
      destruct (make_binarith_int_wt iop iopu lop lopu e1 ty1 e2 ty2
                  eq_refl eq_refl eq_refl eq_refl) as (e' & E & W);
      [ destruct (classify_binarith ty1 ty2); (exact I || discriminate) | exact W1 | exact W2 | ];
      exists e'; split; [exact E | ];
      destruct (classify_binarith ty1 ty2); inv TY; exact W
  end.

(** [pointer_case] proves the goal for a case of an operator on
  pointers or of a shift, from the hypothesis [T] on the Cminor types
  of the arguments. *)

Ltac pointer_case TY T W1 W2 :=
  let T1 := fresh "T" in
  let T2 := fresh "T" in
  destruct T as [T1 T2]; rewrite T1 in W1; rewrite T2 in W2;
  simpl; try rewrite ptr64_true; simpl;
  inv TY; try rewrite Tptr_Tlong in *;
  (eexists; split; [reflexivity | ]); simpl; try rewrite Tptr_Tlong; wt_ops.

Lemma make_cmp_wt:
  forall c e1 ty1 e2 ty2 m ty',
  Ctyping.comparison_type ty1 ty2 m = OK ty' ->
  wt_expr te e1 (typ_of_type ty1) -> wt_expr te e2 (typ_of_type ty2) ->
  exists e', make_cmp c e1 ty1 e2 ty2 = OK e' /\ wt_expr te e' (typ_of_type ty').
Proof.
  intros c e1 ty1 e2 ty2 m ty' TY W1 W2.
  unfold Ctyping.comparison_type in TY. unfold make_cmp, make_cmp_ptr.
  generalize (classify_cmp_typ ty1 ty2).
  destruct (classify_cmp ty1 ty2); intros T;
  [ pointer_case TY T W1 W2 | pointer_case TY T W1 W2 | pointer_case TY T W1 W2
  | pointer_case TY T W1 W2 | pointer_case TY T W1 W2 | binarith_case TY W1 W2 ].
Qed.

Lemma transl_binop_wt:
  forall op e1 ty1 e2 ty2 ty',
  Ctyping.type_binop op ty1 ty2 = OK ty' ->
  pointee_complete ce op ty1 ty2 ->
  wt_expr te e1 (typ_of_type ty1) -> wt_expr te e2 (typ_of_type ty2) ->
  exists e', transl_binop ce op e1 ty1 e2 ty2 = OK e' /\ wt_expr te e' (typ_of_type ty').
Proof.
  intros op e1 ty1 e2 ty2 ty' TY PC W1 W2.
  destruct op; simpl in *;
  try (eapply make_cmp_wt; eauto; fail).
  - (* addition *)
    unfold make_add, make_add_ptr_int, make_add_ptr_long, sizeof.
    generalize (classify_add_typ ty1 ty2).
    destruct (classify_add ty1 ty2); intros T;
    [ rewrite PC; pointer_case TY T W1 W2 | rewrite PC; pointer_case TY T W1 W2
    | rewrite PC; pointer_case TY T W1 W2 | rewrite PC; pointer_case TY T W1 W2
    | unfold Ctyping.binarith_type in TY; binarith_case TY W1 W2 ].
  - (* subtraction *)
    unfold make_sub, sizeof.
    generalize (classify_sub_typ ty1 ty2).
    destruct (classify_sub ty1 ty2); intros T;
    [ rewrite PC; pointer_case TY T W1 W2
    | rewrite PC; unfold Ctyping.ptrdiff_t in TY; rewrite ptr64_true in TY;
      pointer_case TY T W1 W2
    | rewrite PC; pointer_case TY T W1 W2
    | unfold Ctyping.binarith_type in TY; binarith_case TY W1 W2 ].
  - (* multiplication *)
    unfold make_mul. unfold Ctyping.binarith_type in TY. binarith_case TY W1 W2.
  - (* division *)
    unfold make_div. unfold Ctyping.binarith_type in TY. binarith_case TY W1 W2.
  - (* modulus *)
    unfold make_mod. unfold Ctyping.binarith_int_type in TY. binarith_int_case TY W1 W2.
  - (* and *)
    unfold make_and. unfold Ctyping.binarith_int_type in TY. binarith_int_case TY W1 W2.
  - (* or *)
    unfold make_or. unfold Ctyping.binarith_int_type in TY. binarith_int_case TY W1 W2.
  - (* xor *)
    unfold make_xor. unfold Ctyping.binarith_int_type in TY. binarith_int_case TY W1 W2.
  - (* left shift *)
    unfold make_shl. unfold Ctyping.shift_op_type in TY.
    generalize (classify_shift_typ ty1 ty2).
    destruct (classify_shift ty1 ty2); intros T; try discriminate;
    pointer_case TY T W1 W2.
  - (* right shift *)
    unfold make_shr. unfold Ctyping.shift_op_type in TY.
    generalize (classify_shift_typ ty1 ty2).
    destruct (classify_shift ty1 ty2); intros T; try discriminate;
    destruct s; pointer_case TY T W1 W2.
Qed.

(** * Loads *)

Lemma make_load_wt:
  forall addr ty, ty <> Tvoid -> wt_expr te addr AST.Tptr ->
  exists e, make_load addr ty Full = OK e /\ wt_expr te e (typ_of_type ty).
Proof.
  intros. unfold make_load. destruct (access_mode ty) eqn:AM.
  - eexists; split; eauto.
    destruct (access_mode_chunk _ _ AM) as [E _]. rewrite <- E. constructor; auto.
  - eexists; split; eauto. rewrite (access_mode_address_typ ty) by auto. auto.
  - eexists; split; eauto. rewrite (access_mode_address_typ ty) by auto. auto.
  - elim H. apply access_mode_nothing; auto.
Qed.

Lemma make_extract_bitfield_wt:
  forall sz sg pos width addr,
  0 <= pos /\ 0 < width /\ pos + width <= bitsize_carrier sz ->
  wt_expr te addr AST.Tptr ->
  exists e, make_extract_bitfield sz sg pos width addr = OK e /\ wt_expr te e AST.Tint.
Proof.
  intros. unfold make_extract_bitfield. rewrite bits_range_test by auto.
  eexists; split; eauto.
  destruct (chunk_for_carrier_ok sz) as [E _].
  assert (L: wt_expr te (Eload (chunk_for_carrier sz) addr) AST.Tint).
  { rewrite <- E. constructor; auto. }
  destruct (intsize_eq sz IBool || signedness_eq sg Unsigned); wt_ops.
Qed.

(** * Expressions *)

Local Arguments make_load : simpl never.

Theorem transl_expr_lvalue_wt:
     (forall a, wt_rvalue ce te a ->
        exists ta, transl_expr ce a = OK ta /\ wt_expr te ta (typ_of_type (typeof a)))
  /\ (forall a bf, wt_lvalue ce te a bf ->
        exists ta, transl_lvalue ce a = OK (ta, bf) /\ wt_expr te ta AST.Tptr).
Proof.
  apply (wt_rvalue_lvalue_ind ce te); simpl; intros.
  - (* Econst_int *)
    eexists; split; eauto. rewrite H. apply wt_Econst.
  - (* Econst_float *)
    eexists; split; eauto. rewrite H. apply wt_Econst.
  - (* Econst_single *)
    eexists; split; eauto. rewrite H. apply wt_Econst.
  - (* Econst_long *)
    eexists; split; eauto. rewrite H. apply wt_Econst.
  - (* Evar *)
    apply make_load_wt; auto. constructor.
  - (* Etempvar *)
    eexists; split; eauto. rewrite <- H. constructor.
  - (* Ederef *)
    destruct H0 as (ta & TA & WTA). rewrite TA; simpl.
    apply make_load_wt; auto. rewrite <- H1; auto.
  - (* Eaddrof *)
    destruct H0 as (ta & TA & WTA). rewrite TA; simpl.
    exists ta; split; auto. rewrite H1; auto.
  - (* Eunop *)
    destruct H0 as (ta & TA & WTA). rewrite TA; simpl.
    rewrite <- H2. eapply transl_unop_wt; eauto.
  - (* Ebinop *)
    destruct H0 as (ta1 & TA1 & WTA1). destruct H2 as (ta2 & TA2 & WTA2).
    rewrite TA1; simpl. rewrite TA2; simpl.
    rewrite <- H4. eapply transl_binop_wt; eauto.
  - (* Ecast *)
    destruct H0 as (ta & TA & WTA). rewrite TA; simpl.
    apply make_cast_wt; auto.
  - (* Efield *)
    destruct H0 as (ta & TA & WTA). monadInv TA.
    rewrite EQ; simpl. rewrite EQ0; simpl.
    destruct bf.
    + apply make_load_wt; auto.
    + unfold make_load. rewrite H1. apply make_extract_bitfield_wt; auto.
      destruct (make_field_access_inv _ _ _ _ _ _ EQ0) as (ofs & FD & _).
      eapply field_designator_bits_range; eauto.
  - (* Esizeof *)
    unfold sizeof. rewrite H; simpl. eexists; split; eauto.
    rewrite H0. unfold make_ptrofsconst. rewrite ptr64_true. rewrite Tptr_Tlong.
    apply wt_Econst.
  - (* Ealignof *)
    unfold alignof. rewrite H; simpl. eexists; split; eauto.
    rewrite H0. unfold make_ptrofsconst. rewrite ptr64_true. rewrite Tptr_Tlong.
    apply wt_Econst.
  - (* Evar, l-value *)
    eexists; split; eauto. constructor.
  - (* Ederef, l-value *)
    destruct H0 as (ta & TA & WTA). rewrite TA; simpl.
    exists ta; split; auto. rewrite <- H1; auto.
  - (* Efield, l-value *)
    destruct H0 as (ta & TA & WTA). rewrite TA; simpl.
    rewrite (make_field_access_ok _ _ _ ta _ _ H1). eexists; split; eauto.
    assert (P: typ_of_type (typeof a) = AST.Tptr).
    { unfold field_designator in H1. destruct (typeof a); try discriminate; auto. }
    rewrite P in WTA. rewrite Tptr_Tlong in *. wt_ops.
Qed.

End EXPRESSIONS.
