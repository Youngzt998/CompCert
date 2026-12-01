(** Completeness of the pass [SimplExpr]: facts on types and on the
  typing of Clight expressions and statements, for the proofs that the
  pass succeeds and that its output is well typed.

  - No operand of a conversion to a type other than [void], of a
    condition, of a dereference, of an operator or of a call is of
    type [void].
  - The machine types of the types that the pass computes: the type of
    an increment, the type of a value loaded or stored through a
    volatile access, the type of a bit-field.
  - The bit-field designator that [is_bitfield_access] returns for an
    l-value is the one of [Cshmgencomplete.field_designator].
  - The expressions and statements that the smart constructors of the
    pass build ([Ederef'], [Eaddrof'], [makeseq], [makeif]) are well
    typed in the sense of [Cshmgencomplete]. *)

Require Import Coqlib Maps Integers Floats Values AST Memory Errors.
Require Import Ctypes Cop Csyntax Clight.
Require Import SimplExpr SimplExprspec.
Require Import Cshmgencomplete.
Require Ctyping.

(** * Types that are not [void] *)

(** A conversion from [void] goes to [void] only. *)

Lemma wt_cast_from_void:
  forall ty, Ctyping.wt_cast Tvoid ty -> ty = Tvoid.
Proof.
  intros ty H.
  destruct ty as [ | sz sg a | sg a | fs a | t a | t n a | tl tr cc | id a | id a ]; auto;
  try destruct sz; try destruct fs;
  unfold Ctyping.wt_cast in H; simpl in H; elim H; reflexivity.
Qed.

(** No conversion has an array type or a function type as its target. *)

Lemma wt_cast_target:
  forall tfrom tto, Ctyping.wt_cast tfrom tto ->
  match tto with Tarray _ _ _ | Tfunction _ _ _ => False | _ => True end.
Proof.
  intros tfrom tto H.
  destruct tto as [ | sz sg a | sg a | fs a | t a | t n a | tl tr cc | id a | id a ]; auto;
  destruct tfrom as [ | sz' sg' a' | sg' a' | fs' a' | t' a' | t' n' a' | tl' tr' cc' | id' a' | id' a' ];
  try destruct sz'; try destruct fs';
  unfold Ctyping.wt_cast in H; simpl in H; elim H; reflexivity.
Qed.

(** [void] is no type of a condition, of the operand of a dereference,
  of an operand of an operator, or of the function of a call. *)

Lemma wt_bool_not_void: ~ Ctyping.wt_bool Tvoid.
Proof.
  intro H. apply H. reflexivity.
Qed.

Lemma type_deref_not_void:
  forall ty, Ctyping.type_deref Tvoid = OK ty -> False.
Proof.
  intros ty H. discriminate.
Qed.

Lemma type_unop_not_void:
  forall op ty, Ctyping.type_unop op Tvoid = OK ty -> False.
Proof.
  intros op ty H; destruct op; vm_compute in H; discriminate.
Qed.

Lemma type_binop_not_void:
  forall op ty1 ty2 ty,
  Ctyping.type_binop op ty1 ty2 = OK ty -> ty1 <> Tvoid /\ ty2 <> Tvoid.
Proof.
  intros op ty1 ty2 ty H; split; intro E; subst.
- destruct op;
  destruct ty2 as [ | sz sg a | sg a | fs a | t' a | t' n a | tl tr cc | id a | id a ];
  try destruct sz; try destruct fs; try destruct sg; vm_compute in H; discriminate.
- destruct op;
  destruct ty1 as [ | sz sg a | sg a | fs a | t' a | t' n a | tl tr cc | id a | id a ];
  try destruct sz; try destruct fs; try destruct sg; vm_compute in H; discriminate.
Qed.

Lemma classify_fun_not_void:
  forall targs tres cc, classify_fun Tvoid = fun_case_f targs tres cc -> False.
Proof.
  intros targs tres cc H; vm_compute in H; discriminate.
Qed.

(** * Machine types *)

(** The type that [type_binop] gives to an increment or a decrement
  has the machine type of [incrdecr_type]. *)

Lemma incrdecr_type_typ:
  forall op ty ty',
  (op = Oadd \/ op = Osub) ->
  Ctyping.type_binop op ty type_int32s = OK ty' ->
  typ_of_type ty' = typ_of_type (incrdecr_type ty).
Proof.
  intros op ty ty' OP TB.
  destruct OP; subst op;
  destruct ty as [ | sz sg a | sg a | fs a | t a | t n a | tl tr cc | id a | id a ];
  try destruct sz; try destruct sg; try destruct fs;
  vm_compute in TB; inv TB; reflexivity.
Qed.

(** A type accessed by value has the machine type of its chunk. *)

Lemma by_value_chunk_typ:
  forall ty chunk,
  access_mode ty = By_value chunk ->
  type_of_chunk chunk = typ_of_type ty /\ proj_xtype (xtype_of_chunk chunk) = typ_of_type ty.
Proof.
  intros ty chunk AM.
  destruct ty as [ | sz sg a | sg a | fs a | t a | t n a | tl tr cc | id a | id a ];
  try destruct sz; try destruct sg; try destruct fs;
  vm_compute in AM; inv AM; split; reflexivity.
Qed.

(** The access to a volatile l-value that is observable. *)

Lemma chunk_for_volatile_type_inv:
  forall ty bf chunk,
  chunk_for_volatile_type ty bf = Some chunk ->
  bf = Full /\ access_mode ty = By_value chunk /\ type_is_volatile ty = true.
Proof.
  unfold chunk_for_volatile_type; intros ty bf chunk H.
  destruct (type_is_volatile ty); try discriminate.
  destruct (access_mode ty); try discriminate.
  destruct bf; inv H. auto.
Qed.

(** A member that is designated as a bit-field has an integer type,
  of the size of the designator. *)

Remark layout_field_bits_type:
  forall ce pos m ofs sz sg p w,
  layout_field ce pos m = OK (ofs, Bits sz sg p w) ->
  exists sg' a, type_member m = Tint sz sg' a.
Proof.
  intros ce pos m ofs sz sg p w H. destruct m; simpl in H.
- inv H.
- destruct (zle width 0); try discriminate.
  destruct (zlt (bitsize_intsize sz0) width); try discriminate.
  destruct (zle (pos + width) (floor pos (bitalignof_intsize sz0) + bitalignof_intsize sz0));
  inv H; simpl; eauto.
Qed.

Lemma field_offset_rec_bits_type:
  forall ce f m pos ofs sz sg p w ty,
  field_offset_rec ce f m pos = OK (ofs, Bits sz sg p w) ->
  field_type f m = OK ty ->
  exists sg' a, ty = Tint sz sg' a.
Proof.
  intros ce f m. induction m as [ | mb m]; simpl; intros pos ofs sz sg p w ty.
- discriminate.
- destruct (ident_eq f (name_member mb)); intros H H0.
  + inv H0. eapply layout_field_bits_type; eauto.
  + eauto.
Qed.

Lemma union_field_offset_bits_type:
  forall ce f m ofs sz sg p w ty,
  union_field_offset ce f m = OK (ofs, Bits sz sg p w) ->
  field_type f m = OK ty ->
  exists sg' a, ty = Tint sz sg' a.
Proof.
  intros ce f m. induction m as [ | mb m]; simpl; intros ofs sz sg p w ty.
- discriminate.
- destruct (ident_eq f (name_member mb)); intros H H0.
  + inv H0. eapply layout_field_bits_type; eauto.
  + eauto.
Qed.

(** The same for the type that the typing rule of a member access
  gives to the access. *)

Lemma field_designator_bits_type:
  forall ce tyr f ofs sz sg p w id a co ty,
  field_designator ce tyr f = OK (ofs, Bits sz sg p w) ->
  tyr = Tstruct id a \/ tyr = Tunion id a ->
  ce!id = Some co ->
  Ctyping.type_of_member a f (co_members co) = OK ty ->
  exists sg' a', ty = Tint sz sg' a'.
Proof.
  intros ce tyr f ofs sz sg p w id a co ty FD TY CO TM.
  unfold Ctyping.type_of_member in TM. monadInv TM.
  assert (exists sg' a', x = Tint sz sg' a').
  { destruct TY; subst tyr; simpl in FD; rewrite CO in FD.
    - eapply field_offset_rec_bits_type; eauto.
    - eapply union_field_offset_bits_type; eauto. }
  destruct H as (sg' & a' & E). subst x. simpl. eauto.
Qed.

(** * The bit-field designator of an l-value *)

(** [is_bitfield_access] succeeds on a member access whose member has
  a designator, and returns this designator. *)

Lemma is_bitfield_access_field:
  forall ce a f ty g ofs bf,
  field_designator ce (typeof a) f = OK (ofs, bf) ->
  is_bitfield_access ce (Efield a f ty) g = Res bf g (Ple_refl (gen_next g)).
Proof.
  intros ce a f ty g ofs bf FD. unfold field_designator in FD.
  unfold is_bitfield_access.
  destruct (typeof a); try discriminate;
  unfold is_bitfield_access_aux;
  destruct (ce!i) as [co | ]; try discriminate;
  rewrite FD; reflexivity.
Qed.

(** Conversely, the designator that [is_bitfield_access] returns for a
  member access is the one of [field_designator]. *)

Lemma tr_is_bitfield_access_field_designator:
  forall ce a i ty bf, tr_is_bitfield_access ce (Efield a i ty) bf ->
  exists ofs, field_designator ce (typeof a) i = OK (ofs, bf).
Proof.
  intros ce a i ty bf (co & ofs & TR). unfold field_designator.
  destruct (typeof a); try contradiction; destruct TR as [A B]; rewrite A; eauto.
Qed.

Lemma is_bitfield_access_field_inv:
  forall ce a f ty g bf g' I,
  is_bitfield_access ce (Efield a f ty) g = Res bf g' I ->
  exists ofs, field_designator ce (typeof a) f = OK (ofs, bf).
Proof.
  intros. eapply tr_is_bitfield_access_field_designator.
  eapply is_bitfield_access_meets_spec; eauto.
Qed.

(** * Typing of the expressions and statements that the pass builds *)

Section CLIGHT_TYPING.

Variable ce: composite_env.
Variable te: ident -> AST.typ.

(** An l-value whose type is not [void] is an r-value, provided a
  bit-field has the machine type [Tint]. *)

Lemma wt_lvalue_rvalue:
  forall a bf,
  Cshmgencomplete.wt_lvalue ce te a bf -> typeof a <> Tvoid ->
  (bf = Full \/ typ_of_type (typeof a) = AST.Tint) ->
  Cshmgencomplete.wt_rvalue ce te a.
Proof.
  intros a bf WT NV BF. inv WT; simpl in *.
- constructor; auto.
- constructor; auto.
- econstructor. econstructor; eauto.
  destruct bf; auto. destruct BF; auto. discriminate.
Qed.

(** The designator that [is_bitfield_access] returns for a well-typed
  l-value is the designator of its typing. *)

Lemma wt_lvalue_bitfield_unique:
  forall a bf bf',
  Cshmgencomplete.wt_lvalue ce te a bf -> tr_is_bitfield_access ce a bf' -> bf' = bf.
Proof.
  intros a bf bf' WT TR. inv WT.
- simpl in TR; auto.
- simpl in TR; auto.
- destruct (tr_is_bitfield_access_field_designator _ _ _ _ _ TR) as (ofs' & FD). congruence.
Qed.

(** [Ederef'] and [Eaddrof']. *)

Lemma Ederef'_wt:
  forall a ty,
  Cshmgencomplete.wt_rvalue ce te a -> typ_of_type (typeof a) = AST.Tptr ->
  Cshmgencomplete.wt_lvalue ce te (Ederef' a ty) Full /\ typeof (Ederef' a ty) = ty.
Proof.
  intros a ty WT PTR. unfold Ederef'. destruct a; try (split; [constructor; auto | reflexivity]).
  destruct (type_eq ty (typeof a)).
- subst ty. inv WT. split; auto.
- split; [constructor; auto | reflexivity].
Qed.

Lemma Eaddrof'_wt:
  forall a ty,
  Cshmgencomplete.wt_lvalue ce te a Full -> typ_of_type ty = AST.Tptr ->
  Cshmgencomplete.wt_rvalue ce te (Eaddrof' a ty) /\ typeof (Eaddrof' a ty) = ty.
Proof.
  intros a ty WT PTR. unfold Eaddrof'. destruct a; try (split; [constructor; auto | reflexivity]).
  destruct (type_eq ty (typeof a)).
- subst ty. inv WT. split; auto.
- split; [constructor; auto | reflexivity].
Qed.

(** A sequence of well-typed statements is well typed. *)

Lemma makeseq_rec_wt:
  forall rt sl s,
  Cshmgencomplete.wt_stmt ce te rt s -> Forall (Cshmgencomplete.wt_stmt ce te rt) sl ->
  Cshmgencomplete.wt_stmt ce te rt (makeseq_rec s sl).
Proof.
  intros rt sl. induction sl; simpl; intros.
- auto.
- inv H0. apply IHsl; auto. constructor; auto.
Qed.

Lemma makeseq_wt:
  forall rt sl, Forall (Cshmgencomplete.wt_stmt ce te rt) sl ->
  Cshmgencomplete.wt_stmt ce te rt (makeseq sl).
Proof.
  intros. apply makeseq_rec_wt; auto. constructor.
Qed.

(** A conditional statement built by [makeif] is well typed. *)

Lemma makeif_wt:
  forall rt a s1 s2,
  Cshmgencomplete.wt_rvalue ce te a -> Ctyping.wt_bool (typeof a) ->
  Cshmgencomplete.wt_stmt ce te rt s1 -> Cshmgencomplete.wt_stmt ce te rt s2 ->
  Cshmgencomplete.wt_stmt ce te rt (makeif a s1 s2).
Proof.
  intros. unfold makeif.
  destruct (eval_simpl_expr a) as [v | ];
  [ destruct (bool_val v (typeof a) Mem.empty) as [b | ]; [ destruct b | ] | ];
  auto; constructor; auto.
Qed.

End CLIGHT_TYPING.
