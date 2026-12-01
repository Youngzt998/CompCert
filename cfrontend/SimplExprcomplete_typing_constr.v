(** Completeness of the pass [SimplExpr]: the statements and the
  expressions that the pass builds for one node are well typed.

  The typing of the translation of a function assigns to every
  temporary the machine type of its declaration.  This file fixes such
  an assignment [te] and proves, for each construction of the pass,
  that its result is well typed in the sense of [Cshmgencomplete]:

  - the temporary that [gensym] or [temp_for_sd] returns has the
    machine type that the pass asked for ([gensym_te],
    [temp_for_sd_te]);
  - the assignments to the temporaries of a destination ([do_set_wt],
    [finish_wt]), under the invariant [sd_wt] on the destination;
  - the read of an l-value into a temporary ([make_set_wt],
    [transl_valof_wt]) and the assignment to an l-value
    ([make_assign_wt]), with their volatile forms;
  - the statements and the value of an assignment and of an increment
    whose value is used ([assign_val_wt], [postincr_val_wt]), and the
    assignment of an increment whose value is not used
    ([incrdecr_assign_wt]);
  - the arguments of a call or of a builtin function
    ([wt_arguments_args]). *)

Require Import Coqlib Maps Integers Floats Values AST Memory Errors.
Require Import Ctypes Cop Csyntax Clight.
Require Import SimplExpr SimplExprspec.
Require Import Completeness Cshmgencomplete SimplExprcomplete SimplLocalscomplete.
Require Ctyping.
Require Import SimplExprcomplete_temps SimplExprcomplete_support SimplExprcomplete_types.

(** * Types *)

(** A volatile type is accessed by value. *)

Lemma type_is_volatile_by_value:
  forall ty, type_is_volatile ty = true -> exists chunk, access_mode ty = By_value chunk.
Proof.
  unfold type_is_volatile; intros ty H.
  destruct (access_mode ty); try discriminate. eauto.
Qed.

Lemma by_value_not_void:
  forall ty chunk, access_mode ty = By_value chunk -> ty <> Tvoid.
Proof.
  intros ty chunk H E; subst ty; discriminate.
Qed.

(** The operand of a dereference has the machine type of a pointer. *)

Lemma type_deref_ptr:
  forall ty ty', Ctyping.type_deref ty = OK ty' ->
  typ_of_type ty = AST.Tptr /\ ty <> Tvoid.
Proof.
  intros ty ty' H; destruct ty; simpl in H; try discriminate; split; auto; discriminate.
Qed.

(** A struct or a union is not [void]. *)

Lemma composite_not_void:
  forall ty id a, ty = Tstruct id a \/ ty = Tunion id a -> ty <> Tvoid.
Proof.
  intros ty id a [E | E]; subst ty; discriminate.
Qed.

(** The machine type of the type annotation of a constant. *)

Lemma wt_val_int_typ:
  forall n ty, Ctyping.wt_val (Vint n) ty -> typ_of_type ty = AST.Tint.
Proof.
  intros n ty H; inv H; auto. discriminate.
Qed.

Lemma wt_val_long_typ:
  forall n ty, Ctyping.wt_val (Vlong n) ty -> ty <> Tvoid -> typ_of_type ty = AST.Tlong.
Proof.
  intros n ty H NV; inv H; auto. congruence.
Qed.

Lemma wt_val_float_typ:
  forall n ty, Ctyping.wt_val (Vfloat n) ty -> ty <> Tvoid -> typ_of_type ty = AST.Tfloat.
Proof.
  intros n ty H NV; inv H; auto. congruence.
Qed.

Lemma wt_val_single_typ:
  forall n ty, Ctyping.wt_val (Vsingle n) ty -> ty <> Tvoid -> typ_of_type ty = AST.Tsingle.
Proof.
  intros n ty H NV; inv H; auto. congruence.
Qed.

(** [assignable ce ty]: [Cshmgen] translates an assignment to an l-value
  of type [ty] that is no bit-field. *)

Definition assignable (ce: composite_env) (ty: type) : Prop :=
  match access_mode ty with
  | By_value _ => True
  | By_copy => complete_type ce ty = true
  | By_reference | By_nothing => False
  end.

(** The target of a conversion is assignable when it is complete. *)

Lemma assignable_cast_complete:
  forall ce tfrom ty,
  Ctyping.wt_cast tfrom ty -> complete_type ce ty = true -> assignable ce ty.
Proof.
  intros ce tfrom ty WC CT. apply wt_cast_target in WC. unfold assignable.
  destruct ty as [ | sz sg a | sg a | fs a | t a | t n a | tl tr cc | id a | id a ];
  simpl in *; auto; try contradiction; try discriminate.
  destruct sz; destruct sg; exact I.
  destruct fs; exact I.
Qed.

(** No binary operator applies to a first operand of struct or union
  type. *)

Lemma type_binop_not_composite:
  forall op ty1 ty2 ty,
  Ctyping.type_binop op ty1 ty2 = OK ty ->
  match ty1 with Tstruct _ _ | Tunion _ _ => False | _ => True end.
Proof.
  intros op ty1 ty2 ty H.
  destruct ty1 as [ | sz1 sg1 a1 | sg1 a1 | fs1 a1 | t1 a1 | t1 n1 a1 | tl1 tr1 cc1 | id1 a1 | id1 a1 ];
  auto;
  destruct op;
  destruct ty2 as [ | sz sg a | sg a | fs a | t' a | t' n a | tl tr cc | id a | id a ];
  try destruct sz; try destruct fs; try destruct sg; vm_compute in H; discriminate.
Qed.

(** The first operand of a binary operator is assignable when it is
  the target of a conversion. *)

Lemma assignable_binop:
  forall ce op ty1 ty2 ty tfrom,
  Ctyping.type_binop op ty1 ty2 = OK ty -> Ctyping.wt_cast tfrom ty1 -> assignable ce ty1.
Proof.
  intros ce op ty1 ty2 ty tfrom TB WC.
  pose proof (proj1 (type_binop_not_void _ _ _ _ TB)) as NV.
  apply type_binop_not_composite in TB. apply wt_cast_target in WC.
  unfold assignable.
  destruct ty1 as [ | sz sg a | sg a | fs a | t a | t n a | tl tr cc | id a | id a ];
  simpl in *; auto; try contradiction; try congruence.
  destruct sz; destruct sg; exact I.
  destruct fs; exact I.
Qed.

(** [bf_type bf ty]: a bit-field of designator [bf] has the integer
  type [ty]. *)

Definition bf_type (bf: bitfield) (ty: type) : Prop :=
  match bf with
  | Full => True
  | Bits sz _ _ _ => exists sg a, ty = Tint sz sg a
  end.

Lemma bf_type_typ:
  forall bf ty, bf_type bf ty -> bf = Full \/ typ_of_type ty = AST.Tint.
Proof.
  intros bf ty H; destruct bf; auto. destruct H as (sg' & a' & E); subst ty; auto.
Qed.

(** The operators of [make_normalize] on a bit-field. *)

Remark type_binop_and_int:
  forall sz sg a,
  exists ty, Ctyping.type_binop Oand (Tint sz sg a) type_int32s = OK ty
          /\ typ_of_type ty = AST.Tint.
Proof.
  intros; destruct sz; destruct sg; (eexists; split; [ reflexivity | reflexivity ]).
Qed.

Remark type_binop_shl_int:
  forall sz sg a,
  exists ty, Ctyping.type_binop Oshl (Tint sz sg a) type_int32s = OK ty
          /\ typ_of_type ty = AST.Tint.
Proof.
  intros; destruct sz; destruct sg; (eexists; split; [ reflexivity | reflexivity ]).
Qed.

Section CONSTR.

Variable ce: composite_env.
Variable te: ident -> AST.typ.
Variable rt: type.

(** * The temporaries *)

(** [te_agrees g]: [te] gives to every temporary that the generator
  [g] has declared the machine type of its declaration. *)

Definition te_agrees (g: generator) : Prop :=
  forall t ty, In (t, ty) (gen_trail g) -> te t = typ_of_type ty.

Lemma te_agrees_steps:
  forall g1 g2, gen_steps g1 g2 -> te_agrees g2 -> te_agrees g1.
Proof.
  intros g1 g2 ST AG t ty IN. apply AG. eapply gen_steps_trail_incl; eauto.
Qed.

Lemma gensym_te:
  forall ty g t g' I,
  gensym ty g = Res t g' I -> te_agrees g' -> te t = typ_of_type ty.
Proof.
  unfold gensym; intros ty g t g' I H AG. inv H. apply AG. simpl; auto.
Qed.

(** * Destinations *)

(** [sd_wt tyr sd]: the destination [sd] receives a value of type
  [tyr].  At every level, the value converts to the type of the
  conversion, which is not [void] and has the machine type of the
  temporary, and the next level receives the temporary. *)

Fixpoint sd_wt (tyr: type) (sd: set_destination) : Prop :=
  match sd with
  | SDbase tycast ty tmp =>
      Ctyping.wt_cast tyr tycast /\ tycast <> Tvoid
      /\ typ_of_type tycast = typ_of_type ty /\ te tmp = typ_of_type ty
  | SDcons tycast ty tmp sd' =>
      Ctyping.wt_cast tyr tycast /\ tycast <> Tvoid
      /\ typ_of_type tycast = typ_of_type ty /\ te tmp = typ_of_type ty
      /\ sd_wt ty sd'
  end.

Lemma sd_wt_head:
  forall tyr sd, sd_wt tyr sd -> te (sd_temp sd) = typ_of_type (sd_head_type sd).
Proof.
  intros tyr sd H; destruct sd; simpl in *; tauto.
Qed.

(** The temporary that [temp_for_sd] returns has the machine type
  asked for. *)

Lemma temp_for_sd_te:
  forall ty sd g t g' I tyr,
  temp_for_sd ty sd g = Res t g' I -> te_agrees g' -> sd_wt tyr sd ->
  te t = typ_of_type ty.
Proof.
  unfold temp_for_sd; intros ty sd g t g' I tyr H AG SD.
  destruct (type_eq ty (sd_head_type sd)).
- subst ty. monInv H. eapply sd_wt_head; eauto.
- eapply gensym_te; eauto.
Qed.

(** The assignments to the temporaries of a destination. *)

Lemma do_set_wt:
  forall sd a,
  Cshmgencomplete.wt_rvalue ce te a -> sd_wt (typeof a) sd ->
  Forall (Cshmgencomplete.wt_stmt ce te rt) (do_set sd a).
Proof.
  induction sd; simpl; intros a WT SD.
- destruct SD as (A & B & C & D).
  constructor; [ | constructor ].
  constructor.
  + constructor; auto. intros; contradiction.
  + simpl. congruence.
- destruct SD as (A & B & C & D & E).
  constructor.
  + constructor.
    * constructor; auto. intros; contradiction.
    * simpl. congruence.
  + apply IHsd.
    * constructor; auto.
    * simpl; auto.
Qed.

(** The statements and the expression that [finish] returns. *)

Lemma finish_wt:
  forall dst sl a sl' a',
  finish dst sl a = (sl', a') ->
  Forall (Cshmgencomplete.wt_stmt ce te rt) sl ->
  (dst <> For_effects -> Cshmgencomplete.wt_rvalue ce te a) ->
  (forall sd, dst = For_set sd -> sd_wt (typeof a) sd) ->
  Forall (Cshmgencomplete.wt_stmt ce te rt) sl'
  /\ (dst = For_val -> Cshmgencomplete.wt_rvalue ce te a').
Proof.
  intros dst sl a sl' a' F WS WA SD. destruct dst; simpl in F; inv F.
- split; auto. intros _; apply WA; discriminate.
- split; auto. intros; discriminate.
- split; [ | intros; discriminate ].
  apply Forall_app; split; auto.
  apply do_set_wt; auto. apply WA; discriminate.
Qed.

(** The assignment of a converted value and of a constant to a
  temporary. *)

Lemma set_cast_wt:
  forall t a ty,
  Cshmgencomplete.wt_rvalue ce te a -> Ctyping.wt_cast (typeof a) ty -> ty <> Tvoid ->
  te t = typ_of_type ty ->
  Cshmgencomplete.wt_stmt ce te rt (Sset t (Ecast a ty)).
Proof.
  intros t a ty WT WC NV TE. constructor.
- constructor; auto. intros; contradiction.
- exact TE.
Qed.

Lemma set_const_wt:
  forall t n ty,
  typ_of_type ty = AST.Tint -> te t = typ_of_type ty ->
  Cshmgencomplete.wt_stmt ce te rt (Sset t (Econst_int n ty)).
Proof.
  intros t n ty TY TE. constructor.
- constructor; auto.
- exact TE.
Qed.

(** * Reads and assignments *)

(** The statement that reads the l-value [a] into the temporary [t]. *)

Lemma make_set_wt:
  forall bf t a,
  Cshmgencomplete.wt_lvalue ce te a bf -> typeof a <> Tvoid ->
  bf_type bf (typeof a) -> te t = typ_of_type (typeof a) ->
  Cshmgencomplete.wt_stmt ce te rt (make_set bf t a).
Proof.
  intros bf t a WL NV BT TE. unfold make_set.
  destruct (chunk_for_volatile_type (typeof a) bf) as [chunk | ] eqn:C.
- apply chunk_for_volatile_type_inv in C. destruct C as (E & AM & VOL). subst bf.
  apply Cshmgencomplete.wt_Sbuiltin.
  + simpl. split; [ | split; [ | split ] ].
    * constructor; auto.
    * unfold Ctyping.wt_cast; simpl; congruence.
    * discriminate.
    * constructor.
  + reflexivity.
  + reflexivity.
  + intros id E; inv E. rewrite TE.
    symmetry. exact (proj2 (by_value_chunk_typ _ _ AM)).
- constructor; auto.
  eapply wt_lvalue_rvalue; eauto. apply bf_type_typ; auto.
Qed.

(** The statement that assigns the value of [a2] to the l-value [a1]. *)

Lemma make_assign_wt:
  forall bf a1 a2,
  Cshmgencomplete.wt_lvalue ce te a1 bf -> Cshmgencomplete.wt_rvalue ce te a2 ->
  Ctyping.wt_cast (typeof a2) (typeof a1) ->
  bf_type bf (typeof a1) -> assignable ce (typeof a1) ->
  Cshmgencomplete.wt_stmt ce te rt (make_assign bf a1 a2).
Proof.
  intros bf a1 a2 WL WR WC BT AS. unfold make_assign.
  destruct (chunk_for_volatile_type (typeof a1) bf) as [chunk | ] eqn:C.
- apply chunk_for_volatile_type_inv in C. destruct C as (E & AM & VOL). subst bf.
  apply Cshmgencomplete.wt_Sbuiltin.
  + simpl. split; [ | split; [ | split; [ | split; [ | split; [ | split ] ] ] ] ].
    * constructor; auto.
    * unfold Ctyping.wt_cast; simpl; congruence.
    * discriminate.
    * auto.
    * auto.
    * intros E. elim (by_value_not_void _ _ AM E).
    * constructor.
  + reflexivity.
  + simpl. unfold proj_sig_args; simpl.
    rewrite (proj2 (by_value_chunk_typ _ _ AM)). reflexivity.
  + intros; discriminate.
- econstructor; eauto.
  destruct bf.
  + exact AS.
  + destruct BT as (sg' & a' & E). rewrite E. split; auto. discriminate.
Qed.

(** The value of an assignment to a bit-field. *)

Lemma make_assign_value_wt:
  forall bf a,
  Cshmgencomplete.wt_rvalue ce te a -> bf_type bf (typeof a) ->
  Cshmgencomplete.wt_rvalue ce te (make_assign_value bf a).
Proof.
  intros bf a WT BT. destruct bf as [ | sz sg pos width ]; simpl; auto.
  destruct BT as (sg' & a' & E).
  assert (K: forall n, Cshmgencomplete.wt_rvalue ce te (Econst_int n type_int32s))
    by (intros; constructor; reflexivity).
  unfold make_normalize.
  destruct (intsize_eq sz IBool || signedness_eq sg Unsigned).
- destruct (type_binop_and_int sz sg' a') as (ty & TB & TY).
  eapply Cshmgencomplete.wt_Ebinop with (ty' := ty); auto.
  + rewrite E; exact TB.
  + rewrite E; exact TY.
  + exact I.
- destruct (type_binop_shl_int sz sg' a') as (ty & TB & TY).
  eapply Cshmgencomplete.wt_Ebinop with (ty' := type_int32s); auto.
  + eapply Cshmgencomplete.wt_Ebinop with (ty' := ty); auto.
    * rewrite E; exact TB.
    * exact I.
  + rewrite E; reflexivity.
  + exact I.
Qed.

(** An increment or a decrement. *)

Lemma transl_incrdecr_wt:
  forall id a ty1 ty,
  Cshmgencomplete.wt_rvalue ce te a -> typeof a = ty1 ->
  Ctyping.type_binop (match id with Incr => Oadd | Decr => Osub end)
                     ty1 (Tint I32 Signed noattr) = OK ty ->
  pointee_complete ce (match id with Incr => Oadd | Decr => Osub end)
                   ty1 (Tint I32 Signed noattr) ->
  Cshmgencomplete.wt_rvalue ce te (transl_incrdecr id a ty1)
  /\ typeof (transl_incrdecr id a ty1) = incrdecr_type ty1.
Proof.
  intros id a ty1 ty WT TY TB PC.
  assert (K: Cshmgencomplete.wt_rvalue ce te (Econst_int Int.one type_int32s))
    by (constructor; reflexivity).
  destruct id; simpl; split; auto.
- eapply Cshmgencomplete.wt_Ebinop with (ty' := ty); auto.
  + rewrite TY; exact TB.
  + apply incrdecr_type_typ with (op := Oadd); [ left; reflexivity | exact TB ].
  + rewrite TY; exact PC.
- eapply Cshmgencomplete.wt_Ebinop with (ty' := ty); auto.
  + rewrite TY; exact TB.
  + apply incrdecr_type_typ with (op := Osub); [ right; reflexivity | exact TB ].
  + rewrite TY; exact PC.
Qed.

(** The statements and the value of an assignment whose value is
  used: the value [a2] is converted to the type [ty1] of the l-value
  [a1] and put in the temporary [t], which is assigned to [a1]. *)

Lemma assign_val_wt:
  forall bf a1 a2 t ty1,
  Cshmgencomplete.wt_lvalue ce te a1 bf -> typeof a1 = ty1 ->
  bf_type bf ty1 -> assignable ce ty1 -> ty1 <> Tvoid ->
  Cshmgencomplete.wt_rvalue ce te a2 -> Ctyping.wt_cast (typeof a2) ty1 ->
  te t = typ_of_type ty1 ->
  Cshmgencomplete.wt_stmt ce te rt (Sset t (Ecast a2 ty1))
  /\ Cshmgencomplete.wt_stmt ce te rt (make_assign bf a1 (Etempvar t ty1))
  /\ Cshmgencomplete.wt_rvalue ce te (make_assign_value bf (Etempvar t ty1)).
Proof.
  intros bf a1 a2 t ty1 WL TY BT AS NV WR WC TE. subst ty1.
  assert (WT: Cshmgencomplete.wt_rvalue ce te (Etempvar t (typeof a1)))
    by (constructor; auto).
  split; [ | split ].
- apply set_cast_wt; auto.
- apply make_assign_wt; auto. simpl. eapply Ctyping.wt_cast_self; eauto.
- apply make_assign_value_wt; auto.
Qed.

(** The assignment of an incremented or decremented value [a2] to the
  l-value [a1]. *)

Lemma incrdecr_assign_wt:
  forall bf a1 a2 id ty1 ty,
  Cshmgencomplete.wt_lvalue ce te a1 bf -> typeof a1 = ty1 ->
  bf_type bf ty1 -> assignable ce ty1 ->
  Cshmgencomplete.wt_rvalue ce te a2 -> typeof a2 = ty1 ->
  Ctyping.type_binop (match id with Incr => Oadd | Decr => Osub end)
                     ty1 (Tint I32 Signed noattr) = OK ty ->
  pointee_complete ce (match id with Incr => Oadd | Decr => Osub end)
                   ty1 (Tint I32 Signed noattr) ->
  Ctyping.wt_cast (incrdecr_type ty1) ty1 ->
  Cshmgencomplete.wt_stmt ce te rt (make_assign bf a1 (transl_incrdecr id a2 ty1)).
Proof.
  intros bf a1 a2 id ty1 ty WL TY BT AS WR TY2 TB PC WC.
  destruct (transl_incrdecr_wt id a2 ty1 ty WR TY2 TB PC) as [A B].
  apply make_assign_wt; auto.
- rewrite B, TY. exact WC.
- rewrite TY; exact BT.
- rewrite TY; exact AS.
Qed.

(** The statements and the value of an increment or decrement whose
  value is used. *)

Lemma postincr_val_wt:
  forall bf a1 t id ty1 ty,
  Cshmgencomplete.wt_lvalue ce te a1 bf -> typeof a1 = ty1 ->
  bf_type bf ty1 -> assignable ce ty1 -> ty1 <> Tvoid ->
  te t = typ_of_type ty1 ->
  Ctyping.type_binop (match id with Incr => Oadd | Decr => Osub end)
                     ty1 (Tint I32 Signed noattr) = OK ty ->
  pointee_complete ce (match id with Incr => Oadd | Decr => Osub end)
                   ty1 (Tint I32 Signed noattr) ->
  Ctyping.wt_cast (incrdecr_type ty1) ty1 ->
  Cshmgencomplete.wt_stmt ce te rt (make_set bf t a1)
  /\ Cshmgencomplete.wt_stmt ce te rt
        (make_assign bf a1 (transl_incrdecr id (Etempvar t ty1) ty1))
  /\ Cshmgencomplete.wt_rvalue ce te (Etempvar t ty1).
Proof.
  intros bf a1 t id ty1 ty WL TY BT AS NV TE TB PC WC.
  assert (WT: Cshmgencomplete.wt_rvalue ce te (Etempvar t ty1))
    by (constructor; auto).
  split; [ | split ]; auto.
- apply make_set_wt; auto; rewrite TY; auto.
- eapply incrdecr_assign_wt; eauto.
Qed.

(** The read of an l-value.  The expression that [transl_valof]
  returns is an r-value when the type of the l-value is not [void]. *)

Lemma transl_valof_wt:
  forall ty a g sl b g' I bf,
  transl_valof ce ty a g = Res (sl, b) g' I -> te_agrees g' ->
  Cshmgencomplete.wt_lvalue ce te a bf -> typeof a = ty -> bf_type bf ty ->
  Forall (Cshmgencomplete.wt_stmt ce te rt) sl
  /\ typeof b = ty
  /\ (ty <> Tvoid -> Cshmgencomplete.wt_rvalue ce te b).
Proof.
  unfold transl_valof; intros ty a g sl b g' I bf TR AG WL TY BT. subst ty.
  destruct (type_is_volatile (typeof a)) eqn:VOL.
- monInv TR.
  destruct (type_is_volatile_by_value _ VOL) as (chunk & AM).
  assert (NV: typeof a <> Tvoid) by (eapply by_value_not_void; eauto).
  assert (TE: te x = typ_of_type (typeof a)).
  { eapply gensym_te; eauto. eapply te_agrees_steps; [ | eauto ].
    eapply is_bitfield_access_steps; eauto. }
  assert (x0 = bf).
  { eapply wt_lvalue_bitfield_unique; eauto.
    eapply is_bitfield_access_meets_spec; eauto. }
  subst x0.
  split; [ | split ].
  + constructor; [ | constructor ].
    apply make_set_wt; auto.
  + reflexivity.
  + intros _. constructor; auto.
- monInv TR. split; [ constructor | split; auto ].
  intros NV. eapply wt_lvalue_rvalue; eauto.
  apply bf_type_typ; auto.
Qed.

(** * Arguments *)

(** The types of the expressions of a list. *)

Fixpoint exprlist_types (rl: Csyntax.exprlist) : list type :=
  match rl with
  | Csyntax.Enil => nil
  | Csyntax.Econs r rl' => Csyntax.typeof r :: exprlist_types rl'
  end.

Lemma exprlist_types_length:
  forall rl, length (exprlist_types rl) = exprlist_length rl.
Proof.
  induction rl; simpl; congruence.
Qed.

(** The arguments of a call or of a builtin function: well-typed
  expressions [al] that have the types of the arguments [rl] are
  arguments for the parameter types [tyl] when [rl] is. *)

Lemma wt_arguments_args:
  forall rl tyl, Ctyping.wt_arguments rl tyl ->
  forall al,
  Forall (Cshmgencomplete.wt_rvalue ce te) al ->
  map typeof al = exprlist_types rl ->
  ~ In Tvoid tyl ->
  Cshmgencomplete.wt_args ce te al tyl.
Proof.
  induction 1; intros al0 WT TY NV.
- destruct al0; simpl in TY; try discriminate. simpl. constructor.
- destruct al0 as [ | a0 al0 ]; simpl in TY; inv TY. inv WT.
  simpl. split; [ auto | split; [ | split ] ].
  + congruence.
  + intros E; subst ty. elim NV; simpl; auto.
  + apply IHwt_arguments; auto. intros IN; elim NV; simpl; auto.
- destruct al0; simpl; auto.
Qed.

(** The arguments of a builtin function with as many parameter types,
  none of which is [void], are not of type [void]. *)

Lemma wt_arguments_not_void:
  forall rl tyl, Ctyping.wt_arguments rl tyl ->
  exprlist_length rl = length tyl -> ~ In Tvoid tyl ->
  exprlist_all (fun r => Csyntax.typeof r <> Tvoid) rl.
Proof.
  induction 1; simpl; intros LEN NV.
- exact I.
- split.
  + intros E. rewrite E in H. apply wt_cast_from_void in H. subst ty. elim NV; auto.
  + apply IHwt_arguments. congruence. intros IN; elim NV; auto.
- discriminate.
Qed.

End CONSTR.
