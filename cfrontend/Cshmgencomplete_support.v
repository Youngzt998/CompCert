(** Completeness of the pass [Cshmgen]: shared definitions and lemmas.

  This file holds what the proofs of the clauses of
  [Cshmgencomplete.transf_program_complete] share:
  - the values of the architecture constants on x86-64;
  - facts about the Cminor types and the memory chunks of the Clight
    types, about casts, and about bit-field designators;
  - the typing of the code that [make_cast] builds;
  - the shape of the results of the functions of the pass, with a
    specification of [transl_statement] as a relation;
  - induction principles for the statements of Clight and for the
    typing judgments of [Cshmgencomplete]. *)

Require Import Coqlib Errors Maps Integers Floats.
Require Import AST Linking Builtins.
Require Import Ctypes Cop Clight Cminor Csharpminor.
Require Import Cshmgen.
Require Ctyping Cminortyping.
Require Import Completeness.
Require Asmgencomplete.
Require Import Cshmgencomplete Cminorgencomplete.

Local Open Scope error_monad_scope.

(** * The architecture constants *)

(** [Archi.ptr64] is opaque: [simpl] does not reduce a test on it, and
  the lemmas below are used to rewrite it. *)

Lemma ptr64_true: Archi.ptr64 = true.
Proof. reflexivity. Qed.

Lemma big_endian_false: Archi.big_endian = false.
Proof. reflexivity. Qed.

Lemma Tptr_Tlong: Tptr = AST.Tlong.
Proof. unfold Tptr; rewrite ptr64_true; auto. Qed.

Lemma Mptr_Mint64: Mptr = Mint64.
Proof. unfold Mptr; rewrite ptr64_true; auto. Qed.

(** * Cminor types of the Clight types *)

Lemma proj_argtype: forall ty, proj_xtype (argtype_of_type ty) = typ_of_type ty.
Proof.
  destruct ty; simpl; auto; try (destruct i; destruct s; auto); destruct f; auto.
Qed.

Lemma proj_rettype:
  forall ty, rettype_of_type ty <> Xvoid -> proj_xtype (rettype_of_type ty) = typ_of_type ty.
Proof.
  destruct ty; simpl; intros; try congruence; try (destruct i; destruct s; auto); destruct f; auto.
Qed.

(** The conversion [typeconv] keeps the Cminor type. *)

Lemma typeconv_typ: forall ty, typ_of_type (typeconv ty) = typ_of_type ty.
Proof.
  destruct ty; simpl; auto; destruct i; auto.
Qed.

Lemma typeconv_pointer_typ:
  forall ty t a, typeconv ty = Tpointer t a -> typ_of_type ty = AST.Tptr.
Proof. intros. rewrite <- typeconv_typ, H. auto. Qed.

Lemma typeconv_int_typ:
  forall ty sz si a, typeconv ty = Tint sz si a -> typ_of_type ty = AST.Tint.
Proof. intros. rewrite <- typeconv_typ, H. auto. Qed.

Lemma typeconv_long_typ:
  forall ty si a, typeconv ty = Tlong si a -> typ_of_type ty = AST.Tlong.
Proof. intros. rewrite <- typeconv_typ, H. auto. Qed.

Lemma typeconv_float_typ:
  forall ty a, typeconv ty = Tfloat F64 a -> typ_of_type ty = AST.Tfloat.
Proof. intros. rewrite <- typeconv_typ, H. auto. Qed.

Lemma typeconv_single_typ:
  forall ty a, typeconv ty = Tfloat F32 a -> typ_of_type ty = AST.Tsingle.
Proof. intros. rewrite <- typeconv_typ, H. auto. Qed.

(** * Access modes and memory chunks *)

Lemma access_mode_chunk: forall ty chunk,
  access_mode ty = By_value chunk ->
  type_of_chunk chunk = typ_of_type ty /\ Asmgencomplete.wf_chunk chunk.
Proof.
  unfold Asmgencomplete.wf_chunk; destruct ty; simpl; intros; try discriminate;
  try (destruct i; destruct s); try destruct f; inv H; simpl;
  try (rewrite Mptr_Mint64; simpl; rewrite Tptr_Tlong);
  split; auto; split; congruence.
Qed.

Lemma chunk_for_carrier_ok: forall sz,
  type_of_chunk (chunk_for_carrier sz) = AST.Tint /\ Asmgencomplete.wf_chunk (chunk_for_carrier sz).
Proof.
  unfold Asmgencomplete.wf_chunk; destruct sz; simpl; split; auto; split; congruence.
Qed.

Lemma access_mode_nothing: forall ty, access_mode ty = By_nothing <-> ty = Tvoid.
Proof.
  intros; split; intros.
  - destruct ty; simpl in H; auto; try discriminate.
    destruct i; destruct s; discriminate. destruct f; discriminate.
  - subst ty; auto.
Qed.

Lemma access_mode_address_typ:
  forall ty, access_mode ty = By_reference \/ access_mode ty = By_copy ->
  typ_of_type ty = AST.Tptr.
Proof.
  destruct ty; simpl; intros [E | E]; auto; try discriminate;
  try (destruct i; destruct s; discriminate); destruct f; discriminate.
Qed.

(** * Casts *)

(** The cast of an argument beyond the parameter list always succeeds. *)

Lemma default_arg_cast: forall ty, Ctyping.wt_cast ty (default_argument_conversion ty).
Proof.
  unfold Ctyping.wt_cast; destruct ty; simpl; try (destruct i); try (destruct f); simpl;
  try rewrite ptr64_true; congruence.
Qed.

Lemma default_arg_void:
  forall ty, default_argument_conversion ty = Tvoid -> typ_of_type ty = AST.Tint.
Proof.
  destruct ty; simpl; intros; auto; discriminate.
Qed.

(** The casts that [make_binarith] and [make_binarith_int] insert
  succeed outside [bin_default]. *)

Lemma binarith_cast: forall ty1 ty2,
  classify_binarith ty1 ty2 <> bin_default ->
  Ctyping.wt_cast ty1 (binarith_type (classify_binarith ty1 ty2))
  /\ Ctyping.wt_cast ty2 (binarith_type (classify_binarith ty1 ty2)).
Proof.
  unfold Ctyping.wt_cast; intros.
  destruct ty1; destruct ty2; simpl in *; try congruence;
  try (destruct i); try (destruct s); try (destruct i0); try (destruct s0);
  try destruct f; try destruct f0; simpl; try rewrite ptr64_true; split; congruence.
Qed.

(** * Bit-field designators *)

(** A bit-field designator that [field_designator] returns lies inside
  its carrier: the range tests of [make_extract_bitfield] and
  [make_store_bitfield] succeed on it. *)

Lemma layout_field_bits_range: forall ce pos m ofs sz sg p w,
  layout_field ce pos m = OK (ofs, Bits sz sg p w) ->
  0 <= p /\ 0 < w /\ p + w <= bitsize_carrier sz.
Proof.
  unfold layout_field; intros. destruct m; try discriminate.
  destruct (zle width 0); try discriminate.
  destruct (zlt (bitsize_intsize sz0) width); try discriminate.
  assert (S: bitalignof_intsize sz0 > 0) by (destruct sz0; simpl; lia).
  assert (C: bitsize_intsize sz0 <= bitsize_carrier sz0) by (destruct sz0; simpl; lia).
  assert (E: bitalignof_intsize sz0 = bitsize_carrier sz0) by (destruct sz0; auto).
  generalize (floor_interval pos (bitalignof_intsize sz0) S); intros [A B].
  destruct (zle (pos + width) (floor pos (bitalignof_intsize sz0) + bitalignof_intsize sz0)); inv H; lia.
Qed.

Lemma field_offset_rec_bits_range: forall ce i ms pos ofs sz sg p w,
  field_offset_rec ce i ms pos = OK (ofs, Bits sz sg p w) ->
  0 <= p /\ 0 < w /\ p + w <= bitsize_carrier sz.
Proof.
  induction ms; simpl; intros; try discriminate.
  destruct (ident_eq i (name_member a)). eapply layout_field_bits_range; eauto. eauto.
Qed.

Lemma union_field_offset_bits_range: forall ce i ms ofs sz sg p w,
  union_field_offset ce i ms = OK (ofs, Bits sz sg p w) ->
  0 <= p /\ 0 < w /\ p + w <= bitsize_carrier sz.
Proof.
  induction ms; simpl; intros; try discriminate.
  destruct (ident_eq i (name_member a)). eapply layout_field_bits_range; eauto. eauto.
Qed.

Lemma field_designator_bits_range: forall ce ty i ofs sz sg p w,
  field_designator ce ty i = OK (ofs, Bits sz sg p w) ->
  0 <= p /\ 0 < w /\ p + w <= bitsize_carrier sz.
Proof.
  unfold field_designator; intros.
  destruct ty; try discriminate; destruct (ce!i0) as [co|]; try discriminate.
- eapply field_offset_rec_bits_range; eauto.
- eapply union_field_offset_bits_range; eauto.
Qed.

Lemma bits_range_test: forall sz p w,
  0 <= p /\ 0 < w /\ p + w <= bitsize_carrier sz ->
  zle 0 p && zlt 0 w && zle (p + w) (bitsize_carrier sz) = true.
Proof.
  intros sz p w (A & B & C).
  destruct (zle 0 p); try lia. destruct (zlt 0 w); try lia.
  destruct (zle (p + w) (bitsize_carrier sz)); try lia. auto.
Qed.

(** * Typing of the code that [make_cast] builds *)

Lemma make_cmpu_ne_zero_wt: forall te e,
  wt_expr te e AST.Tint -> wt_expr te (make_cmpu_ne_zero e) AST.Tint.
Proof.
  intros. unfold make_cmpu_ne_zero.
  destruct e; try (eapply wt_Ebinop; [reflexivity | eauto | apply wt_Econst]).
  destruct b; auto; (eapply wt_Ebinop; [reflexivity | eauto | apply wt_Econst]).
Qed.

Lemma make_cast_int_wt: forall te e sz si,
  wt_expr te e AST.Tint -> wt_expr te (make_cast_int e sz si) AST.Tint.
Proof.
  intros; unfold make_cast_int; destruct sz, si; auto using make_cmpu_ne_zero_wt;
  (eapply wt_Eunop; [reflexivity | auto]).
Qed.

(** [wt_ops] types an expression that the pass builds from typed
  subexpressions with operators, constants and conversions. *)

Ltac wt_ops :=
  unfold make_singleoffloat, make_floatofsingle, make_floatofint, make_singleofint,
         make_intoffloat, make_intofsingle, make_longofint, make_floatoflong,
         make_singleoflong, make_longoffloat, make_longofsingle,
         make_intconst, make_longconst, make_floatconst, make_singleconst in *;
  repeat match goal with s: signedness |- _ => destruct s end;
  repeat match goal with
  | |- _ => assumption
  | |- wt_expr _ (make_cast_int _ _ _) _ => apply make_cast_int_wt
  | |- wt_expr _ (make_cmpu_ne_zero _) _ => apply make_cmpu_ne_zero_wt
  | |- wt_expr _ (Eunop _ _) _ => eapply wt_Eunop; [reflexivity | ]
  | |- wt_expr _ (Ebinop _ _ _) _ => eapply wt_Ebinop; [reflexivity | | ]
  | |- wt_expr _ (Econst _) _ => apply wt_Econst
  end.

Lemma make_cast_wt: forall te from to e,
  Ctyping.wt_cast from to -> (to = Tvoid -> typ_of_type from = AST.Tint) ->
  wt_expr te e (typ_of_type from) ->
  exists e', make_cast from to e = OK e' /\ wt_expr te e' (typ_of_type to).
Proof.
  unfold Ctyping.wt_cast, make_cast; intros te from to e WT VOID TY.
  destruct to; destruct from; simpl in *; try rewrite ptr64_true in *; try rewrite Tptr_Tlong in *;
  repeat match goal with
  | [ H: context [match ?i with I8 => _ | _ => _ end] |- _ ] => destruct i
  | [ |- context [match ?i with I8 => _ | _ => _ end] ] => destruct i
  | [ H: context [intsize_eq ?a ?b] |- _ ] => destruct (intsize_eq a b)
  | [ |- context [intsize_eq ?a ?b] ] => destruct (intsize_eq a b)
  | [ H: context [match ?f with F32 => _ | F64 => _ end] |- _ ] => destruct f
  | [ |- context [match ?f with F32 => _ | F64 => _ end] ] => destruct f
  end; simpl in *; try congruence;
  (eexists; split; [reflexivity | ]);
  try (rewrite <- (VOID eq_refl); exact TY);
  wt_ops.
Qed.

(** * Shapes of the results of the pass *)

(** ** Field accesses *)

Lemma make_field_access_inv:
  forall ce ty i a a' bf,
  make_field_access ce ty i a = OK (a', bf) ->
  exists ofs,
     field_designator ce ty i = OK (ofs, bf)
  /\ a' = Ebinop Oaddl a (Econst (Olongconst (Int64.repr ofs))).
Proof.
  unfold make_field_access, field_designator; intros.
  rewrite ptr64_true in H.
  destruct ty; try discriminate; destruct (ce!i0) as [co|]; try discriminate;
  monadInv H; exists x; rewrite EQ; auto.
Qed.

Lemma make_field_access_ok:
  forall ce ty i a ofs bf,
  field_designator ce ty i = OK (ofs, bf) ->
  make_field_access ce ty i a = OK (Ebinop Oaddl a (Econst (Olongconst (Int64.repr ofs))), bf).
Proof.
  unfold make_field_access, field_designator; intros.
  rewrite ptr64_true.
  destruct ty; try discriminate; destruct (ce!i0) as [co|]; try discriminate;
  rewrite H; auto.
Qed.

(** ** Stores *)

(** The value that a store to a bit-field writes to the carrier. *)

Definition bitfield_store_value (sz: intsize) (pos width: Z) (addr val: expr) : expr :=
  let amount := first_bit sz pos width in
  let mask := Int.shl (Int.repr (two_p width - 1)) (Int.repr amount) in
  Ebinop Oor (Ebinop Oand (Ebinop Oshl val (make_intconst (Int.repr amount))) (make_intconst mask))
             (Ebinop Oand (Eload (chunk_for_carrier sz) addr) (make_intconst (Int.not mask))).

Lemma make_store_inv:
  forall ce addr ty bf rhs ts,
  make_store ce addr ty bf rhs = OK ts ->
     (exists chunk, bf = Full /\ access_mode ty = By_value chunk /\ ts = Sstore chunk addr rhs)
  \/ (bf = Full /\ access_mode ty = By_copy /\ complete_type ce ty = true
      /\ ts = Sbuiltin None (EF_memcpy (Ctypes.sizeof ce ty) (alignof_blockcopy ce ty))
                            (addr :: rhs :: nil))
  \/ (exists sz sg pos width,
        bf = Bits sz sg pos width
        /\ 0 <= pos /\ 0 < width /\ pos + width <= bitsize_carrier sz
        /\ ts = Sstore (chunk_for_carrier sz) addr (bitfield_store_value sz pos width addr rhs)).
Proof.
  unfold make_store; intros. destruct bf.
  - destruct (access_mode ty) eqn:AM; try discriminate.
    + inv H. left; exists m; auto.
    + unfold make_memcpy, sizeof in H. destruct (complete_type ce ty) eqn:C; try discriminate.
      inv H. right; left; auto.
  - unfold make_store_bitfield in H.
    destruct (zle 0 pos); try discriminate. destruct (zlt 0 width); try discriminate.
    destruct (zle (pos + width) (bitsize_carrier sz)); try discriminate.
    simpl in H. inv H. right; right. exists sz, sg, pos, width; auto.
Qed.

(** ** Calls *)

(** A property holds of the statement that [make_funcall] returns if
  it holds of its two forms, without and with the normalization of
  the result. *)

Lemma make_funcall_cases:
  forall (P: stmt -> Prop) x tres sg fn args,
  P (Scall x sg fn args) ->
  (forall id, x = Some id ->
     P (Sseq (Scall x sg fn args) (Sset id (make_normalization tres (Evar id))))) ->
  P (make_funcall x tres sg fn args).
Proof.
  intros. unfold make_funcall. destruct x; auto.
  destruct (Conventions1.return_value_needs_normalization (sig_res sg)); auto.
Qed.

(** The signature of a call whose arguments are as many as the
  parameters of the function type. *)

Lemma typlist_of_arglist_eq:
  forall al tyl, length al = length tyl ->
  typlist_of_arglist al tyl = map argtype_of_type tyl.
Proof.
  induction al; destruct tyl; simpl; intros; try discriminate; auto.
  f_equal. apply IHal. congruence.
Qed.

Lemma typlist_of_arglist_length:
  forall al tyl, length (typlist_of_arglist al tyl) = length al.
Proof.
  induction al; destruct tyl; simpl; auto.
Qed.

(** ** Functions *)

Lemma transl_function_inv:
  forall ce f tf, transl_function ce f = OK tf ->
     transl_statement ce (Clight.fn_return f) 1%nat 0%nat (Clight.fn_body f) = OK (fn_body tf)
  /\ mmap (transl_var ce) (Clight.fn_vars f) = OK (fn_vars tf)
  /\ fn_sig tf = signature_of_function f
  /\ fn_params tf = map fst (Clight.fn_params f)
  /\ fn_temps tf = map fst (Clight.fn_temps f).
Proof.
  unfold transl_function; intros.
  destruct (transl_statement ce (Clight.fn_return f) 1%nat 0%nat (Clight.fn_body f)) as [tbody|] eqn:B;
  simpl in H; try discriminate.
  destruct (mmap (transl_var ce) (Clight.fn_vars f)) as [tvars|] eqn:V; simpl in H; try discriminate.
  inv H; simpl; auto.
Qed.

(** The variables of a translated function. *)

Lemma transl_vars_ok:
  forall ce vars,
  (forall id ty, In (id, ty) vars -> complete_type ce ty = true) ->
  exists tvars, mmap (transl_var ce) vars = OK tvars.
Proof.
  induction vars as [ | [id ty] vars]; simpl; intros.
  - eauto.
  - destruct IHvars as [tvars E]. { intros; eapply H; eauto. }
    unfold transl_var at 1, sizeof; simpl. rewrite (H id ty) by auto. simpl. rewrite E. simpl. eauto.
Qed.

Lemma transl_vars_inv:
  forall ce vars tvars, mmap (transl_var ce) vars = OK tvars ->
     map fst tvars = map fst vars
  /\ list_forall2 (fun (v: ident * type) (tv: ident * Z) => snd tv = Ctypes.sizeof ce (snd v)) vars tvars.
Proof.
  induction vars as [ | [id ty] vars]; simpl; intros.
  - inv H. split; constructor.
  - unfold transl_var at 1, sizeof in H; simpl in H.
    destruct (complete_type ce ty); simpl in H; try discriminate.
    destruct (mmap (transl_var ce) vars) as [tvars'|] eqn:E; simpl in H; try discriminate.
    inv H. destruct (IHvars tvars' eq_refl) as [A B]. simpl. split.
    congruence. constructor; auto.
Qed.

(** * Induction principles *)

Scheme cl_statement_ind2 := Induction for Clight.statement Sort Prop
  with cl_labeled_statements_ind2 := Induction for Clight.labeled_statements Sort Prop.
Combined Scheme cl_statement_lblstmt_ind from cl_statement_ind2, cl_labeled_statements_ind2.

Scheme wt_rvalue_ind2 := Minimality for wt_rvalue Sort Prop
  with wt_lvalue_ind2 := Minimality for wt_lvalue Sort Prop.
Combined Scheme wt_rvalue_lvalue_ind from wt_rvalue_ind2, wt_lvalue_ind2.

Scheme wt_stmt_ind2 := Minimality for Cshmgencomplete.wt_stmt Sort Prop
  with wt_lblstmts_ind2 := Minimality for wt_lblstmts Sort Prop.
Combined Scheme wt_stmt_lblstmts_ind from wt_stmt_ind2, wt_lblstmts_ind2.

(** * [transl_statement] as a relation *)

(** [tr_stmt ce rt nbrk ncnt s ts]: the statement [ts] is the result of
  [transl_statement ce rt nbrk ncnt] on the statement [s].  The
  relation has one rule for each case of [transl_statement] and each
  form of the result of [make_store]; a rule gives the constructors
  of [ts] and the equations of the translations of the expressions of
  [s]. *)

Inductive tr_stmt (ce: composite_env) (rt: type) : nat -> nat -> Clight.statement -> stmt -> Prop :=
  | tr_Sskip: forall nbrk ncnt,
      tr_stmt ce rt nbrk ncnt Clight.Sskip Sskip
  | tr_Sassign_value: forall nbrk ncnt b c tb tc tc' chunk,
      transl_lvalue ce b = OK (tb, Full) -> transl_expr ce c = OK tc ->
      make_cast (typeof c) (typeof b) tc = OK tc' ->
      access_mode (typeof b) = By_value chunk ->
      tr_stmt ce rt nbrk ncnt (Clight.Sassign b c) (Sstore chunk tb tc')
  | tr_Sassign_copy: forall nbrk ncnt b c tb tc tc',
      transl_lvalue ce b = OK (tb, Full) -> transl_expr ce c = OK tc ->
      make_cast (typeof c) (typeof b) tc = OK tc' ->
      access_mode (typeof b) = By_copy ->
      tr_stmt ce rt nbrk ncnt (Clight.Sassign b c)
        (Sbuiltin None (EF_memcpy (Ctypes.sizeof ce (typeof b)) (alignof_blockcopy ce (typeof b)))
                       (tb :: tc' :: nil))
  | tr_Sassign_bits: forall nbrk ncnt b c tb tc tc' sz sg pos width,
      transl_lvalue ce b = OK (tb, Bits sz sg pos width) -> transl_expr ce c = OK tc ->
      make_cast (typeof c) (typeof b) tc = OK tc' ->
      tr_stmt ce rt nbrk ncnt (Clight.Sassign b c)
        (Sstore (chunk_for_carrier sz) tb (bitfield_store_value sz pos width tb tc'))
  | tr_Sset: forall nbrk ncnt x b tb,
      transl_expr ce b = OK tb ->
      tr_stmt ce rt nbrk ncnt (Clight.Sset x b) (Sset x tb)
  | tr_Scall: forall nbrk ncnt x b cl args res cconv tb tcl,
      classify_fun (typeof b) = fun_case_f args res cconv ->
      transl_expr ce b = OK tb -> transl_arglist ce cl args = OK tcl ->
      tr_stmt ce rt nbrk ncnt (Clight.Scall x b cl)
        (make_funcall x res
           (mksignature (typlist_of_arglist cl args) (rettype_of_type res) cconv) tb tcl)
  | tr_Sbuiltin: forall nbrk ncnt x ef tyargs bl tbl,
      transl_arglist ce bl tyargs = OK tbl ->
      tr_stmt ce rt nbrk ncnt (Clight.Sbuiltin x ef tyargs bl) (Sbuiltin x ef tbl)
  | tr_Ssequence: forall nbrk ncnt s1 s2 ts1 ts2,
      tr_stmt ce rt nbrk ncnt s1 ts1 -> tr_stmt ce rt nbrk ncnt s2 ts2 ->
      tr_stmt ce rt nbrk ncnt (Clight.Ssequence s1 s2) (Sseq ts1 ts2)
  | tr_Sifthenelse: forall nbrk ncnt e s1 s2 te ts1 ts2,
      transl_expr ce e = OK te ->
      tr_stmt ce rt nbrk ncnt s1 ts1 -> tr_stmt ce rt nbrk ncnt s2 ts2 ->
      tr_stmt ce rt nbrk ncnt (Clight.Sifthenelse e s1 s2)
        (Sifthenelse (make_boolean te (typeof e)) ts1 ts2)
  | tr_Sloop: forall nbrk ncnt s1 s2 ts1 ts2,
      tr_stmt ce rt 1%nat 0%nat s1 ts1 -> tr_stmt ce rt 0%nat (S ncnt) s2 ts2 ->
      tr_stmt ce rt nbrk ncnt (Clight.Sloop s1 s2) (Sblock (Sloop (Sseq (Sblock ts1) ts2)))
  | tr_Sbreak: forall nbrk ncnt,
      tr_stmt ce rt nbrk ncnt Clight.Sbreak (Sexit nbrk)
  | tr_Scontinue: forall nbrk ncnt,
      tr_stmt ce rt nbrk ncnt Clight.Scontinue (Sexit ncnt)
  | tr_Sreturn_some: forall nbrk ncnt e te te',
      transl_expr ce e = OK te -> make_cast (typeof e) rt te = OK te' ->
      tr_stmt ce rt nbrk ncnt (Clight.Sreturn (Some e)) (Sreturn (Some te'))
  | tr_Sreturn_none: forall nbrk ncnt,
      tr_stmt ce rt nbrk ncnt (Clight.Sreturn None) (Sreturn None)
  | tr_Sswitch: forall nbrk ncnt a sl ta tsl (long: bool),
      transl_expr ce a = OK ta ->
      tr_lbl_stmt ce rt 0%nat (S ncnt) sl tsl ->
      classify_switch (typeof a) = (if long then switch_case_l else switch_case_i) ->
      tr_stmt ce rt nbrk ncnt (Clight.Sswitch a sl) (Sblock (Sswitch long ta tsl))
  | tr_Slabel: forall nbrk ncnt lbl s ts,
      tr_stmt ce rt nbrk ncnt s ts ->
      tr_stmt ce rt nbrk ncnt (Clight.Slabel lbl s) (Slabel lbl ts)
  | tr_Sgoto: forall nbrk ncnt lbl,
      tr_stmt ce rt nbrk ncnt (Clight.Sgoto lbl) (Sgoto lbl)

with tr_lbl_stmt (ce: composite_env) (rt: type) : nat -> nat -> Clight.labeled_statements -> lbl_stmt -> Prop :=
  | tr_LSnil: forall nbrk ncnt,
      tr_lbl_stmt ce rt nbrk ncnt Clight.LSnil LSnil
  | tr_LScons: forall nbrk ncnt c s sl ts tsl,
      tr_stmt ce rt nbrk ncnt s ts -> tr_lbl_stmt ce rt nbrk ncnt sl tsl ->
      tr_lbl_stmt ce rt nbrk ncnt (Clight.LScons c s sl) (LScons c ts tsl).

Scheme tr_stmt_ind2 := Minimality for tr_stmt Sort Prop
  with tr_lbl_stmt_ind2 := Minimality for tr_lbl_stmt Sort Prop.
Combined Scheme tr_stmt_lbl_stmt_ind from tr_stmt_ind2, tr_lbl_stmt_ind2.

Lemma tr_stmt_holds:
  forall ce rt,
     (forall s nbrk ncnt ts,
        transl_statement ce rt nbrk ncnt s = OK ts -> tr_stmt ce rt nbrk ncnt s ts)
  /\ (forall sl nbrk ncnt tsl,
        transl_lbl_stmt ce rt nbrk ncnt sl = OK tsl -> tr_lbl_stmt ce rt nbrk ncnt sl tsl).
Proof.
  intros ce rt. apply cl_statement_lblstmt_ind; simpl.
  - (* Sskip *)
    intros until ts; intros E. inv E. constructor.
  - (* Sassign *)
    intros b c nbrk ncnt ts E. monadInv E.
    destruct (make_store_inv _ _ _ _ _ _ EQ3)
      as [(chunk & A & B & C) | [(A & B & C & D) | (sz & sg & pos & width & A & _ & _ & _ & B)]]; subst.
    + eapply tr_Sassign_value; eauto.
    + eapply tr_Sassign_copy; eauto.
    + eapply tr_Sassign_bits; eauto.
  - (* Sset *)
    intros x b nbrk ncnt ts E. monadInv E. constructor; auto.
  - (* Scall *)
    intros x b cl nbrk ncnt ts E.
    destruct (classify_fun (typeof b)) as [args res cconv | ] eqn:CF; try discriminate.
    monadInv E. eapply tr_Scall; eauto.
  - (* Sbuiltin *)
    intros x ef tyargs bl nbrk ncnt ts E. monadInv E. constructor; auto.
  - (* Ssequence *)
    intros s1 IH1 s2 IH2 nbrk ncnt ts E. monadInv E. constructor; auto.
  - (* Sifthenelse *)
    intros e s1 IH1 s2 IH2 nbrk ncnt ts E. monadInv E. constructor; auto.
  - (* Sloop *)
    intros s1 IH1 s2 IH2 nbrk ncnt ts E. monadInv E. constructor; auto.
  - (* Sbreak *)
    intros until ts; intros E. inv E. constructor.
  - (* Scontinue *)
    intros until ts; intros E. inv E. constructor.
  - (* Sreturn *)
    intros opta nbrk ncnt ts E. destruct opta as [e | ].
    + monadInv E. econstructor; eauto.
    + inv E. constructor.
  - (* Sswitch *)
    intros a sl IH nbrk ncnt ts E. monadInv E.
    destruct (classify_switch (typeof a)) eqn:CS; inv EQ2.
    + apply tr_Sswitch; auto.
    + apply tr_Sswitch; auto.
  - (* Slabel *)
    intros lbl s IH nbrk ncnt ts E. monadInv E. constructor; auto.
  - (* Sgoto *)
    intros until ts; intros E. inv E. constructor.
  - (* LSnil *)
    intros until tsl; intros E. inv E. constructor.
  - (* LScons *)
    intros c s IH1 sl IH2 nbrk ncnt tsl E. monadInv E. constructor; auto.
Qed.

Lemma tr_stmt_of:
  forall ce rt nbrk ncnt s ts,
  transl_statement ce rt nbrk ncnt s = OK ts -> tr_stmt ce rt nbrk ncnt s ts.
Proof.
  intros. apply (proj1 (tr_stmt_holds ce rt)); auto.
Qed.

(** The body of a translated function. *)

Lemma transl_function_body:
  forall ce f tf, transl_function ce f = OK tf ->
  tr_stmt ce (Clight.fn_return f) 1%nat 0%nat (Clight.fn_body f) (fn_body tf).
Proof.
  intros. apply tr_stmt_of. eapply transl_function_inv; eauto.
Qed.
