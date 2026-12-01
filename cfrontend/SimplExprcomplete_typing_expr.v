(** Completeness of the pass [SimplExpr]: the translation of a
  well-typed expression is well typed.

  Each lemma of this file is one case of the induction over the typing
  derivation of an expression: under the invariants of
  [SimplExprcomplete_typing_inv] for the operands, the invariant holds
  of the node.  The theorem [transl_expr_wt] puts the cases together.

  The rules of the typing judgment of CompCert C give each case the
  types it needs:
  - no operand that the pass translates for its value is of type
    [void] ([wt_cast_from_void], [wt_bool_not_void],
    [type_unop_not_void], [type_binop_not_void],
    [classify_fun_not_void], and the clauses [assign_complete],
    [call_ok] and [builtin_ok] of the predicate);
  - the l-value of an assignment is accessed by value, or by copy at a
    complete type ([assignable_cast_complete], [assignable_binop]);
  - a temporary that receives the result of a call or of a builtin
    function has the machine type of this result (the clause [call_ok]
    and the rule of the builtin function, [builtin_result_type]). *)

Require Import Coqlib Maps Integers Floats Values AST Memory Errors.
Require Import Ctypes Cop Csyntax Clight.
Require Import SimplExpr SimplExprspec.
Require Import Completeness Cshmgencomplete SimplExprcomplete SimplLocalscomplete.
Require Ctyping.
Require Import SimplExprcomplete_temps SimplExprcomplete_support SimplExprcomplete_types.
Require Import SimplExprcomplete_typing_constr SimplExprcomplete_typing_inv.

Section CASES.

Variable ce: composite_env.
Variable ge: Ctyping.typenv.
Variable lv: list (ident * type).
Variable te: ident -> AST.typ.
Variable rt: type.

(** * R-values without assignment *)

Lemma rvalue_Eval:
  forall v ty, Ctyping.wt_val v ty -> rvalue_inv ce te rt (Csyntax.Eval v ty).
Proof.
  intros v ty WV; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD.
  destruct v; monInv TR;
  (use_finish; [ constructor | intros NE; specialize (T1 NE) | exact SD ]).
- constructor. eapply wt_val_int_typ; eauto.
- constructor. eapply wt_val_long_typ; eauto.
- constructor. eapply wt_val_float_typ; eauto.
- constructor. eapply wt_val_single_typ; eauto.
Qed.

Lemma rvalue_Evalof:
  forall l,
  SimplExprcomplete.wt_lvalue ce ge lv l -> lvalue_inv ce te rt l ->
  rvalue_inv ce te rt (Csyntax.Evalof l (Csyntax.typeof l)).
Proof.
  intros l WL IH; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N. monInv TR. agrees. types. use_ihs.
  match goal with
  | V: transl_valof _ _ ?a1 _ = Res (?sl2, ?a2) _ _,
    W: Cshmgencomplete.wt_lvalue _ _ ?a1 ?bf |- _ =>
      destruct (transl_valof_wt ce te rt _ _ _ _ _ _ _ bf V) as (V1 & V2 & V3); auto
  end.
  use_finish.
- forall_wt.
- intros NE. apply V3. auto.
- intros sd E. rewrite V2. auto.
Qed.

Lemma rvalue_Eaddrof:
  forall l,
  SimplExprcomplete.wt_lvalue ce ge lv l -> lvalue_inv ce te rt l ->
  rvalue_inv ce te rt (Csyntax.Eaddrof l (Tpointer (Csyntax.typeof l) noattr)).
Proof.
  intros l WL IH; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N. monInv TR. agrees. types. use_ihs.
  match goal with
  | LB: lvalue_bf ce l ?bf |- _ =>
      assert (bf = Full)
        by (apply (addrof_full_bf ce l (Tpointer (Csyntax.typeof l) noattr) bf); assumption);
      subst bf
  end.
  match goal with
  | W: Cshmgencomplete.wt_lvalue ce te ?a1 Full |- _ =>
      destruct (Eaddrof'_wt ce te a1 (Tpointer (Csyntax.typeof l) noattr) W (eq_refl _))
        as [V1 V2]
  end.
  use_finish.
- forall_wt.
- intros _; exact V1.
- intros sd E. rewrite V2. auto.
Qed.

Lemma rvalue_Eunop:
  forall op r ty,
  SimplExprcomplete.wt_rvalue ce ge lv r -> rvalue_inv ce te rt r ->
  Ctyping.type_unop op (Csyntax.typeof r) = OK ty ->
  rvalue_inv ce te rt (Csyntax.Eunop op r ty).
Proof.
  intros op r ty WR IH TU; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N.
  assert (NV: Csyntax.typeof r <> Tvoid).
  { intros E; rewrite E in TU; eapply type_unop_not_void; eauto. }
  monInv TR. agrees. types. use_ihs.
  use_finish.
- forall_wt.
- intros NE. apply Cshmgencomplete.wt_Eunop with (ty' := ty); auto. ty_rw; auto.
- exact SD.
Qed.

Lemma rvalue_Ebinop:
  forall op r1 r2 ty,
  SimplExprcomplete.wt_rvalue ce ge lv r1 -> rvalue_inv ce te rt r1 ->
  SimplExprcomplete.wt_rvalue ce ge lv r2 -> rvalue_inv ce te rt r2 ->
  Ctyping.type_binop op (Csyntax.typeof r1) (Csyntax.typeof r2) = OK ty ->
  rvalue_inv ce te rt (Csyntax.Ebinop op r1 r2 ty).
Proof.
  intros op r1 r2 ty WR1 IH1 WR2 IH2 TB; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N.
  destruct (type_binop_not_void _ _ _ _ TB) as [NV1 NV2].
  monInv TR. agrees. types. use_ihs.
  use_finish.
- forall_wt.
- intros NE. apply Cshmgencomplete.wt_Ebinop with (ty' := ty); auto; ty_rw; auto.
- exact SD.
Qed.

Lemma rvalue_Ecast:
  forall r ty,
  SimplExprcomplete.wt_rvalue ce ge lv r -> rvalue_inv ce te rt r ->
  Ctyping.wt_cast (Csyntax.typeof r) ty ->
  rvalue_inv ce te rt (Csyntax.Ecast r ty).
Proof.
  intros r ty WR IH WC; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N.
  assert (VAL: dst <> For_effects -> Csyntax.typeof r <> Tvoid).
  { intros NE E. rewrite E in WC. apply wt_cast_from_void in WC. elim (T1 NE WC). }
  destruct dst as [ | | sd0 ]; spec_t1; spec_sd.
- monInv TR. agrees. types. use_ihs.
  match goal with
  | |- context [Ecast ?y ty] =>
      assert (WE: Cshmgencomplete.wt_rvalue ce te (Ecast y ty))
        by (constructor; auto; [ ty_rw; auto | intros; contradiction ])
  end.
  finish_dst.
- simpl in TR. agrees. use_ihs. split; auto. intros; discriminate.
- monInv TR. agrees. types. use_ihs.
  match goal with
  | |- context [Ecast ?y ty] =>
      assert (WE: Cshmgencomplete.wt_rvalue ce te (Ecast y ty))
        by (constructor; auto; [ ty_rw; auto | intros; contradiction ])
  end.
  finish_dst.
Qed.

Lemma rvalue_Esizeof:
  forall ty, rvalue_inv ce te rt (Csyntax.Esizeof ty Ctyping.size_t).
Proof.
  intros ty; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N. monInv TR. use_finish.
- constructor.
- intros _. constructor; auto.
- exact SD.
Qed.

Lemma rvalue_Ealignof:
  forall ty, rvalue_inv ce te rt (Csyntax.Ealignof ty Ctyping.size_t).
Proof.
  intros ty; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N. monInv TR. use_finish.
- constructor.
- intros _. constructor; auto.
- exact SD.
Qed.

Lemma rvalue_Ecomma:
  forall r1 r2,
  SimplExprcomplete.wt_rvalue ce ge lv r1 -> rvalue_inv ce te rt r1 ->
  SimplExprcomplete.wt_rvalue ce ge lv r2 -> rvalue_inv ce te rt r2 ->
  rvalue_inv ce te rt (Csyntax.Ecomma r1 r2 (Csyntax.typeof r2)).
Proof.
  intros r1 r2 WR1 IH1 WR2 IH2; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N. monInv TR. agrees. use_ihs.
  match goal with
  | H: transl_expr _ dst r2 _ = Res (?sl2, ?a2) _ _ |- _ =>
      destruct (IH2 _ _ _ _ _ _ H) as [W2 V2]; auto
  end.
  split; auto. forall_wt.
Qed.

Lemma rvalue_Eparen:
  forall r tycast ty, rvalue_inv ce te rt (Csyntax.Eparen r tycast ty).
Proof.
  intros r tycast ty; red; intros dst g sl a g' Ig TR AG N T1 SD.
  monInv TR.
Qed.

(** * Sequential operators and conditionals *)

Lemma rvalue_Eseqand:
  forall r1 r2,
  SimplExprcomplete.wt_rvalue ce ge lv r1 -> rvalue_inv ce te rt r1 ->
  SimplExprcomplete.wt_rvalue ce ge lv r2 -> rvalue_inv ce te rt r2 ->
  Ctyping.wt_bool (Csyntax.typeof r1) -> Ctyping.wt_bool (Csyntax.typeof r2) ->
  rvalue_inv ce te rt (Csyntax.Eseqand r1 r2 (Tint I32 Signed noattr)).
Proof.
  intros r1 r2 WR1 IH1 WR2 IH2 WB1 WB2; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N.
  assert (NV1: Csyntax.typeof r1 <> Tvoid)
    by (intros E; rewrite E in WB1; exact (wt_bool_not_void WB1)).
  assert (NV2: Csyntax.typeof r2 <> Tvoid)
    by (intros E; rewrite E in WB2; exact (wt_bool_not_void WB2)).
  assert (WC2: Ctyping.wt_cast (Csyntax.typeof r2) type_bool)
    by (apply Ctyping.wt_bool_cast; auto).
  destruct dst as [ | | sd0 ]; spec_t1; spec_sd;
  monInv TR; agrees; temps; tempvars ce; types; use_ihs;
  match goal with
  | E: typeof ?y = Csyntax.typeof r1 |- _ =>
      assert (WBy: Ctyping.wt_bool (typeof y)) by (rewrite E; exact WB1)
  end.
- set_ih IH2 r2.
  split; [ | intros _; auto ].
  forall_wt. apply makeif_wt; auto.
  + apply makeseq_wt; auto.
  + apply set_const_wt; auto.
- split; [ | intros; discriminate ].
  forall_wt. apply makeif_wt; auto.
  + apply makeseq_wt; auto.
  + constructor.
- set_ih IH2 r2.
  split; [ | intros; discriminate ].
  forall_wt. apply makeif_wt; auto; apply makeseq_wt; auto.
  apply do_set_wt; auto. constructor; reflexivity.
Qed.

Lemma rvalue_Eseqor:
  forall r1 r2,
  SimplExprcomplete.wt_rvalue ce ge lv r1 -> rvalue_inv ce te rt r1 ->
  SimplExprcomplete.wt_rvalue ce ge lv r2 -> rvalue_inv ce te rt r2 ->
  Ctyping.wt_bool (Csyntax.typeof r1) -> Ctyping.wt_bool (Csyntax.typeof r2) ->
  rvalue_inv ce te rt (Csyntax.Eseqor r1 r2 (Tint I32 Signed noattr)).
Proof.
  intros r1 r2 WR1 IH1 WR2 IH2 WB1 WB2; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N.
  assert (NV1: Csyntax.typeof r1 <> Tvoid)
    by (intros E; rewrite E in WB1; exact (wt_bool_not_void WB1)).
  assert (NV2: Csyntax.typeof r2 <> Tvoid)
    by (intros E; rewrite E in WB2; exact (wt_bool_not_void WB2)).
  assert (WC2: Ctyping.wt_cast (Csyntax.typeof r2) type_bool)
    by (apply Ctyping.wt_bool_cast; auto).
  destruct dst as [ | | sd0 ]; spec_t1; spec_sd;
  monInv TR; agrees; temps; tempvars ce; types; use_ihs;
  match goal with
  | E: typeof ?y = Csyntax.typeof r1 |- _ =>
      assert (WBy: Ctyping.wt_bool (typeof y)) by (rewrite E; exact WB1)
  end.
- set_ih IH2 r2.
  split; [ | intros _; auto ].
  forall_wt. apply makeif_wt; auto.
  + apply set_const_wt; auto.
  + apply makeseq_wt; auto.
- split; [ | intros; discriminate ].
  forall_wt. apply makeif_wt; auto.
  + constructor.
  + apply makeseq_wt; auto.
- set_ih IH2 r2.
  split; [ | intros; discriminate ].
  forall_wt. apply makeif_wt; auto; apply makeseq_wt; auto.
  apply do_set_wt; auto. constructor; reflexivity.
Qed.

Lemma rvalue_Econdition:
  forall r1 r2 r3 ty,
  SimplExprcomplete.wt_rvalue ce ge lv r1 -> rvalue_inv ce te rt r1 ->
  SimplExprcomplete.wt_rvalue ce ge lv r2 -> rvalue_inv ce te rt r2 ->
  SimplExprcomplete.wt_rvalue ce ge lv r3 -> rvalue_inv ce te rt r3 ->
  Ctyping.wt_bool (Csyntax.typeof r1) ->
  Ctyping.wt_cast (Csyntax.typeof r2) ty -> Ctyping.wt_cast (Csyntax.typeof r3) ty ->
  rvalue_inv ce te rt (Csyntax.Econdition r1 r2 r3 ty).
Proof.
  intros r1 r2 r3 ty WR1 IH1 WR2 IH2 WR3 IH3 WB1 WC2 WC3;
  red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N.
  assert (NV1: Csyntax.typeof r1 <> Tvoid)
    by (intros E; rewrite E in WB1; exact (wt_bool_not_void WB1)).
  assert (VAL2: dst <> For_effects -> Csyntax.typeof r2 <> Tvoid).
  { intros NE E. rewrite E in WC2. apply wt_cast_from_void in WC2. elim (T1 NE WC2). }
  assert (VAL3: dst <> For_effects -> Csyntax.typeof r3 <> Tvoid).
  { intros NE E. rewrite E in WC3. apply wt_cast_from_void in WC3. elim (T1 NE WC3). }
  destruct dst as [ | | sd0 ]; spec_t1; spec_sd;
  monInv TR; agrees; temps; tempvars ce; types; use_ihs;
  match goal with
  | E: typeof ?y = Csyntax.typeof r1 |- _ =>
      assert (WBy: Ctyping.wt_bool (typeof y)) by (rewrite E; exact WB1)
  end.
- set_ih IH2 r2. set_ih IH3 r3.
  split; [ | intros _; auto ].
  forall_wt. apply makeif_wt; auto; apply makeseq_wt; auto.
- split; [ | intros; discriminate ].
  forall_wt. apply makeif_wt; auto; apply makeseq_wt; auto.
- set_ih IH2 r2. set_ih IH3 r3.
  split; [ | intros; discriminate ].
  forall_wt. apply makeif_wt; auto; apply makeseq_wt; auto.
Qed.

(** * Assignments *)

Lemma rvalue_Eassign:
  forall l r,
  SimplExprcomplete.wt_lvalue ce ge lv l -> lvalue_inv ce te rt l ->
  SimplExprcomplete.wt_rvalue ce ge lv r -> rvalue_inv ce te rt r ->
  Ctyping.wt_cast (Csyntax.typeof r) (Csyntax.typeof l) ->
  rvalue_inv ce te rt (Csyntax.Eassign l r (Csyntax.typeof l)).
Proof.
  intros l r WL IHL WR IHR WC; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N.
  assert (NVL: Csyntax.typeof l <> Tvoid)
    by (intros E; rewrite E in CS; discriminate).
  assert (NVR: Csyntax.typeof r <> Tvoid).
  { intros E. rewrite E in WC. apply wt_cast_from_void in WC. contradiction. }
  assert (ASG: assignable ce (Csyntax.typeof l))
    by (eapply assignable_cast_complete; eauto).
  destruct dst as [ | | sd0 ]; spec_t1; spec_sd;
  monInv TR; agrees; temps; tempvars ce; types; use_ihs; bf_unique;
  match goal with
  | E: typeof ?a2 = Csyntax.typeof r |- _ =>
      assert (WCa: Ctyping.wt_cast (typeof a2) (Csyntax.typeof l)) by (rewrite E; exact WC)
  end.
- match goal with
  | W: Cshmgencomplete.wt_lvalue ce te ?a1 ?bf |- context [Sset ?t (Ecast ?a2 _)] =>
      destruct (assign_val_wt ce te rt bf a1 a2 t (Csyntax.typeof l))
        as (A1 & A2 & A3); auto
  end.
  finish_dst.
- split; [ | intros; discriminate ].
  forall_wt. apply make_assign_wt; auto; ty_rw; auto.
- match goal with
  | W: Cshmgencomplete.wt_lvalue ce te ?a1 ?bf |- context [Sset ?t (Ecast ?a2 _)] =>
      destruct (assign_val_wt ce te rt bf a1 a2 t (Csyntax.typeof l))
        as (A1 & A2 & A3); auto
  end.
  finish_dst.
Qed.

Lemma rvalue_Eassignop:
  forall op l r ty,
  SimplExprcomplete.wt_lvalue ce ge lv l -> lvalue_inv ce te rt l ->
  SimplExprcomplete.wt_rvalue ce ge lv r -> rvalue_inv ce te rt r ->
  Ctyping.type_binop op (Csyntax.typeof l) (Csyntax.typeof r) = OK ty ->
  Ctyping.wt_cast ty (Csyntax.typeof l) ->
  rvalue_inv ce te rt (Csyntax.Eassignop op l r ty (Csyntax.typeof l)).
Proof.
  intros op l r ty WL IHL WR IHR TB WC; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N.
  destruct (type_binop_not_void _ _ _ _ TB) as [NVL NVR].
  assert (ASG: assignable ce (Csyntax.typeof l))
    by (eapply assignable_binop; eauto).
  destruct dst as [ | | sd0 ]; spec_t1; spec_sd;
  monInv TR; agrees; temps; tempvars ce; types; use_ihs;
  match goal with
  | V: transl_valof _ _ ?a1 _ = Res (?sl3, ?a3) _ _,
    W: Cshmgencomplete.wt_lvalue _ _ ?a1 ?bf |- _ =>
      destruct (transl_valof_wt ce te rt _ _ _ _ _ _ _ bf V) as (V1 & V2 & V3); auto
  end;
  bf_unique;
  match goal with
  | V: transl_valof _ _ _ _ = Res (_, ?a3) _ _,
    R: transl_expr _ For_val r _ = Res (_, ?a2) _ _ |- _ =>
      assert (WB: Cshmgencomplete.wt_rvalue ce te (Ebinop op a3 a2 ty))
        by (apply Cshmgencomplete.wt_Ebinop with (ty' := ty); auto; ty_rw; auto)
  end.
- match goal with
  | W: Cshmgencomplete.wt_lvalue ce te ?a1 ?bf |- context [Sset ?t (Ecast ?a2 _)] =>
      destruct (assign_val_wt ce te rt bf a1 a2 t (Csyntax.typeof l))
        as (A1 & A2 & A3); auto
  end.
  finish_dst.
- split; [ | intros; discriminate ].
  forall_wt. apply make_assign_wt; auto; ty_rw; auto.
- match goal with
  | W: Cshmgencomplete.wt_lvalue ce te ?a1 ?bf |- context [Sset ?t (Ecast ?a2 _)] =>
      destruct (assign_val_wt ce te rt bf a1 a2 t (Csyntax.typeof l))
        as (A1 & A2 & A3); auto
  end.
  finish_dst.
Qed.

Lemma rvalue_Epostincr:
  forall id l ty,
  SimplExprcomplete.wt_lvalue ce ge lv l -> lvalue_inv ce te rt l ->
  Ctyping.type_binop (match id with Incr => Oadd | Decr => Osub end)
                     (Csyntax.typeof l) (Tint I32 Signed noattr) = OK ty ->
  Ctyping.wt_cast (incrdecr_type (Csyntax.typeof l)) (Csyntax.typeof l) ->
  rvalue_inv ce te rt (Csyntax.Epostincr id l (Csyntax.typeof l)).
Proof.
  intros id l ty WL IHL TB WC; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N.
  destruct (type_binop_not_void _ _ _ _ TB) as [NVL _].
  assert (ASG: assignable ce (Csyntax.typeof l))
    by (eapply assignable_binop; eauto).
  destruct dst as [ | | sd0 ]; spec_t1; spec_sd;
  monInv TR; agrees; temps; tempvars ce; types; use_ihs.
- bf_unique.
  match goal with
  | W: Cshmgencomplete.wt_lvalue ce te ?a1 ?bf,
    T: te ?t = typ_of_type (Csyntax.typeof l) |- _ =>
      destruct (postincr_val_wt ce te rt bf a1 t id (Csyntax.typeof l) ty)
        as (A1 & A2 & A3); auto
  end.
  finish_dst.
- match goal with
  | V: transl_valof _ _ ?a1 _ = Res (?sl3, ?a3) _ _,
    W: Cshmgencomplete.wt_lvalue _ _ ?a1 ?bf |- _ =>
      destruct (transl_valof_wt ce te rt _ _ _ _ _ _ _ bf V) as (V1 & V2 & V3); auto
  end.
  bf_unique.
  split; [ | intros; discriminate ].
  forall_wt. eapply incrdecr_assign_wt; eauto.
- bf_unique.
  match goal with
  | W: Cshmgencomplete.wt_lvalue ce te ?a1 ?bf,
    T: te ?t = typ_of_type (Csyntax.typeof l) |- _ =>
      destruct (postincr_val_wt ce te rt bf a1 t id (Csyntax.typeof l) ty)
        as (A1 & A2 & A3); auto
  end.
  finish_dst.
Qed.

(** * Calls and builtin functions *)

Lemma rvalue_Ecall:
  forall r1 rargs tyargs tyres cconv,
  SimplExprcomplete.wt_rvalue ce ge lv r1 -> rvalue_inv ce te rt r1 ->
  SimplExprcomplete.wt_exprlist ce ge lv rargs -> exprlist_inv ce te rt rargs ->
  classify_fun (Csyntax.typeof r1) = fun_case_f tyargs tyres cconv ->
  Ctyping.wt_arguments rargs tyargs ->
  rvalue_inv ce te rt (Csyntax.Ecall r1 rargs tyres).
Proof.
  intros r1 rargs tyargs tyres cconv WR IH1 WRL IHL CLF WA;
  red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N.
  destruct CC as (CC1 & CC2 & CC3).
  assert (NV1: Csyntax.typeof r1 <> Tvoid).
  { intros E; rewrite E in CLF; eapply classify_fun_not_void; eauto. }
  assert (NVA: ~ In Tvoid tyargs) by eauto.
  destruct dst as [ | | sd0 ]; spec_t1; spec_sd;
  monInv TR; agrees; temps; tempvars ce; types; use_ihs;
  match goal with
  | A: map typeof ?al = exprlist_types rargs |- _ =>
      assert (WARGS: Cshmgencomplete.wt_args ce te al tyargs)
        by (apply (wt_arguments_args ce te rargs tyargs WA al); auto)
  end;
  match goal with
  | |- context [Scall ?o ?a ?al] =>
      assert (WCALL: Cshmgencomplete.wt_stmt ce te rt (Scall o a al))
        by (apply Cshmgencomplete.wt_Scall with (targs := tyargs) (tres := tyres) (cc := cconv);
            auto; [ ty_rw; auto | intros id E; inv E; congruence ])
  end.
- finish_dst.
- split; [ | intros; discriminate ]. forall_wt.
- finish_dst.
Qed.

Lemma rvalue_Ebuiltin:
  forall ef tyargs rargs ty,
  SimplExprcomplete.wt_exprlist ce ge lv rargs -> exprlist_inv ce te rt rargs ->
  Ctyping.wt_arguments rargs tyargs ->
  builtin_result_ok ef tyargs ty ->
  rvalue_inv ce te rt (Csyntax.Ebuiltin ef tyargs rargs ty).
Proof.
  intros ef tyargs rargs ty WRL IHL WA BR; red; intros dst g sl a g' Ig TR AG N T1 SD.
  simpl in T1, SD. nodes N.
  destruct CB as (CB1 & CB2 & CB3).
  assert (NVA: exprlist_all (fun r => Csyntax.typeof r <> Tvoid) rargs)
    by (eapply wt_arguments_not_void; eauto).
  pose proof (builtin_result_type _ _ _ BR) as RES.
  destruct dst as [ | | sd0 ]; spec_t1; spec_sd;
  monInv TR; agrees; temps; tempvars ce; types; use_ihs;
  match goal with
  | A: map typeof ?al = exprlist_types rargs |- _ =>
      assert (WARGS: Cshmgencomplete.wt_args ce te al tyargs)
        by (apply (wt_arguments_args ce te rargs tyargs WA al); auto);
      assert (LEN: length al = length tyargs)
        by (rewrite <- (map_length typeof al), A, exprlist_types_length; exact CB1)
  end;
  match goal with
  | |- context [Sbuiltin ?o ef tyargs ?al] =>
      assert (WBUILTIN: Cshmgencomplete.wt_stmt ce te rt (Sbuiltin o ef tyargs al))
        by (apply Cshmgencomplete.wt_Sbuiltin; auto; intros id E; inv E; congruence)
  end.
- finish_dst.
- split; [ | intros; discriminate ]. forall_wt.
- finish_dst.
Qed.

(** * L-values *)

Lemma lvalue_Eloc:
  forall b ofs bf ty, lvalue_inv ce te rt (Csyntax.Eloc b ofs bf ty).
Proof.
  intros b ofs bf ty; red; intros g sl a g' Ig TR AG N.
  monInv TR.
Qed.

Lemma lvalue_Evar:
  forall x ty, lvalue_inv ce te rt (Csyntax.Evar x ty).
Proof.
  intros x ty; red; intros g sl a g' Ig TR AG N.
  monInv TR.
  split. constructor.
  exists Full. split. constructor. split. reflexivity. exact Logic.I.
Qed.

Lemma lvalue_Ederef:
  forall r ty,
  SimplExprcomplete.wt_rvalue ce ge lv r -> rvalue_inv ce te rt r ->
  Ctyping.type_deref (Csyntax.typeof r) = OK ty ->
  lvalue_inv ce te rt (Csyntax.Ederef r ty).
Proof.
  intros r ty WR IH TD; red; intros g sl a g' Ig TR AG N.
  nodes N.
  destruct (type_deref_ptr _ _ TD) as [PTR NV].
  monInv TR. agrees. types. use_ihs.
  match goal with
  | W: Cshmgencomplete.wt_rvalue ce te ?y, E: typeof ?y = Csyntax.typeof r |- _ =>
      assert (P: typ_of_type (typeof y) = AST.Tptr) by (rewrite E; exact PTR);
      destruct (Ederef'_wt ce te y ty W P) as [V1 V2]
  end.
  split; auto.
  exists Full. split; auto. split. reflexivity. exact Logic.I.
Qed.

Lemma lvalue_Efield:
  forall r f id a co ty,
  SimplExprcomplete.wt_rvalue ce ge lv r -> rvalue_inv ce te rt r ->
  Csyntax.typeof r = Tstruct id a \/ Csyntax.typeof r = Tunion id a ->
  ce!id = Some co ->
  Ctyping.type_of_member a f (co_members co) = OK ty ->
  lvalue_inv ce te rt (Csyntax.Efield r f ty).
Proof.
  intros r f id a co ty WR IH TY CO TM; red; intros g sl a0 g' Ig TR AG N.
  nodes N.
  assert (NV: Csyntax.typeof r <> Tvoid) by (eapply composite_not_void; eauto).
  destruct CF as (ofs & bf & FD).
  monInv TR. agrees. types. use_ihs.
  split; auto. exists bf. split; [ | split ].
- econstructor; eauto. ty_rw; eauto.
- simpl. exists ofs; auto.
- destruct bf; simpl; auto. eapply field_designator_bits_type; eauto.
Qed.

(** * Lists of expressions *)

Lemma exprlist_Enil:
  exprlist_inv ce te rt Csyntax.Enil.
Proof.
  red; intros g sl al g' Ig TR AG N NV.
  monInv TR. split; [ constructor | split; [ constructor | reflexivity ] ].
Qed.

Lemma exprlist_Econs:
  forall r1 rl,
  SimplExprcomplete.wt_rvalue ce ge lv r1 -> rvalue_inv ce te rt r1 ->
  SimplExprcomplete.wt_exprlist ce ge lv rl -> exprlist_inv ce te rt rl ->
  exprlist_inv ce te rt (Csyntax.Econs r1 rl).
Proof.
  intros r1 rl WR IH1 WRL IHL; red; intros g sl al g' Ig TR AG N NV.
  simpl in NV. destruct NV as [NV1 NVL]. nodes N.
  monInv TR. agrees. types. use_ihs.
  split; [ forall_wt | split ].
- constructor; auto.
- simpl. congruence.
Qed.

(** * The translation of a well-typed expression *)

Theorem transl_expr_wt:
     (forall r, SimplExprcomplete.wt_rvalue ce ge lv r -> rvalue_inv ce te rt r)
  /\ (forall l, SimplExprcomplete.wt_lvalue ce ge lv l -> lvalue_inv ce te rt l)
  /\ (forall rl, SimplExprcomplete.wt_exprlist ce ge lv rl -> exprlist_inv ce te rt rl).
Proof.
  apply wt_expr_ind3; intros.
- apply rvalue_Eval; auto.
- apply rvalue_Evalof; auto.
- apply rvalue_Eaddrof; auto.
- apply rvalue_Eunop; auto.
- apply rvalue_Ebinop; auto.
- apply rvalue_Ecast; auto.
- apply rvalue_Eseqand; auto.
- apply rvalue_Eseqor; auto.
- apply rvalue_Econdition; auto.
- apply rvalue_Esizeof.
- apply rvalue_Ealignof.
- apply rvalue_Eassign; auto.
- eapply rvalue_Eassignop; eauto.
- eapply rvalue_Epostincr; eauto.
- apply rvalue_Ecomma; auto.
- eapply rvalue_Ecall; eauto.
- apply rvalue_Ebuiltin; auto.
- apply rvalue_Eparen.
- apply lvalue_Eloc.
- apply lvalue_Evar.
- apply lvalue_Evar.
- apply lvalue_Ederef; auto.
- eapply lvalue_Efield; eauto.
- apply exprlist_Enil.
- apply exprlist_Econs; auto.
Qed.

End CASES.
