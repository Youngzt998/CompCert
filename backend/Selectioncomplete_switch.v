(** Completeness of the pass [Selection]: the translation of a switch
  preserves the invariant of [Selectioncomplete_support]. *)

Require Import Coqlib Maps Errors AST Linking Integers Builtins Op.
Require Import Cminor CminorSel Cminortyping Switch.
Require Import SelectOp SplitLong SelectLong SelectDiv Selection.
Require Import SelectSwitchproof.
Require Import Completeness Asmgencomplete Selectioncomplete RTLgencomplete.
Require Import Selectioncomplete_support.

Local Open Scope cminorsel_scope.

(** * The translation of a decision tree, case by case *)

Lemma sel_switch_int_action:
  forall arg act, sel_switch_int arg (CTaction act) = XEexit act.
Proof. reflexivity. Qed.

Lemma sel_switch_int_ifeq:
  forall arg key act t,
  sel_switch_int arg (CTifeq key act t) =
  XEcondition (CEcond (Ccompimm Ceq (Int.repr key)) (Eletvar arg ::: Enil))
              (XEexit act) (sel_switch_int arg t).
Proof. reflexivity. Qed.

Lemma sel_switch_int_iflt:
  forall arg key t1 t2,
  sel_switch_int arg (CTiflt key t1 t2) =
  XEcondition (CEcond (Ccompuimm Clt (Int.repr key)) (Eletvar arg ::: Enil))
              (sel_switch_int arg t1) (sel_switch_int arg t2).
Proof. reflexivity. Qed.

Lemma sel_switch_int_jumptable:
  forall arg ofs sz tbl t,
  sel_switch_int arg (CTjumptable ofs sz tbl t) =
  XElet (addimm (Int.neg (Int.repr ofs)) (Eletvar arg))
    (XEcondition (CEcond (Ccompuimm Clt (Int.repr sz)) (Eletvar O ::: Enil))
                 (XEjumptable (Eletvar O) tbl)
                 (sel_switch_int (S arg) t)).
Proof. reflexivity. Qed.

Lemma sel_switch_long_action:
  forall arg act, sel_switch_long arg (CTaction act) = XEexit act.
Proof. reflexivity. Qed.

Lemma sel_switch_long_ifeq:
  forall arg key act t,
  sel_switch_long arg (CTifeq key act t) =
  XEcondition (CEcond (Ccomplimm Ceq (Int64.repr key)) (Eletvar arg ::: Enil))
              (XEexit act) (sel_switch_long arg t).
Proof. reflexivity. Qed.

Lemma sel_switch_long_iflt:
  forall arg key t1 t2,
  sel_switch_long arg (CTiflt key t1 t2) =
  XEcondition (CEcond (Ccompluimm Clt (Int64.repr key)) (Eletvar arg ::: Enil))
              (sel_switch_long arg t1) (sel_switch_long arg t2).
Proof. reflexivity. Qed.

Lemma sel_switch_long_jumptable:
  forall arg ofs sz tbl t,
  sel_switch_long arg (CTjumptable ofs sz tbl t) =
  XElet (addlimm (Int64.neg (Int64.repr ofs)) (Eletvar arg))
    (XEcondition (CEcond (Ccompluimm Clt (Int64.repr sz)) (Eletvar O ::: Enil))
                 (XEjumptable (Eop Olowlong (Eletvar O ::: Enil)) tbl)
                 (sel_switch_long (S arg) t)).
Proof. reflexivity. Qed.

Section SWITCH.

Variable p: Cminor.program.
Variable env: ident -> typ.
Variable f: Cminor.function.

(** The constructor [addlimm] preserves the invariant. *)

Lemma addlimm_good:
  forall le n a,
  good_expr p env f le a Tlong -> good_expr p env f le (addlimm n a) Tlong.
Proof.
  intros. unfold addlimm.
  destruct (Int64.eq n Int64.zero). auto.
  destruct (addlimm_match a); InvGood.
- change (longconst (Int64.add n m)) with (Eop (Op.Olongconst (Int64.add n m)) Enil).
  auto with good.
- eapply good_Eop_gen.
  discriminate.
  simpl; auto.
  simpl. rewrite offset_addressing_total_globals; auto.
  simpl. unfold type_of_addressing64. rewrite offset_addressing_total_type. auto.
  reflexivity.
- auto with good.
Qed.

(** * The invariant on exit expressions *)

Definition good_exitexpr (k: nat) (le: list typ) (x: exitexpr) : Prop :=
  RTLgencomplete.wt_exitexpr env le x
  /\ all_exitexpr (expr_clause p f) exit_ok k x
  /\ globals_usable_list p (globals_exitexpr x).

Lemma good_XEexit:
  forall k le n, (n < k)%nat -> good_exitexpr k le (XEexit n).
Proof.
  intros; split; [|split]. constructor. simpl; auto. simpl; apply gul_nil.
Qed.

Lemma good_XEcondition:
  forall k le c x1 x2,
  good_condexpr p env f le c -> good_exitexpr k le x1 -> good_exitexpr k le x2 ->
  good_exitexpr k le (XEcondition c x1 x2).
Proof.
  intros k le c x1 x2 (A & B & C) (A1 & B1 & C1) (A2 & B2 & C2); split; [|split].
  constructor; auto.
  simpl; auto.
  simpl; auto using gul_app.
Qed.

Lemma good_XEjumptable:
  forall k le a tbl,
  good_expr p env f le a Tint ->
  list_length_z tbl * 4 <= Int.max_unsigned ->
  (forall n, In n tbl -> (n < k)%nat) ->
  good_exitexpr k le (XEjumptable a tbl).
Proof.
  intros k le a tbl (A & B & C) LEN TBL; split; [|split].
  constructor; auto.
  simpl. split; auto. apply Forall_forall; auto.
  simpl; auto.
Qed.

Lemma good_XElet:
  forall k le a x t,
  good_expr p env f le a t -> good_exitexpr k (t :: le) x ->
  good_exitexpr k le (XElet a x).
Proof.
  intros k le a x t (A & B & C) (A1 & B1 & C1); split; [|split].
  econstructor; eauto.
  simpl; auto.
  simpl; auto using gul_app.
Qed.

(** * The translation of a tree *)

Lemma sel_switch_int_good:
  forall k t,
  (forall act, In act (tree_actions t) -> (act < k)%nat) ->
  jumptables_bounded t = true ->
  forall le arg, nth_error le arg = Some Tint ->
  good_exitexpr k le (sel_switch_int arg t).
Proof.
  induction t as [act | key act t1 IHt1 | key t1 IHt1 t2 IHt2 | ofs sz tbl t1 IHt1];
  intros ACT JB le arg ARG; simpl in ACT, JB.
- rewrite sel_switch_int_action. apply good_XEexit. auto.
- rewrite sel_switch_int_ifeq. apply good_XEcondition.
  + apply good_CEcond. simpl. auto with good.
  + apply good_XEexit. auto.
  + apply IHt1; auto.
- rewrite sel_switch_int_iflt. apply andb_prop in JB. destruct JB as [JB1 JB2].
  apply good_XEcondition.
  + apply good_CEcond. simpl. auto with good.
  + apply IHt1; auto. intros; apply ACT; apply in_or_app; auto.
  + apply IHt2; auto. intros; apply ACT; apply in_or_app; auto.
- rewrite sel_switch_int_jumptable. apply andb_prop in JB. destruct JB as [JB1 JB2].
  apply good_XElet with Tint.
  + apply addimm_good. auto with good.
  + apply good_XEcondition.
    * apply good_CEcond. simpl. auto with good.
    * apply good_XEjumptable. auto with good.
      destruct (zle (list_length_z tbl * 4) Int.max_unsigned); auto; discriminate.
      intros; apply ACT; apply in_or_app; auto.
    * apply IHt1; auto. intros; apply ACT; apply in_or_app; auto.
Qed.

Lemma sel_switch_long_good:
  forall k t,
  (forall act, In act (tree_actions t) -> (act < k)%nat) ->
  jumptables_bounded t = true ->
  forall le arg, nth_error le arg = Some Tlong ->
  good_exitexpr k le (sel_switch_long arg t).
Proof.
  induction t as [act | key act t1 IHt1 | key t1 IHt1 t2 IHt2 | ofs sz tbl t1 IHt1];
  intros ACT JB le arg ARG; simpl in ACT, JB.
- rewrite sel_switch_long_action. apply good_XEexit. auto.
- rewrite sel_switch_long_ifeq. apply good_XEcondition.
  + apply good_CEcond. simpl. auto with good.
  + apply good_XEexit. auto.
  + apply IHt1; auto.
- rewrite sel_switch_long_iflt. apply andb_prop in JB. destruct JB as [JB1 JB2].
  apply good_XEcondition.
  + apply good_CEcond. simpl. auto with good.
  + apply IHt1; auto. intros; apply ACT; apply in_or_app; auto.
  + apply IHt2; auto. intros; apply ACT; apply in_or_app; auto.
- rewrite sel_switch_long_jumptable. apply andb_prop in JB. destruct JB as [JB1 JB2].
  apply good_XElet with Tlong.
  + apply addlimm_good. auto with good.
  + apply good_XEcondition.
    * apply good_CEcond. simpl. auto with good.
    * apply good_XEjumptable.
      assert (good_expr p env f (Tlong :: le) (Eletvar O) Tlong) by auto with good.
      auto with good.
      destruct (zle (list_length_z tbl * 4) Int.max_unsigned); auto; discriminate.
      intros; apply ACT; apply in_or_app; auto.
    * apply IHt1; auto. intros; apply ACT; apply in_or_app; auto.
Qed.

(** * The translation of a switch *)

Lemma good_Sswitch:
  forall k a x t,
  good_expr p env f nil a t -> good_exitexpr k (t :: nil) x ->
  good_stmt p env f k (Sswitch (XElet a x)).
Proof.
  intros k a x t GA GX.
  destruct (good_XElet k nil a x t GA GX) as (A & B & C).
  split; [|split].
- constructor. exact A.
- simpl. split. split; simpl; auto. exact B.
- exact C.
Qed.

Theorem switch_good_holds: switch_good p env f.
Proof.
  red; intros k a dfl cases t DFL CASES.
  assert (ACT: forall modulus,
               sel_switch_tree modulus dfl cases = Some t ->
               forall act, In act (tree_actions t) -> (act < k)%nat).
  { intros modulus ST act IN.
    destruct (sel_switch_tree_actions _ _ _ _ ST act IN) as [E | [key IN']].
    subst; auto. eauto. }
  split; intros GA ST.
- apply good_Sswitch with Tint; auto.
  apply sel_switch_int_good; eauto. eapply sel_switch_tree_bounded; eauto.
- apply good_Sswitch with Tlong; auto.
  apply sel_switch_long_good; eauto. eapply sel_switch_tree_bounded; eauto.
Qed.

End SWITCH.
