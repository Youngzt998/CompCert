(** Soundness of the check of the well-formedness of CompCert C programs:
  the typing of expressions. *)

From Coq Require Import String.
Require Import Coqlib Errors Maps Integers AST Values Builtins Iteration.
Require Import Ctypes Cop Csyntax.
Require Import Completeness.
Require Cshmgencomplete Selectioncomplete.
Require Import Ctyping SimplExprcomplete Cwfcheck.
Require Import Cwfchecksound_support Cwfchecksound_program.

Local Open Scope error_monad_scope.

(** The hints of [Ctyping] that the proofs of this file use.  [Ctyping]
  declares them in the hint database [ty].  A library that is loaded
  after [Ctyping] and creates this database again, as [RTLtyping] does,
  removes them. *)

Local Hint Constructors wt_val: ty.
Local Hint Resolve check_cast_sound check_bool_sound: ty.

(** This file proves that the checks [Cwfcheck.check_wt_rvalue],
  [Cwfcheck.check_wt_lvalue] and [Cwfcheck.check_wt_exprlist] are sound
  for the typing judgments [SimplExprcomplete.wt_rvalue],
  [SimplExprcomplete.wt_lvalue] and [SimplExprcomplete.wt_exprlist]. *)

(** * The premises of the typing rules *)

(** A type annotation that passes [check_annot] is the prescribed type. *)

Lemma check_annot_sound:
  forall rule ty ty', check_annot rule ty ty' = OK tt -> ty = ty'.
Proof.
  unfold check_annot; intros. CheckInv. auto.
Qed.

(** The Boolean forms of [wt_int] and of [wt_val] imply them. *)

Lemma wt_int_b_sound:
  forall n sz sg, wt_int_b n sz sg = true -> wt_int n sz sg.
Proof.
  unfold wt_int_b, wt_int; intros n sz sg B.
  destruct sz; [ destruct sg | destruct sg | auto | ].
- apply Int.same_if_eq; auto.
- apply Int.same_if_eq; auto.
- apply Int.same_if_eq; auto.
- apply Int.same_if_eq; auto.
- apply orb_true_iff in B. destruct B as [B | B]; apply Int.same_if_eq in B; auto.
Qed.

Local Opaque Archi.ptr64.

Lemma wt_val_b_sound:
  forall v ty, wt_val_b v ty = true -> wt_val v ty.
Proof.
  intros v ty B.
  destruct v; destruct ty; simpl in B; try discriminate B;
  repeat match goal with
  | [ sz: intsize |- _ ] => destruct sz; try discriminate B
  | [ fs: floatsize |- _ ] => destruct fs; try discriminate B
  end;
  try (apply negb_true_iff in B);
  eauto using wt_int_b_sound with ty.
Qed.

Local Transparent Archi.ptr64.

(** [wt_builtin_b] implies the last premise of the rule [wt_Ebuiltin]. *)

Lemma wt_builtin_b_sound:
  forall ef tyargs ty,
  wt_builtin_b ef tyargs ty = true -> builtin_result_ok ef tyargs ty.
Proof.
  unfold wt_builtin_b, builtin_result_ok; intros ef tyargs ty B.
  apply orb_true_iff in B. destruct B as [B | B]; InvBooleans; auto.
Qed.

(** The tactic [AnnotInv] replaces every type annotation that passed
  [check_annot] by the prescribed type. *)

Ltac AnnotInv :=
  repeat match goal with
  | [ H: check_annot _ _ _ = OK _ |- _ ] => apply check_annot_sound in H; subst
  end.

(** * Expressions *)

Section WT_EXPR.

Variable ce: composite_env.
Variable ge: typenv.
Variable lv: list (ident * type).

Let ls := PTree_Properties.of_list lv.

Lemma check_wt_rvalue_sound:
  forall a, check_wt_rvalue ce ge ls a = OK tt -> wt_rvalue ce ge lv a
with check_wt_lvalue_sound:
  forall a, check_wt_lvalue ce ge ls a = OK tt -> wt_lvalue ce ge lv a
with check_wt_exprlist_sound:
  forall rl, check_wt_exprlist ce ge ls rl = OK tt -> wt_exprlist ce ge lv rl.
Proof.
- destruct a; simpl; intros CHK; try discriminate CHK.
  + (* Eval *)
    CheckInv. constructor. apply wt_val_b_sound; auto.
  + (* Evalof *)
    CheckInv. AnnotInv. constructor; auto.
  + (* Eaddrof *)
    CheckInv. AnnotInv. constructor; auto.
  + (* Eunop *)
    CheckInv. AnnotInv. constructor; auto.
  + (* Ebinop *)
    CheckInv. AnnotInv. constructor; auto.
  + (* Ecast *)
    CheckInv. constructor; eauto with ty.
  + (* Eseqand *)
    CheckInv. AnnotInv. constructor; eauto with ty.
  + (* Eseqor *)
    CheckInv. AnnotInv. constructor; eauto with ty.
  + (* Econdition *)
    CheckInv. constructor; eauto with ty.
  + (* Esizeof *)
    AnnotInv. constructor.
  + (* Ealignof *)
    AnnotInv. constructor.
  + (* Eassign *)
    CheckInv. AnnotInv. constructor; eauto with ty.
  + (* Eassignop *)
    CheckInv. AnnotInv. constructor; eauto with ty.
  + (* Epostincr *)
    CheckInv. AnnotInv. econstructor; eauto with ty.
  + (* Ecomma *)
    CheckInv. AnnotInv. constructor; auto.
  + (* Ecall *)
    CheckInv. CheckCase EQ2. CheckInv. AnnotInv.
    econstructor; eauto. eapply check_arguments_sound; eauto.
  + (* Ebuiltin *)
    CheckInv. econstructor; eauto.
    eapply check_arguments_sound; eauto.
    apply wt_builtin_b_sound; auto.
- destruct a; simpl; intros CHK; try discriminate CHK.
  + (* Evar *)
    CheckCase CHK.
    * (* a parameter or a local variable *)
      CheckInv. apply wt_Evar_local.
      apply PTree_Properties.in_of_list. exact CASE.
    * (* a global identifier *)
      CheckCase CHK. eapply wt_Evar_global; [ | eexact CASE0 ].
      intros IN. apply PTree_Properties.of_list_dom in IN.
      destruct IN as (ty' & B). fold ls in B. congruence.
  + (* Efield *)
    CheckInv. CheckCase EQ0; CheckCase EQ0; CheckInv; AnnotInv;
    eapply wt_Efield; eauto.
  + (* Ederef *)
    CheckInv. AnnotInv. constructor; auto.
  + (* Eloc *)
    constructor.
- destruct rl; simpl; intros CHK.
  + constructor.
  + CheckInv. constructor; auto.
Qed.

End WT_EXPR.

(** The statement of [Cwfchecksound_program]. *)

Theorem check_wt_expr_sound: check_wt_expr_sound_statement.
Proof.
  intros ce ge lv. split; [ | split ].
- apply check_wt_rvalue_sound.
- apply check_wt_lvalue_sound.
- apply check_wt_exprlist_sound.
Qed.
