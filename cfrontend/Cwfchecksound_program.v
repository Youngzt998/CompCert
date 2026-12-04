(** Soundness of the check of the well-formedness of CompCert C programs:
  the clauses on a program. *)

From Coq Require Import String.
Require Import Coqlib Errors Maps Integers AST Values Builtins Iteration.
Require Import Ctypes Cop Csyntax.
Require Import Completeness.
Require Cshmgencomplete Selectioncomplete.
Require Import Ctyping SimplExprcomplete Cwfcheck.
Require Import Cwfchecksound_support Cwfchecksound_function.

Local Open Scope error_monad_scope.

(** The hints of [Ctyping] that the proofs of this file use.  [Ctyping]
  declares them in the hint database [ty].  A library that is loaded
  after [Ctyping] and creates this database again, as [RTLtyping] does,
  removes them. *)

Local Hint Resolve check_cast_sound check_bool_sound: ty.

(** [Cwfcheck.check_program] is the sequence of one check per clause of
  [SimplExprcomplete.wf_program].  This file derives the soundness of
  [check_program] from the soundness of the check of the typing of
  expressions, which is stated below and proved in another file.  The
  soundness of the checks of the other clauses is proved here and in
  [Cwfchecksound_function]. *)

(** * Typing *)

(** The part that is proved in another file: the checks of the typing
  judgments of expressions are sound.  The checks take the parameters
  and the local variables [lv] of the function as the map
  [PTree_Properties.of_list lv]. *)

Definition check_wt_expr_sound_statement : Prop :=
  forall (ce: composite_env) (ge: typenv) (lv: list (ident * type)),
     (forall a,
        check_wt_rvalue ce ge (PTree_Properties.of_list lv) a = OK tt ->
        wt_rvalue ce ge lv a)
  /\ (forall a,
        check_wt_lvalue ce ge (PTree_Properties.of_list lv) a = OK tt ->
        wt_lvalue ce ge lv a)
  /\ (forall rl,
        check_wt_exprlist ce ge (PTree_Properties.of_list lv) rl = OK tt ->
        wt_exprlist ce ge lv rl).

(** The typing of statements, given that of r-values. *)

Section WT_STMT.

Variable ce: composite_env.
Variable ge: typenv.
Variable lv: list (ident * type).
Variable rt: type.

Let ls := PTree_Properties.of_list lv.

Hypothesis check_wt_rvalue_sound:
  forall a, check_wt_rvalue ce ge ls a = OK tt -> wt_rvalue ce ge lv a.

Lemma check_wt_stmt_sound:
  forall s, check_wt_stmt ce ge ls rt s = OK tt -> wt_stmt ce ge lv rt s
with check_wt_lblstmts_sound:
  forall sl, check_wt_lblstmts ce ge ls rt sl = OK tt -> wt_lblstmts ce ge lv rt sl.
Proof.
- destruct s; simpl; intros CHK.
  + constructor.
  + constructor; auto.
  + CheckInv. constructor; auto.
  + CheckInv. constructor; eauto with ty.
  + CheckInv. constructor; eauto with ty.
  + CheckInv. constructor; eauto with ty.
  + CheckInv. constructor; eauto with ty.
  + constructor.
  + constructor.
  + destruct o; CheckInv; constructor; eauto with ty.
  + CheckInv. CheckCase EQ0.
    * eapply wt_Sswitch; eauto.
    * eapply wt_Sswitch with (sz := I32); eauto.
  + constructor; auto.
  + constructor.
- destruct sl; simpl; intros CHK.
  + constructor.
  + CheckInv. constructor; auto.
Qed.

End WT_STMT.

(** The typing of functions and of programs. *)

Lemma check_wt_function_sound:
  check_wt_expr_sound_statement ->
  forall ce ge f, check_wt_function ce ge f = OK tt -> wt_function ce ge f.
Proof.
  intros EXPR ce ge f CHK. constructor.
  unfold check_wt_function, local_set in CHK.
  eapply check_wt_stmt_sound; [ | eassumption ].
  intros a. apply (EXPR ce ge (fn_params f ++ fn_vars f)).
Qed.

Lemma check_wt_fundef_sound:
  check_wt_expr_sound_statement ->
  forall ce ge id fd, check_wt_fundef ce ge id fd = OK tt -> wt_fundef ce ge fd.
Proof.
  intros EXPR ce ge id fd CHK. destruct fd; simpl in CHK; CheckInv.
- constructor. apply check_wt_function_sound; auto.
- constructor. auto.
Qed.

Lemma check_wt_program_sound:
  check_wt_expr_sound_statement ->
  forall (p: program), check_wt_program p = OK tt -> wt_program p.
Proof.
  intros EXPR p CHK. unfold check_wt_program in CHK. cbv zeta in CHK.
  apply wt_program_intro. intros id fd IN.
  exploit check_all_sound. eexact CHK. eexact IN. cbv beta iota. intros C.
  eapply check_wt_fundef_sound; eauto.
Qed.

(** * Functions *)

Lemma check_functions_sound:
  forall (p: program),
  check_functions p (prog_defmap p) = OK tt ->
  forall id f, In (id, Gfun (Internal f)) p.(prog_defs) -> wf_function p f.
Proof.
  intros p CHK id f IN. unfold check_functions in CHK.
  exploit check_all_sound. eexact CHK. eexact IN. cbv beta iota. intros C.
  CheckInv. apply check_function_sound; auto.
Qed.

(** * Clauses on the global definitions of a program *)

Lemma check_externals_well_declared_sound:
  forall (p: program),
  check_externals_well_declared p = OK tt -> externals_well_declared p.
Proof.
  unfold check_externals_well_declared, externals_well_declared;
  intros p CHK id ef targs tres cc IN.
  exploit check_all_sound. eexact CHK. eexact IN. cbv beta iota. intros C.
  CheckInv. auto.
Qed.

Lemma check_helpers_declared_sound:
  forall (p: program),
  check_helpers_declared (prog_defmap p) = OK tt -> helpers_declared p.
Proof.
  unfold check_helpers_declared, helpers_declared; intros p CHK name sg IN.
  cbv zeta in CHK.
  exploit check_all_sound. eexact CHK. eexact IN. simpl. intros C.
  CheckInv. apply existsb_exists in COND. destruct COND as ([id g] & IN' & R).
  unfold runtime_declared in R. simpl in R.
  destruct g as [ [ f | ef targs tres cc ] | v ]; try discriminate.
  destruct ef; try discriminate. InvBooleans. subst.
  exists id, targs, tres, cc. apply PTree.elements_complete; auto.
Qed.

Lemma check_public_defined_sound:
  forall (p: program),
  check_public_defined p (prog_defmap p) = OK tt -> public_defined p.
Proof.
  unfold check_public_defined, public_defined; intros p CHK id IN.
  exploit check_all_sound. eexact CHK. eexact IN. cbv beta. intros C.
  CheckInv. apply defined_b_sound; auto.
Qed.

Lemma check_init_refs_ok_sound:
  forall (p: program),
  check_init_refs_ok p (prog_defmap p) = OK tt -> init_refs_ok p.
Proof.
  unfold check_init_refs_ok, init_refs_ok; intros p CHK id v id' ofs IN1 IN2.
  exploit check_all_sound. eexact CHK. eexact IN1. cbv beta iota. intros C.
  exploit check_all_sound. eexact C. eexact IN2. cbv beta iota. intros C'.
  CheckInv. InvBooleans. split.
- apply defined_b_sound; auto.
- apply known_runtime_b_false. apply negb_true_iff; auto.
Qed.

Lemma check_defs_count_bounded_sound:
  forall (p: program),
  check_defs_count_bounded p = OK tt -> defs_count_bounded p.
Proof.
  unfold check_defs_count_bounded, defs_count_bounded; intros p CHK.
  CheckInv. auto.
Qed.

(** * Well-formed programs *)

(** The soundness of [check_program] follows from the soundness of the
  check of the typing of expressions. *)

Theorem check_program_sound_derive:
  check_wt_expr_sound_statement -> check_program_sound_statement.
Proof.
  intros EXPR p CHK.
  unfold check_program in CHK. cbv zeta in CHK. CheckInv.
  split; [ | split; [ | split; [ | split; [ | split; [ | split ] ] ] ] ].
- apply check_wt_program_sound; auto.
- apply check_functions_sound; auto.
- apply check_externals_well_declared_sound; auto.
- apply check_helpers_declared_sound; auto.
- apply check_public_defined_sound; auto.
- apply check_init_refs_ok_sound; auto.
- apply check_defs_count_bounded_sound; auto.
Qed.
