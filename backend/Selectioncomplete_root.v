(** Completeness of the pass [Selection]: the proof of the statement
  [Selectioncomplete.transf_program_complete].

  [Selectioncomplete_support] defines the invariant that every
  CminorSel expression and statement built by the pass satisfies, and
  proves the parts of the statement that do not depend on the selection
  of operators.  [Selectioncomplete_ops] and [Selectioncomplete_long]
  prove that the selection of operators preserves the invariant,
  [Selectioncomplete_misc], [Selectioncomplete_switch] and
  [Selectioncomplete_stmt] that the other functions of the pass do.
  This file proves the invariant for the translation of expressions and
  of functions, and concludes. *)

Require Import Coqlib Maps Errors AST Linking Integers Builtins Op.
Require Import Cminor CminorSel Cminortyping Switch.
Require Import SelectOp SplitLong SelectLong SelectDiv Selection.
Require Import SplitLongproof SelectSwitchproof Selectionproof.
Require Import Completeness Asmgencomplete Selectioncomplete RTLgencomplete.
Require Import Selectioncomplete_support.
Require Import Selectioncomplete_misc Selectioncomplete_switch Selectioncomplete_stmt.
Require Import Selectioncomplete_ops Selectioncomplete_long.

Local Open Scope cminorsel_scope.

(** * The translation of a constant *)

Lemma sel_constant_good:
  forall (p: Cminor.program) env f le cst,
  (forall id ofs, cst = Cminor.Oaddrsymbol id ofs -> global_usable p id) ->
  good_expr p env f le (sel_constant cst) (type_constant cst).
Proof.
  intros p env f le cst U. destruct cst; simpl.
- auto with good.
- auto with good.
- auto with good.
- change (longconst i) with (Eop (Op.Olongconst i) Enil). auto with good.
- assert (G: global_usable p i) by eauto.
  unfold addrsymbol. destruct (symbol_is_relocatable i).
  + destruct (Ptrofs.eq i0 Ptrofs.zero).
    * auto with good.
    * change (Olea_ptr (Aindexed (Ptrofs.unsigned i0)))
        with (Oleal (Aindexed (Ptrofs.unsigned i0))).
      assert (good_expr p env f le (Eop (Oindirectsymbol i) Enil) Tlong) by auto with good.
      auto with good.
  + change (Olea_ptr (Aglobal i i0)) with (Oleal (Aglobal i i0)). auto with good.
- unfold addrstack. change (Olea_ptr (Ainstack i)) with (Oleal (Ainstack i)). auto with good.
Qed.

(** * The translation of an expression *)

Lemma sel_expr_good:
  forall (p: Cminor.program) (hf: helper_functions) env f,
  helper_functions_declared p hf ->
  forall a t,
  Cminortyping.wt_expr env a t -> sub_expr_wf p f a ->
  forall le, good_expr p env f le (sel_expr a) t.
Proof.
  intros p hf env f HF. induction 1; intros (V & C & G) le; simpl in *.
- apply good_Evar. destruct V as [V _]. apply in_app_or; auto.
- apply sel_constant_good. intros id ofs E; subst c. destruct G as [G _]. exact G.
- eapply sel_unop_good; eauto. apply IHwt_expr. red; tauto.
- assert (G1: good_expr p env f le (sel_expr a1) targ1) by (apply IHwt_expr1; red; tauto).
  assert (G2: good_expr p env f le (sel_expr a2) targ2) by (apply IHwt_expr2; red; tauto).
  destruct (typ_eq targ1 Tlong).
  + subst targ1. eapply sel_binop_long_good; eauto.
  + eapply sel_binop_int_good; eauto.
- assert (G1: good_expr p env f le (sel_expr a1) Tptr) by (apply IHwt_expr; red; tauto).
  destruct (misc_good_holds p env f le) as (ADDR & _).
  destruct (ADDR chunk _ G1) as [GA GG].
  unfold load. destruct (addressing chunk (sel_expr a1)) as [mode args]; simpl in *.
  apply good_Eload; auto. destruct C as [C _]. exact C.
Qed.

(** * The translation of a function *)

(** The translation of a well-formed function succeeds, gives a
  well-formed function of CminorSel, and names usable identifiers of
  the source program alone. *)

Lemma sel_function_good:
  forall (p: Cminor.program) (hf: helper_functions) f,
  helper_functions_declared p hf ->
  Selectioncomplete.wf_function p f ->
  exists tf, sel_function (prog_defmap p) hf f = OK tf
          /\ RTLgencomplete.wf_function tf
          /\ function_refs_ok p tf.
Proof.
  intros p hf f HF WF.
  destruct (type_function_complete f (Selectioncomplete.wf_typing _ _ WF)) as [env TF].
  destruct (type_function_sound _ _ TF) as [_ PARAMS BODY].
  destruct (sel_stmt_good p hf env f (misc_good_holds p env f) (switch_good_holds p env f)
                 (fun le a t W S => sel_expr_good p hf env f HF a t W S le)
                 (Cminor.fn_body f) O BODY (wf_function_sub_stmt_wf p f WF) Sskip)
    as (body' & SS & (GW & GA & GG) & LBL).
  exists (mkfunction (Cminor.fn_sig f) (Cminor.fn_params f) (Cminor.fn_vars f)
                     (Cminor.fn_stackspace f) body').
  split; [|split].
- unfold sel_function. rewrite TF; simpl. rewrite SS; simpl. reflexivity.
- constructor; simpl.
  + exists env; split; auto.
  + eapply all_stmt_mono; [ | | | eexact GA].
    * intros a [A _]. apply (expr_ok'_ok f); auto.
    * auto.
    * intros k s [A _]. apply (stmt_ok'_ok f); auto.
  + rewrite LBL. apply (Selectioncomplete.wf_labels _ _ WF).
  + apply (Selectioncomplete.wf_stackspace _ _ WF).
- split; simpl.
  + exact GG.
  + eapply all_stmt_mono; [ | | | eexact GA].
    * intros a [_ A]; exact A.
    * auto.
    * intros k s [_ A]; exact A.
Qed.

(** * The statement *)

(** [Selection.sel_program] succeeds on every well-formed Cminor
  program, and its output is a well-formed CminorSel program. *)

Theorem transf_program_complete_proved:
  Selectioncomplete.transf_program_complete.
Proof.
  red. intros p WF. apply sel_program_wf; auto.
  intros. apply sel_function_good; auto.
Qed.
