(** The clause of CompCert C on the size of a function: the weight of
  the CminorSel expressions that the constructors of [SelectOp]
  build.

  [Selection] translates a Cminor operator with a constructor of
  [SelectOp], of [SplitLong], of [SelectLong] or of [SelectDiv].  A
  constructor chooses the CminorSel expression from the shapes of its
  arguments.  This file is about the constructors of [SelectOp] that
  the translation of an expression, of a load, of a store and of a
  condition calls, and about the five constructors of [SplitLong]
  that [Selection] calls on x86-64, where a 64-bit integer is one
  value: [longuoffloat], [floatoflongu], [longuofsingle],
  [singleoflongu] and [lowlong].

  The file defines [sel_calls_ok], the test that an expression holds
  no builtin expression and that the signature of every call of the
  run-time library in the expression passes
  [Csizecomplete_measures.sig_ok].  An expression that passes the
  test names no debug variable ([sel_calls_ok_debug]) and passes the
  test of the signatures ([sel_calls_ok_sigs]).

  For each constructor [c], the file proves two lemmas.
  - [c_weight]: the weight [Csizecomplete_measures.sel_wexpr] of the
    result is at most the sum of the weights of the arguments plus a
    constant.  The constant is 5, the weight of one operation, except
    in these cases.  An immediate shift ([shlimm], [shruimm],
    [shrimm]): 10, for a shift amount that is out of range and
    becomes a constant operand.  A multiplication by a constant
    ([mulimm_base], [mulimm]): 35, and for [mul] 30 more than the two
    arguments.  The conversions [intuoffloat] and [floatofintu]: 10;
    [intuofsingle] and [singleofintu]: 15; [longuofsingle]: 10.  The
    address of a symbol ([addrsymbol]) weighs at most 10, for both
    answers of [symbol_is_relocatable].
  - [c_calls_ok]: the result passes [sel_calls_ok] if the arguments
    pass it.
  [addressing] returns an addressing mode and its arguments: the
  lemmas bound the weight of the load ([addressing_weight_load]) and
  of the store ([addressing_weight_store]) that have these
  arguments.

  The file also defines the tactics of these proofs: [Cases], the
  case analysis on every test of the goal; [wuse1] and [wuse2], which
  add the weight lemma of a constructor for each of its applications
  in the goal; [wfin], which proves an inequality between weights;
  [cfin], which proves that an expression passes [sel_calls_ok]. *)

Require Import Coqlib AST Integers Floats.
Require Import Op CminorSel.
Require Import SelectOp SplitLong.
Require RTLgencomplete_support.
Require Import Csizecomplete_measures Csizecomplete_support.

Local Open Scope cminorsel_scope.
Local Open Scope Z_scope.

(** * The calls of an expression *)

(** [sel_calls_ok a] is true when the expression [a] contains no builtin
  expression and the signature of every call of the run-time library
  in [a] passes [sig_ok]. *)

Fixpoint sel_calls_ok (a: expr) : bool :=
  match a with
  | Evar _ | Eletvar _ => true
  | Eop _ al | Eload _ _ al => sel_calls_ok_list al
  | Econdition c b d => sel_calls_ok_cond c && sel_calls_ok b && sel_calls_ok d
  | Elet b c => sel_calls_ok b && sel_calls_ok c
  | Ebuiltin _ _ => false
  | Eexternal _ sg al => sig_ok sg && sel_calls_ok_list al
  end

with sel_calls_ok_list (al: exprlist) : bool :=
  match al with
  | Enil => true
  | Econs a bl => sel_calls_ok a && sel_calls_ok_list bl
  end

with sel_calls_ok_cond (c: condexpr) : bool :=
  match c with
  | CEcond _ al => sel_calls_ok_list al
  | CEcondition a b d => sel_calls_ok_cond a && sel_calls_ok_cond b && sel_calls_ok_cond d
  | CElet a b => sel_calls_ok a && sel_calls_ok_cond b
  end.

(** An expression that passes the test names no debug variable, and
  its signatures pass the test of [Csizecomplete_measures]. *)

Lemma sel_calls_ok_debug_sigs:
  (forall a, sel_calls_ok a = true -> sel_dexpr a = nil /\ sel_sexpr a = true)
  /\ (forall al, sel_calls_ok_list al = true ->
                 sel_dexprlist al = nil /\ sel_sexprlist al = true)
  /\ (forall c, sel_calls_ok_cond c = true -> sel_dcond c = nil /\ sel_scond c = true).
Proof.
  apply RTLgencomplete_support.expr_exprlist_condexpr_ind; intros;
  cbn [sel_calls_ok sel_calls_ok_list sel_calls_ok_cond
       sel_dexpr sel_dexprlist sel_dcond sel_sexpr sel_sexprlist sel_scond] in *;
  try discriminate;
  repeat match goal with
         | H: _ && _ = true |- _ => apply andb_prop in H; destruct H
         end;
  repeat match goal with
         | IH: ?P = true -> _ /\ _, H: ?P = true |- _ =>
             let D := fresh "D" in let S := fresh "S" in
             destruct (IH H) as [D S]; clear IH; rewrite ?D, ?S
         end;
  repeat match goal with
         | H: sig_ok _ = true |- _ => rewrite H; clear H
         end;
  auto.
Qed.

Lemma sel_calls_ok_debug:
  forall a, sel_calls_ok a = true -> sel_dexpr a = nil.
Proof.
  intros a H. exact (proj1 (proj1 sel_calls_ok_debug_sigs a H)).
Qed.

Lemma sel_calls_ok_sigs:
  forall a, sel_calls_ok a = true -> sel_sexpr a = true.
Proof.
  intros a H. exact (proj2 (proj1 sel_calls_ok_debug_sigs a H)).
Qed.

Lemma sel_calls_ok_list_debug:
  forall al, sel_calls_ok_list al = true -> sel_dexprlist al = nil.
Proof.
  intros al H. exact (proj1 (proj1 (proj2 sel_calls_ok_debug_sigs) al H)).
Qed.

Lemma sel_calls_ok_list_sigs:
  forall al, sel_calls_ok_list al = true -> sel_sexprlist al = true.
Proof.
  intros al H. exact (proj2 (proj1 (proj2 sel_calls_ok_debug_sigs) al H)).
Qed.

Lemma sel_calls_ok_cond_debug:
  forall c, sel_calls_ok_cond c = true -> sel_dcond c = nil.
Proof.
  intros c H. exact (proj1 (proj2 (proj2 sel_calls_ok_debug_sigs) c H)).
Qed.

Lemma sel_calls_ok_cond_sigs:
  forall c, sel_calls_ok_cond c = true -> sel_scond c = true.
Proof.
  intros c H. exact (proj2 (proj2 (proj2 sel_calls_ok_debug_sigs) c H)).
Qed.

(** * Tactics *)

(** On x86-64, a 64-bit integer is not split into two 32-bit halves:
  [splitlong_false] reduces the tests of [Archi.splitlong]. *)

Ltac splitlong_false := change Archi.splitlong with false; cbv iota.

(** Case analysis on every test and on every [match] of the goal
  whose argument has no bound variable. *)

Ltac Cases :=
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c
         | |- context [match ?m with _ => _ end] => destruct m
         end.

(** The weights of the goal, reduced on the constructors of the
  expressions. *)

Ltac wnorm := cbn [sel_wexpr sel_wexprlist sel_wcond sel_len].

(** [wuse1 f lem] and [wuse2 f lem] add to the goal the lemma [lem] on
  the weight of the result of the constructor [f], of one or of two
  arguments, for each application of [f] whose weight the goal
  holds, and replace this weight by a variable. *)

Ltac wuse1 f lem :=
  wnorm;
  repeat match goal with
         | |- context [sel_wexpr (f ?x)] =>
             generalize (lem x); generalize (sel_wexpr (f x)); intro
         end.

Ltac wuse2 f lem :=
  wnorm;
  repeat match goal with
         | |- context [sel_wexpr (f ?x ?y)] =>
             generalize (lem x y); generalize (sel_wexpr (f x y)); intro
         end.

(** [wfin] proves an inequality between weights: every weight that is
  left in the goal becomes a variable that is at least the least
  weight of its kind, and the goal becomes linear arithmetic. *)

Ltac wfin :=
  wnorm;
  repeat match goal with
         | |- context [sel_wexpr ?e] =>
             generalize (sel_wexpr_least e); generalize (sel_wexpr e); intro
         | |- context [sel_wexprlist ?al] =>
             generalize (sel_wexprlist_pos al); generalize (sel_wexprlist al); intro
         | |- context [sel_len ?al] =>
             generalize (sel_len_pos al); generalize (sel_len al); intro
         end;
  unfold uses_weight; intros; lia.

(** [cfin] proves that an expression passes [sel_calls_ok]: the
  hypotheses on the arguments are split into hypotheses on their
  parts, the goal is split into goals on the parts of the expression,
  and the lemmas of the hint database [selcalls] prove the goals on
  the results of the constructors. *)

Create HintDb selcalls.

Ltac cnorm := cbn [sel_calls_ok sel_calls_ok_list sel_calls_ok_cond].

Ltac csplit :=
  repeat (cnorm;
          match goal with
          | |- _ && _ = true => apply andb_true_intro; split
          end);
  cnorm;
  try match goal with
      | |- true = true => reflexivity
      | |- sig_ok _ = true => reflexivity
      end;
  try assumption.

Ltac cfin :=
  cbn [sel_calls_ok sel_calls_ok_list sel_calls_ok_cond] in *;
  repeat match goal with
         | H: _ && _ = true |- _ => apply andb_prop in H; destruct H
         end;
  csplit; solve [auto 10 with selcalls].

Global Hint Extern 1 (sel_calls_ok _ = true) => progress csplit : selcalls.

(** * Constants *)

Lemma addrsymbol_weight:
  forall id ofs, sel_wexpr (addrsymbol id ofs) <= 10.
Proof.
  intros. unfold addrsymbol. Cases; wfin.
Qed.

Lemma addrsymbol_calls_ok:
  forall id ofs, sel_calls_ok (addrsymbol id ofs) = true.
Proof.
  intros. unfold addrsymbol. Cases; reflexivity.
Qed.

Lemma addrstack_weight:
  forall ofs, sel_wexpr (addrstack ofs) <= 5.
Proof.
  intros. unfold addrstack. wfin.
Qed.

Lemma addrstack_calls_ok:
  forall ofs, sel_calls_ok (addrstack ofs) = true.
Proof.
  reflexivity.
Qed.

(** * Integer operations *)

Lemma notint_weight:
  forall e, sel_wexpr (notint e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold notint. Cases; wfin.
Qed.

Lemma notint_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (notint e) = true.
Proof.
  intros. unfold notint. Cases; cfin.
Qed.

Lemma addimm_weight:
  forall n e, sel_wexpr (addimm n e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold addimm. Cases; wfin.
Qed.

Lemma addimm_calls_ok:
  forall n e, sel_calls_ok e = true -> sel_calls_ok (addimm n e) = true.
Proof.
  intros. unfold addimm. Cases; cfin.
Qed.

Global Hint Resolve notint_calls_ok addimm_calls_ok: selcalls.

Lemma add_weight:
  forall e1 e2, sel_wexpr (add e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold add. Cases; wuse2 addimm addimm_weight; wfin.
Qed.

Lemma add_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (add e1 e2) = true.
Proof.
  intros. unfold add. Cases; cfin.
Qed.

Lemma negint_weight:
  forall e, sel_wexpr (negint e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold negint. Cases; wfin.
Qed.

Lemma negint_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (negint e) = true.
Proof.
  intros. unfold negint. Cases; cfin.
Qed.

Lemma sub_weight:
  forall e1 e2, sel_wexpr (sub e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold sub. Cases; wuse2 addimm addimm_weight; wfin.
Qed.

Lemma sub_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (sub e1 e2) = true.
Proof.
  intros. unfold sub. Cases; cfin.
Qed.

Global Hint Resolve add_calls_ok negint_calls_ok sub_calls_ok: selcalls.

(** An immediate shift whose amount is out of range is the shift
  operation applied to the amount as a constant: the result then
  weighs 10 more than the argument. *)

Lemma shlimm_weight:
  forall e n, sel_wexpr (shlimm e n) <= 10 + sel_wexpr e.
Proof.
  intros. unfold shlimm. Cases; wfin.
Qed.

Lemma shlimm_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (shlimm e n) = true.
Proof.
  intros. unfold shlimm. Cases; cfin.
Qed.

Lemma shruimm_weight:
  forall e n, sel_wexpr (shruimm e n) <= 10 + sel_wexpr e.
Proof.
  intros. unfold shruimm. Cases; wfin.
Qed.

Lemma shruimm_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (shruimm e n) = true.
Proof.
  intros. unfold shruimm. Cases; cfin.
Qed.

Lemma shrimm_weight:
  forall e n, sel_wexpr (shrimm e n) <= 10 + sel_wexpr e.
Proof.
  intros. unfold shrimm. Cases; wfin.
Qed.

Lemma shrimm_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (shrimm e n) = true.
Proof.
  intros. unfold shrimm. Cases; cfin.
Qed.

Global Hint Resolve shlimm_calls_ok shruimm_calls_ok shrimm_calls_ok: selcalls.

(** A multiplication by a constant that has two bits set is the sum
  of two shifts of the argument, which a [Elet] binds: 35 more than
  the argument. *)

Lemma mulimm_base_weight:
  forall n e, sel_wexpr (mulimm_base n e) <= 35 + sel_wexpr e.
Proof.
  intros. unfold mulimm_base.
  Cases; wuse2 add add_weight; wuse2 shlimm shlimm_weight; wfin.
Qed.

Lemma mulimm_base_calls_ok:
  forall n e, sel_calls_ok e = true -> sel_calls_ok (mulimm_base n e) = true.
Proof.
  intros. unfold mulimm_base. Cases; cfin.
Qed.

Global Hint Resolve mulimm_base_calls_ok: selcalls.

Lemma mulimm_weight:
  forall n e, sel_wexpr (mulimm n e) <= 35 + sel_wexpr e.
Proof.
  intros. unfold mulimm.
  Cases; wuse2 addimm addimm_weight; wuse2 mulimm_base mulimm_base_weight; wfin.
Qed.

Lemma mulimm_calls_ok:
  forall n e, sel_calls_ok e = true -> sel_calls_ok (mulimm n e) = true.
Proof.
  intros. unfold mulimm. Cases; cfin.
Qed.

Global Hint Resolve mulimm_calls_ok: selcalls.

(** A multiplication of which one argument is a constant, of weight
  5, weighs at most 35 more than the other argument. *)

Lemma mul_weight:
  forall e1 e2, sel_wexpr (mul e1 e2) <= 30 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold mul. Cases; wuse2 mulimm mulimm_weight; wfin.
Qed.

Lemma mul_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (mul e1 e2) = true.
Proof.
  intros. unfold mul. Cases; cfin.
Qed.

Lemma mulhs_weight:
  forall e1 e2, sel_wexpr (mulhs e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold mulhs. wfin.
Qed.

Lemma mulhs_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (mulhs e1 e2) = true.
Proof.
  intros. unfold mulhs. cfin.
Qed.

Lemma mulhu_weight:
  forall e1 e2, sel_wexpr (mulhu e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold mulhu. wfin.
Qed.

Lemma mulhu_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (mulhu e1 e2) = true.
Proof.
  intros. unfold mulhu. cfin.
Qed.

Global Hint Resolve mul_calls_ok mulhs_calls_ok mulhu_calls_ok: selcalls.

(** * Bitwise operations *)

Lemma andimm_weight:
  forall n e, sel_wexpr (andimm n e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold andimm. Cases; wfin.
Qed.

Lemma andimm_calls_ok:
  forall n e, sel_calls_ok e = true -> sel_calls_ok (andimm n e) = true.
Proof.
  intros. unfold andimm. Cases; cfin.
Qed.

Global Hint Resolve andimm_calls_ok: selcalls.

Lemma and_weight:
  forall e1 e2, sel_wexpr (and e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold and. Cases; wuse2 andimm andimm_weight; wfin.
Qed.

Lemma and_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (and e1 e2) = true.
Proof.
  intros. unfold and. Cases; cfin.
Qed.

Lemma orimm_weight:
  forall n e, sel_wexpr (orimm n e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold orimm. Cases; wfin.
Qed.

Lemma orimm_calls_ok:
  forall n e, sel_calls_ok e = true -> sel_calls_ok (orimm n e) = true.
Proof.
  intros. unfold orimm. Cases; cfin.
Qed.

Global Hint Resolve orimm_calls_ok: selcalls.

Lemma or_weight:
  forall e1 e2, sel_wexpr (or e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold or. Cases; wuse2 orimm orimm_weight; wfin.
Qed.

Lemma or_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (or e1 e2) = true.
Proof.
  intros. unfold or. Cases; cfin.
Qed.

Lemma xorimm_weight:
  forall n e, sel_wexpr (xorimm n e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold xorimm. Cases; wfin.
Qed.

Lemma xorimm_calls_ok:
  forall n e, sel_calls_ok e = true -> sel_calls_ok (xorimm n e) = true.
Proof.
  intros. unfold xorimm. Cases; cfin.
Qed.

Global Hint Resolve xorimm_calls_ok: selcalls.

Lemma xor_weight:
  forall e1 e2, sel_wexpr (xor e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold xor. Cases; wuse2 xorimm xorimm_weight; wfin.
Qed.

Lemma xor_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (xor e1 e2) = true.
Proof.
  intros. unfold xor. Cases; cfin.
Qed.

Global Hint Resolve and_calls_ok or_calls_ok xor_calls_ok: selcalls.

(** * Divisions, moduli and shifts *)

Lemma divu_base_weight:
  forall e1 e2, sel_wexpr (divu_base e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold divu_base. wfin.
Qed.

Lemma divu_base_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (divu_base e1 e2) = true.
Proof.
  intros. unfold divu_base. cfin.
Qed.

Lemma modu_base_weight:
  forall e1 e2, sel_wexpr (modu_base e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold modu_base. wfin.
Qed.

Lemma modu_base_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (modu_base e1 e2) = true.
Proof.
  intros. unfold modu_base. cfin.
Qed.

Lemma divs_base_weight:
  forall e1 e2, sel_wexpr (divs_base e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold divs_base. wfin.
Qed.

Lemma divs_base_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (divs_base e1 e2) = true.
Proof.
  intros. unfold divs_base. cfin.
Qed.

Lemma mods_base_weight:
  forall e1 e2, sel_wexpr (mods_base e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold mods_base. wfin.
Qed.

Lemma mods_base_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (mods_base e1 e2) = true.
Proof.
  intros. unfold mods_base. cfin.
Qed.

Lemma shrximm_weight:
  forall e n, sel_wexpr (shrximm e n) <= 5 + sel_wexpr e.
Proof.
  intros. unfold shrximm. Cases; wfin.
Qed.

Lemma shrximm_calls_ok:
  forall e n, sel_calls_ok e = true -> sel_calls_ok (shrximm e n) = true.
Proof.
  intros. unfold shrximm. Cases; cfin.
Qed.

Global Hint Resolve divu_base_calls_ok modu_base_calls_ok divs_base_calls_ok
                    mods_base_calls_ok shrximm_calls_ok: selcalls.

(** A shift by a constant, of weight 5, is an immediate shift. *)

Lemma shl_weight:
  forall e1 e2, sel_wexpr (shl e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold shl. Cases; wuse2 shlimm shlimm_weight; wfin.
Qed.

Lemma shl_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (shl e1 e2) = true.
Proof.
  intros. unfold shl. Cases; cfin.
Qed.

Lemma shr_weight:
  forall e1 e2, sel_wexpr (shr e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold shr. Cases; wuse2 shrimm shrimm_weight; wfin.
Qed.

Lemma shr_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (shr e1 e2) = true.
Proof.
  intros. unfold shr. Cases; cfin.
Qed.

Lemma shru_weight:
  forall e1 e2, sel_wexpr (shru e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold shru. Cases; wuse2 shruimm shruimm_weight; wfin.
Qed.

Lemma shru_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (shru e1 e2) = true.
Proof.
  intros. unfold shru. Cases; cfin.
Qed.

Global Hint Resolve shl_calls_ok shr_calls_ok shru_calls_ok: selcalls.

(** * Floating-point arithmetic *)

Lemma negf_weight:
  forall e, sel_wexpr (negf e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold negf. wfin.
Qed.

Lemma negf_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (negf e) = true.
Proof.
  intros. unfold negf. cfin.
Qed.

Lemma absf_weight:
  forall e, sel_wexpr (absf e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold absf. wfin.
Qed.

Lemma absf_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (absf e) = true.
Proof.
  intros. unfold absf. cfin.
Qed.

Lemma addf_weight:
  forall e1 e2, sel_wexpr (addf e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold addf. wfin.
Qed.

Lemma addf_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (addf e1 e2) = true.
Proof.
  intros. unfold addf. cfin.
Qed.

Lemma subf_weight:
  forall e1 e2, sel_wexpr (subf e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold subf. wfin.
Qed.

Lemma subf_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (subf e1 e2) = true.
Proof.
  intros. unfold subf. cfin.
Qed.

Lemma mulf_weight:
  forall e1 e2, sel_wexpr (mulf e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold mulf. wfin.
Qed.

Lemma mulf_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (mulf e1 e2) = true.
Proof.
  intros. unfold mulf. cfin.
Qed.

Lemma negfs_weight:
  forall e, sel_wexpr (negfs e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold negfs. wfin.
Qed.

Lemma negfs_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (negfs e) = true.
Proof.
  intros. unfold negfs. cfin.
Qed.

Lemma absfs_weight:
  forall e, sel_wexpr (absfs e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold absfs. wfin.
Qed.

Lemma absfs_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (absfs e) = true.
Proof.
  intros. unfold absfs. cfin.
Qed.

Lemma addfs_weight:
  forall e1 e2, sel_wexpr (addfs e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold addfs. wfin.
Qed.

Lemma addfs_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (addfs e1 e2) = true.
Proof.
  intros. unfold addfs. cfin.
Qed.

Lemma subfs_weight:
  forall e1 e2, sel_wexpr (subfs e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold subfs. wfin.
Qed.

Lemma subfs_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (subfs e1 e2) = true.
Proof.
  intros. unfold subfs. cfin.
Qed.

Lemma mulfs_weight:
  forall e1 e2, sel_wexpr (mulfs e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold mulfs. wfin.
Qed.

Lemma mulfs_calls_ok:
  forall e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (mulfs e1 e2) = true.
Proof.
  intros. unfold mulfs. cfin.
Qed.

Global Hint Resolve negf_calls_ok absf_calls_ok addf_calls_ok subf_calls_ok mulf_calls_ok
                    negfs_calls_ok absfs_calls_ok addfs_calls_ok subfs_calls_ok
                    mulfs_calls_ok: selcalls.

(** * Comparisons *)

Lemma compimm_weight:
  forall default sem c e n,
  sel_wexpr (compimm default sem c e n) <= 5 + sel_wexpr e.
Proof.
  intros. unfold compimm. Cases; wfin.
Qed.

Lemma compimm_calls_ok:
  forall default sem c e n,
  sel_calls_ok e = true -> sel_calls_ok (compimm default sem c e n) = true.
Proof.
  intros. unfold compimm. Cases; cfin.
Qed.

Global Hint Resolve compimm_calls_ok: selcalls.

Lemma comp_weight:
  forall c e1 e2, sel_wexpr (comp c e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold comp. Cases;
  try match goal with
      | |- context [sel_wexpr (compimm ?d ?s ?c' ?e ?n)] =>
          generalize (compimm_weight d s c' e n)
      end;
  wfin.
Qed.

Lemma comp_calls_ok:
  forall c e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (comp c e1 e2) = true.
Proof.
  intros. unfold comp. Cases; cfin.
Qed.

Lemma compu_weight:
  forall c e1 e2, sel_wexpr (compu c e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold compu. Cases;
  try match goal with
      | |- context [sel_wexpr (compimm ?d ?s ?c' ?e ?n)] =>
          generalize (compimm_weight d s c' e n)
      end;
  wfin.
Qed.

Lemma compu_calls_ok:
  forall c e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (compu c e1 e2) = true.
Proof.
  intros. unfold compu. Cases; cfin.
Qed.

Lemma compf_weight:
  forall c e1 e2, sel_wexpr (compf c e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold compf. wfin.
Qed.

Lemma compf_calls_ok:
  forall c e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (compf c e1 e2) = true.
Proof.
  intros. unfold compf. cfin.
Qed.

Lemma compfs_weight:
  forall c e1 e2, sel_wexpr (compfs c e1 e2) <= 5 + sel_wexpr e1 + sel_wexpr e2.
Proof.
  intros. unfold compfs. wfin.
Qed.

Lemma compfs_calls_ok:
  forall c e1 e2, sel_calls_ok e1 = true -> sel_calls_ok e2 = true ->
  sel_calls_ok (compfs c e1 e2) = true.
Proof.
  intros. unfold compfs. cfin.
Qed.

Global Hint Resolve comp_calls_ok compu_calls_ok compf_calls_ok compfs_calls_ok: selcalls.

(** * Conversions between integers *)

Lemma cast8unsigned_weight:
  forall e, sel_wexpr (cast8unsigned e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold cast8unsigned. Cases; wuse2 andimm andimm_weight; wfin.
Qed.

Lemma cast8unsigned_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (cast8unsigned e) = true.
Proof.
  intros. unfold cast8unsigned. Cases; cfin.
Qed.

Lemma cast8signed_weight:
  forall e, sel_wexpr (cast8signed e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold cast8signed. Cases; wfin.
Qed.

Lemma cast8signed_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (cast8signed e) = true.
Proof.
  intros. unfold cast8signed. Cases; cfin.
Qed.

Lemma cast16unsigned_weight:
  forall e, sel_wexpr (cast16unsigned e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold cast16unsigned. Cases; wuse2 andimm andimm_weight; wfin.
Qed.

Lemma cast16unsigned_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (cast16unsigned e) = true.
Proof.
  intros. unfold cast16unsigned. Cases; cfin.
Qed.

Lemma cast16signed_weight:
  forall e, sel_wexpr (cast16signed e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold cast16signed. Cases; wfin.
Qed.

Lemma cast16signed_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (cast16signed e) = true.
Proof.
  intros. unfold cast16signed. Cases; cfin.
Qed.

Global Hint Resolve cast8unsigned_calls_ok cast8signed_calls_ok cast16unsigned_calls_ok
                    cast16signed_calls_ok: selcalls.

(** * Conversions between integers and floating-point numbers *)

Lemma singleoffloat_weight:
  forall e, sel_wexpr (singleoffloat e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold singleoffloat. wfin.
Qed.

Lemma singleoffloat_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (singleoffloat e) = true.
Proof.
  intros. unfold singleoffloat. cfin.
Qed.

Lemma floatofsingle_weight:
  forall e, sel_wexpr (floatofsingle e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold floatofsingle. wfin.
Qed.

Lemma floatofsingle_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (floatofsingle e) = true.
Proof.
  intros. unfold floatofsingle. cfin.
Qed.

Lemma intoffloat_weight:
  forall e, sel_wexpr (intoffloat e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold intoffloat. wfin.
Qed.

Lemma intoffloat_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (intoffloat e) = true.
Proof.
  intros. unfold intoffloat. cfin.
Qed.

Lemma floatofint_weight:
  forall e, sel_wexpr (floatofint e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold floatofint. Cases; wfin.
Qed.

Lemma floatofint_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (floatofint e) = true.
Proof.
  intros. unfold floatofint. Cases; cfin.
Qed.

Global Hint Resolve singleoffloat_calls_ok floatofsingle_calls_ok intoffloat_calls_ok
                    floatofint_calls_ok: selcalls.

(** The conversions with unsigned 32-bit integers go through 64-bit
  integers: two operations. *)

Lemma intuoffloat_weight:
  forall e, sel_wexpr (intuoffloat e) <= 10 + sel_wexpr e.
Proof.
  intros. unfold intuoffloat. splitlong_false. wfin.
Qed.

Lemma intuoffloat_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (intuoffloat e) = true.
Proof.
  intros. unfold intuoffloat. splitlong_false. cfin.
Qed.

Lemma floatofintu_weight:
  forall e, sel_wexpr (floatofintu e) <= 10 + sel_wexpr e.
Proof.
  intros. unfold floatofintu. splitlong_false. Cases; wfin.
Qed.

Lemma floatofintu_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (floatofintu e) = true.
Proof.
  intros. unfold floatofintu. splitlong_false. Cases; cfin.
Qed.

Lemma intofsingle_weight:
  forall e, sel_wexpr (intofsingle e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold intofsingle. wfin.
Qed.

Lemma intofsingle_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (intofsingle e) = true.
Proof.
  intros. unfold intofsingle. cfin.
Qed.

Lemma singleofint_weight:
  forall e, sel_wexpr (singleofint e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold singleofint. Cases; wfin.
Qed.

Lemma singleofint_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (singleofint e) = true.
Proof.
  intros. unfold singleofint. Cases; cfin.
Qed.

Global Hint Resolve intuoffloat_calls_ok floatofintu_calls_ok intofsingle_calls_ok
                    singleofint_calls_ok: selcalls.

(** The conversions between unsigned 32-bit integers and
  single-precision numbers go through double-precision numbers:
  three operations. *)

Lemma intuofsingle_weight:
  forall e, sel_wexpr (intuofsingle e) <= 15 + sel_wexpr e.
Proof.
  intros. unfold intuofsingle.
  wuse1 intuoffloat intuoffloat_weight; wuse1 floatofsingle floatofsingle_weight; wfin.
Qed.

Lemma intuofsingle_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (intuofsingle e) = true.
Proof.
  intros. unfold intuofsingle. cfin.
Qed.

Lemma singleofintu_weight:
  forall e, sel_wexpr (singleofintu e) <= 15 + sel_wexpr e.
Proof.
  intros. unfold singleofintu.
  Cases; wuse1 singleoffloat singleoffloat_weight; wuse1 floatofintu floatofintu_weight; wfin.
Qed.

Lemma singleofintu_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (singleofintu e) = true.
Proof.
  intros. unfold singleofintu. Cases; cfin.
Qed.

Global Hint Resolve intuofsingle_calls_ok singleofintu_calls_ok: selcalls.

(** * Addressing modes *)

(** [addressing chunk e] returns the arguments of [e] when [e] is the
  computation of an address that fits an addressing mode, and [e]
  alone otherwise.  A load of these arguments weighs at most 5 more
  than [e], and so does a store, which reads one more register than
  the arguments. *)

Lemma addressing_weight_load:
  forall chunk e,
  uses_weight (sel_len (snd (addressing chunk e)))
  + sel_wexprlist (snd (addressing chunk e)) <= 5 + sel_wexpr e.
Proof.
  intros. unfold addressing. Cases; cbn [snd]; wfin.
Qed.

Lemma addressing_weight_store:
  forall chunk e,
  uses_weight (sel_len (snd (addressing chunk e)) + 1)
  + sel_wexprlist (snd (addressing chunk e)) <= 5 + sel_wexpr e.
Proof.
  intros. unfold addressing. Cases; cbn [snd]; wfin.
Qed.

Lemma addressing_calls_ok:
  forall chunk e, sel_calls_ok e = true ->
  sel_calls_ok_list (snd (addressing chunk e)) = true.
Proof.
  intros. unfold addressing. Cases; cbn [snd]; cfin.
Qed.

(** * The constructors of [SplitLong] that x86-64 uses *)

(** The conversions between unsigned 64-bit integers and
  floating-point numbers are calls of the run-time library, whose
  signatures have no argument of type [Xany32]. *)

Section SPLITLONG.

Context {hf: helper_functions}.

Lemma longuoffloat_weight:
  forall e, sel_wexpr (longuoffloat e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold longuoffloat. wfin.
Qed.

Lemma longuoffloat_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (longuoffloat e) = true.
Proof.
  intros. unfold longuoffloat. cfin.
Qed.

Lemma floatoflongu_weight:
  forall e, sel_wexpr (floatoflongu e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold floatoflongu. wfin.
Qed.

Lemma floatoflongu_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (floatoflongu e) = true.
Proof.
  intros. unfold floatoflongu. cfin.
Qed.

Lemma longuofsingle_weight:
  forall e, sel_wexpr (longuofsingle e) <= 10 + sel_wexpr e.
Proof.
  intros. unfold longuofsingle, longuoffloat, floatofsingle. wfin.
Qed.

Lemma longuofsingle_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (longuofsingle e) = true.
Proof.
  intros. unfold longuofsingle, longuoffloat, floatofsingle. cfin.
Qed.

Lemma singleoflongu_weight:
  forall e, sel_wexpr (singleoflongu e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold singleoflongu. wfin.
Qed.

Lemma singleoflongu_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (singleoflongu e) = true.
Proof.
  intros. unfold singleoflongu. cfin.
Qed.

Lemma lowlong_weight:
  forall e, sel_wexpr (lowlong e) <= 5 + sel_wexpr e.
Proof.
  intros. unfold lowlong. Cases; wfin.
Qed.

Lemma lowlong_calls_ok:
  forall e, sel_calls_ok e = true -> sel_calls_ok (lowlong e) = true.
Proof.
  intros. unfold lowlong. Cases; cfin.
Qed.

End SPLITLONG.

Global Hint Resolve longuoffloat_calls_ok floatoflongu_calls_ok longuofsingle_calls_ok
                    singleoflongu_calls_ok lowlong_calls_ok: selcalls.
