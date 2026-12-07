(** Completeness of the check of the well-formedness of CompCert C
  programs: the clauses on a program. *)

From Coq Require Import String.
Require Import Coqlib Errors Maps Integers AST Values Builtins Iteration.
Require Import Ctypes Cop Csyntax.
Require Import Completeness.
Require Cshmgencomplete Selectioncomplete.
Require Import Ctyping SimplExprcomplete Cwfcheck.
Require Import Cwfcheckcomplete_support Cwfcheckcomplete_function.

Local Open Scope error_monad_scope.

(** This file proves that each check of [Cwfcheck.check_program] on the
  global definitions of a program succeeds when the program satisfies
  the clause of [SimplExprcomplete.wf_program] that it checks. *)

(** * Functions *)

Lemma check_functions_complete:
  forall (p: program),
  (forall id f, In (id, Gfun (Internal f)) p.(prog_defs) -> wf_function p f) ->
  check_functions p (prog_defmap p) = OK tt.
Proof.
  intros p WF. unfold check_functions. apply check_all_complete.
  intros [id [ [f | ef targs tres cc] | v ]] IN; try reflexivity.
  cbv beta iota.
  rewrite check_function_complete by exact (WF id f IN). reflexivity.
Qed.

(** * Clauses on the global definitions of a program *)

Lemma check_externals_well_declared_complete:
  forall (p: program),
  externals_well_declared p -> check_externals_well_declared p = OK tt.
Proof.
  unfold check_externals_well_declared, externals_well_declared; intros p EXT.
  apply check_all_complete.
  intros [id [ [f | ef targs tres cc] | v ]] IN; try reflexivity.
  cbv beta iota. apply pred_dec_true. exact (EXT id ef targs tres cc IN).
Qed.

Lemma check_helpers_declared_complete:
  forall (p: program),
  helpers_declared p -> check_helpers_declared (prog_defmap p) = OK tt.
Proof.
  unfold check_helpers_declared, helpers_declared; intros p HLP. cbv zeta.
  apply check_all_complete. intros [name sg] IN. cbn [fst snd].
  destruct (HLP name sg IN) as (id & targs & tres & cc & D).
  assert (E: existsb (runtime_declared name sg) (PTree.elements (prog_defmap p))
             = true).
  { apply existsb_exists.
    exists (id, Gfun (External (EF_runtime name sg) targs tres cc)). split.
    - apply PTree.elements_correct. exact D.
    - unfold runtime_declared. cbn [snd].
      rewrite ! proj_sumbool_is_true by reflexivity. reflexivity. }
  rewrite E. reflexivity.
Qed.

Lemma check_public_defined_complete:
  forall (p: program),
  public_defined p -> check_public_defined p (prog_defmap p) = OK tt.
Proof.
  unfold check_public_defined, public_defined; intros p PUB.
  apply check_all_complete. intros x IN. cbv beta.
  rewrite defined_b_complete by exact (PUB x IN). reflexivity.
Qed.

Lemma check_init_refs_ok_complete:
  forall (p: program),
  init_refs_ok p -> check_init_refs_ok p (prog_defmap p) = OK tt.
Proof.
  unfold check_init_refs_ok, init_refs_ok; intros p INI.
  apply check_all_complete.
  intros [id [ fd | v ]] IN; try reflexivity.
  cbv beta iota. apply check_all_complete.
  intros i IN'. destruct i as [ | | | | | | | id' ofs ]; try reflexivity.
  destruct (INI id v id' ofs IN IN') as [A B].
  rewrite defined_b_complete by exact A.
  rewrite known_runtime_b_complete by exact B. reflexivity.
Qed.

Lemma check_defs_count_bounded_complete:
  forall (p: program),
  defs_count_bounded p -> check_defs_count_bounded p = OK tt.
Proof.
  unfold check_defs_count_bounded, defs_count_bounded; intros p B.
  apply zle_true. exact B.
Qed.
