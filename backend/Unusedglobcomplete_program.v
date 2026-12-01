(** Completeness of the pass [Unusedglob]: the pass succeeds on a
  well-formed program, and the image of this program is well formed.

  The pass fails in two cases.
  - Its traversal does not end within the number of iterations of
    [PrimIter.iterate].  A step of the traversal reads the definition
    of one identifier that it has reached.  In a well-formed program
    every identifier that it reaches is defined: it names a
    definition or is the entry point.  The traversal therefore
    reaches one identifier per definition at most, and one more, and
    the clause [defs_count_bounded] allows this number of steps.
  - The traversal returns an identifier that is not defined.  The
    same invariant excludes this case.

  The image keeps the definitions whose names the traversal
  returned.  Each clause of the predicate of RTL holds of the image:
  - a function of the image is a function of the program;
  - an identifier that a definition of the image names is among those
    that the traversal returned, and these are defined in the image;
  - the public identifiers are among them too;
  - the image has no more definitions than the program. *)

Require Import Coqlib Errors Maps AST.
Require Import RTL.
Require Import Unusedglob Unusedglobproof.
Require Import Completeness Completeness_transform Tailcallcomplete.
Require Unusedglobcomplete.
Require Import Unusedglobcomplete_iteration Unusedglobcomplete_support.

(** * The traversal *)

(** [p] is a program in which the references of every definition are
  defined.  The invariant of the traversal is that every identifier
  of the workset is defined in [p]. *)

Section TRAVERSAL.

Variable p: RTL.program.

Hypothesis REFS:
  forall id gd id',
  In (id, gd) (prog_defs p) -> ref_def gd id' -> global_defined p id'.

(** A step returns a set of defined identifiers, or a workset that
  satisfies the invariant and whose [seen_minus_todo] is one more. *)

Lemma iter_step_ok:
  forall w: workset,
  set_defined p w ->
  match iter_step (prog_defmap p) w with
  | inl s => set_defined p s
  | inr w' => set_defined p w' /\ seen_minus_todo w' = seen_minus_todo w + 1
  end.
Proof.
  intros w SD. unfold iter_step.
  destruct (w_todo w) as [ | id rem] eqn:TODO.
- exact SD.
- apply add_ref_definition_inv with
    (Added := global_defined p)
    (Inv := fun w': workset =>
              set_defined p w' /\ seen_minus_todo w' = seen_minus_todo w + 1).
  + intros id' w' DEF IW. apply add_workset_ok; auto.
  + intros gd id' E R. apply REFS with id gd; auto. apply in_prog_defmap; auto.
  + split. exact SD.
    unfold seen_minus_todo. rewrite TODO.
    change (Z.of_nat (IS.cardinal (w_seen w)) - Z.of_nat (length rem)
            = Z.of_nat (IS.cardinal (w_seen w)) - Z.of_nat (S (length rem)) + 1).
    lia.
Qed.

(** The initial workset satisfies the invariant, and its set has as
  many identifiers as its list. *)

Lemma initial_workset_ok:
  public_defined p ->
  set_defined p (initial_workset p) /\ seen_minus_todo (initial_workset p) = 0.
Proof.
  intros PUB.
  apply initial_workset_inv with
    (Added := global_defined p)
    (Inv := fun w: workset => set_defined p w /\ seen_minus_todo w = 0).
- intros id w DEF IW. apply add_workset_ok; auto.
- right; auto.
- exact PUB.
- split.
  + intros id IN. simpl in IN. apply ISF.empty_iff in IN. contradiction.
  + reflexivity.
Qed.

(** The traversal returns a set of defined identifiers.  The measure
  of a workset bounds the number of the steps that remain: it is the
  number of the definitions of [p], plus one, minus
  [seen_minus_todo]. *)

Lemma used_globals_succeeds:
  public_defined p -> defs_count_bounded p ->
  exists s, used_globals p (prog_defmap p) = Some s /\ set_defined p s.
Proof.
  intros PUB CNT. destruct (initial_workset_ok PUB) as [SD0 E0].
  unfold used_globals.
  apply iterate_succeeds with
    (P := fun w: workset => set_defined p w)
    (Q := set_defined p)
    (m := fun w => list_length_z (prog_defs p) + 1 - seen_minus_todo w).
- intros w SD. cbv beta. split.
  + generalize (set_defined_cardinal p w SD). unfold seen_minus_todo. lia.
  + generalize (iter_step_ok w SD).
    destruct (iter_step (prog_defmap p) w) as [s | w']; auto.
    intros [SD' E]. split; auto. lia.
- exact SD0.
- cbv beta. rewrite E0. unfold defs_count_bounded in CNT. lia.
Qed.

End TRAVERSAL.

(** * Success of the pass *)

Theorem transform_program_succeeds:
  forall p, wf_program p -> exists tp, Unusedglob.transform_program p = OK tp.
Proof.
  intros p (WFF & PUB & INIT & CNT).
  assert (REFS: forall id gd id',
            In (id, gd) (prog_defs p) -> ref_def gd id' -> global_defined p id').
  { apply ref_def_defined; auto.
    intros id f IN. exact (proj2 (WFF id f IN)). }
  destruct (used_globals_succeeds p REFS PUB CNT) as (s & UG & SD).
  unfold Unusedglob.transform_program. cbv zeta.
  rewrite UG. rewrite (set_defined_for_all p s SD). eauto.
Qed.

(** * The image of a well-formed program *)

Theorem transform_program_wf:
  forall p tp,
  wf_program p -> Unusedglob.transform_program p = OK tp -> wf_program tp.
Proof.
  intros p tp (WFF & PUB & INIT & CNT) TR.
  destruct (transf_program_match _ _ TR) as (u & USED & MATCH).
  assert (DEFMAP := image_defmap p tp u MATCH).
  assert (EXT: forall id ef,
            (prog_defmap tp)!id = Some (Gfun (External ef)) ->
            (prog_defmap p)!id = Some (Gfun (External ef))).
  { intros id ef E. apply DEFMAP; auto. }
  split; [ | split; [ | split]].
- intros id f IN.
  destruct (WFF id f (image_defs p tp u MATCH _ _ IN)) as [WF RU].
  split; auto.
  apply references_usable_transport with p; auto.
  intros id' R.
  exact (image_ref_defined p tp u USED MATCH id (Gfun (Internal f)) id' IN R).
- intros id IN. rewrite (match_prog_public _ _ _ MATCH) in IN.
  apply (image_used_defined p tp u USED MATCH).
  apply (used_public _ _ USED); auto.
- apply (init_refs_ok_transport EXT); auto.
  + intros id v IN. apply (image_defs p tp u MATCH); auto.
  + intros id v id' ofs IN INI.
    exact (image_ref_defined p tp u USED MATCH id (Gvar v) id' IN
             (ex_intro _ ofs INI)).
- apply (defs_count_bounded_transport
           (defmap_incl_length_z DEFMAP (match_prog_unique _ _ _ MATCH))); auto.
Qed.

(** * The statement of [Unusedglobcomplete] *)

Theorem transf_program_complete_proved: Unusedglobcomplete.transf_program_complete.
Proof.
  unfold Unusedglobcomplete.transf_program_complete, complete. intros p WF.
  destruct (transform_program_succeeds p WF) as [tp TR].
  exists tp; split; auto. apply transform_program_wf with p; auto.
Qed.
