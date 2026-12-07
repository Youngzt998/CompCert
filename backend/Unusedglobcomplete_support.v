(** Completeness of the pass [Unusedglob]: shared definitions and lemmas.

  This file holds what the proof of
  [Unusedglobcomplete.transf_program_complete] says of the functions
  of the pass and of the clauses of the predicate of RTL, one at a
  time:
  - the sets of identifiers that are all defined in a program: their
    cardinal, and the test of the pass on them;
  - the properties of a workset that the functions of the pass
    preserve when they add identifiers to it;
  - the identifiers that the pass reads in a definition, which are
    defined in a well-formed program;
  - the definitions of the image of a program, and the identifiers
    that they name.

  In this file and in the files that import it, [global_defined] is
  the predicate of [Completeness].  The test of the pass that has the
  same name is written [Unusedglob.global_defined]. *)

Require Import Coqlib Maps AST.
Require Import RTL.
Require Import Unusedglob Unusedglobproof.
Require Import Completeness Completeness_transform Tailcallcomplete.

(** * Sets of defined identifiers *)

(** [set_defined p s]: every identifier of the set [s] names a
  definition of [p] or is its entry point. *)

Definition set_defined (p: RTL.program) (s: IS.t) : Prop :=
  forall id, IS.In id s -> global_defined p id.

(** Such a set has one element per definition of [p] at most, and one
  more for the entry point. *)

Lemma set_defined_cardinal:
  forall (p: RTL.program) s,
  set_defined p s ->
  Z.of_nat (IS.cardinal s) <= list_length_z (prog_defs p) + 1.
Proof.
  intros p s SD.
  assert (ND: NoDup (IS.elements s)).
  { generalize (IS.elements_3w s). generalize (IS.elements s).
    induction 1 as [ | id l NIN ND IH]; constructor; auto.
    intro IN. apply NIN. apply SetoidList.InA_alt. exists id; auto. }
  assert (INCL: incl (IS.elements s) (prog_main p :: prog_defs_names p)).
  { intros id IN.
    assert (D: global_defined p id).
    { apply SD. apply IS.elements_2. apply SetoidList.InA_alt. exists id; auto. }
    destruct D as [D | D]; simpl; auto. }
  assert (LEN: (length (IS.elements s) <= S (length (prog_defs_names p)))%nat).
  { exact (NoDup_incl_length ND INCL). }
  rewrite <- (list_length_z_map (@fst ident (globdef fundef unit)) (prog_defs p)).
  change (map fst (prog_defs p)) with (prog_defs_names p).
  rewrite list_length_z_nat, IS.cardinal_1. lia.
Qed.

(** The test that the pass applies to the identifiers that its
  traversal returns accepts a defined identifier, hence a set of
  defined identifiers. *)

Lemma global_defined_bool:
  forall (p: RTL.program) id,
  global_defined p id -> Unusedglob.global_defined p (prog_defmap p) id = true.
Proof.
  unfold global_defined, Unusedglob.global_defined; intros p id [IN | EQ].
- destruct (prog_defmap_dom _ _ IN) as [g E]. rewrite E. auto.
- destruct ((prog_defmap p)!id); auto. apply proj_sumbool_is_true; auto.
Qed.

Lemma set_defined_for_all:
  forall (p: RTL.program) s,
  set_defined p s ->
  IS.for_all (Unusedglob.global_defined p (prog_defmap p)) s = true.
Proof.
  intros p s SD. apply ISF.for_all_iff.
- hnf; simpl; intros; congruence.
- red; intros id IN. apply global_defined_bool. apply SD; auto.
Qed.

(** * Worksets *)

(** The traversal of the pass works on a workset [w]: the set
  [w_seen w] of the identifiers that it has reached, and the list
  [w_todo w] of those among them whose definition it has not read
  yet.  [seen_minus_todo w] is the number of the identifiers of the
  set minus the number of the identifiers of the list.  [add_workset]
  adds an identifier to both or to neither, so the functions of the
  pass that add identifiers to a workset leave this number unchanged,
  and a step of the traversal, which takes one identifier from the
  list, raises it by one. *)

Definition seen_minus_todo (w: workset) : Z :=
  Z.of_nat (IS.cardinal (w_seen w)) - Z.of_nat (length (w_todo w)).

(** Adding a defined identifier to a workset whose identifiers are
  defined gives such a workset, with the same number. *)

Lemma add_workset_ok:
  forall (p: RTL.program) (n: Z) id (w: workset),
  global_defined p id ->
  set_defined p w /\ seen_minus_todo w = n ->
  set_defined p (add_workset id w) /\ seen_minus_todo (add_workset id w) = n.
Proof.
  intros p n id w DEF [SD E]. unfold add_workset.
  destruct (IS.mem id (w_seen w)) eqn:MEM.
- auto.
- split.
  + intros id' IN. simpl in IN. apply ISF.add_iff in IN.
    destruct IN as [EQ | IN].
    * subst id'. exact DEF.
    * apply SD; auto.
  + unfold seen_minus_todo in *.
    change (Z.of_nat (IS.cardinal (IS.add id (w_seen w)))
            - Z.of_nat (S (length (w_todo w))) = n).
    rewrite ISP.add_cardinal_2 by (apply ISF.not_mem_iff; auto).
    lia.
Qed.

(** ** The functions that add identifiers to a workset *)

(** [Inv] is a property of worksets that adding an identifier of the
  class [Added] preserves.  A function of the pass that adds
  identifiers to a workset preserves [Inv] if these identifiers are
  in [Added].  For the functions that read a definition, they are
  the references of the definition, as [Unusedglobproof.ref_def]
  states them. *)

Section ADD_INVARIANT.

Variable Added: ident -> Prop.
Variable Inv: workset -> Prop.

Hypothesis add_workset_inv:
  forall id w, Added id -> Inv w -> Inv (add_workset id w).

Lemma addlist_workset_inv:
  forall l w,
  (forall id, In id l -> Added id) ->
  Inv w -> Inv (addlist_workset l w).
Proof.
  induction l as [ | id l IH]; simpl; intros w AL IW.
- exact IW.
- apply IH; auto.
Qed.

Lemma add_ref_function_inv:
  forall f w,
  (forall id, ref_function f id -> Added id) ->
  Inv w -> Inv (add_ref_function f w).
Proof.
  intros f w AF IW. unfold add_ref_function.
  apply PTree_Properties.fold_rec with (P := fun (c: code) w' => Inv w').
- auto.
- exact IW.
- intros c w' pc i _ GET IW'. unfold add_ref_instruction.
  apply addlist_workset_inv; auto.
  intros id IN. apply AF. exists pc, i; auto.
Qed.

Lemma add_ref_globvar_inv:
  forall gv w,
  (forall id, ref_init (gvar_init gv) id -> Added id) ->
  Inv w -> Inv (add_ref_globvar gv w).
Proof.
  intros gv. unfold add_ref_globvar, ref_init.
  induction (gvar_init gv) as [ | i l IH]; simpl; intros w AI IW.
- exact IW.
- apply IH.
  + intros id [ofs IN]. apply AI. exists ofs; auto.
  + destruct i as [n | n | n | n | n | n | n | id ofs]; simpl; auto.
    apply add_workset_inv; auto. apply AI. exists ofs; auto.
Qed.

Lemma add_ref_definition_inv:
  forall pm id w,
  (forall gd id', pm!id = Some gd -> ref_def gd id' -> Added id') ->
  Inv w -> Inv (add_ref_definition pm id w).
Proof.
  intros pm id w. unfold add_ref_definition.
  destruct (pm!id) as [[[f | ef] | gv] | ]; intros AD IW; auto.
- apply add_ref_function_inv; auto.
  intros id' R. exact (AD (Gfun (Internal f)) id' eq_refl R).
- apply add_ref_globvar_inv; auto.
  intros id' R. exact (AD (Gvar gv) id' eq_refl R).
Qed.

Lemma initial_workset_inv:
  forall p: RTL.program,
  Added (prog_main p) ->
  (forall id, In id (prog_public p) -> Added id) ->
  Inv {| w_seen := IS.empty; w_todo := nil |} ->
  Inv (initial_workset p).
Proof.
  intros p AM AP IE. unfold initial_workset. apply add_workset_inv; auto.
  revert AP IE. generalize {| w_seen := IS.empty; w_todo := nil |}.
  induction (prog_public p) as [ | id l IH]; simpl; intros w AP IW.
- exact IW.
- apply IH; auto.
Qed.

End ADD_INVARIANT.

(** * References *)

(** The pass reads in an instruction [i] the identifiers of
  [ref_instruction i]: those of [instr_globals i], and the function
  that a call or a tail call names. *)

Lemma instr_globals_ref:
  forall i id, In id (instr_globals i) -> In id (ref_instruction i).
Proof.
  destruct i; simpl; intros id IN; auto; contradiction.
Qed.

(** These identifiers are defined if the instruction satisfies the two
  conditions of [references_usable]. *)

Lemma ref_instruction_defined:
  forall (p: RTL.program) i,
  (forall id, In id (instr_globals i) -> global_usable p id) ->
  instr_calls_usable p i ->
  forall id, In id (ref_instruction i) -> global_defined p id.
Proof.
  intros p i G CU id IN.
  destruct i as [s | op args res s | chunk addr args dst s | chunk addr args src s
                | sig [r | id'] args res s | sig [r | id'] args | ef args res s
                | cond args s1 s2 | arg tbl | optarg];
  simpl in IN, G, CU; try contradiction;
  try (exact (proj1 (G id IN)));
  destruct IN as [E | []]; subst id'; exact (proj1 CU).
Qed.

(** In a program whose internal functions and whose initializers name
  usable identifiers, the references of a definition are defined. *)

Lemma ref_def_defined:
  forall p: RTL.program,
  (forall id f, In (id, Gfun (Internal f)) (prog_defs p) -> references_usable p f) ->
  init_refs_ok p ->
  forall id gd id',
  In (id, gd) (prog_defs p) -> ref_def gd id' -> global_defined p id'.
Proof.
  intros p RU INIT id gd id' IN R.
  destruct gd as [[f | ef] | gv]; simpl in R.
- destruct R as (pc & i & GET & INI).
  destruct (RU id f IN pc i GET) as [G CU].
  apply ref_instruction_defined with i; auto.
- contradiction.
- destruct R as [ofs INI]. exact (proj1 (INIT id gv id' ofs IN INI)).
Qed.

(** [references_usable p f] carries over to a program [tp] in which
  the references of the function [f] are defined, if [tp] binds an
  identifier to an external function only where [p] does. *)

Lemma references_usable_transport:
  forall (p tp: RTL.program) f,
  (forall id ef,
   (prog_defmap tp)!id = Some (Gfun (External ef)) ->
   (prog_defmap p)!id = Some (Gfun (External ef))) ->
  (forall id, ref_function f id -> global_defined tp id) ->
  references_usable p f -> references_usable tp f.
Proof.
  intros p tp f EXT DEF RU pc i GET.
  destruct (RU pc i GET) as [G CU].
  assert (D: forall id, In id (ref_instruction i) -> global_defined tp id).
  { intros id IN. apply DEF. exists pc, i; auto. }
  split.
- intros id IN. apply (global_usable_transport EXT); auto.
  apply D. apply instr_globals_ref; auto.
- destruct i as [s | op args res s | chunk addr args dst s | chunk addr args src s
                | sig [r | id] args res s | sig [r | id] args | ef args res s
                | cond args s1 s2 | arg tbl | optarg];
  simpl; simpl in CU; auto;
  apply (call_usable_transport EXT); auto; apply D; simpl; auto.
Qed.

(** * The image of a program *)

(** [u] is a set of identifiers that satisfies [valid_used_set p u],
  and [tp] is the program that keeps the definitions of [p] whose
  names are in [u], as [match_prog_1 u p tp] says.
  [Unusedglobproof.transf_program_match] gives such a set for the
  image [tp] of [p] by the pass. *)

Section IMAGE.

Variables p tp: RTL.program.
Variable u: IS.t.

Hypothesis USED: valid_used_set p u.
Hypothesis MATCH: match_prog_1 u p tp.

(** [tp] binds an identifier to a definition only if [p] binds it to
  the same definition.  This is the hypothesis of the lemmas of
  [Completeness_transform] on a pass that removes definitions. *)

Lemma image_defmap:
  forall id g, (prog_defmap tp)!id = Some g -> (prog_defmap p)!id = Some g.
Proof.
  intros id g E. rewrite (match_prog_def _ _ _ MATCH) in E.
  destruct (IS.mem id u); auto. discriminate.
Qed.

(** A definition of [tp] is a definition of [p], and its name is in
  [u]. *)

Lemma image_defs:
  forall id g, In (id, g) (prog_defs tp) -> In (id, g) (prog_defs p).
Proof.
  exact (defmap_incl_defs image_defmap (match_prog_unique _ _ _ MATCH)).
Qed.

Lemma image_defs_used:
  forall id g,
  In (id, g) (prog_defs tp) -> IS.In id u /\ (prog_defmap p)!id = Some g.
Proof.
  intros id g IN.
  assert (E: (prog_defmap tp)!id = Some g).
  { apply prog_defmap_norepet; auto. apply (match_prog_unique _ _ _ MATCH). }
  rewrite (match_prog_def _ _ _ MATCH) in E.
  destruct (IS.mem id u) eqn:MEM.
- split; auto. apply IS.mem_2; auto.
- discriminate.
Qed.

(** An identifier of [u] is defined in [tp]. *)

Lemma image_used_defined:
  forall id, IS.In id u -> global_defined tp id.
Proof.
  intros id IN.
  destruct (used_defined _ _ USED id IN) as [D | D].
- left. destruct (prog_defmap_dom _ _ D) as [g E].
  change id with (fst (id, g)). apply in_map. apply in_prog_defmap.
  rewrite (match_prog_def _ _ _ MATCH). rewrite (IS.mem_1 IN). exact E.
- right. rewrite (match_prog_main _ _ _ MATCH). exact D.
Qed.

(** The references of a definition of [tp] are defined in [tp]. *)

Lemma image_ref_defined:
  forall id gd id',
  In (id, gd) (prog_defs tp) -> ref_def gd id' -> global_defined tp id'.
Proof.
  intros id gd id' IN R.
  destruct (image_defs_used id gd IN) as [INU E].
  apply image_used_defined. apply (used_closed _ _ USED id gd id'); auto.
Qed.

End IMAGE.
