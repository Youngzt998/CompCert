(** Completeness of the pass [RTLgen]: the global definitions of a
  translated program. *)

Require Import Coqlib Errors Maps Integers AST Linking Iteration.
Require Import CminorSel RTL.
Require RTLgen RTLgenproof.
Require Import Completeness.

(** * The translation of a program succeeds *)

(** The translation of a program succeeds as soon as the translation
  of each of its internal functions succeeds. *)

Lemma transf_globdefs_succeeds:
  forall (l: list (ident * globdef (AST.fundef CminorSel.function) unit)),
  (forall id f, In (id, Gfun (Internal f)) l ->
   exists tf, RTLgen.transl_function f = OK tf) ->
  exists l', transf_globdefs
               (fun (i: ident) (f: AST.fundef CminorSel.function) => RTLgen.transl_fundef f)
               (fun (i: ident) (v: unit) => OK v) l = OK l'.
Proof.
  induction l as [| [id g] l IHl]; intros H.
  - simpl. eauto.
  - destruct IHl as [l' E]. { intros id0 f I. apply (H id0 f). simpl; auto. }
    destruct g as [fd | v].
    + assert (TFD: exists tfd, RTLgen.transl_fundef fd = OK tfd).
      { destruct fd as [f | ef].
        - destruct (H id f) as [tf TF]. simpl; auto.
          exists (Internal tf).
          unfold RTLgen.transl_fundef, transf_partial_fundef. rewrite TF. reflexivity.
        - exists (External ef). reflexivity. }
      destruct TFD as [tfd TFD].
      cbn [transf_globdefs]. rewrite TFD. rewrite E. simpl. eauto.
    + simpl. rewrite E. simpl. eauto.
Qed.

Lemma transl_program_succeeds:
  forall p: CminorSel.program,
  (forall id f, In (id, Gfun (Internal f)) (prog_defs p) ->
   exists tf, RTLgen.transl_function f = OK tf) ->
  exists tp, RTLgen.transl_program p = OK tp.
Proof.
  intros p H.
  unfold RTLgen.transl_program, transform_partial_program, transform_partial_program2.
  destruct (transf_globdefs_succeeds (prog_defs p) H) as [l' E].
  unfold CminorSel.fundef in E. rewrite E. simpl. eauto.
Qed.

(** * The global definitions of the translated program *)

Lemma forall2_map_fst:
  forall (B D: Type) (P: ident * B -> ident * D -> Prop)
         (l1: list (ident * B)) (l2: list (ident * D)),
  list_forall2 P l1 l2 -> (forall x y, P x y -> fst x = fst y) ->
  map fst l1 = map fst l2 /\ length l1 = length l2.
Proof.
  induction 1; simpl; intros FST.
  - auto.
  - destruct IHlist_forall2 as [E L]; auto. rewrite (FST _ _ H), E, L. auto.
Qed.

(** The translation keeps the names of the definitions, the entry
  point, the public identifiers and the number of definitions. *)

Lemma program_names:
  forall p tp, RTLgen.transl_program p = OK tp ->
     prog_defs_names tp = prog_defs_names p
  /\ prog_main tp = prog_main p
  /\ prog_public tp = prog_public p
  /\ length (prog_defs tp) = length (prog_defs p).
Proof.
  intros p tp T. apply RTLgenproof.transf_program_match in T.
  destruct T as [D [M PU]].
  destruct (forall2_map_fst _ _ _ _ _ D) as [E L]. { intros x y [E _]. auto. }
  split; [| split; [auto | split; [auto |]]].
  - unfold prog_defs_names. symmetry. exact E.
  - symmetry. exact L.
Qed.

(** An identifier names the same external function, if any, in the
  two programs. *)

Lemma defmap_external:
  forall p tp id ef, RTLgen.transl_program p = OK tp ->
  ((prog_defmap tp)!id = Some (Gfun (External ef))
   <-> (prog_defmap p)!id = Some (Gfun (External ef))).
Proof.
  intros p tp id ef T. apply RTLgenproof.transf_program_match in T.
  generalize (Linking.match_program_defmap _ _ _ _ _ T id). intro R.
  split; intro E; unfold RTL.fundef, CminorSel.fundef in *;
  rewrite E in R; inversion R as [| x y M]; subst;
  inversion M as [ctx' f1 f2 LO MF | v1 v2 MV]; subst;
  unfold RTLgen.transl_fundef, transf_partial_fundef in MF.
  - destruct f1 as [f|e]; simpl in MF. monadInv MF. inv MF. auto.
  - inv MF. auto.
Qed.

(** Every internal function of the translated program is the
  translation of an internal function of the source program, defined
  under the same identifier. *)

Lemma internal_function_source:
  forall p tp id tf, RTLgen.transl_program p = OK tp ->
  In (id, Gfun (Internal tf)) (prog_defs tp) ->
  exists f, In (id, Gfun (Internal f)) (prog_defs p)
         /\ RTLgen.transl_function f = OK tf.
Proof.
  intros p tp id tf T I. apply RTLgenproof.transf_program_match in T.
  destruct T as [D _].
  exploit list_forall2_in_right; eauto. intros [[id' g] [I' [E M]]].
  simpl in E, M. subst id'.
  inversion M as [ctx' f1 f2 LO MF | v1 v2 MV]; subst;
  unfold RTLgen.transl_fundef, transf_partial_fundef in MF.
  destruct f1 as [f|e]; simpl in MF; monadInv MF. exists f; split; auto.
Qed.

(** Every variable of the translated program is a variable of the
  source program, defined under the same identifier. *)

Lemma variable_source:
  forall p tp id v, RTLgen.transl_program p = OK tp ->
  In (id, Gvar v) (prog_defs tp) -> In (id, Gvar v) (prog_defs p).
Proof.
  intros p tp id v T I. apply RTLgenproof.transf_program_match in T.
  destruct T as [D _].
  exploit list_forall2_in_right; eauto. intros [[id' g] [I' [E M]]].
  simpl in E, M. subst id'.
  inversion M as [ctx' f1 f2 LO MF | v1 v2 MV]; subst.
  inversion MV; subst. exact I'.
Qed.

(** The clauses of [Completeness] on the global identifiers pass from
  the source program to the translated program. *)

Lemma global_defined_preserved:
  forall p tp id, RTLgen.transl_program p = OK tp ->
  global_defined p id -> global_defined tp id.
Proof.
  intros p tp id T D. destruct (program_names _ _ T) as [N [M _]].
  unfold global_defined in *. destruct D as [D|D].
  - left. change (In id (prog_defs_names tp)). rewrite N. exact D.
  - right. change (id = prog_main tp). rewrite M. exact D.
Qed.

Lemma global_usable_preserved:
  forall p tp id, RTLgen.transl_program p = OK tp ->
  global_usable p id -> global_usable tp id.
Proof.
  intros p tp id T [D K]. split.
  - eapply global_defined_preserved; eauto.
  - intro K'. apply K. destruct K' as [name [sg [bf [E B]]]].
    exists name, sg, bf. split; auto.
    apply (defmap_external _ _ _ _ T). exact E.
Qed.

Lemma call_usable_preserved:
  forall p tp id sg, RTLgen.transl_program p = OK tp ->
  call_usable p id sg -> call_usable tp id sg.
Proof.
  intros p tp id sg T [D K]. split.
  - eapply global_defined_preserved; eauto.
  - intros name sg' bf E B. eapply K; eauto.
    apply (defmap_external _ _ _ _ T). exact E.
Qed.

Lemma list_length_z_length:
  forall (A: Type) (l: list A), list_length_z l = Z.of_nat (length l).
Proof.
  induction l; simpl. reflexivity. rewrite list_length_z_cons. lia.
Qed.

(** * The property of the translation of a program *)

Theorem transl_program_level_holds:
  forall p: CminorSel.program,
  (forall id f, In (id, Gfun (Internal f)) p.(prog_defs) ->
     exists tf, RTLgen.transl_function f = OK tf) ->
  exists tp, RTLgen.transl_program p = OK tp
  /\ (forall id tf, In (id, Gfun (Internal tf)) tp.(prog_defs) ->
        exists f, In (id, Gfun (Internal f)) p.(prog_defs)
               /\ RTLgen.transl_function f = OK tf)
  /\ (forall id, global_usable p id -> global_usable tp id)
  /\ (forall id sg, call_usable p id sg -> call_usable tp id sg)
  /\ (public_defined p -> public_defined tp)
  /\ (init_refs_ok p -> init_refs_ok tp)
  /\ (defs_count_bounded p -> defs_count_bounded tp).
Proof.
  intros p H.
  destruct (transl_program_succeeds p H) as [tp TP].
  exists tp. split. exact TP.
  destruct (program_names _ _ TP) as (NA & MA & PU & LEN).
  split; [| split; [| split; [| split; [| split]]]].
  - intros id tf IN. eapply internal_function_source; eauto.
  - intros id U. eapply global_usable_preserved; eauto.
  - intros id sg U. eapply call_usable_preserved; eauto.
  - intros PD id IN. change (In id (prog_public tp)) in IN. rewrite PU in IN.
    eapply global_defined_preserved; eauto.
  - intros IR id v id' ofs IN IN'.
    eapply global_usable_preserved. eexact TP.
    eapply IR. eapply variable_source; eauto. exact IN'.
  - intros DC. unfold defs_count_bounded in *.
    change (list_length_z (prog_defs tp) + 3 <= Zpos PrimIter.num_iterations).
    change (list_length_z (prog_defs p) + 3 <= Zpos PrimIter.num_iterations) in DC.
    rewrite list_length_z_length in *. rewrite LEN. exact DC.
Qed.
