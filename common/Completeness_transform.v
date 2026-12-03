(** Completeness of compilation passes: programs transformed definition
  by definition.

  Most passes build the image of a program with
  [AST.transform_program] or with [AST.transform_partial_program]:
  the pass gives the image of each internal function, and the
  external functions, the variables, the names of the definitions,
  the public identifiers and the entry point are those of the
  program.  The completeness proof of such a pass carries the clauses
  of [Completeness] on the global definitions from a program to its
  image.  This file gives what these proofs share, for the programs
  whose function definitions have the type [AST.fundef F]:
  - the relation [program_rel R p tp] between a program [p] and its
    image [tp], where [R] relates an internal function to its image,
    and what it says of the names of the definitions, of the lists
    [prog_defs] and of the maps [prog_defmap] of [p] and [tp];
  - the lemmas that give this relation for [AST.transform_program],
    for [AST.transform_partial_program] and for two programs related
    by [Linking.match_program];
  - the transport of each clause of [Completeness] on the global
    definitions from [p] to [tp];
  - the success of [AST.transform_partial_program] when the
    transformation succeeds on every internal function;
  - for a pass that removes definitions, the two facts on its image
    that the transport lemmas need.

  A proof that uses this file states the relation once for its pass,
  for instance
  [forall p, program_rel (fun f tf => tf = transf_function f) p (transf_program p)]
  by [transform_program_rel], and applies the lemmas on [program_rel]
  to this statement. *)

Require Import Coqlib Errors Maps AST Linking.
Require Import Completeness.

(** * The relation between a program and its image *)

Section RELATION.

Context {F1 F2 V: Type}.

(** [R f tf]: the internal function [tf] is an image of the internal
  function [f]. *)

Variable R: F1 -> F2 -> Prop.

(** The image of an internal function is an internal function, and an
  external function is its own image. *)

Inductive fundef_rel: fundef F1 -> fundef F2 -> Prop :=
  | fundef_rel_internal: forall f tf,
      R f tf ->
      fundef_rel (Internal f) (Internal tf)
  | fundef_rel_external: forall ef,
      fundef_rel (External ef) (External ef).

(** The image of a function definition is a function definition, and
  a variable is its own image. *)

Inductive globdef_rel: globdef (fundef F1) V -> globdef (fundef F2) V -> Prop :=
  | globdef_rel_gfun: forall fd tfd,
      fundef_rel fd tfd ->
      globdef_rel (Gfun fd) (Gfun tfd)
  | globdef_rel_gvar: forall v,
      globdef_rel (Gvar v) (Gvar v).

(** A definition and its image have the same name. *)

Definition ident_globdef_rel
    (d: ident * globdef (fundef F1) V) (td: ident * globdef (fundef F2) V) : Prop :=
  fst d = fst td /\ globdef_rel (snd d) (snd td).

(** [program_rel p tp]: the definitions of [tp] are the images of the
  definitions of [p], in the same order, and [tp] has the entry point
  and the public identifiers of [p]. *)

Record program_rel (p: program (fundef F1) V) (tp: program (fundef F2) V) : Prop :=
  mk_program_rel {
    program_rel_defs:
      list_forall2 ident_globdef_rel (prog_defs p) (prog_defs tp);
    program_rel_main:
      prog_main tp = prog_main p;
    program_rel_public:
      prog_public tp = prog_public p
  }.

End RELATION.

Arguments program_rel_defs {F1 F2 V R p tp} _.
Arguments program_rel_main {F1 F2 V R p tp} _.
Arguments program_rel_public {F1 F2 V R p tp} _.

(** ** A definition and its image *)

Section GLOBDEF_REL.

Context {F1 F2 V: Type} {R: F1 -> F2 -> Prop}.

(** The image of a definition of each kind. *)

Lemma globdef_rel_internal:
  forall f (tg: globdef (fundef F2) V),
  globdef_rel R (Gfun (Internal f)) tg ->
  exists tf, tg = Gfun (Internal tf) /\ R f tf.
Proof.
  intros f tg G. inv G.
  match goal with H: fundef_rel _ _ _ |- _ => inv H end.
  eauto.
Qed.

Lemma globdef_rel_external:
  forall ef (tg: globdef (fundef F2) V),
  globdef_rel R (Gfun (External ef)) tg -> tg = Gfun (External ef).
Proof.
  intros ef tg G. inv G.
  match goal with H: fundef_rel _ _ _ |- _ => inv H end.
  auto.
Qed.

Lemma globdef_rel_var:
  forall v (tg: globdef (fundef F2) V),
  globdef_rel R (Gvar v) tg -> tg = Gvar v.
Proof.
  intros v tg G. inv G. auto.
Qed.

(** The definition whose image is of each kind. *)

Lemma globdef_rel_internal_inv:
  forall (g: globdef (fundef F1) V) tf,
  globdef_rel R g (Gfun (Internal tf)) ->
  exists f, g = Gfun (Internal f) /\ R f tf.
Proof.
  intros g tf G. inv G.
  match goal with H: fundef_rel _ _ _ |- _ => inv H end.
  eauto.
Qed.

Lemma globdef_rel_external_inv:
  forall (g: globdef (fundef F1) V) ef,
  globdef_rel R g (Gfun (External ef)) -> g = Gfun (External ef).
Proof.
  intros g ef G. inv G.
  match goal with H: fundef_rel _ _ _ |- _ => inv H end.
  auto.
Qed.

Lemma globdef_rel_var_inv:
  forall (g: globdef (fundef F1) V) v,
  globdef_rel R g (Gvar v) -> g = Gvar v.
Proof.
  intros g v G. inv G. auto.
Qed.

End GLOBDEF_REL.

(** ** The definitions of a program and of its image *)

(** Two options related by [option_rel], one of which is a value. *)

Remark option_rel_some_left:
  forall (A B: Type) (P: A -> B -> Prop) x oy,
  option_rel P (Some x) oy -> exists y, oy = Some y /\ P x y.
Proof.
  intros A B P x oy H. inv H. eauto.
Qed.

Remark option_rel_some_right:
  forall (A B: Type) (P: A -> B -> Prop) ox y,
  option_rel P ox (Some y) -> exists x, ox = Some x /\ P x y.
Proof.
  intros A B P ox y H. inv H. eauto.
Qed.

Section PROGRAM_REL.

Context {F1 F2 V: Type} {R: F1 -> F2 -> Prop}.
Context {p: program (fundef F1) V} {tp: program (fundef F2) V}.

Hypothesis REL: program_rel R p tp.

(** The image has the names of the definitions of the program, in the
  same order, and as many definitions.  [program_rel_main] and
  [program_rel_public] say that it has the entry point and the public
  identifiers of the program. *)

Lemma program_rel_names:
  prog_defs_names tp = prog_defs_names p.
Proof.
  unfold prog_defs_names. generalize (program_rel_defs REL).
  induction 1 as [ | d l td tl [E G] H IH]; simpl; congruence.
Qed.

Lemma program_rel_length_z:
  list_length_z (prog_defs tp) = list_length_z (prog_defs p).
Proof.
  generalize (program_rel_defs REL).
  induction 1 as [ | d l td tl D H IH].
- reflexivity.
- rewrite ! list_length_z_cons. congruence.
Qed.

(** A definition of the program has its image among the definitions
  of the image, under the same name. *)

Lemma program_rel_internal:
  forall id f,
  In (id, Gfun (Internal f)) (prog_defs p) ->
  exists tf, In (id, Gfun (Internal tf)) (prog_defs tp) /\ R f tf.
Proof.
  intros id f IN.
  destruct (list_forall2_in_left _ (program_rel_defs REL) IN)
    as ([tid tg] & TIN & E & G).
  simpl in E, G. subst tid.
  destruct (globdef_rel_internal _ _ G) as (tf & EQ & RF). subst tg.
  exists tf; auto.
Qed.

Lemma program_rel_external:
  forall id ef,
  In (id, Gfun (External ef)) (prog_defs p) ->
  In (id, Gfun (External ef)) (prog_defs tp).
Proof.
  intros id ef IN.
  destruct (list_forall2_in_left _ (program_rel_defs REL) IN)
    as ([tid tg] & TIN & E & G).
  simpl in E, G. subst tid.
  rewrite (globdef_rel_external _ _ G) in TIN. exact TIN.
Qed.

Lemma program_rel_var:
  forall id v,
  In (id, Gvar v) (prog_defs p) -> In (id, Gvar v) (prog_defs tp).
Proof.
  intros id v IN.
  destruct (list_forall2_in_left _ (program_rel_defs REL) IN)
    as ([tid tg] & TIN & E & G).
  simpl in E, G. subst tid.
  rewrite (globdef_rel_var _ _ G) in TIN. exact TIN.
Qed.

(** A definition of the image is the image of a definition of the
  program, under the same name. *)

Lemma program_rel_internal_inv:
  forall id tf,
  In (id, Gfun (Internal tf)) (prog_defs tp) ->
  exists f, In (id, Gfun (Internal f)) (prog_defs p) /\ R f tf.
Proof.
  intros id tf TIN.
  destruct (list_forall2_in_right _ (program_rel_defs REL) TIN)
    as ([id1 g] & IN & E & G).
  simpl in E, G. subst id1.
  destruct (globdef_rel_internal_inv _ _ G) as (f & EQ & RF). subst g.
  exists f; auto.
Qed.

Lemma program_rel_external_inv:
  forall id ef,
  In (id, Gfun (External ef)) (prog_defs tp) ->
  In (id, Gfun (External ef)) (prog_defs p).
Proof.
  intros id ef TIN.
  destruct (list_forall2_in_right _ (program_rel_defs REL) TIN)
    as ([id1 g] & IN & E & G).
  simpl in E, G. subst id1.
  rewrite (globdef_rel_external_inv _ _ G) in IN. exact IN.
Qed.

Lemma program_rel_var_inv:
  forall id v,
  In (id, Gvar v) (prog_defs tp) -> In (id, Gvar v) (prog_defs p).
Proof.
  intros id v TIN.
  destruct (list_forall2_in_right _ (program_rel_defs REL) TIN)
    as ([id1 g] & IN & E & G).
  simpl in E, G. subst id1.
  rewrite (globdef_rel_var_inv _ _ G) in IN. exact IN.
Qed.

(** The definition that an identifier is bound to in the image is the
  image of the definition that it is bound to in the program. *)

Lemma program_rel_defmap:
  forall id,
  option_rel (globdef_rel R) (prog_defmap p)!id (prog_defmap tp)!id.
Proof.
  intros id.
  exact (PTree_Properties.of_list_related (globdef_rel R) id (program_rel_defs REL)).
Qed.

Lemma program_rel_defmap_internal:
  forall id f,
  (prog_defmap p)!id = Some (Gfun (Internal f)) ->
  exists tf, (prog_defmap tp)!id = Some (Gfun (Internal tf)) /\ R f tf.
Proof.
  intros id f E. generalize (program_rel_defmap id). rewrite E. intros OR.
  destruct (option_rel_some_left _ _ _ _ _ OR) as (tg & TE & G).
  destruct (globdef_rel_internal _ _ G) as (tf & EQ & RF). subst tg.
  exists tf; auto.
Qed.

Lemma program_rel_defmap_external:
  forall id ef,
  (prog_defmap p)!id = Some (Gfun (External ef)) ->
  (prog_defmap tp)!id = Some (Gfun (External ef)).
Proof.
  intros id ef E. generalize (program_rel_defmap id). rewrite E. intros OR.
  destruct (option_rel_some_left _ _ _ _ _ OR) as (tg & TE & G).
  rewrite (globdef_rel_external _ _ G) in TE. exact TE.
Qed.

Lemma program_rel_defmap_var:
  forall id v,
  (prog_defmap p)!id = Some (Gvar v) -> (prog_defmap tp)!id = Some (Gvar v).
Proof.
  intros id v E. generalize (program_rel_defmap id). rewrite E. intros OR.
  destruct (option_rel_some_left _ _ _ _ _ OR) as (tg & TE & G).
  rewrite (globdef_rel_var _ _ G) in TE. exact TE.
Qed.

Lemma program_rel_defmap_internal_inv:
  forall id tf,
  (prog_defmap tp)!id = Some (Gfun (Internal tf)) ->
  exists f, (prog_defmap p)!id = Some (Gfun (Internal f)) /\ R f tf.
Proof.
  intros id tf TE. generalize (program_rel_defmap id). rewrite TE. intros OR.
  destruct (option_rel_some_right _ _ _ _ _ OR) as (g & E & G).
  destruct (globdef_rel_internal_inv _ _ G) as (f & EQ & RF). subst g.
  exists f; auto.
Qed.

Lemma program_rel_defmap_external_inv:
  forall id ef,
  (prog_defmap tp)!id = Some (Gfun (External ef)) ->
  (prog_defmap p)!id = Some (Gfun (External ef)).
Proof.
  intros id ef TE. generalize (program_rel_defmap id). rewrite TE. intros OR.
  destruct (option_rel_some_right _ _ _ _ _ OR) as (g & E & G).
  rewrite (globdef_rel_external_inv _ _ G) in E. exact E.
Qed.

Lemma program_rel_defmap_var_inv:
  forall id v,
  (prog_defmap tp)!id = Some (Gvar v) -> (prog_defmap p)!id = Some (Gvar v).
Proof.
  intros id v TE. generalize (program_rel_defmap id). rewrite TE. intros OR.
  destruct (option_rel_some_right _ _ _ _ _ OR) as (g & E & G).
  rewrite (globdef_rel_var_inv _ _ G) in E. exact E.
Qed.

End PROGRAM_REL.

(** * The relation for the transformations of [AST] and of [Linking] *)

Section TRANSFORMATIONS.

Context {F1 F2 V: Type}.

(** The image of a program by [transform_program (transf_fundef f)]:
  the image of an internal function [x] is [f x]. *)

Lemma transform_program_rel:
  forall (f: F1 -> F2) (p: program (fundef F1) V),
  program_rel (fun x tx => tx = f x) p (transform_program (transf_fundef f) p).
Proof.
  intros f p. constructor; auto. simpl.
  induction (prog_defs p) as [ | [id g] l IH]; simpl; constructor; auto.
  destruct g as [[x | ef] | v]; split; simpl; auto; repeat constructor.
Qed.

(** The image of a program by
  [transform_partial_program (transf_partial_fundef f)], when there
  is one: the image of an internal function [x] is the result of
  [f x]. *)

Lemma transform_partial_program_rel:
  forall (f: F1 -> res F2) (p: program (fundef F1) V) (tp: program (fundef F2) V),
  transform_partial_program (transf_partial_fundef f) p = OK tp ->
  program_rel (fun x tx => f x = OK tx) p tp.
Proof.
  unfold transform_partial_program, transform_partial_program2; intros f p tp TR.
  monadInv TR. constructor; auto. simpl.
  revert x EQ. induction (prog_defs p) as [ | [id g] l IH]; simpl; intros tl EQ.
- inv EQ. constructor.
- destruct g as [fd | v].
  + destruct (transf_partial_fundef f fd) as [tfd | msg] eqn:TF; try discriminate.
    monadInv EQ. constructor; auto.
    split; auto. constructor.
    destruct fd as [x0 | ef]; simpl in TF.
    * monadInv TF. constructor; auto.
    * inv TF. constructor.
  + destruct v as [info init ro vo]; simpl in EQ. monadInv EQ.
    constructor; auto.
    split; auto. constructor.
Qed.

(** The preservation proof of a pass states its transformation as
  [match_program mf eq p tp], where [mf cu fd tfd] relates a function
  definition [fd] of a compilation unit [cu] to its image [tfd].
  The two programs are related by [program_rel R] if [mf cu] implies
  [fundef_rel R] for every [cu] such that [linkorder cu p]. *)

Context {LV: Linker V}.

Lemma match_program_rel:
  forall (R: F1 -> F2 -> Prop)
         (mf: program (fundef F1) V -> fundef F1 -> fundef F2 -> Prop)
         (p: program (fundef F1) V) (tp: program (fundef F2) V),
  (forall cu fd tfd, linkorder cu p -> mf cu fd tfd -> fundef_rel R fd tfd) ->
  match_program mf eq p tp ->
  program_rel R p tp.
Proof.
  intros R mf p tp IMP (DEFS & MAIN & PUBLIC). constructor; auto.
  eapply list_forall2_imply. eexact DEFS.
  intros [id g] [tid tg] _ _ [E G]. simpl in E, G. split; auto.
  inv G.
- constructor. eapply IMP; eauto.
- match goal with H: match_globvar _ _ _ |- _ => inv H end. constructor.
Qed.

(** The forms of [mf] in the preservation proofs of the passes: the
  image of a function definition is given by [transf_fundef f] or by
  [transf_partial_fundef f].  In the last two lemmas, the
  transformation [f cu] of a function depends on the compilation
  unit [cu] that defines it. *)

Lemma match_transform_program_rel:
  forall (f: F1 -> F2) (p: program (fundef F1) V) (tp: program (fundef F2) V),
  match_program (fun cu fd tfd => tfd = transf_fundef f fd) eq p tp ->
  program_rel (fun x tx => tx = f x) p tp.
Proof.
  intros f p tp. apply match_program_rel.
  intros cu fd tfd LO EQ. subst tfd.
  destruct fd as [x | ef]; simpl; constructor; auto.
Qed.

Lemma match_transform_partial_program_rel:
  forall (f: F1 -> res F2) (p: program (fundef F1) V) (tp: program (fundef F2) V),
  match_program (fun cu fd tfd => transf_partial_fundef f fd = OK tfd) eq p tp ->
  program_rel (fun x tx => f x = OK tx) p tp.
Proof.
  intros f p tp. apply match_program_rel.
  intros cu fd tfd LO TF.
  destruct fd as [x | ef]; simpl in TF.
- monadInv TF. constructor; auto.
- inv TF. constructor.
Qed.

Lemma match_transform_program_contextual_rel:
  forall (f: program (fundef F1) V -> F1 -> F2)
         (p: program (fundef F1) V) (tp: program (fundef F2) V),
  match_program (fun cu fd tfd => tfd = transf_fundef (f cu) fd) eq p tp ->
  program_rel (fun x tx => exists cu, linkorder cu p /\ tx = f cu x) p tp.
Proof.
  intros f p tp. apply match_program_rel.
  intros cu fd tfd LO EQ. subst tfd.
  destruct fd as [x | ef]; simpl; constructor. exists cu; auto.
Qed.

Lemma match_transform_partial_program_contextual_rel:
  forall (f: program (fundef F1) V -> F1 -> res F2)
         (p: program (fundef F1) V) (tp: program (fundef F2) V),
  match_program (fun cu fd tfd => transf_partial_fundef (f cu) fd = OK tfd) eq p tp ->
  program_rel (fun x tx => exists cu, linkorder cu p /\ f cu x = OK tx) p tp.
Proof.
  intros f p tp. apply match_program_rel.
  intros cu fd tfd LO TF.
  destruct fd as [x | ef]; simpl in TF.
- monadInv TF. constructor. exists cu; auto.
- inv TF. constructor.
Qed.

End TRANSFORMATIONS.

(** * Transport of the clauses of [Completeness] *)

(** ** Under hypotheses on the definitions of the two programs *)

(** The lemmas of this part carry a clause from a program [p] to a
  program [tp] under the hypotheses on the definitions of [tp] that
  the clause needs.  The image of a program by a pass that removes
  definitions satisfies these hypotheses. *)

Lemma defs_count_bounded_transport:
  forall {G1 V1 G2 V2: Type} {p: program G1 V1} {tp: program G2 V2},
  list_length_z (prog_defs tp) <= list_length_z (prog_defs p) ->
  defs_count_bounded p -> defs_count_bounded tp.
Proof.
  unfold defs_count_bounded; intros. lia.
Qed.

Section CLAUSES_TRANSPORT.

Context {F1 F2: Type}.
Context {p: program (fundef F1) unit} {tp: program (fundef F2) unit}.

(** An identifier bound to an external function in [tp] is bound to
  the same external function in [p]. *)

Hypothesis EXTERNALS:
  forall id ef,
  (prog_defmap tp)!id = Some (Gfun (External ef)) ->
  (prog_defmap p)!id = Some (Gfun (External ef)).

Lemma known_runtime_transport_inv:
  forall id, known_runtime tp id -> known_runtime p id.
Proof.
  unfold known_runtime; intros id (name & sg & bf & A & B).
  exists name, sg, bf; auto.
Qed.

(** An identifier that is usable in [p] and defined in [tp] is usable
  in [tp]. *)

Lemma global_usable_transport:
  forall id, global_usable p id -> global_defined tp id -> global_usable tp id.
Proof.
  unfold global_usable; intros id [A B] D. split; auto.
  intro K. elim B. apply known_runtime_transport_inv; auto.
Qed.

Lemma call_usable_transport:
  forall id sg,
  call_usable p id sg -> global_defined tp id -> call_usable tp id sg.
Proof.
  unfold call_usable; intros id sg [A B] D. split; auto.
  intros name sg' bf E L. apply B with name bf; auto.
Qed.

(** The initializers of [tp] name usable identifiers if the variables
  of [tp] are variables of [p] and the identifiers that their
  initializers name are defined in [tp]. *)

Lemma init_refs_ok_transport:
  (forall id v, In (id, Gvar v) (prog_defs tp) -> In (id, Gvar v) (prog_defs p)) ->
  (forall id v id' ofs,
     In (id, Gvar v) (prog_defs tp) -> In (Init_addrof id' ofs) (gvar_init v) ->
     global_defined tp id') ->
  init_refs_ok p -> init_refs_ok tp.
Proof.
  unfold init_refs_ok; intros VARS DEF IR id v id' ofs IN INIT.
  apply global_usable_transport.
- apply IR with id v ofs; auto.
- apply DEF with id v ofs; auto.
Qed.

End CLAUSES_TRANSPORT.

(** ** From a program to its image *)

(** The clauses that are defined for the programs of any language. *)

Section PROGRAM_REL_CLAUSES.

Context {F1 F2 V: Type} {R: F1 -> F2 -> Prop}.
Context {p: program (fundef F1) V} {tp: program (fundef F2) V}.

Hypothesis REL: program_rel R p tp.

(** An identifier that is defined in the program is defined in its
  image, which has as many definitions. *)

Lemma program_rel_global_defined:
  forall id, global_defined p id -> global_defined tp id.
Proof.
  unfold global_defined; intros id D.
  rewrite (program_rel_names REL), (program_rel_main REL). exact D.
Qed.

Lemma program_rel_public_defined:
  public_defined p -> public_defined tp.
Proof.
  unfold public_defined; intros PD id IN.
  apply program_rel_global_defined. apply PD.
  rewrite <- (program_rel_public REL). exact IN.
Qed.

Lemma program_rel_defs_count_bounded:
  defs_count_bounded p -> defs_count_bounded tp.
Proof.
  apply defs_count_bounded_transport. rewrite (program_rel_length_z REL). lia.
Qed.

End PROGRAM_REL_CLAUSES.

(** The clauses that are defined for the programs whose function
  definitions have the type [AST.fundef F] and whose variables carry
  the information [unit]. *)

Section PROGRAM_REL_FUNDEF_CLAUSES.

Context {F1 F2: Type} {R: F1 -> F2 -> Prop}.
Context {p: program (fundef F1) unit} {tp: program (fundef F2) unit}.

Hypothesis REL: program_rel R p tp.

(** The program and its image bind the same identifiers to known
  runtime functions. *)

Lemma program_rel_known_runtime:
  forall id, known_runtime p id -> known_runtime tp id.
Proof.
  exact (known_runtime_transport_inv (program_rel_defmap_external REL)).
Qed.

Lemma program_rel_known_runtime_inv:
  forall id, known_runtime tp id -> known_runtime p id.
Proof.
  exact (known_runtime_transport_inv (program_rel_defmap_external_inv REL)).
Qed.

(** An identifier that is usable in the program is usable in its
  image, and the initializers of the image name usable identifiers
  if those of the program do. *)

Lemma program_rel_global_usable:
  forall id, global_usable p id -> global_usable tp id.
Proof.
  intros id U.
  apply (global_usable_transport (program_rel_defmap_external_inv REL)); auto.
  apply (program_rel_global_defined REL). apply U.
Qed.

Lemma program_rel_call_usable:
  forall id sg, call_usable p id sg -> call_usable tp id sg.
Proof.
  intros id sg U.
  apply (call_usable_transport (program_rel_defmap_external_inv REL)); auto.
  apply (program_rel_global_defined REL). apply U.
Qed.

Lemma program_rel_init_refs_ok:
  init_refs_ok p -> init_refs_ok tp.
Proof.
  intros IR.
  apply (init_refs_ok_transport (program_rel_defmap_external_inv REL)); auto.
- exact (program_rel_var_inv REL).
- intros id v id' ofs IN INIT.
  apply (program_rel_global_defined REL).
  apply (IR id v id' ofs); auto. apply (program_rel_var_inv REL); auto.
Qed.

End PROGRAM_REL_FUNDEF_CLAUSES.

(** * Success of a partial transformation *)

Section SUCCESS.

Context {F1 F2 V: Type}.

(** [transform_partial_program (transf_partial_fundef f)] returns a
  program if [f] returns a function on every internal function of
  the program. *)

Lemma transform_partial_program_succeeds:
  forall (f: F1 -> res F2) (p: program (fundef F1) V),
  (forall id x, In (id, Gfun (Internal x)) (prog_defs p) ->
   exists tx, f x = OK tx) ->
  exists tp, transform_partial_program (transf_partial_fundef f) p = OK tp.
Proof.
  intros f p SUCC.
  assert (DEFS: forall l: list (ident * globdef (fundef F1) V),
            (forall id x, In (id, Gfun (Internal x)) l -> exists tx, f x = OK tx) ->
            exists tl,
            transf_globdefs (fun (i: ident) fd => transf_partial_fundef f fd)
                            (fun (i: ident) (v: V) => OK v) l = OK tl).
  { induction l as [ | [id g] l IH]; intros S.
    - simpl. eauto.
    - destruct IH as [tl E]. { intros id' x IN. apply (S id' x). simpl; auto. }
      destruct g as [[x | ef] | v].
      + destruct (S id x) as [tx TX]. { simpl; auto. }
        simpl. rewrite TX. simpl. rewrite E. simpl. eauto.
      + simpl. rewrite E. simpl. eauto.
      + simpl. rewrite E. simpl. eauto. }
  destruct (DEFS (prog_defs p) SUCC) as [tl E].
  unfold transform_partial_program, transform_partial_program2.
  rewrite E. simpl. eauto.
Qed.

(** The same, for a predicate [P] that holds of every internal
  function of the program and on which [f] returns a function. *)

Lemma transform_partial_program_succeeds_pred:
  forall (P: F1 -> Prop) (f: F1 -> res F2) (p: program (fundef F1) V),
  (forall x, P x -> exists tx, f x = OK tx) ->
  (forall id x, In (id, Gfun (Internal x)) (prog_defs p) -> P x) ->
  exists tp, transform_partial_program (transf_partial_fundef f) p = OK tp.
Proof.
  intros P f p SUCC ALL. apply transform_partial_program_succeeds.
  intros id x IN. apply SUCC. apply ALL with id; auto.
Qed.

End SUCCESS.

(** * Passes that remove definitions *)

(** A pass that removes definitions gives a program [tp] that binds an
  identifier to a definition only if [p] binds this identifier to the
  same definition.  If the definitions of [tp] have distinct names,
  they are then definitions of [p], and [tp] has at most as many
  definitions as [p].  These two facts are the hypotheses on the
  definitions of [tp] that [init_refs_ok_transport] and
  [defs_count_bounded_transport] need. *)

Remark list_norepet_nodup:
  forall (A: Type) (l: list A), list_norepet l -> NoDup l.
Proof.
  induction 1; constructor; auto.
Qed.

Remark list_length_z_nat:
  forall (A: Type) (l: list A), list_length_z l = Z.of_nat (length l).
Proof.
  induction l as [ | a l IH].
- reflexivity.
- rewrite list_length_z_cons, IH. simpl length. lia.
Qed.

Section DEFMAP_INCL.

Context {G V: Type}.
Context {p tp: program G V}.

Hypothesis DEFMAP:
  forall id g, (prog_defmap tp)!id = Some g -> (prog_defmap p)!id = Some g.

Hypothesis NOREPET: list_norepet (prog_defs_names tp).

Lemma defmap_incl_defs:
  forall id g, In (id, g) (prog_defs tp) -> In (id, g) (prog_defs p).
Proof.
  intros id g IN. apply in_prog_defmap. apply DEFMAP.
  apply prog_defmap_norepet; auto.
Qed.

Lemma defmap_incl_length_z:
  list_length_z (prog_defs tp) <= list_length_z (prog_defs p).
Proof.
  assert (INCL: incl (prog_defs_names tp) (prog_defs_names p)).
  { intros id IN. unfold prog_defs_names in *.
    apply list_in_map_inv in IN. destruct IN as ([id1 g] & E & IN).
    simpl in E. subst id1.
    change id with (fst (id, g)). apply in_map. apply defmap_incl_defs; auto. }
  assert (LEN: (length (prog_defs_names tp) <= length (prog_defs_names p))%nat).
  { apply NoDup_incl_length; auto. apply list_norepet_nodup; auto. }
  rewrite <- (list_length_z_map (@fst ident (globdef G V)) (prog_defs tp)).
  rewrite <- (list_length_z_map (@fst ident (globdef G V)) (prog_defs p)).
  change (list_length_z (prog_defs_names tp) <= list_length_z (prog_defs_names p)).
  rewrite ! list_length_z_nat. lia.
Qed.

End DEFMAP_INCL.
