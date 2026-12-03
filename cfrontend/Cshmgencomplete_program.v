(** Completeness of the pass [Cshmgen]: the global definitions.

  [transl_program] succeeds as soon as [transl_function] succeeds on
  every function that the program defines and every external function
  has the signature of its type.  Its result keeps the names, the
  variables and the external functions of the program, so the clauses
  on the global definitions carry over, and every internal function
  of the result is the translation of an internal function of the
  program in the composite environment of the program. *)

Require Import Coqlib Errors Maps Integers.
Require Import AST Linking Builtins.
Require Import Ctypes Cop Clight Csharpminor.
Require Import Cshmgen Cshmgenproof.
Require Import Completeness.
Require Selectioncomplete.
Require Import Cshmgencomplete Cminorgencomplete.

Local Open Scope error_monad_scope.

(** * The definitions of a program and of its translation *)

(** [transl_globdef_rel ce d d']: the definition [d'] is the translation
  of the definition [d]: it has the same name; a function definition
  becomes its image by [transl_fundef ce]; a variable keeps its
  initialization data. *)

Definition transl_globdef_rel (ce: composite_env)
    (d: ident * globdef Clight.fundef type) (d': ident * globdef fundef unit) : Prop :=
  fst d' = fst d /\
  match snd d with
  | Gfun fd => exists fd', snd d' = Gfun fd' /\ transl_fundef ce (fst d) fd = OK fd'
  | Gvar v => exists v', snd d' = Gvar v' /\ gvar_init v' = gvar_init v
  end.

Lemma transf_globdefs_rel:
  forall ce defs defs',
  transf_globdefs (transl_fundef ce) transl_globvar defs = OK defs' ->
  list_forall2 (transl_globdef_rel ce) defs defs'.
Proof.
  induction defs as [ | [id g] defs]; simpl; intros.
  - inv H. constructor.
  - destruct g as [fd | v].
    + destruct (transl_fundef ce id fd) as [fd' | ] eqn:TF; try discriminate.
      monadInv H. constructor; auto. split; simpl; eauto.
    + monadInv H. constructor; auto. split; simpl; auto.
      eexists; split; reflexivity.
Qed.

Lemma transl_program_defs:
  forall p tp, transl_program p = OK tp ->
  list_forall2 (transl_globdef_rel (prog_comp_env p)) (prog_defs p) (AST.prog_defs tp).
Proof.
  unfold transl_program, transform_partial_program2; intros. monadInv H. simpl.
  apply transf_globdefs_rel; auto.
Qed.

Lemma transl_program_main:
  forall p tp, transl_program p = OK tp -> AST.prog_main tp = prog_main p.
Proof.
  unfold transl_program, transform_partial_program2; intros. monadInv H. reflexivity.
Qed.

Lemma transl_program_public:
  forall p tp, transl_program p = OK tp -> AST.prog_public tp = prog_public p.
Proof.
  unfold transl_program, transform_partial_program2; intros. monadInv H. reflexivity.
Qed.

Remark transl_globdef_rel_names:
  forall ce l l', list_forall2 (transl_globdef_rel ce) l l' -> map fst l' = map fst l.
Proof.
  induction 1; simpl; auto. destruct H as [A B]. congruence.
Qed.

Lemma transl_program_names:
  forall p tp, transl_program p = OK tp -> prog_defs_names tp = prog_defs_names p.
Proof.
  intros. unfold prog_defs_names; simpl.
  eapply transl_globdef_rel_names. apply transl_program_defs; auto.
Qed.

Remark list_forall2_length_z:
  forall (A B: Type) (P: A -> B -> Prop) l1 l2,
  list_forall2 P l1 l2 -> list_length_z l2 = list_length_z l1.
Proof.
  induction 1. auto. rewrite ! list_length_z_cons. congruence.
Qed.

Lemma transl_program_defs_length:
  forall p tp, transl_program p = OK tp ->
  list_length_z (AST.prog_defs tp) = list_length_z (prog_defs p).
Proof.
  intros. eapply list_forall2_length_z. apply transl_program_defs; auto.
Qed.

(** A definition of the translation comes from a definition of the
  program. *)

Lemma transl_program_internal_inv:
  forall p tp id tf, transl_program p = OK tp ->
  In (id, Gfun (AST.Internal tf)) (AST.prog_defs tp) ->
  exists f, In (id, Gfun (Internal f)) (prog_defs p)
         /\ transl_function (prog_comp_env p) f = OK tf.
Proof.
  intros.
  destruct (list_forall2_in_right _ (transl_program_defs _ _ H) H0)
    as ([id1 g1] & IN & A & B).
  simpl in *. subst id1. destruct g1 as [fd | v].
  - destruct B as (fd' & E & T). inv E.
    destruct fd as [f | ef targs tres cc]; simpl in T.
    + monadInv T. exists f; auto.
    + destruct (signature_eq (ef_sig ef) (signature_of_type targs tres cc)); inv T.
  - destruct B as (v' & E & _). discriminate.
Qed.

Lemma transl_program_var_inv:
  forall p tp id v', transl_program p = OK tp ->
  In (id, Gvar v') (AST.prog_defs tp) ->
  exists v, In (id, Gvar v) (prog_defs p) /\ gvar_init v' = gvar_init v.
Proof.
  intros.
  destruct (list_forall2_in_right _ (transl_program_defs _ _ H) H0)
    as ([id1 g1] & IN & A & B).
  simpl in *. subst id1. destruct g1 as [fd | v].
  - destruct B as (fd' & E & T). discriminate.
  - destruct B as (v1 & E & I). inv E. exists v; auto.
Qed.

(** The definition that an identifier is bound to in the translation
  matches the definition that it is bound to in the program. *)

Lemma transl_program_defmap:
  forall p tp id, transl_program p = OK tp ->
  option_rel (match_globdef match_fundef match_varinfo p)
             (prog_defmap p)!id (prog_defmap tp)!id.
Proof.
  intros. exact (match_program_defmap _ _ _ _ _ (transf_program_match _ _ H) id).
Qed.

(** An identifier is bound to an external function in the translation
  exactly when it is bound to the same external function in the
  program. *)

Lemma transl_program_defmap_external:
  forall p tp id ef targs tres cc, transl_program p = OK tp ->
  (prog_defmap p)!id = Some (Gfun (External ef targs tres cc)) ->
  (prog_defmap tp)!id = Some (Gfun (AST.External ef)).
Proof.
  intros p tp id ef targs tres cc TP E.
  generalize (transl_program_defmap _ _ id TP). intros R.
  rewrite E in R. inv R.
  match goal with HM: match_globdef _ _ _ _ _ |- _ => inv HM end.
  match goal with HF: match_fundef _ _ _ |- _ => inv HF end.
  reflexivity.
Qed.

Lemma transl_program_defmap_external_inv:
  forall p tp id ef, transl_program p = OK tp ->
  (prog_defmap tp)!id = Some (Gfun (AST.External ef)) ->
  exists targs tres cc, (prog_defmap p)!id = Some (Gfun (External ef targs tres cc)).
Proof.
  intros p tp id ef TP E.
  generalize (transl_program_defmap _ _ id TP). intros R.
  rewrite E in R. inv R.
  match goal with HM: match_globdef _ _ _ _ _ |- _ => inv HM end.
  match goal with HF: match_fundef _ _ _ |- _ => inv HF end.
  eauto.
Qed.

(** * The clauses on identifiers *)

Lemma transl_program_global_defined:
  forall p tp id, transl_program p = OK tp ->
  global_defined p id -> global_defined tp id.
Proof.
  unfold global_defined; intros p tp id TP D.
  rewrite (transl_program_names _ _ TP).
  rewrite (transl_program_main _ _ TP). exact D.
Qed.

Lemma transl_program_known_runtime_inv:
  forall p tp id, transl_program p = OK tp ->
  Completeness.known_runtime tp id -> Cshmgencomplete.known_runtime p id.
Proof.
  unfold Completeness.known_runtime, Cshmgencomplete.known_runtime.
  intros p tp id TP (name & sg & bf & A & B).
  destruct (transl_program_defmap_external_inv _ _ _ _ TP A) as (targs & tres & cc & C).
  exists name, sg, targs, tres, cc, bf; auto.
Qed.

Lemma transl_program_global_usable:
  forall p tp id, transl_program p = OK tp ->
  Cshmgencomplete.global_usable p id -> Completeness.global_usable tp id.
Proof.
  unfold Cshmgencomplete.global_usable, Completeness.global_usable; intros p tp id TP [A B].
  split.
  - eapply transl_program_global_defined; eauto.
  - intro K. elim B. eapply transl_program_known_runtime_inv; eauto.
Qed.

(** * The clauses on the global definitions *)

Lemma transl_program_globdefs:
  forall p tp, transl_program p = OK tp ->
     (Cshmgencomplete.helpers_declared p -> Selectioncomplete.helpers_declared tp)
  /\ (public_defined p -> public_defined tp)
  /\ (Cshmgencomplete.init_refs_ok p -> Completeness.init_refs_ok tp)
  /\ (defs_count_bounded p -> defs_count_bounded tp).
Proof.
  intros p tp TP. split; [| split; [| split]].
  - intros HELP name sg IN.
    destruct (HELP name sg IN) as (id & targs & tres & cc & D).
    exists id. eapply transl_program_defmap_external; eauto.
  - intros PUB id IN. eapply transl_program_global_defined; eauto. apply PUB.
    rewrite (transl_program_public _ _ TP) in IN. exact IN.
  - intros INIT id v' id' ofs IN INI.
    destruct (transl_program_var_inv _ _ _ _ TP IN) as (v & INV & E).
    rewrite E in INI.
    eapply transl_program_global_usable; eauto.
    exact (INIT id v id' ofs INV INI).
  - unfold defs_count_bounded. intros B.
    rewrite (transl_program_defs_length _ _ TP). exact B.
Qed.

(** * Success of the pass on a program *)

Lemma transf_globdefs_succeeds:
  forall ce (defs: list (ident * globdef Clight.fundef type)),
  (forall id f, In (id, Gfun (Internal f)) defs ->
     exists tf, transl_function ce f = OK tf) ->
  (forall id ef targs tres cc, In (id, Gfun (External ef targs tres cc)) defs ->
     ef_sig ef = signature_of_type targs tres cc) ->
  exists defs', transf_globdefs (transl_fundef ce) transl_globvar defs = OK defs'.
Proof.
  induction defs as [ | [id g] defs]; simpl; intros INT EXT.
  - eauto.
  - destruct IHdefs as [defs' E]. { intros; eapply INT; eauto. } { intros; eapply EXT; eauto. }
    destruct g as [fd | v].
    + destruct fd as [f | ef targs tres cc].
      * destruct (INT id f) as [tf TF]; auto. simpl. rewrite TF. simpl. rewrite E. simpl. eauto.
      * simpl. destruct (signature_eq (ef_sig ef) (signature_of_type targs tres cc)) as [S | S].
        rewrite E. simpl. eauto.
        elim S. eapply EXT; eauto.
    + simpl. rewrite E. simpl. eauto.
Qed.

Lemma transl_program_succeeds:
  forall p,
  (forall id f, In (id, Gfun (Internal f)) (prog_defs p) ->
     exists tf, transl_function (prog_comp_env p) f = OK tf) ->
  externals_well_declared p ->
  exists tp, transl_program p = OK tp.
Proof.
  intros p INT EXT.
  destruct (transf_globdefs_succeeds (prog_comp_env p) (prog_defs p) INT EXT) as [defs' E].
  unfold transl_program, transform_partial_program2. simpl.
  rewrite E. simpl. eauto.
Qed.

(** * The program *)

(** On a well-formed program all of whose functions translate,
  [transl_program] succeeds; every internal function of the result is
  the translation of an internal function of the program under the
  same identifier; [global_usable] passes from the program to the
  result; every external function of the definition map of the result
  comes from the same external function of the program; and the
  clauses on the global definitions hold of the result. *)

Theorem transl_program_complete:
  forall p,
  Cshmgencomplete.wf_program p ->
  (forall id f, In (id, Gfun (Internal f)) (prog_defs p) ->
     exists tf, transl_function (prog_comp_env p) f = OK tf) ->
  exists tp, transl_program p = OK tp
    /\ (forall id tf, In (id, Gfun (AST.Internal tf)) (AST.prog_defs tp) ->
          exists f, In (id, Gfun (Internal f)) (prog_defs p)
                 /\ transl_function (prog_comp_env p) f = OK tf)
    /\ (forall id, Cshmgencomplete.global_usable p id -> Completeness.global_usable tp id)
    /\ (forall id ef, (prog_defmap tp)!id = Some (Gfun (AST.External ef)) ->
          exists targs tres cc, (prog_defmap p)!id = Some (Gfun (External ef targs tres cc)))
    /\ Selectioncomplete.helpers_declared tp
    /\ public_defined tp
    /\ Completeness.init_refs_ok tp
    /\ defs_count_bounded tp.
Proof.
  intros p (WFF & EXT & HELP & PUB & INIT & CNT) FUN.
  destruct (transl_program_succeeds p FUN EXT) as [tp TP].
  destruct (transl_program_globdefs p tp TP) as (E1 & E2 & E3 & E4).
  exists tp. split; auto.
  split. { intros; eapply transl_program_internal_inv; eauto. }
  split. { intros; eapply transl_program_global_usable; eauto. }
  split. { intros; eapply transl_program_defmap_external_inv; eauto. }
  auto.
Qed.
