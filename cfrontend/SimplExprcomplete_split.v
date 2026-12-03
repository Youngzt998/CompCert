(** Completeness of the pass [SimplExpr]: the statement follows from
  five propositions on the translation of one function.

  [SimplExpr.transl_program] transforms a program definition by
  definition.  The lemmas of [SimplExprcomplete_support] reduce the
  success of the pass to the success of [SimplExpr.transl_function] on
  every function of the program, and give the clauses of
  [SimplLocalscomplete.wf_program] on the global definitions of the
  image.  The clauses on a function of the image are divided among the
  five propositions below:

  - [success_statement]: [transl_function] succeeds;
  - [typing_statement]: the result is well typed;
  - [temps_statement]: every temporary of the result is declared;
  - [control_statement]: the exits, the labels and the keys of the
    switches of the result;
  - [globals_statement]: the references of the result to its variables
    and to the global definitions.

  The clauses that relate the temporaries of the result to its
  parameters and local variables are those of
  [SimplExprcomplete_temps]; the clauses on the parameters and local
  variables themselves are those of the function translated. *)

Require Import Coqlib Maps Integers Floats Values AST Memory Errors.
Require Import Ctypes Cop Csyntax Clight.
Require Import SimplExpr SimplExprspec.
Require Import Completeness Cshmgencomplete SimplExprcomplete SimplLocalscomplete.
Require Ctyping.
Require Import SimplExprcomplete_temps SimplExprcomplete_support.

(** * The five propositions *)

(** The pass fails at an [Eloc], at an [Eparen], at an [Eval] of a
  pointer or of [Vundef], and at an access to a member that has no
  offset in the type of the expression that the pass built for the
  struct or union.  [transl_function] therefore succeeds on a function
  whose nodes are source forms, whose member accesses resolve, and
  whose type annotations agree with the types of the operands. *)

Definition success_statement : Prop :=
  forall ce f,
  body_nodes source_form f ->
  body_nodes (field_resolves ce) f ->
  body_nodes annot_ok f ->
  exists tf, transl_function ce f = OK tf.

(** The translation of a function that is well typed and satisfies the
  clauses of [SimplExprcomplete.wf_function] is well typed.  The types
  [ge] of the global identifiers are arbitrary. *)

Definition typing_statement : Prop :=
  forall p ge f tf,
  SimplExprcomplete.wf_function p f ->
  SimplExprcomplete.wt_function p.(prog_comp_env) ge f ->
  transl_function p.(prog_comp_env) f = OK tf ->
  Cshmgencomplete.wt_function p.(prog_comp_env) tf.

(** Every temporary that the translation of a function reads or sets
  is one of the temporaries that the translation declares. *)

Definition temps_statement : Prop :=
  forall ce f tf,
  transl_function ce f = OK tf ->
  forall id, In id (temps_of tf.(fn_body)) -> In id (var_names tf.(fn_temps)).

(** The translation of a function keeps its exits enclosed, has its
  labels and the targets of its [Sgoto] statements, and keeps the keys
  of its switches in the range of the type of their argument. *)

Definition control_statement : Prop :=
  forall ce f tf,
  transl_function ce f = OK tf ->
     (jumps_enclosed false false f.(Csyntax.fn_body) ->
      exits_ok false false tf.(fn_body))
  /\ (SimplExprcomplete.labels_wf f -> Cshmgencomplete.labels_wf tf)
  /\ (body_nodes annot_ok f ->
      SimplExprcomplete.switch_keys_in_range f.(Csyntax.fn_body) ->
      Cshmgencomplete.switch_keys_in_range tf.(fn_body)).

(** In the translation of a function of a well-formed program, every
  use of a parameter or of a local variable has the machine type of
  its declaration, and every reference to a global identifier
  satisfies [Cshmgencomplete.globals_ok] in the image of the program. *)

Definition globals_statement : Prop :=
  forall p p' id f tf,
  SimplExprcomplete.wf_program p -> transl_program p = OK p' ->
  In (id, Gfun (Internal f)) p.(prog_defs) ->
  transl_function p.(prog_comp_env) f = OK tf ->
     evar_types_agree tf
  /\ globals_ok p' (var_names (tf.(fn_params) ++ tf.(fn_vars))) tf.

(** * The derivation *)

(** A temporary that a statement sets is a temporary of the statement. *)

Lemma written_temps_temps_of:
  forall s id, In id (written_temps s) -> In id (temps_of s)
with written_temps_ls_temps_of:
  forall ls id, In id (written_temps_ls ls) -> In id (temps_of_ls ls).
Proof.
- clear written_temps_temps_of.
  induction s; simpl; intros id IN; try contradiction;
  repeat rewrite in_app_iff in *; simpl in *; intuition eauto.
- clear written_temps_ls_temps_of.
  induction ls; simpl; intros id IN; try contradiction;
  repeat rewrite in_app_iff in *; intuition eauto.
Qed.

(** The only type that is accessed by nothing is [void]. *)

Remark access_mode_by_nothing:
  forall ty, access_mode ty = By_nothing -> ty = Tvoid.
Proof.
  intros ty AM.
  destruct ty as [ | sz sg a | sg a | fs a | t a | t n a | tl tr cc | id a | id a ]; auto;
  try destruct sz; try destruct sg; try destruct fs; discriminate.
Qed.

(** A parameter of the function translated can be assigned to. *)

Lemma params_storable_store_ok:
  forall ce f,
  SimplExprcomplete.params_storable ce f ->
  forall id ty, In (id, ty) (Csyntax.fn_params f) -> store_ok ce ty.
Proof.
  intros ce f PS id ty IN. destruct (PS id ty IN) as [A B].
  unfold store_ok. destruct (access_mode ty) eqn:AM; auto.
  apply access_mode_by_nothing in AM. subst ty. discriminate.
Qed.

Theorem derive:
  success_statement -> typing_statement -> temps_statement ->
  control_statement -> globals_statement ->
  SimplExprcomplete.transf_program_complete.
Proof.
  intros SUCC TY TMP CTL GLOB.
  unfold SimplExprcomplete.transf_program_complete, complete. intros p WF.
  pose proof WF as (WT & WFF & EXT & HELP & PUB & INIT & CNT).
  (* The pass succeeds. *)
  destruct (transl_program_succeeds_gen p) as (p' & TP).
  { intros id f IN. pose proof (WFF id f IN) as WFf. apply SUCC.
    - exact (SimplExprcomplete.wf_source_form _ _ WFf).
    - exact (SimplExprcomplete.wf_field_resolves _ _ WFf).
    - eapply wf_program_annot_ok; eauto. }
  exists p'; split; auto.
  (* The clauses on the global definitions. *)
  destruct (transl_program_globdefs p p' TP) as (E1 & E2 & E3 & E4 & E5).
  assert (CE: prog_comp_env p' = prog_comp_env p)
    by (eapply transl_program_comp_env; eauto).
  split; [| split; [| split; [| split; [| split]]]]; auto.
  (* The clauses on a function of the image. *)
  intros id tf IN.
  destruct (transl_program_internal_inv _ _ _ _ TP IN) as (f & INF & TF).
  pose proof (WFF id f INF) as WFf.
  pose proof (wf_program_wt_function p id f WF INF) as WTf.
  destruct (transl_function_fields _ _ _ TF) as (F1 & F2 & F3 & F4).
  destruct (CTL _ _ _ TF) as (C1 & C2 & C3).
  destruct (GLOB p p' id f tf WF TP INF TF) as (G1 & G2).
  pose proof (TMP _ _ _ TF) as DECL.
  constructor.
  - (* wf_typed *)
    rewrite CE. eapply TY; eauto.
  - (* wf_evar_types_agree *)
    exact G1.
  - (* wf_params_temps_disjoint *)
    eapply transl_function_wf_params_temps_disjoint; eauto.
  - (* wf_written_temps_fresh *)
    eapply transl_function_wf_written_temps_fresh; eauto.
    intros x INx. apply DECL. apply written_temps_temps_of; auto.
  - (* wf_locals_norepet *)
    rewrite F3, F4. exact (SimplExprcomplete.wf_names_norepet _ _ WFf).
  - (* wf_vars_temps_disjoint *)
    eapply transl_function_wf_vars_temps_disjoint; eauto.
  - (* wf_params_storable *)
    rewrite CE. intros x ty INx. rewrite F3 in INx.
    eapply params_storable_store_ok; eauto.
    exact (SimplExprcomplete.wf_params_storable _ _ WFf).
  - (* wf_vars_complete *)
    rewrite CE. intros x ty INx. rewrite F4 in INx.
    exact (SimplExprcomplete.wf_vars_complete _ _ WFf x ty INx).
  - (* wf_temps_declared *)
    intros x INx. unfold var_names. rewrite map_app. apply in_or_app. right.
    apply DECL; auto.
  - (* wf_stack_bounded *)
    rewrite CE, F3, F4. exact (SimplExprcomplete.wf_stack_bounded _ _ WFf).
  - (* wf_exits_ok *)
    apply C1. exact (SimplExprcomplete.wf_jumps_enclosed _ _ WFf).
  - (* wf_labels_wf *)
    apply C2. exact (SimplExprcomplete.wf_labels _ _ WFf).
  - (* wf_switch_keys *)
    apply C3.
    + eapply wf_program_annot_ok; eauto.
    + exact (SimplExprcomplete.wf_switch_keys_in_range _ _ WFf).
  - (* wf_globals_ok *)
    exact G2.
Qed.
