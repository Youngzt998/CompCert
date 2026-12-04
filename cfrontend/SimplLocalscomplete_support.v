(** Completeness of the pass [SimplLocals]: shared definitions and lemmas.

  This file holds what the proofs of the clauses of
  [SimplLocalscomplete.transf_program_complete] share:
  - induction principles for the statements of Clight;
  - a specification of [simpl_stmt] as a relation;
  - the two forms of the statement that replaces an assignment to a
    lifted variable;
  - the shape of the function that [transf_function] returns, and an
    induction principle for the statements that it adds at function
    entry;
  - facts about casts and the typing of the added statements;
  - the relation between the global definitions of a program and those
    of its image by [transf_program]. *)

Require Import Coqlib Errors Maps Integers AST Linking.
Require Import Ctypes Cop Clight.
Require Import Completeness Cshmgencomplete SimplLocalscomplete.
Require Import SimplLocals SimplLocalsproof.

(** * Induction principles for statements *)

Scheme statement_ind2 := Induction for statement Sort Prop
  with labeled_statements_ind2 := Induction for labeled_statements Sort Prop.
Combined Scheme statement_lblstmt_ind from statement_ind2, labeled_statements_ind2.

(** * The checks of [simpl_stmt] *)

Remark check_temp_inv:
  forall cenv id u, check_temp cenv id = OK u -> VSet.mem id cenv = false.
Proof.
  unfold check_temp; intros. destruct (VSet.mem id cenv); congruence.
Qed.

Remark check_opttemp_inv:
  forall cenv optid u, check_opttemp cenv optid = OK u ->
  forall id, optid = Some id -> VSet.mem id cenv = false.
Proof.
  unfold check_opttemp; intros. subst optid. eapply check_temp_inv; eauto.
Qed.

Remark check_temp_ok:
  forall cenv id, ~ VSet.In id cenv -> check_temp cenv id = OK tt.
Proof.
  unfold check_temp; intros. destruct (VSet.mem id cenv) eqn:M; auto.
  elim H. apply VSet.mem_2; auto.
Qed.

Remark check_opttemp_ok:
  forall cenv optid,
  (forall id, In id (temps_of_dest optid) -> ~ VSet.In id cenv) ->
  check_opttemp cenv optid = OK tt.
Proof.
  unfold check_opttemp; intros. destruct optid; auto.
  apply check_temp_ok. apply H. simpl; auto.
Qed.

(** * [simpl_stmt] as a relation *)

(** [simpl_stmt_spec cenv s s']: the statement [s'] is the result of
  [simpl_stmt cenv] on the statement [s].  The relation has one rule
  for each case of [simpl_stmt]; the premises on [VSet.mem] are the
  checks that the function performed. *)

Inductive simpl_stmt_spec (cenv: compilenv) : statement -> statement -> Prop :=
  | spec_Sskip:
      simpl_stmt_spec cenv Sskip Sskip
  | spec_Sassign_lifted: forall id ty a,
      VSet.mem id cenv = true ->
      simpl_stmt_spec cenv (Sassign (Evar id ty) a)
                           (Sset_debug id ty (simpl_expr cenv a))
  | spec_Sassign: forall a1 a2,
      is_liftable_var cenv a1 = None ->
      simpl_stmt_spec cenv (Sassign a1 a2)
                           (Sassign (simpl_expr cenv a1) (simpl_expr cenv a2))
  | spec_Sset: forall id a,
      VSet.mem id cenv = false ->
      simpl_stmt_spec cenv (Sset id a) (Sset id (simpl_expr cenv a))
  | spec_Scall: forall optid a al,
      (forall id, optid = Some id -> VSet.mem id cenv = false) ->
      simpl_stmt_spec cenv (Scall optid a al)
                           (Scall optid (simpl_expr cenv a) (simpl_exprlist cenv al))
  | spec_Sbuiltin: forall optid ef tyargs al,
      (forall id, optid = Some id -> VSet.mem id cenv = false) ->
      simpl_stmt_spec cenv (Sbuiltin optid ef tyargs al)
                           (Sbuiltin optid ef tyargs (simpl_exprlist cenv al))
  | spec_Ssequence: forall s1 s2 s1' s2',
      simpl_stmt_spec cenv s1 s1' -> simpl_stmt_spec cenv s2 s2' ->
      simpl_stmt_spec cenv (Ssequence s1 s2) (Ssequence s1' s2')
  | spec_Sifthenelse: forall a s1 s2 s1' s2',
      simpl_stmt_spec cenv s1 s1' -> simpl_stmt_spec cenv s2 s2' ->
      simpl_stmt_spec cenv (Sifthenelse a s1 s2)
                           (Sifthenelse (simpl_expr cenv a) s1' s2')
  | spec_Sloop: forall s1 s2 s1' s2',
      simpl_stmt_spec cenv s1 s1' -> simpl_stmt_spec cenv s2 s2' ->
      simpl_stmt_spec cenv (Sloop s1 s2) (Sloop s1' s2')
  | spec_Sbreak:
      simpl_stmt_spec cenv Sbreak Sbreak
  | spec_Scontinue:
      simpl_stmt_spec cenv Scontinue Scontinue
  | spec_Sreturn: forall opta,
      simpl_stmt_spec cenv (Sreturn opta)
                           (Sreturn (option_map (simpl_expr cenv) opta))
  | spec_Sswitch: forall a ls ls',
      simpl_lblstmt_spec cenv ls ls' ->
      simpl_stmt_spec cenv (Sswitch a ls) (Sswitch (simpl_expr cenv a) ls')
  | spec_Slabel: forall lbl s s',
      simpl_stmt_spec cenv s s' ->
      simpl_stmt_spec cenv (Slabel lbl s) (Slabel lbl s')
  | spec_Sgoto: forall lbl,
      simpl_stmt_spec cenv (Sgoto lbl) (Sgoto lbl)

with simpl_lblstmt_spec (cenv: compilenv) : labeled_statements -> labeled_statements -> Prop :=
  | spec_LSnil:
      simpl_lblstmt_spec cenv LSnil LSnil
  | spec_LScons: forall c s s' ls ls',
      simpl_stmt_spec cenv s s' -> simpl_lblstmt_spec cenv ls ls' ->
      simpl_lblstmt_spec cenv (LScons c s ls) (LScons c s' ls').

Scheme simpl_stmt_spec_ind2 := Minimality for simpl_stmt_spec Sort Prop
  with simpl_lblstmt_spec_ind2 := Minimality for simpl_lblstmt_spec Sort Prop.
Combined Scheme simpl_stmt_lblstmt_spec_ind
  from simpl_stmt_spec_ind2, simpl_lblstmt_spec_ind2.

Lemma simpl_stmt_spec_holds:
  forall cenv,
     (forall s s', simpl_stmt cenv s = OK s' -> simpl_stmt_spec cenv s s')
  /\ (forall ls ls', simpl_lblstmt cenv ls = OK ls' -> simpl_lblstmt_spec cenv ls ls').
Proof.
  intros cenv. apply statement_lblstmt_ind; simpl.
  - (* Sskip *)
    intros s' E. inv E. constructor.
  - (* Sassign *)
    intros a1 a2 s' E. generalize (is_liftable_var_charact cenv a1).
    destruct (is_liftable_var cenv a1) as [id | ] eqn:L; intros C; inv E.
    + destruct C as (ty & A & M). subst a1. apply spec_Sassign_lifted; auto.
    + apply spec_Sassign; auto.
  - (* Sset *)
    intros id a s' E. monadInv E. apply spec_Sset. eapply check_temp_inv; eauto.
  - (* Scall *)
    intros optid a al s' E. monadInv E. apply spec_Scall. eapply check_opttemp_inv; eauto.
  - (* Sbuiltin *)
    intros optid ef tyargs al s' E. monadInv E. apply spec_Sbuiltin. eapply check_opttemp_inv; eauto.
  - (* Ssequence *)
    intros s1 IH1 s2 IH2 s' E. monadInv E. constructor; auto.
  - (* Sifthenelse *)
    intros a s1 IH1 s2 IH2 s' E. monadInv E. constructor; auto.
  - (* Sloop *)
    intros s1 IH1 s2 IH2 s' E. monadInv E. constructor; auto.
  - (* Sbreak *)
    intros s' E. inv E. constructor.
  - (* Scontinue *)
    intros s' E. inv E. constructor.
  - (* Sreturn *)
    intros opta s' E. inv E. constructor.
  - (* Sswitch *)
    intros a ls IH s' E. monadInv E. constructor; auto.
  - (* Slabel *)
    intros lbl s IH s' E. monadInv E. constructor; auto.
  - (* Sgoto *)
    intros lbl s' E. inv E. constructor.
  - (* LSnil *)
    intros ls' E. inv E. constructor.
  - (* LScons *)
    intros c s IH1 ls IH2 ls' E. monadInv E. constructor; auto.
Qed.

Lemma simpl_stmt_spec_of:
  forall cenv s s', simpl_stmt cenv s = OK s' -> simpl_stmt_spec cenv s s'.
Proof.
  intros. apply (proj1 (simpl_stmt_spec_holds cenv)); auto.
Qed.

Lemma simpl_exprlist_length:
  forall cenv al, length (simpl_exprlist cenv al) = length al.
Proof.
  intros. unfold simpl_exprlist. apply map_length.
Qed.

(** * The statement that replaces an assignment to a lifted variable *)

(** [make_cast] returns its argument or a cast of its argument. *)

Lemma make_cast_cases:
  forall a ty, make_cast a ty = a \/ make_cast a ty = Ecast a ty.
Proof.
  intros. unfold make_cast. destruct (classify_cast (typeof a) ty); auto.
  match goal with i: intsize |- _ => destruct i end; auto.
Qed.

(** A property holds of [Sset_debug id ty a] if it holds of its two
  forms, without and with the debug annotation. *)

Lemma Sset_debug_cases:
  forall (P: statement -> Prop) id ty a,
  P (Sset id (make_cast a ty)) ->
  P (Ssequence (Sset id (make_cast a ty)) (Sdebug_temp id ty)) ->
  P (Sset_debug id ty a).
Proof.
  intros. unfold Sset_debug. destruct (Compopts.debug tt); auto.
Qed.

(** * The function that [transf_function] returns *)

Lemma transf_function_shape:
  forall f tf, transf_function f = OK tf ->
  exists body',
     simpl_stmt (cenv_for f) (fn_body f) = OK body'
  /\ list_disjoint (var_names (fn_params f)) (var_names (fn_temps f))
  /\ tf = {| fn_return := fn_return f; fn_callconv := fn_callconv f;
             fn_params := fn_params f;
             fn_vars := remove_lifted (cenv_for f) (fn_params f ++ fn_vars f);
             fn_temps := add_lifted (cenv_for f) (fn_vars f) (fn_temps f);
             fn_body := add_debug_params (fn_params f)
                          (store_params (cenv_for f) (fn_params f)
                            (add_debug_vars (remove_lifted (cenv_for f) (fn_params f ++ fn_vars f)) body')) |}.
Proof.
  unfold transf_function; intros. monadInv H. exists x; auto.
Qed.

Lemma remove_lifted_charact:
  forall cenv vars id ty,
  In (id, ty) (remove_lifted cenv vars) <-> In (id, ty) vars /\ VSet.mem id cenv = false.
Proof.
  intros. unfold remove_lifted. rewrite filter_charact. simpl.
  destruct (VSet.mem id cenv); simpl; intuition congruence.
Qed.

Lemma add_lifted_charact:
  forall cenv vars1 vars2 id ty,
  In (id, ty) (add_lifted cenv vars1 vars2) <->
  (In (id, ty) vars1 /\ VSet.mem id cenv = true) \/ In (id, ty) vars2.
Proof.
  intros. unfold add_lifted. rewrite in_app, filter_charact. simpl. tauto.
Qed.

(** A lifted identifier names a parameter or a variable. *)

Lemma lifted_in_locals:
  forall f id, VSet.In id (cenv_for f) -> In id (var_names (fn_params f ++ fn_vars f)).
Proof.
  intros. eapply cenv_for_gen_domain. exact H.
Qed.

(** A declared name that is not lifted stays among the variables. *)

Lemma remove_lifted_names:
  forall cenv vars id,
  In id (var_names vars) -> VSet.mem id cenv = false ->
  In id (var_names (remove_lifted cenv vars)).
Proof.
  unfold var_names; intros. apply list_in_map_inv in H. destruct H as ([id' ty] & E & IN).
  simpl in E; subst id'. change id with (fst (id, ty)). apply in_map.
  apply remove_lifted_charact; auto.
Qed.

(** ** The statements added at function entry *)

(** The body of the function that [transf_function] returns is the
  result of [simpl_stmt] preceded by three groups of statements: a
  debug annotation for every parameter, a store for every parameter
  that stays in memory, and a debug annotation for every variable that
  stays in memory.  A property [P] holds of the whole body if it holds
  of the result of [simpl_stmt] and if each added statement preserves
  it.  On x86, [Conventions1.parameter_needs_normalization] is the
  constant [false], so a lifted parameter gets no statement. *)

Lemma entry_code_ind:
  forall (P: statement -> Prop) cenv params vars,
  (forall id ty s, In (id, ty) params ->
     P s -> P (Ssequence (Sdebug_temp id ty) s)) ->
  (forall id ty s, In (id, ty) params -> VSet.mem id cenv = false ->
     P s -> P (Ssequence (Sassign (Evar id ty) (Etempvar id ty)) s)) ->
  (forall id ty s, In (id, ty) vars ->
     P s -> P (Ssequence (Sdebug_var id ty) s)) ->
  forall s, P s ->
  P (add_debug_params params (store_params cenv params (add_debug_vars vars s))).
Proof.
  intros P cenv params vars DP ST DV s PS.
  assert (A: P (add_debug_vars vars s)).
  { unfold add_debug_vars. destruct (Compopts.debug tt); auto.
    assert (G: forall l, incl l vars -> P (fold_right add_debug_var s l)).
    { induction l as [ | [id ty] l]; simpl; intros I; auto.
      apply DV. apply I; simpl; auto.
      apply IHl. red; intros; apply I; simpl; auto. }
    apply G. apply incl_refl. }
  assert (B: forall s1, P s1 -> P (store_params cenv params s1)).
  { intros s1 PS1.
    assert (G: forall l, incl l params -> P (store_params cenv l s1)).
    { induction l as [ | [id ty] l]; simpl; intros I; auto.
      assert (R: P (store_params cenv l s1)).
      { apply IHl. red; intros; apply I; simpl; auto. }
      destruct (VSet.mem id cenv) eqn:M.
      - unfold Conventions1.parameter_needs_normalization. exact R.
      - apply ST; auto. apply I; simpl; auto. }
    apply G. apply incl_refl. }
  assert (C: forall s1, P s1 -> P (add_debug_params params s1)).
  { intros s1 PS1. unfold add_debug_params. destruct (Compopts.debug tt); auto.
    assert (G: forall l, incl l params -> P (fold_right add_debug_param s1 l)).
    { induction l as [ | [id ty] l]; simpl; intros I; auto.
      apply DP. apply I; simpl; auto.
      apply IHl. red; intros; apply I; simpl; auto. }
    apply G. apply incl_refl. }
  auto.
Qed.

(** * Casts and the typing of the added statements *)

(** When [make_cast] returns its argument and the target type is not
  [void], the argument has the Cminor type of the target type. *)

Lemma classify_cast_identity_typ:
  forall tfrom tto, tto <> Tvoid ->
  match classify_cast tfrom tto with
  | cast_case_pointer | cast_case_i2i I32 _ | cast_case_f2f | cast_case_s2s
  | cast_case_l2l | cast_case_struct _ _ | cast_case_union _ _ | cast_case_void =>
      typ_of_type tfrom = typ_of_type tto
  | _ => True
  end.
Proof.
  intros. destruct tto; destruct tfrom; try congruence;
  try destruct i; try destruct i0; try destruct f; try destruct f0;
  vm_compute; auto.
Qed.

Lemma make_cast_typ:
  forall a tto, tto <> Tvoid ->
  typ_of_type (typeof (make_cast a tto)) = typ_of_type tto.
Proof.
  intros. unfold make_cast. generalize (classify_cast_identity_typ (typeof a) tto H).
  destruct (classify_cast (typeof a) tto); simpl; auto;
  repeat match goal with i : intsize |- _ => destruct i end; simpl; auto.
Qed.

(** A type that an assignment stores casts to itself. *)

Lemma store_ok_cast_self:
  forall ce ty, store_ok ce ty -> classify_cast ty ty <> cast_case_default.
Proof.
  unfold store_ok; intros. destruct ty; simpl in *; try contradiction;
  try destruct i; try destruct f; vm_compute; congruence.
Qed.

(** Every type casts to its converted type, which has the same Cminor type. *)

Lemma typeconv_cast:
  forall ty, classify_cast ty (typeconv ty) <> cast_case_default
          /\ typ_of_type (typeconv ty) = typ_of_type ty
          /\ (typeconv ty = Tvoid -> ty = Tvoid).
Proof.
  destruct ty; try destruct i; try destruct f; vm_compute; intuition congruence.
Qed.

(** A type of access mode [By_value] is complete. *)

Lemma by_value_complete:
  forall ce ty chunk, access_mode ty = By_value chunk -> complete_type ce ty = true.
Proof.
  destruct ty; simpl; intros; try discriminate; auto.
Qed.

(** The signature of the debug annotation of a temporary. *)

Lemma debug_temp_sig:
  forall k id ty,
  proj_sig_args (ef_sig (EF_debug k id (typ_of_type ty :: nil))) = map typ_of_type (typeconv ty :: nil).
Proof.
  intros. destruct ty; simpl; try destruct i; try destruct f; reflexivity.
Qed.

(** The typing of the added statements. *)

Lemma debug_var_wt:
  forall ce te rt id ty, wt_stmt ce te rt (Sdebug_var id ty).
Proof.
  intros. unfold Sdebug_var. apply wt_Sbuiltin.
  - simpl. split; [| split; [| split]].
    + apply wt_Eaddrof. apply wt_lv_var. reflexivity.
    + red. simpl. congruence.
    + intro E; discriminate E.
    + constructor.
  - reflexivity.
  - reflexivity.
  - intros id0 E; discriminate E.
Qed.

Lemma debug_temp_wt:
  forall ce te rt id ty, te id = typ_of_type ty -> wt_stmt ce te rt (Sdebug_temp id ty).
Proof.
  intros. unfold Sdebug_temp. destruct (typeconv_cast ty) as (A & B & C).
  apply wt_Sbuiltin.
  - simpl. split; [| split; [| split]].
    + apply wt_Etempvar. auto.
    + exact A.
    + intro E. rewrite (C E). reflexivity.
    + constructor.
  - reflexivity.
  - apply debug_temp_sig.
  - intros id0 E; discriminate E.
Qed.

Lemma store_param_wt:
  forall ce te rt id ty, store_ok ce ty -> te id = typ_of_type ty ->
  wt_stmt ce te rt (Sassign (Evar id ty) (Etempvar id ty)).
Proof.
  intros. apply wt_Sassign with (bf := Full).
  - apply wt_lv_var.
  - apply wt_Etempvar; auto.
  - red. simpl. eapply store_ok_cast_self; eauto.
  - simpl. unfold store_ok in H. destruct (access_mode ty); auto.
Qed.

(** * The global definitions of a program and of its image *)

(** [transf_globdef_rel d d']: the definition [d'] is the image of the
  definition [d]: it has the same name; a function definition becomes
  its image by [transf_fundef]; a variable is unchanged. *)

Definition transf_globdef_rel (d d': ident * globdef fundef type) : Prop :=
  fst d' = fst d /\
  match snd d with
  | Gfun fd => exists fd', snd d' = Gfun fd' /\ transf_fundef fd = OK fd'
  | Gvar v => snd d' = Gvar v
  end.

Lemma transf_program_defs:
  forall p p', transf_program p = OK p' ->
  list_forall2 transf_globdef_rel (prog_defs p) (prog_defs p').
Proof.
  intros. destruct (match_transf_program _ _ H) as [[M _] _].
  eapply list_forall2_imply. eexact M.
  intros [id g] [id' g'] _ _ [A B]. unfold transf_globdef_rel; simpl in *.
  split. congruence.
  inv B.
  - eauto.
  - match goal with HV: match_globvar _ _ _ |- _ => inv HV end. auto.
Qed.

Lemma transf_program_comp_env:
  forall p p', transf_program p = OK p' -> prog_comp_env p' = prog_comp_env p.
Proof.
  unfold transf_program; intros. monadInv H. reflexivity.
Qed.

Lemma transf_program_main:
  forall p p', transf_program p = OK p' -> prog_main p' = prog_main p.
Proof.
  intros. destruct (match_transf_program _ _ H) as [M _]. exact (match_program_main M).
Qed.

Lemma transf_program_public:
  forall p p', transf_program p = OK p' -> prog_public p' = prog_public p.
Proof.
  intros. destruct (match_transf_program _ _ H) as [M _].
  exact (match_program_public _ _ _ _ _ M).
Qed.

Remark transf_globdef_rel_names:
  forall l l', list_forall2 transf_globdef_rel l l' -> map fst l' = map fst l.
Proof.
  induction 1; simpl; auto. destruct H as [A B]. congruence.
Qed.

Lemma transf_program_names:
  forall p p', transf_program p = OK p' -> prog_defs_names p' = prog_defs_names p.
Proof.
  intros. unfold prog_defs_names; simpl.
  apply transf_globdef_rel_names. apply transf_program_defs; auto.
Qed.

Remark list_forall2_length_z:
  forall (A B: Type) (P: A -> B -> Prop) l1 l2,
  list_forall2 P l1 l2 -> list_length_z l2 = list_length_z l1.
Proof.
  induction 1. auto. rewrite ! list_length_z_cons. congruence.
Qed.

Lemma transf_program_defs_length:
  forall p p', transf_program p = OK p' ->
  list_length_z (prog_defs p') = list_length_z (prog_defs p).
Proof.
  intros. eapply list_forall2_length_z. apply transf_program_defs; auto.
Qed.

(** A definition of the image comes from a definition of the program. *)

Lemma transf_program_internal_inv:
  forall p p' id tf, transf_program p = OK p' ->
  In (id, Gfun (Internal tf)) (prog_defs p') ->
  exists f, In (id, Gfun (Internal f)) (prog_defs p) /\ transf_function f = OK tf.
Proof.
  intros.
  destruct (list_forall2_in_right _ (transf_program_defs _ _ H) H0)
    as ([id1 g1] & IN & A & B).
  simpl in *. subst id1. destruct g1 as [fd | v].
  - destruct B as (fd' & E & T). inv E.
    destruct fd as [f | ef targs tres cc]; simpl in T.
    + monadInv T. exists f; auto.
    + inv T.
  - discriminate.
Qed.

Lemma transf_program_external_inv:
  forall p p' id ef targs tres cc, transf_program p = OK p' ->
  In (id, Gfun (External ef targs tres cc)) (prog_defs p') ->
  In (id, Gfun (External ef targs tres cc)) (prog_defs p).
Proof.
  intros.
  destruct (list_forall2_in_right _ (transf_program_defs _ _ H) H0)
    as ([id1 g1] & IN & A & B).
  simpl in *. subst id1. destruct g1 as [fd | v].
  - destruct B as (fd' & E & T). inv E.
    destruct fd as [f | ef1 targs1 tres1 cc1]; simpl in T.
    + monadInv T.
    + inv T. auto.
  - discriminate.
Qed.

Lemma transf_program_var_inv:
  forall p p' id v, transf_program p = OK p' ->
  In (id, Gvar v) (prog_defs p') -> In (id, Gvar v) (prog_defs p).
Proof.
  intros.
  destruct (list_forall2_in_right _ (transf_program_defs _ _ H) H0)
    as ([id1 g1] & IN & A & B).
  simpl in *. subst id1. destruct g1 as [fd | v1].
  - destruct B as (fd' & E & T). discriminate.
  - inv B. auto.
Qed.

(** The definition that an identifier is bound to in the image is the
  image of the definition that it is bound to in the program. *)

Lemma transf_program_defmap:
  forall p p' id, transf_program p = OK p' ->
  option_rel (match_globdef (fun (_: AST.program fundef type) f tf => transf_fundef f = OK tf) eq
                            (program_of_program p))
             (prog_defmap p)!id (prog_defmap p')!id.
Proof.
  intros. destruct (match_transf_program _ _ H) as [M _].
  exact (match_program_defmap _ _ _ _ _ M id).
Qed.

(** An identifier is bound to an external function in the image
  exactly when it is bound to the same external function in the
  program. *)

Lemma transf_program_defmap_external:
  forall p p' id ef targs tres cc, transf_program p = OK p' ->
  (prog_defmap p)!id = Some (Gfun (External ef targs tres cc)) ->
  (prog_defmap p')!id = Some (Gfun (External ef targs tres cc)).
Proof.
  intros p p' id ef targs tres cc TP E.
  generalize (transf_program_defmap _ _ id TP). intros R.
  rewrite E in R. inv R.
  match goal with HM: match_globdef _ _ _ _ _ |- _ => inv HM end.
  match goal with HT: transf_fundef _ = OK _ |- _ => simpl in HT; inv HT end.
  reflexivity.
Qed.

Lemma transf_program_defmap_external_inv:
  forall p p' id ef targs tres cc, transf_program p = OK p' ->
  (prog_defmap p')!id = Some (Gfun (External ef targs tres cc)) ->
  (prog_defmap p)!id = Some (Gfun (External ef targs tres cc)).
Proof.
  intros p p' id ef targs tres cc TP E.
  generalize (transf_program_defmap _ _ id TP). intros R.
  rewrite E in R. inv R.
  match goal with HM: match_globdef _ _ _ _ _ |- _ => inv HM end.
  match goal with
  | HT: transf_fundef ?fd = OK _ |- _ =>
      destruct fd; simpl in HT; [monadInv HT | inv HT]
  end.
  reflexivity.
Qed.

(** The clauses on identifiers carry over to the image. *)

Lemma transf_program_global_defined:
  forall p p' id, transf_program p = OK p' ->
  global_defined p id -> global_defined p' id.
Proof.
  unfold global_defined; intros p p' id TP D.
  rewrite (transf_program_names _ _ TP).
  simpl in *. rewrite (transf_program_main _ _ TP). exact D.
Qed.

Lemma transf_program_known_runtime_inv:
  forall p p' id, transf_program p = OK p' ->
  known_runtime p' id -> known_runtime p id.
Proof.
  unfold known_runtime; intros p p' id TP (name & sg & targs & tres & cc & bf & A & B).
  exists name, sg, targs, tres, cc, bf; split; auto.
  eapply transf_program_defmap_external_inv; eauto.
Qed.

Lemma transf_program_global_usable:
  forall p p' id, transf_program p = OK p' ->
  Cshmgencomplete.global_usable p id -> Cshmgencomplete.global_usable p' id.
Proof.
  unfold Cshmgencomplete.global_usable; intros p p' id TP [A B]. split.
  - eapply transf_program_global_defined; eauto.
  - intro K. elim B. eapply transf_program_known_runtime_inv; eauto.
Qed.
