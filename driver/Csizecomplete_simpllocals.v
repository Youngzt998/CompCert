(** The clause of CompCert C on the size of a function: [SimplLocals]
  keeps the weight and the debug variables of a function.

  [Csizecomplete_measures] defines two weights of a Clight function.
  Both count 5 and the weight of the body.  [cl_weight_locals], the
  weight of a function that [SimplLocals] translates, counts 168 more for
  each parameter and 51 more for each local variable.  [cl_weight],
  the weight of a function that [Cshmgen] translates, counts 1 more for
  each parameter.  [Csizecomplete_measures] defines two lists of debug
  variables in the same way.  Both contain the variables that the
  builtins [EF_debug 2] of the body and the external functions of the
  program name.  [cl_debug_idents_locals], the list of a function
  that [SimplLocals] translates, contains the parameters and the local
  variables as well.  [cl_debug_idents] is the list of a function
  that [Cshmgen] translates.

  This file proves [Csizecomplete_passes.simpllocals_keeps_csize]
  ([simpllocals_keeps_csize_holds]): every internal function of the
  Clight program that [SimplLocals.transf_program] returns is the
  image of an internal function of the input of the same name, that
  is, the function that [SimplLocals.transf_function] returns for it;
  its weight [cl_weight] is at most the weight [cl_weight_locals] of
  this function, and its debug variables [cl_debug_idents] are among
  the debug variables [cl_debug_idents_locals] of this function.  The
  proof holds for every Clight program on which the pass succeeds, and
  for both answers of [Compopts.debug], which is declared without a
  definition.

  The file proves, for the functions of [SimplLocals]:
  - [simpl_expr] increases the weight of no expression
    ([simpl_expr_weight]) and of no left-hand side of an assignment
    ([simpl_expr_wassign]), and [make_cast] adds at most the weight of
    a cast ([make_cast_weight]);
  - the statement that replaces an assignment to a lifted variable
    weighs at most 66 in addition to its value, where the assignment
    weighs 70 in addition to its value ([Sset_debug_weight]), and its
    debug variable is the lifted variable ([Sset_debug_debug]);
  - [simpl_stmt] increases the weight of no statement
    ([simpl_stmt_weight]), and every debug variable of its result is a
    debug variable of the statement or a lifted variable
    ([simpl_stmt_debug]);
  - of the statements that [transf_function] writes at function entry,
    the debug builtins of the parameters weigh at most 41 for each
    parameter and name parameters ([add_debug_params_weight],
    [add_debug_params_debug]), the assignments of the parameters weigh
    at most 75 for each parameter ([store_params_weight]), the debug
    builtins of the variables that stay in memory weigh at most 51 for
    each such variable ([add_debug_vars_weight]), and the last two
    groups name no debug variable ([store_params_debug],
    [add_debug_vars_debug]);
  - the two facts for the image of a function
    ([transf_function_weight], [transf_function_debug]): the weights
    of the statements at function entry sum to at most 167 for each
    parameter and 51 for each local variable, and a lifted variable is
    a parameter or a local variable. *)

Require Import Coqlib Maps AST Errors.
Require Import Ctypes Cop Clight.
Require Import SimplLocals.
Require Import SimplLocalscomplete_support.
Require Import Csizecomplete_measures Csizecomplete_support Csizecomplete_passes.

Local Open Scope Z_scope.

(** * Expressions *)

(** [simpl_expr] replaces a lifted variable, of weight 15, by a
  temporary, of weight 5, and keeps every other construct. *)

Lemma simpl_expr_weight:
  forall cenv a, cl_wexpr (simpl_expr cenv a) <= cl_wexpr a.
Proof.
  induction a as [ | | | | id ty | | | | | | | | | ]; cbn [simpl_expr cl_wexpr]; try lia.
  destruct (VSet.mem id cenv); cbn [cl_wexpr]; lia.
Qed.

Lemma simpl_exprlist_weight:
  forall cenv al, cl_wexprlist (simpl_exprlist cenv al) <= cl_wexprlist al.
Proof.
  intros. unfold cl_wexprlist, simpl_exprlist.
  apply weight_sum_map_le. apply simpl_expr_weight.
Qed.

Lemma simpl_exprlist_length_z:
  forall cenv al, list_length_z (simpl_exprlist cenv al) = list_length_z al.
Proof.
  intros. unfold simpl_exprlist. apply list_length_z_map.
Qed.

(** The weight of an assignment without the weight of its value
  ([cl_wassign]) depends on whether the left-hand side is a member.
  [simpl_expr] returns a member exactly when its argument is a
  member. *)

Lemma simpl_expr_wassign:
  forall cenv a, cl_wassign (simpl_expr cenv a) <= cl_wassign a.
Proof.
  intros. generalize (simpl_expr_weight cenv a).
  destruct a as [ | | | | id ty | | | | | | | | | ];
  cbn [simpl_expr cl_wassign cl_wexpr]; try lia.
  destruct (VSet.mem id cenv); cbn [cl_wassign cl_wexpr]; lia.
Qed.

(** [make_cast a ty] is [a] or the cast of [a] to [ty]. *)

Lemma make_cast_weight:
  forall a ty, cl_wexpr (make_cast a ty) <= cl_wcast + cl_wexpr a.
Proof.
  intros. destruct (make_cast_cases a ty) as [E | E]; rewrite E.
- unfold cl_wcast. lia.
- cbn [cl_wexpr]. lia.
Qed.

(** * The debug builtins that the pass writes *)

(** The debug builtin of a temporary, [Sdebug_temp id ty], has the
  kind 2: it reads the temporary [id], weighs 41 and names the debug
  variable [id].  The debug builtin of a variable that stays in
  memory, [Sdebug_var id ty], has the kind 5: it reads the address of
  the variable, weighs 51 and names no debug variable, since the debug
  variables are those of the builtins of kind 2
  ([Csizecomplete_measures.ef_debug_ident]). *)

Lemma Sdebug_temp_weight:
  forall id ty, cl_wstmt (Sdebug_temp id ty) = 41.
Proof.
  reflexivity.
Qed.

Lemma Sdebug_temp_debug:
  forall id ty, cl_dstmt (Sdebug_temp id ty) = id :: nil.
Proof.
  reflexivity.
Qed.

Lemma Sdebug_var_weight:
  forall id ty, cl_wstmt (Sdebug_var id ty) = 51.
Proof.
  reflexivity.
Qed.

Lemma Sdebug_var_debug:
  forall id ty, cl_dstmt (Sdebug_var id ty) = nil.
Proof.
  reflexivity.
Qed.

(** * The statement that replaces an assignment to a lifted variable *)

(** [Sset_debug id ty a] is the assignment of [make_cast a ty] to the
  temporary [id], followed by the debug builtin of [id] when
  [Compopts.debug] answers [true].  Its weight is at most 25 for the
  cast and 41 for the builtin, in addition to the weight of [a].  The
  assignment [Sassign (Evar id ty) a] that it replaces weighs 70 in
  addition to the weight of [a]. *)

Lemma Sset_debug_weight:
  forall id ty a, cl_wstmt (Sset_debug id ty a) <= 66 + cl_wexpr a.
Proof.
  intros. generalize (make_cast_weight a ty). unfold cl_wcast. intros C.
  unfold Sset_debug. destruct (Compopts.debug tt); cbn [cl_wstmt].
- rewrite Sdebug_temp_weight. lia.
- lia.
Qed.

Lemma Sset_debug_debug:
  forall id ty a v, In v (cl_dstmt (Sset_debug id ty a)) -> v = id.
Proof.
  intros id ty a v. unfold Sset_debug.
  destruct (Compopts.debug tt); cbn [cl_dstmt app].
- rewrite Sdebug_temp_debug. intros [E | []]. symmetry. exact E.
- intros [].
Qed.

(** * Statements *)

(** The weight of the result of [simpl_stmt] is at most the weight of
  the statement.  The proof is by induction on the relation
  [SimplLocalscomplete_support.simpl_stmt_spec] between a statement
  and the result of [simpl_stmt]. *)

Lemma simpl_stmt_lblstmt_weight:
  forall cenv,
     (forall s s', simpl_stmt_spec cenv s s' -> cl_wstmt s' <= cl_wstmt s)
  /\ (forall ls ls', simpl_lblstmt_spec cenv ls ls' -> cl_wls ls' <= cl_wls ls).
Proof.
  intros cenv. apply simpl_stmt_lblstmt_spec_ind.
- (* Sskip *)
  lia.
- (* Sassign to a lifted variable *)
  intros id ty a M. cbn [cl_wstmt cl_wassign cl_wexpr].
  generalize (Sset_debug_weight id ty (simpl_expr cenv a)) (simpl_expr_weight cenv a). lia.
- (* Sassign *)
  intros a1 a2 L. cbn [cl_wstmt].
  generalize (simpl_expr_wassign cenv a1) (simpl_expr_weight cenv a2). lia.
- (* Sset *)
  intros id a M. cbn [cl_wstmt]. apply simpl_expr_weight.
- (* Scall *)
  intros optid a al M. cbn [cl_wstmt]. rewrite simpl_exprlist_length_z.
  generalize (simpl_expr_weight cenv a) (simpl_exprlist_weight cenv al). lia.
- (* Sbuiltin *)
  intros optid ef tyargs al M. cbn [cl_wstmt]. rewrite simpl_exprlist_length_z.
  generalize (simpl_exprlist_weight cenv al). lia.
- (* Ssequence *)
  intros s1 s2 s1' s2' S1 IH1 S2 IH2. cbn [cl_wstmt]. lia.
- (* Sifthenelse *)
  intros a s1 s2 s1' s2' S1 IH1 S2 IH2. cbn [cl_wstmt].
  generalize (simpl_expr_weight cenv a). lia.
- (* Sloop *)
  intros s1 s2 s1' s2' S1 IH1 S2 IH2. cbn [cl_wstmt]. lia.
- (* Sbreak *)
  lia.
- (* Scontinue *)
  lia.
- (* Sreturn *)
  intros opta. destruct opta as [a|]; cbn [option_map cl_wstmt].
  + generalize (simpl_expr_weight cenv a). lia.
  + lia.
- (* Sswitch *)
  intros a ls ls' S IH. cbn [cl_wstmt].
  generalize (simpl_expr_weight cenv a). lia.
- (* Slabel *)
  intros lbl s s' S IH. cbn [cl_wstmt]. lia.
- (* Sgoto *)
  intros lbl. lia.
- (* LSnil *)
  lia.
- (* LScons *)
  intros c s s' ls ls' S IH1 SL IH2. cbn [cl_wls]. lia.
Qed.

Lemma simpl_stmt_weight:
  forall cenv s s', simpl_stmt cenv s = OK s' -> cl_wstmt s' <= cl_wstmt s.
Proof.
  intros cenv s s' TR.
  apply (proj1 (simpl_stmt_lblstmt_weight cenv)). apply simpl_stmt_spec_of. exact TR.
Qed.

(** A debug variable of the result of [simpl_stmt] is a debug variable
  of the statement, or it is a lifted variable: the pass writes a
  debug builtin where it replaces an assignment to a lifted variable,
  and it keeps the external function of every other builtin. *)

Lemma simpl_stmt_lblstmt_debug:
  forall cenv,
     (forall s s', simpl_stmt_spec cenv s s' ->
      forall v, In v (cl_dstmt s') -> In v (cl_dstmt s) \/ VSet.mem v cenv = true)
  /\ (forall ls ls', simpl_lblstmt_spec cenv ls ls' ->
      forall v, In v (cl_dls ls') -> In v (cl_dls ls) \/ VSet.mem v cenv = true).
Proof.
  intros cenv. apply simpl_stmt_lblstmt_spec_ind.
- (* Sskip *)
  intros v IN. auto.
- (* Sassign to a lifted variable *)
  intros id ty a M v IN. apply Sset_debug_debug in IN. subst v. auto.
- (* Sassign *)
  intros a1 a2 L v IN. auto.
- (* Sset *)
  intros id a M v IN. auto.
- (* Scall *)
  intros optid a al M v IN. auto.
- (* Sbuiltin *)
  intros optid ef tyargs al M v IN. auto.
- (* Ssequence *)
  intros s1 s2 s1' s2' S1 IH1 S2 IH2 v IN. cbn [cl_dstmt] in *.
  rewrite in_app in IN. rewrite in_app.
  destruct IN as [IN | IN]; [apply IH1 in IN | apply IH2 in IN]; tauto.
- (* Sifthenelse *)
  intros a s1 s2 s1' s2' S1 IH1 S2 IH2 v IN. cbn [cl_dstmt] in *.
  rewrite in_app in IN. rewrite in_app.
  destruct IN as [IN | IN]; [apply IH1 in IN | apply IH2 in IN]; tauto.
- (* Sloop *)
  intros s1 s2 s1' s2' S1 IH1 S2 IH2 v IN. cbn [cl_dstmt] in *.
  rewrite in_app in IN. rewrite in_app.
  destruct IN as [IN | IN]; [apply IH1 in IN | apply IH2 in IN]; tauto.
- (* Sbreak *)
  intros v IN. auto.
- (* Scontinue *)
  intros v IN. auto.
- (* Sreturn *)
  intros opta v IN. destruct opta; auto.
- (* Sswitch *)
  intros a ls ls' S IH v IN. cbn [cl_dstmt] in *. auto.
- (* Slabel *)
  intros lbl s s' S IH v IN. cbn [cl_dstmt] in *. auto.
- (* Sgoto *)
  intros lbl v IN. auto.
- (* LSnil *)
  intros v IN. auto.
- (* LScons *)
  intros c s s' ls ls' S IH1 SL IH2 v IN. cbn [cl_dls] in *.
  rewrite in_app in IN. rewrite in_app.
  destruct IN as [IN | IN]; [apply IH1 in IN | apply IH2 in IN]; tauto.
Qed.

Lemma simpl_stmt_debug:
  forall cenv s s' v, simpl_stmt cenv s = OK s' ->
  In v (cl_dstmt s') -> In v (cl_dstmt s) \/ VSet.mem v cenv = true.
Proof.
  intros cenv s s' v TR.
  apply (proj1 (simpl_stmt_lblstmt_debug cenv)). apply simpl_stmt_spec_of. exact TR.
Qed.

(** * The statements at function entry *)

(** [add_debug_vars] writes, when [Compopts.debug] answers [true], one
  debug builtin of weight 51 for each variable of its list. *)

Lemma add_debug_vars_weight:
  forall vars s,
  cl_wstmt (add_debug_vars vars s) <= 51 * list_length_z vars + cl_wstmt s.
Proof.
  intros. unfold add_debug_vars. destruct (Compopts.debug tt).
- induction vars as [|[id ty] vars IH]; cbn [fold_right add_debug_var].
  + change (list_length_z (@nil (ident * type))) with 0. lia.
  + rewrite list_length_z_cons. cbn [cl_wstmt]. rewrite Sdebug_var_weight. lia.
- generalize (list_length_z_pos vars). lia.
Qed.

Lemma add_debug_vars_debug:
  forall vars s, cl_dstmt (add_debug_vars vars s) = cl_dstmt s.
Proof.
  intros. unfold add_debug_vars. destruct (Compopts.debug tt).
- induction vars as [|[id ty] vars IH]; cbn [fold_right add_debug_var].
  + reflexivity.
  + cbn [cl_dstmt]. rewrite Sdebug_var_debug. exact IH.
- reflexivity.
Qed.

(** [store_params] writes at most one statement for each parameter:
  the assignment of the temporary to the variable, of weight 75, for
  a parameter that stays in memory, and an assignment with a cast, of
  weight 30 at most, for a lifted parameter that needs a
  normalization. *)

Lemma store_params_weight:
  forall cenv params s,
  cl_wstmt (store_params cenv params s) <= 75 * list_length_z params + cl_wstmt s.
Proof.
  induction params as [|[id ty] params IH]; intros s; cbn [store_params].
- change (list_length_z (@nil (ident * type))) with 0. lia.
- rewrite list_length_z_cons.
  generalize (IH s) (list_length_z_pos params). intros IHs POS.
  destruct (VSet.mem id cenv).
  + destruct (Conventions1.parameter_needs_normalization (argtype_of_type ty)).
    * cbn [cl_wstmt]. generalize (make_cast_weight (Etempvar id ty) ty).
      cbn [cl_wexpr]. unfold cl_wcast. lia.
    * lia.
  + cbn [cl_wstmt cl_wassign cl_wexpr]. lia.
Qed.

Lemma store_params_debug:
  forall cenv params s, cl_dstmt (store_params cenv params s) = cl_dstmt s.
Proof.
  induction params as [|[id ty] params IH]; intros s; cbn [store_params].
- reflexivity.
- destruct (VSet.mem id cenv).
  + destruct (Conventions1.parameter_needs_normalization (argtype_of_type ty)).
    * cbn [cl_dstmt app]. apply IH.
    * apply IH.
  + cbn [cl_dstmt app]. apply IH.
Qed.

(** [add_debug_params] writes, when [Compopts.debug] answers [true],
  one debug builtin of weight 41 for each parameter, which names the
  parameter. *)

Lemma add_debug_params_weight:
  forall params s,
  cl_wstmt (add_debug_params params s) <= 41 * list_length_z params + cl_wstmt s.
Proof.
  intros. unfold add_debug_params. destruct (Compopts.debug tt).
- induction params as [|[id ty] params IH]; cbn [fold_right add_debug_param].
  + change (list_length_z (@nil (ident * type))) with 0. lia.
  + rewrite list_length_z_cons. cbn [cl_wstmt]. rewrite Sdebug_temp_weight. lia.
- generalize (list_length_z_pos params). lia.
Qed.

Lemma add_debug_params_debug:
  forall params s v, In v (cl_dstmt (add_debug_params params s)) ->
  In v (map fst params) \/ In v (cl_dstmt s).
Proof.
  intros params s v. unfold add_debug_params. destruct (Compopts.debug tt).
- induction params as [|[id ty] params IH]; cbn [fold_right add_debug_param].
  + auto.
  + cbn [cl_dstmt]. rewrite Sdebug_temp_debug. cbn [app map fst In].
    intros [E | IN]; auto. destruct (IH IN); auto.
- auto.
Qed.

(** A list that [filter] returns is at most as long as its argument.
  [remove_lifted], which returns the parameters and the local
  variables that stay in memory, filters their list. *)

Lemma filter_length_z:
  forall (A: Type) (f: A -> bool) (l: list A),
  list_length_z (filter f l) <= list_length_z l.
Proof.
  induction l as [|a l IH]; cbn [filter].
- apply Z.le_refl.
- rewrite list_length_z_cons.
  destruct (f a); [rewrite list_length_z_cons|]; lia.
Qed.

Lemma remove_lifted_length:
  forall cenv (vars: list (ident * type)),
  @list_length_z (ident * type) (remove_lifted cenv vars) <= list_length_z vars.
Proof.
  intros. unfold remove_lifted. apply filter_length_z.
Qed.

(** * Functions *)

(** The image of a function [f], the function that [transf_function]
  returns for [f], has the parameters of [f].  Its body is the result
  of [simpl_stmt] on the body of [f], preceded by the statements at
  function entry: at most 41 and 75 for each parameter, and 51 for
  each parameter or local variable that stays in memory.  With 1 for
  each parameter in [cl_weight], this is at most the 168 for each
  parameter and the 51 for each local variable of
  [cl_weight_locals]. *)

Lemma transf_function_weight:
  forall f tf, transf_function f = OK tf -> cl_weight tf <= cl_weight_locals f.
Proof.
  intros f tf TF.
  destruct (transf_function_shape _ _ TF) as (body' & SB & DISJ & E).
  subst tf. unfold cl_weight, cl_weight_locals. cbn [fn_params fn_body].
  set (cenv := cenv_for f) in *.
  set (vars' := remove_lifted cenv (fn_params f ++ fn_vars f)).
  generalize
    (add_debug_params_weight (fn_params f)
       (store_params cenv (fn_params f) (add_debug_vars vars' body')))
    (store_params_weight cenv (fn_params f) (add_debug_vars vars' body'))
    (add_debug_vars_weight vars' body')
    (remove_lifted_length cenv (fn_params f ++ fn_vars f))
    (simpl_stmt_weight _ _ _ SB).
  fold vars'. rewrite list_length_z_app. lia.
Qed.

(** A debug variable of the body of the image is a parameter, a local
  variable or a debug variable of the body of the function: the debug
  builtins at function entry name parameters, and a lifted variable is
  a parameter or a local variable
  ([SimplLocalscomplete_support.lifted_in_locals]). *)

Lemma transf_function_debug:
  forall f tf, transf_function f = OK tf ->
  incl (cl_dstmt (fn_body tf))
       (map fst (fn_params f) ++ map fst (fn_vars f) ++ cl_dstmt (fn_body f)).
Proof.
  intros f tf TF.
  destruct (transf_function_shape _ _ TF) as (body' & SB & DISJ & E).
  subst tf. cbn [fn_body]. intros v IN. rewrite !in_app.
  apply add_debug_params_debug in IN. destruct IN as [IN | IN].
- auto.
- rewrite store_params_debug, add_debug_vars_debug in IN.
  destruct (simpl_stmt_debug _ _ _ _ SB IN) as [IN' | M].
  + auto.
  + apply VSet.mem_2 in M. apply lifted_in_locals in M.
    unfold var_names in M. rewrite map_app, in_app in M. tauto.
Qed.

(** * Programs *)

(** An internal function of the output is the image of an internal
  function of the input of the same name
  ([SimplLocalscomplete_support.transf_program_internal_inv]), and the
  external functions of the output are external functions of the
  input ([Csizecomplete_support.debug_externals_simpllocals]). *)

Theorem simpllocals_keeps_csize_holds:
  simpllocals_keeps_csize.
Proof.
  intros p tp WF TR id tf IN.
  destruct (transf_program_internal_inv _ _ _ _ TR IN) as (f & INF & TF).
  exists f. split; [exact INF|]. split.
- apply transf_function_weight. exact TF.
- unfold cl_debug_idents, cl_debug_idents_locals. intros v INV.
  rewrite in_app in INV. rewrite !in_app. destruct INV as [INV | INV].
  + apply (transf_function_debug _ _ TF) in INV. rewrite !in_app in INV. tauto.
  + apply (debug_externals_simpllocals _ _ TR) in INV. tauto.
Qed.
