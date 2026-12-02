(** The clause of CompCert C on the size of a function: [SimplExpr]
  keeps the weight and the debug variables of a function.

  [Csizecomplete_measures] defines the weight of a CompCert C function
  ([c_weight]) and the weight of a Clight function that
  [SimplLocals] reads ([cl_weight_locals]), with the lists of their
  debug variables ([c_debug_idents], [cl_debug_idents_locals]).  This
  file proves [Csizecomplete_passes.simplexpr_keeps_csize]
  ([simplexpr_keeps_csize_holds]): every internal function of the
  Clight program that [SimplExpr.transl_program] returns is the
  translation of an internal function of the CompCert C program of the
  same name, its weight is at most the weight of this function, and
  its debug variables are among the debug variables of this function.
  The proof holds for every CompCert C program on which the pass
  succeeds: it does not use the hypothesis of the statement that the
  CompCert C program is well formed.  [SimplExpr.first_unused_ident],
  which is declared without a definition, gives the first temporary.
  [SimplExpr.transl_function] translates the body from this
  identifier, or from an identifier above the parameters and the local
  variables.  The bounds on the translation of a statement hold for
  every generator of temporaries, so they hold of both translations,
  whatever [SimplExpr.first_unused_ident] answers.

  The file defines the weight and the debug variables of a list of
  Clight statements ([cl_wstmts], [cl_dstmts]), the length of a chain
  of temporaries ([sd_len]) and of the chain of a destination
  ([dst_len]), and the quantity that the weight of an expression
  bounds for each destination ([tr_weight]).  It proves, for the
  functions of [SimplExpr]:
  - the weight and the debug variables of what each smart constructor
    builds: [makeseq], [makeif], [do_set], [finish], [Ederef'],
    [Eaddrof'], [transl_incrdecr], [make_set], [transl_valof],
    [make_assign], [make_assign_value];
  - for an expression [a] that [transl_expr] translates into the
    statements [sl] and the expression [b] ([transl_expr_weight]):
    when [a] is translated for its value, the weight of [sl] plus the
    weight of [b] is at most [c_wexpr 0 a]; when [a] is translated for
    its effects, the weight of [sl] is at most [c_wexpr 0 a]; when the
    value of [a] is assigned to a chain of [k] temporaries, the weight
    of [sl] is at most [c_wexpr k a];
  - the weight of the translation of a statement is at most the weight
    of the statement ([transl_stmt_weight]);
  - the debug variables of the statements that translate an
    expression are among those of the expression
    ([transl_expr_debug]), and the debug variables of the translation
    of a statement are among those of the statement
    ([transl_stmt_debug]): the builtins that the pass writes for the
    accesses to volatile objects name no debug variable;
  - the two facts for both translations of [transl_function]
    ([transl_function_keeps]). *)

Require Import Coqlib AST Memory Errors.
Require Import Ctypes Cop Csyntax Clight.
Require Import SimplExpr SimplExprspec.
Require Import SimplExprcomplete_support.
Require Import Csizecomplete_measures Csizecomplete_support Csizecomplete_passes.

Local Open Scope Z_scope.

(** * Lists of statements *)

(** The weight of a list of statements is the sum of the weights of
  its elements. *)

Fixpoint cl_wstmts (sl: list statement) : Z :=
  match sl with
  | nil => 0
  | s :: sl' => cl_wstmt s + cl_wstmts sl'
  end.

Lemma cl_wstmts_app:
  forall sl1 sl2, cl_wstmts (sl1 ++ sl2) = cl_wstmts sl1 + cl_wstmts sl2.
Proof.
  induction sl1 as [|s sl1 IH]; intros sl2; cbn [app cl_wstmts].
- lia.
- rewrite IH. lia.
Qed.

Lemma cl_wstmts_pos:
  forall sl, 0 <= cl_wstmts sl.
Proof.
  induction sl as [|s sl IH]; cbn [cl_wstmts].
- lia.
- generalize (cl_wstmt_pos s). lia.
Qed.

(** The debug variables of a list of statements are those of its
  elements. *)

Fixpoint cl_dstmts (sl: list statement) : list ident :=
  match sl with
  | nil => nil
  | s :: sl' => cl_dstmt s ++ cl_dstmts sl'
  end.

Lemma cl_dstmts_app:
  forall sl1 sl2, cl_dstmts (sl1 ++ sl2) = cl_dstmts sl1 ++ cl_dstmts sl2.
Proof.
  induction sl1 as [|s sl1 IH]; intros sl2; cbn [app cl_dstmts].
- reflexivity.
- rewrite IH. rewrite app_ass. reflexivity.
Qed.

(** The weight of a list of Clight expressions and the length of a
  list, for a list of one or two elements and for a list with one
  more element. *)

Lemma cl_wexprlist_cons:
  forall a al, cl_wexprlist (a :: al) = cl_wexpr a + cl_wexprlist al.
Proof.
  reflexivity.
Qed.

Lemma cl_wexprlist_nil:
  cl_wexprlist nil = 0.
Proof.
  reflexivity.
Qed.

Lemma list_length_z_nil:
  forall (A: Type), list_length_z (@nil A) = 0.
Proof.
  reflexivity.
Qed.

(** * The smart constructors *)

(** The sequence of a list of statements has the weight and the debug
  variables of the list. *)

Lemma makeseq_rec_weight:
  forall sl s, cl_wstmt (makeseq_rec s sl) = cl_wstmt s + cl_wstmts sl.
Proof.
  induction sl as [|s' sl IH]; intros s; cbn [makeseq_rec cl_wstmts].
- lia.
- rewrite IH. cbn [cl_wstmt]. lia.
Qed.

Lemma makeseq_weight:
  forall sl, cl_wstmt (makeseq sl) = cl_wstmts sl.
Proof.
  intros. unfold makeseq. rewrite makeseq_rec_weight. cbn [cl_wstmt]. lia.
Qed.

Lemma makeseq_rec_debug:
  forall sl s, cl_dstmt (makeseq_rec s sl) = cl_dstmt s ++ cl_dstmts sl.
Proof.
  induction sl as [|s' sl IH]; intros s; cbn [makeseq_rec cl_dstmts].
- rewrite app_nil_r. reflexivity.
- rewrite IH. cbn [cl_dstmt]. rewrite app_ass. reflexivity.
Qed.

Lemma makeseq_debug:
  forall sl, cl_dstmt (makeseq sl) = cl_dstmts sl.
Proof.
  intros. unfold makeseq. rewrite makeseq_rec_debug. reflexivity.
Qed.

(** A conditional statement that [makeif] builds is one of its two
  branches or a conditional statement of Clight. *)

Lemma makeif_weight:
  forall a s1 s2,
  cl_wstmt (makeif a s1 s2) <= 20 + cl_wexpr a + cl_wstmt s1 + cl_wstmt s2.
Proof.
  intros. generalize (cl_wexpr_least a) (cl_wstmt_pos s1) (cl_wstmt_pos s2); intros.
  unfold makeif. destruct (eval_simpl_expr a) as [v|].
- destruct (bool_val v (typeof a) Mem.empty) as [[]|]; cbn [cl_wstmt]; lia.
- cbn [cl_wstmt]. lia.
Qed.

Lemma makeif_debug:
  forall a s1 s2 l,
  incl (cl_dstmt s1) l -> incl (cl_dstmt s2) l -> incl (cl_dstmt (makeif a s1 s2)) l.
Proof.
  intros a s1 s2 l I1 I2.
  assert (I3: incl (cl_dstmt (Sifthenelse a s1 s2)) l).
  { cbn [cl_dstmt]. apply incl_app; auto. }
  unfold makeif. destruct (eval_simpl_expr a) as [v|]; auto.
  destruct (bool_val v (typeof a) Mem.empty) as [[]|]; auto.
Qed.

(** The length of a chain of temporaries. *)

Fixpoint sd_len (sd: set_destination) : Z :=
  match sd with
  | SDbase _ _ _ => 1
  | SDcons _ _ _ sd' => sd_len sd' + 1
  end.

Lemma sd_len_pos:
  forall sd, 1 <= sd_len sd.
Proof.
  induction sd; cbn [sd_len]; lia.
Qed.

(** The assignments to a chain of temporaries: one assignment with a
  cast for each temporary.  The first reads the expression [a], and
  each of the others reads a temporary. *)

Lemma do_set_weight:
  forall sd a, cl_wstmts (do_set sd a) = c_wset * sd_len sd - 5 + cl_wexpr a.
Proof.
  induction sd as [tycast ty tmp | tycast ty tmp sd IH]; intros a;
  cbn [do_set cl_wstmts sd_len].
- cbn [cl_wstmt cl_wexpr]. unfold cl_wcast, c_wset. lia.
- rewrite IH. cbn [cl_wstmt cl_wexpr]. unfold cl_wcast, c_wset. lia.
Qed.

Lemma do_set_debug:
  forall sd a, cl_dstmts (do_set sd a) = nil.
Proof.
  induction sd as [tycast ty tmp | tycast ty tmp sd IH]; intros a;
  cbn [do_set cl_dstmts cl_dstmt app].
- reflexivity.
- apply IH.
Qed.

(** The length of the chain of a destination, and the quantity that
  the weight of an expression bounds: for a translation for the value
  of the expression, the weight of the statements and of the
  expression that are returned; for the other destinations, the
  weight of the statements. *)

Definition dst_len (dst: destination) : Z :=
  match dst with
  | For_val | For_effects => 0
  | For_set sd => sd_len sd
  end.

Definition tr_weight (dst: destination) (sl: list statement) (a: expr) : Z :=
  match dst with
  | For_val => cl_wstmts sl + cl_wexpr a
  | For_effects | For_set _ => cl_wstmts sl
  end.

Lemma finish_weight:
  forall dst sl a sl' a',
  finish dst sl a = (sl', a') ->
  tr_weight dst sl' a' <= cl_wstmts sl + cl_wexpr a + c_wset * dst_len dst.
Proof.
  intros dst sl a sl' a' F. generalize (cl_wexpr_least a); intros.
  destruct dst as [| | sd]; cbn [finish] in F; inv F; cbn [tr_weight dst_len].
- unfold c_wset; lia.
- unfold c_wset; lia.
- rewrite cl_wstmts_app, do_set_weight. unfold c_wset. lia.
Qed.

Lemma finish_debug:
  forall dst sl a sl' a',
  finish dst sl a = (sl', a') -> cl_dstmts sl' = cl_dstmts sl.
Proof.
  intros dst sl a sl' a' F.
  destruct dst as [| | sd]; cbn [finish] in F; inv F; auto.
  rewrite cl_dstmts_app, do_set_debug. apply app_nil_r.
Qed.

(** A dereference and an address that the smart constructors build. *)

Lemma Ederef'_weight:
  forall a ty, cl_wexpr (Ederef' a ty) <= 5 + cl_wexpr a.
Proof.
  intros. unfold Ederef'. destruct a; cbn [cl_wexpr]; try lia.
  destruct (type_eq ty (typeof a)); cbn [cl_wexpr]; lia.
Qed.

Lemma Eaddrof'_weight:
  forall a ty, cl_wexpr (Eaddrof' a ty) <= cl_wexpr a.
Proof.
  intros. unfold Eaddrof'. destruct a; cbn [cl_wexpr]; try lia.
  destruct (type_eq ty (typeof a)); cbn [cl_wexpr]; lia.
Qed.

(** An increment or a decrement: an addition or a subtraction of a
  constant. *)

Lemma transl_incrdecr_weight:
  forall id a ty, cl_wexpr (transl_incrdecr id a ty) <= 65 + cl_wexpr a.
Proof.
  intros. unfold transl_incrdecr. destruct id; cbn [cl_wexpr cl_wbinop]; lia.
Qed.

(** The read of an l-value into a temporary: an assignment, or a
  builtin of one argument when the type of the l-value is volatile. *)

Lemma make_set_weight:
  forall bf id l,
  cl_wstmt (make_set bf id l)
  <= (if type_is_volatile (typeof l) then 36 else 0) + cl_wexpr l.
Proof.
  intros. unfold make_set, chunk_for_volatile_type.
  destruct (type_is_volatile (typeof l)).
- destruct (access_mode (typeof l)); try (cbn [cl_wstmt]; lia).
  destruct bf; cbn [cl_wstmt].
  + rewrite list_length_z_cons, list_length_z_nil, cl_wexprlist_cons, cl_wexprlist_nil.
    cbn [cl_wexpr]. lia.
  + lia.
- cbn [cl_wstmt]. lia.
Qed.

Lemma make_set_debug:
  forall bf id l, cl_dstmt (make_set bf id l) = nil.
Proof.
  intros. unfold make_set.
  destruct (chunk_for_volatile_type (typeof l) bf); reflexivity.
Qed.

Section SIMPL_EXPR.

Variable ce: composite_env.

(** The value of an l-value: the l-value, or a temporary that a read
  of the l-value sets when the type is volatile. *)

Lemma transl_valof_weight:
  forall ty l g sl a g' I,
  transl_valof ce ty l g = Res (sl, a) g' I ->
  cl_wstmts sl + cl_wexpr a <= (if type_is_volatile ty then 41 else 0) + cl_wexpr l.
Proof.
  unfold transl_valof; intros ty l g sl a g' I TR.
  destruct (type_is_volatile ty); monInv TR.
- cbn [cl_wstmts cl_wexpr].
  match goal with
  | |- context [make_set ?bf ?id l] => generalize (make_set_weight bf id l)
  end.
  destruct (type_is_volatile (typeof l)); lia.
- cbn [cl_wstmts]. lia.
Qed.

Lemma transl_valof_debug:
  forall ty l g sl a g' I,
  transl_valof ce ty l g = Res (sl, a) g' I -> cl_dstmts sl = nil.
Proof.
  unfold transl_valof; intros ty l g sl a g' I TR.
  destruct (type_is_volatile ty); monInv TR.
- cbn [cl_dstmts]. rewrite make_set_debug. reflexivity.
- reflexivity.
Qed.

(** The weight of an assignment to the l-value [a], without the weight
  of the value: a store, a store into a bit-field when [a] is a
  member, or a builtin of two arguments when the type of [a] is
  volatile. *)

Definition cl_wlhs (a: expr) : Z :=
  match a with
  | Efield _ _ _ => 70 + 2 * cl_wexpr a
  | _ => 62 + cl_wexpr a
  end.

Lemma make_assign_weight:
  forall bf l r, cl_wstmt (make_assign bf l r) <= cl_wlhs l + cl_wexpr r.
Proof.
  intros.
  assert (A: cl_wassign l <= cl_wlhs l /\ 62 + cl_wexpr l <= cl_wlhs l).
  { generalize (cl_wexpr_least l); intros.
    destruct l; cbn [cl_wassign cl_wlhs]; lia. }
  unfold make_assign. destruct (chunk_for_volatile_type (typeof l) bf); cbn [cl_wstmt].
- rewrite !list_length_z_cons, list_length_z_nil, !cl_wexprlist_cons, cl_wexprlist_nil.
  cbn [cl_wexpr]. lia.
- lia.
Qed.

Lemma make_assign_debug:
  forall bf l r, cl_dstmt (make_assign bf l r) = nil.
Proof.
  intros. unfold make_assign.
  destruct (chunk_for_volatile_type (typeof l) bf); reflexivity.
Qed.

(** The weight of the value of an assignment to the l-value [a], read
  from a temporary: the temporary, or its normalization to the width
  of a bit-field when [a] is a member. *)

Definition cl_wvalue (a: expr) : Z :=
  match a with
  | Efield _ _ _ => 65
  | _ => 5
  end.

Lemma make_assign_value_weight:
  forall l g bf g' I t ty,
  is_bitfield_access ce l g = Res bf g' I ->
  cl_wexpr (make_assign_value bf (Etempvar t ty)) <= cl_wvalue l.
Proof.
  intros l g bf g' I t ty BF.
  assert (N: forall sz sg width,
             cl_wexpr (make_normalize sz sg width (Etempvar t ty)) <= 65).
  { intros. unfold make_normalize.
    destruct (intsize_eq sz IBool || signedness_eq sg Unsigned);
    cbn [cl_wexpr cl_wbinop]; lia. }
  destruct l; try (monInv BF; cbn [make_assign_value cl_wexpr cl_wvalue]; lia).
  cbn [cl_wvalue]. destruct bf; cbn [make_assign_value cl_wexpr]; [lia | apply N].
Qed.

Lemma cl_wlhs_wvalue_bounds:
  forall a,
     cl_wlhs a + cl_wvalue a <= 135 + 2 * cl_wexpr a
  /\ cl_wlhs a <= 70 + 2 * cl_wexpr a
  /\ 5 <= cl_wvalue a.
Proof.
  intros. generalize (cl_wexpr_least a); intros.
  destruct a; cbn [cl_wlhs cl_wvalue]; lia.
Qed.

(** The translation of a variable is the variable. *)

Lemma transl_expr_var:
  forall l g sl a g' I,
  transl_expr ce For_val l g = Res (sl, a) g' I ->
  c_is_var l = true ->
     cl_wstmts sl = 0 /\ cl_wexpr a = 15 /\ cl_wlhs a = 77 /\ cl_wvalue a = 5
  /\ typeof a = Csyntax.typeof l.
Proof.
  intros l g sl a g' I TR V. destruct l; try discriminate.
  monInv TR. repeat split; reflexivity.
Qed.

(** * The weight of the translation of an expression *)

(** The hypotheses of the induction are applied to the translations
  of the subexpressions. *)

Ltac app_IH :=
  repeat match goal with
  | IH: context [transl_expr], EQ: transl_expr _ _ _ _ = Res _ _ _ |- _ =>
      apply IH in EQ
  | IH: context [transl_exprlist], EQ: transl_exprlist _ _ _ = Res _ _ _ |- _ =>
      apply IH in EQ
  end.

(** The bounds that are known become premises of the goal: the bound
  of [finish], the bound of [transl_valof], and the inequalities and
  the equalities between weights of the context. *)

Ltac facts_to_goal :=
  repeat match goal with
  | H: finish _ _ _ = (_, _) |- _ => apply finish_weight in H
  | H: transl_valof _ _ _ _ = Res _ _ _ |- _ => apply transl_valof_weight in H
  end;
  repeat match goal with
  | H: _ <= _ |- _ => revert H
  | H: @eq Z _ _ |- _ => revert H
  end.

(** The weights of the goal are computed down to the weights of the
  lists of statements and of the expressions that the translations of
  the subexpressions return. *)

Ltac norm :=
  repeat (progress
    (cbn [tr_weight dst_len sd_len cl_wstmts cl_wstmt cl_wexpr cl_wbinop
          c_wexpr c_wexprlist];
     rewrite ?cl_wstmts_app, ?do_set_weight, ?makeseq_weight;
     change (0 + 1) with 1)).

(** The weight of each statement and of each expression that a smart
  constructor builds is replaced by a variable with its bound. *)

Ltac bound_parts :=
  repeat match goal with
  | |- context [cl_wstmt (makeif ?a ?s1 ?s2)] =>
      generalize (makeif_weight a s1 s2);
      generalize (cl_wstmt (makeif a s1 s2)); intro
  | |- context [cl_wstmt (make_assign ?bf ?l ?r)] =>
      generalize (make_assign_weight bf l r);
      generalize (cl_wstmt (make_assign bf l r)); intro
  | |- context [cl_wstmt (make_set ?bf ?id ?l)] =>
      generalize (make_set_weight bf id l);
      generalize (cl_wstmt (make_set bf id l)); intro
  | |- context [cl_wexpr (transl_incrdecr ?id ?a ?ty)] =>
      generalize (transl_incrdecr_weight id a ty);
      generalize (cl_wexpr (transl_incrdecr id a ty)); intro
  | |- context [cl_wexpr (Ederef' ?a ?ty)] =>
      generalize (Ederef'_weight a ty);
      generalize (cl_wexpr (Ederef' a ty)); intro
  | |- context [cl_wexpr (Eaddrof' ?a ?ty)] =>
      generalize (Eaddrof'_weight a ty);
      generalize (cl_wexpr (Eaddrof' a ty)); intro
  | BF: is_bitfield_access _ _ _ = Res ?bf _ _
    |- context [cl_wexpr (make_assign_value ?bf (Etempvar ?t ?ty))] =>
      generalize (make_assign_value_weight _ _ _ _ _ t ty BF);
      generalize (cl_wexpr (make_assign_value bf (Etempvar t ty))); intro
  end.

(** No weight of a list of statements is negative, and the weight of
  an expression is at least 5. *)

Ltac pos_facts :=
  repeat match goal with
  | |- context [cl_wstmts ?sl] =>
      generalize (cl_wstmts_pos sl); generalize (cl_wstmts sl); intros ? ?
  | |- context [cl_wexpr ?a] =>
      generalize (cl_wexpr_least a); generalize (cl_wexpr a); intros ? ?
  end.

(** The cases on the tests of the goal: whether a type is volatile. *)

Ltac destruct_ifs :=
  repeat match goal with
  | |- context [if ?c then _ else _] => destruct c
  end.

(** The goal is a bound on a weight.  With the bounds that are known
  and the bounds on what the smart constructors build, it is an
  inequality between sums of weights. *)

Ltac weigh :=
  facts_to_goal; norm; bound_parts; norm;
  repeat match goal with
  | H: typeof ?a = Csyntax.typeof _ |- context [typeof ?a] => rewrite H
  end;
  pos_facts; unfold c_wset, cl_wcast; destruct_ifs; intros; lia.

(** The cases on the left-hand side [l] of an assignment: it is a
  variable, and its translation is this variable, or the general
  bounds on the weight of the assignment hold. *)

Ltac lhs_cases l :=
  cbn [c_wexpr];
  match goal with
  | EQ: transl_expr _ For_val l _ = Res (_, ?a) _ _ |- _ =>
      let V := fresh "V" in
      destruct (c_is_var l) eqn:V;
      [ destruct (transl_expr_var _ _ _ _ _ _ EQ V) as (? & ? & ? & ? & ?)
      | destruct (cl_wlhs_wvalue_bounds a) as (? & ? & ?) ]
  end.

Lemma transl_expr_exprlist_weight:
  (forall a dst g sl b g' I,
   transl_expr ce dst a g = Res (sl, b) g' I ->
   tr_weight dst sl b <= c_wexpr (dst_len dst) a)
  /\
  (forall rl g sl bl g' I,
   transl_exprlist ce rl g = Res (sl, bl) g' I ->
   cl_wstmts sl + 26 * list_length_z bl + cl_wexprlist bl <= c_wexprlist rl).
Proof.
  apply expr_exprlist_ind.
- (* Eval *)
  intros v ty dst g sl b g' I TR. simpl in TR.
  destruct v; monInv TR; weigh.
- (* Evar *)
  intros until I; intros TR. monInv TR. weigh.
- (* Efield *)
  intros until I; intros TR. monInv TR. app_IH. weigh.
- (* Evalof *)
  intros until I; intros TR. monInv TR. app_IH. weigh.
- (* Ederef *)
  intros until I; intros TR. monInv TR. app_IH. weigh.
- (* Eaddrof *)
  intros until I; intros TR. monInv TR. app_IH. weigh.
- (* Eunop *)
  intros until I; intros TR. monInv TR. app_IH. weigh.
- (* Ebinop *)
  intros until I; intros TR. monInv TR. app_IH. weigh.
- (* Ecast *)
  intros until I; intros TR.
  destruct dst as [| | sd]; [monInv TR | simpl in TR | monInv TR]; app_IH; weigh.
- (* Eseqand *)
  intros r1 IH1 r2 IH2 ty dst g sl b g' I TR.
  generalize (c_wexpr_mono r2 0 1 ltac:(lia)); intros.
  destruct dst as [| | sd]; monInv TR; app_IH; weigh.
- (* Eseqor *)
  intros r1 IH1 r2 IH2 ty dst g sl b g' I TR.
  generalize (c_wexpr_mono r2 0 1 ltac:(lia)); intros.
  destruct dst as [| | sd]; monInv TR; app_IH; weigh.
- (* Econdition *)
  intros r1 IH1 r2 IH2 r3 IH3 ty dst g sl b g' I TR.
  generalize (c_wexpr_mono r2 0 1 ltac:(lia)) (c_wexpr_mono r3 0 1 ltac:(lia)); intros.
  destruct dst as [| | sd]; monInv TR; app_IH; weigh.
- (* Esizeof *)
  intros until I; intros TR. monInv TR. weigh.
- (* Ealignof *)
  intros until I; intros TR. monInv TR. weigh.
- (* Eassign *)
  intros l IHl r IHr ty dst g sl b g' I TR.
  destruct dst as [| | sd]; monInv TR; lhs_cases l; app_IH; weigh.
- (* Eassignop *)
  intros op l IHl r IHr tyres ty dst g sl b g' I TR.
  destruct dst as [| | sd]; monInv TR; lhs_cases l; app_IH; weigh.
- (* Epostincr *)
  intros id l IHl ty dst g sl b g' I TR.
  destruct dst as [| | sd]; monInv TR; lhs_cases l; app_IH; weigh.
- (* Ecomma *)
  intros until I; intros TR. monInv TR. app_IH.
  destruct dst as [| | sd]; weigh.
- (* Ecall *)
  intros until I; intros TR.
  destruct dst as [| | sd]; monInv TR; app_IH; weigh.
- (* Ebuiltin *)
  intros until I; intros TR.
  destruct dst as [| | sd]; monInv TR; app_IH; weigh.
- (* Eloc *)
  intros until I; intros TR. monInv TR.
- (* Eparen *)
  intros until I; intros TR. monInv TR.
- (* Enil *)
  intros until I; intros TR. monInv TR.
  rewrite list_length_z_nil, cl_wexprlist_nil. cbn [cl_wstmts c_wexprlist]. lia.
- (* Econs *)
  intros until I; intros TR. monInv TR. app_IH.
  rewrite list_length_z_cons, cl_wexprlist_cons. weigh.
Qed.

Lemma transl_expr_weight:
  forall a dst g sl b g' I,
  transl_expr ce dst a g = Res (sl, b) g' I ->
  tr_weight dst sl b <= c_wexpr (dst_len dst) a.
Proof.
  exact (proj1 transl_expr_exprlist_weight).
Qed.

(** * The debug variables of the translation of an expression *)

(** A list of debug variables that is built from lists of the context
  by concatenation, by [makeif] and by [makeseq] is included in a
  concatenation of lists that include these lists. *)

Ltac incl_solve :=
  first
    [ assumption
    | apply incl_nil_l
    | apply incl_refl
    | apply incl_app; incl_solve
    | apply makeif_debug; incl_solve
    | rewrite makeseq_debug; incl_solve
    | rewrite do_set_debug; incl_solve
    | apply incl_appl; incl_solve
    | apply incl_appr; incl_solve ].

(** The goal is an inclusion of the debug variables of a list of
  statements.  [finish], [transl_valof], [do_set], [make_set] and
  [make_assign] add no debug variable. *)

Ltac debug_solve :=
  repeat match goal with
  | F: finish _ _ _ = (_, _) |- _ => rewrite (finish_debug _ _ _ _ _ F); clear F
  | V: transl_valof _ _ _ _ = Res _ _ _ |- _ => apply transl_valof_debug in V
  end;
  rewrite ?cl_dstmts_app; cbn [cl_dstmts cl_dstmt c_dexpr c_dexprlist];
  rewrite ?do_set_debug, ?make_set_debug, ?make_assign_debug;
  repeat match goal with
  | V: cl_dstmts _ = nil |- _ => rewrite V; clear V
  end;
  incl_solve.

Lemma transl_expr_exprlist_debug:
  (forall a dst g sl b g' I,
   transl_expr ce dst a g = Res (sl, b) g' I ->
   incl (cl_dstmts sl) (c_dexpr a))
  /\
  (forall rl g sl bl g' I,
   transl_exprlist ce rl g = Res (sl, bl) g' I ->
   incl (cl_dstmts sl) (c_dexprlist rl)).
Proof.
  apply expr_exprlist_ind.
- (* Eval *)
  intros v ty dst g sl b g' I TR. simpl in TR.
  destruct v; monInv TR; debug_solve.
- (* Evar *)
  intros until I; intros TR. monInv TR. debug_solve.
- (* Efield *)
  intros until I; intros TR. monInv TR. app_IH. debug_solve.
- (* Evalof *)
  intros until I; intros TR. monInv TR. app_IH. debug_solve.
- (* Ederef *)
  intros until I; intros TR. monInv TR. app_IH. debug_solve.
- (* Eaddrof *)
  intros until I; intros TR. monInv TR. app_IH. debug_solve.
- (* Eunop *)
  intros until I; intros TR. monInv TR. app_IH. debug_solve.
- (* Ebinop *)
  intros until I; intros TR. monInv TR. app_IH. debug_solve.
- (* Ecast *)
  intros until I; intros TR.
  destruct dst as [| | sd]; [monInv TR | simpl in TR | monInv TR]; app_IH; debug_solve.
- (* Eseqand *)
  intros until I; intros TR.
  destruct dst as [| | sd]; monInv TR; app_IH; debug_solve.
- (* Eseqor *)
  intros until I; intros TR.
  destruct dst as [| | sd]; monInv TR; app_IH; debug_solve.
- (* Econdition *)
  intros until I; intros TR.
  destruct dst as [| | sd]; monInv TR; app_IH; debug_solve.
- (* Esizeof *)
  intros until I; intros TR. monInv TR. debug_solve.
- (* Ealignof *)
  intros until I; intros TR. monInv TR. debug_solve.
- (* Eassign *)
  intros until I; intros TR.
  destruct dst as [| | sd]; monInv TR; app_IH; debug_solve.
- (* Eassignop *)
  intros until I; intros TR.
  destruct dst as [| | sd]; monInv TR; app_IH; debug_solve.
- (* Epostincr *)
  intros until I; intros TR.
  destruct dst as [| | sd]; monInv TR; app_IH; debug_solve.
- (* Ecomma *)
  intros until I; intros TR. monInv TR. app_IH. debug_solve.
- (* Ecall *)
  intros until I; intros TR.
  destruct dst as [| | sd]; monInv TR; app_IH; debug_solve.
- (* Ebuiltin *)
  intros until I; intros TR.
  destruct dst as [| | sd]; monInv TR; app_IH; debug_solve.
- (* Eloc *)
  intros until I; intros TR. monInv TR.
- (* Eparen *)
  intros until I; intros TR. monInv TR.
- (* Enil *)
  intros until I; intros TR. monInv TR. debug_solve.
- (* Econs *)
  intros until I; intros TR. monInv TR. app_IH. debug_solve.
Qed.

Lemma transl_expr_debug:
  forall a dst g sl b g' I,
  transl_expr ce dst a g = Res (sl, b) g' I ->
  incl (cl_dstmts sl) (c_dexpr a).
Proof.
  exact (proj1 transl_expr_exprlist_debug).
Qed.

(** * Statements *)

(** The three translations of an expression that the translation of a
  statement calls. *)

Lemma transl_expression_weight:
  forall r g s a g' I,
  transl_expression ce r g = Res (s, a) g' I ->
  cl_wstmt s + cl_wexpr a <= c_wexpr 0 r.
Proof.
  intros r g s a g' I TR. monInv TR. rewrite makeseq_weight.
  match goal with
  | EQ: transl_expr _ _ _ _ = Res _ _ _ |- _ => exact (transl_expr_weight _ _ _ _ _ _ _ EQ)
  end.
Qed.

Lemma transl_expression_debug:
  forall r g s a g' I,
  transl_expression ce r g = Res (s, a) g' I ->
  incl (cl_dstmt s) (c_dexpr r).
Proof.
  intros r g s a g' I TR. monInv TR. rewrite makeseq_debug.
  match goal with
  | EQ: transl_expr _ _ _ _ = Res _ _ _ |- _ => exact (transl_expr_debug _ _ _ _ _ _ _ EQ)
  end.
Qed.

Lemma transl_expr_stmt_weight:
  forall r g s g' I,
  transl_expr_stmt ce r g = Res s g' I ->
  cl_wstmt s <= c_wexpr 0 r.
Proof.
  intros r g s g' I TR. monInv TR. rewrite makeseq_weight.
  match goal with
  | EQ: transl_expr _ _ _ _ = Res _ _ _ |- _ => exact (transl_expr_weight _ _ _ _ _ _ _ EQ)
  end.
Qed.

Lemma transl_expr_stmt_debug:
  forall r g s g' I,
  transl_expr_stmt ce r g = Res s g' I ->
  incl (cl_dstmt s) (c_dexpr r).
Proof.
  intros r g s g' I TR. monInv TR. rewrite makeseq_debug.
  match goal with
  | EQ: transl_expr _ _ _ _ = Res _ _ _ |- _ => exact (transl_expr_debug _ _ _ _ _ _ _ EQ)
  end.
Qed.

Lemma transl_if_weight:
  forall r s1 s2 g s g' I,
  transl_if ce r s1 s2 g = Res s g' I ->
  cl_wstmt s <= 20 + c_wexpr 0 r + cl_wstmt s1 + cl_wstmt s2.
Proof.
  intros r s1 s2 g s g' I TR. monInv TR.
  rewrite makeseq_weight, cl_wstmts_app. cbn [cl_wstmts].
  match goal with
  | EQ: transl_expr _ _ _ _ = Res _ _ _ |- context [makeif ?a _ _] =>
      generalize (transl_expr_weight _ _ _ _ _ _ _ EQ) (makeif_weight a s1 s2)
  end.
  cbn [tr_weight dst_len]. lia.
Qed.

Lemma transl_if_debug:
  forall r s1 s2 g s g' I,
  transl_if ce r s1 s2 g = Res s g' I ->
  incl (cl_dstmt s) (c_dexpr r ++ cl_dstmt s1 ++ cl_dstmt s2).
Proof.
  intros r s1 s2 g s g' I TR. monInv TR.
  rewrite makeseq_debug, cl_dstmts_app. cbn [cl_dstmts].
  match goal with
  | EQ: transl_expr _ _ _ _ = Res _ _ _ |- _ => apply transl_expr_debug in EQ
  end.
  incl_solve.
Qed.

(** The weight of the translation of a statement is at most the
  weight of the statement, and the weight of the translation of the
  cases of a switch is at most the weight of the cases.  In each case
  of the induction, the bounds on the translations of the expressions
  and of the statements inside the statement give the bound. *)

Ltac stmt_weigh :=
  repeat match goal with
  | EQ: transl_expression _ _ _ = Res _ _ _ |- _ => apply transl_expression_weight in EQ
  | EQ: transl_expr_stmt _ _ _ = Res _ _ _ |- _ => apply transl_expr_stmt_weight in EQ
  | EQ: transl_if _ _ _ _ _ = Res _ _ _ |- _ => apply transl_if_weight in EQ
  | IH: context [transl_stmt], EQ: transl_stmt _ _ _ = Res _ _ _ |- _ => apply IH in EQ
  | IH: context [transl_lblstmt], EQ: transl_lblstmt _ _ _ = Res _ _ _ |- _ => apply IH in EQ
  end;
  repeat match goal with
  | H: context [cl_wexpr ?a] |- _ =>
      lazymatch goal with
      | P: 5 <= cl_wexpr a |- _ => fail
      | _ => generalize (cl_wexpr_least a); intro
      end
  end;
  repeat match goal with
  | s: Csyntax.statement |- _ =>
      lazymatch goal with
      | P: 0 <= c_wstmt s |- _ => fail
      | _ => generalize (c_wstmt_pos s); intro
      end
  end;
  cbn [cl_wstmt cl_wls c_wstmt c_wls] in *; unfold cl_wcast in *; lia.

Lemma transl_stmt_lblstmt_weight:
  (forall s g ts g' I,
   transl_stmt ce s g = Res ts g' I -> cl_wstmt ts <= c_wstmt s)
  /\
  (forall ls g tls g' I,
   transl_lblstmt ce ls g = Res tls g' I -> cl_wls tls <= c_wls ls).
Proof.
  apply statement_lblstmts_ind.
- (* Sskip *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_weigh.
- (* Sdo *)
  intros until I; intros TR. cbn [transl_stmt] in TR. stmt_weigh.
- (* Ssequence *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_weigh.
- (* Sifthenelse *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR.
  match goal with
  | EQ: (if ?c then _ else _) _ = Res _ _ _ |- _ => destruct c; monInv EQ
  end; stmt_weigh.
- (* Swhile *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_weigh.
- (* Sdowhile *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_weigh.
- (* Sfor *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR.
  match goal with
  | EQ: (if ?c then _ else _) _ = Res _ _ _ |- _ => destruct c; monInv EQ
  end; stmt_weigh.
- (* Sbreak *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_weigh.
- (* Scontinue *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_weigh.
- (* Sreturn *)
  intros o g ts g' I TR.
  destruct o as [e|]; cbn [transl_stmt] in TR; monInv TR; stmt_weigh.
- (* Sswitch *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_weigh.
- (* Slabel *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_weigh.
- (* Sgoto *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_weigh.
- (* LSnil *)
  intros until I; intros TR. cbn [transl_lblstmt] in TR. monInv TR. stmt_weigh.
- (* LScons *)
  intros until I; intros TR. cbn [transl_lblstmt] in TR. monInv TR. stmt_weigh.
Qed.

Lemma transl_stmt_weight:
  forall s g ts g' I,
  transl_stmt ce s g = Res ts g' I -> cl_wstmt ts <= c_wstmt s.
Proof.
  exact (proj1 transl_stmt_lblstmt_weight).
Qed.

(** The debug variables of the translation of a statement are among
  those of the statement, and the same for the cases of a switch. *)

Ltac stmt_debug :=
  repeat match goal with
  | EQ: transl_expression _ _ _ = Res _ _ _ |- _ => apply transl_expression_debug in EQ
  | EQ: transl_expr_stmt _ _ _ = Res _ _ _ |- _ => apply transl_expr_stmt_debug in EQ
  | EQ: transl_if _ _ _ _ _ = Res _ _ _ |- _ =>
      apply transl_if_debug in EQ; cbn [cl_dstmt app] in EQ; rewrite app_nil_r in EQ
  | IH: context [transl_stmt], EQ: transl_stmt _ _ _ = Res _ _ _ |- _ => apply IH in EQ
  | IH: context [transl_lblstmt], EQ: transl_lblstmt _ _ _ = Res _ _ _ |- _ => apply IH in EQ
  end;
  cbn [cl_dstmt cl_dls c_dstmt c_dls]; incl_solve.

Lemma transl_stmt_lblstmt_debug:
  (forall s g ts g' I,
   transl_stmt ce s g = Res ts g' I -> incl (cl_dstmt ts) (c_dstmt s))
  /\
  (forall ls g tls g' I,
   transl_lblstmt ce ls g = Res tls g' I -> incl (cl_dls tls) (c_dls ls)).
Proof.
  apply statement_lblstmts_ind.
- (* Sskip *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_debug.
- (* Sdo *)
  intros until I; intros TR. cbn [transl_stmt] in TR. stmt_debug.
- (* Ssequence *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_debug.
- (* Sifthenelse *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR.
  match goal with
  | EQ: (if ?c then _ else _) _ = Res _ _ _ |- _ => destruct c; monInv EQ
  end; stmt_debug.
- (* Swhile *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_debug.
- (* Sdowhile *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_debug.
- (* Sfor *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR.
  match goal with
  | EQ: (if ?c then _ else _) _ = Res _ _ _ |- _ => destruct c; monInv EQ
  end; stmt_debug.
- (* Sbreak *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_debug.
- (* Scontinue *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_debug.
- (* Sreturn *)
  intros o g ts g' I TR.
  destruct o as [e|]; cbn [transl_stmt] in TR; monInv TR; stmt_debug.
- (* Sswitch *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_debug.
- (* Slabel *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_debug.
- (* Sgoto *)
  intros until I; intros TR. cbn [transl_stmt] in TR. monInv TR. stmt_debug.
- (* LSnil *)
  intros until I; intros TR. cbn [transl_lblstmt] in TR. monInv TR. stmt_debug.
- (* LScons *)
  intros until I; intros TR. cbn [transl_lblstmt] in TR. monInv TR. stmt_debug.
Qed.

Lemma transl_stmt_debug:
  forall s g ts g' I,
  transl_stmt ce s g = Res ts g' I -> incl (cl_dstmt ts) (c_dstmt s).
Proof.
  exact (proj1 transl_stmt_lblstmt_debug).
Qed.

(** * Functions *)

(** [transl_function] translates the body from the generator that
  [first_unused_ident] gives, or from a generator above the
  parameters and the local variables.  Both translations keep the
  parameters and the local variables, and the two facts on the
  translation of a statement hold for every generator: the weight of
  the Clight function is at most the weight of the function, and the
  debug variables of its body are among those of the body of the
  function. *)

Lemma transl_function_keeps:
  forall f tf, transl_function ce f = OK tf ->
     cl_weight_locals tf <= c_weight f
  /\ fn_params tf = Csyntax.fn_params f
  /\ fn_vars tf = Csyntax.fn_vars f
  /\ incl (cl_dstmt (fn_body tf)) (c_dstmt (Csyntax.fn_body f)).
Proof.
  unfold transl_function; intros f tf TF. cbv zeta in TF.
  destruct (transl_stmt ce (Csyntax.fn_body f) (initial_generator tt))
    as [msg | tbody g i] eqn:T; try discriminate.
  destruct (temps_fresh (initial_generator tt) g (Csyntax.fn_params f ++ Csyntax.fn_vars f)).
- inv TF. unfold cl_weight_locals, c_weight. cbn [fn_params fn_vars fn_body].
  generalize (transl_stmt_weight _ _ _ _ _ T) (transl_stmt_debug _ _ _ _ _ T); intros.
  repeat split; auto. lia.
- destruct (transl_stmt ce (Csyntax.fn_body f) (mkgenerator (first_temp f) nil))
    as [msg' | tbody' g'' i'] eqn:T'; inv TF.
  unfold cl_weight_locals, c_weight. cbn [fn_params fn_vars fn_body].
  generalize (transl_stmt_weight _ _ _ _ _ T') (transl_stmt_debug _ _ _ _ _ T'); intros.
  repeat split; auto. lia.
Qed.

End SIMPL_EXPR.

(** * Programs *)

(** An internal function of the Clight program is the translation of
  an internal function of the CompCert C program of the same name
  ([SimplExprcomplete_support.transl_program_internal_inv]), and the
  external functions of the Clight program are external functions of
  the CompCert C program
  ([Csizecomplete_support.debug_externals_simplexpr]). *)

Theorem simplexpr_keeps_csize_holds:
  simplexpr_keeps_csize.
Proof.
  intros p tp WF TR id tf IN.
  destruct (transl_program_internal_inv _ _ _ _ TR IN) as (f & INF & TF).
  destruct (transl_function_keeps _ _ _ TF) as (W & P & V & D).
  exists f. split; [exact INF|]. split; [exact W|].
  unfold cl_debug_idents_locals, c_debug_idents. rewrite P, V.
  apply incl_app; [apply incl_appl; apply incl_refl|]. apply incl_appr.
  apply incl_app; [apply incl_appl; apply incl_refl|]. apply incl_appr.
  apply incl_app; [apply incl_appl; exact D|]. apply incl_appr.
  apply debug_externals_simplexpr. exact TR.
Qed.
