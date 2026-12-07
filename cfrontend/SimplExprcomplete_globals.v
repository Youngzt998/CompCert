(** Completeness of the pass [SimplExpr]: the uses of variables and the
  references to global definitions in the translation of a function.

  This file proves [SimplExprcomplete_split.globals_statement]: in the
  translation of a function of a well-formed program, every use of a
  parameter or of a local variable has the type of its declaration
  ([SimplLocalscomplete.evar_types_agree]), and every reference to a
  global identifier satisfies [Cshmgencomplete.globals_ok] in the image
  of the program.

  Every variable [Evar x ty] of the translation is the copy of a node
  [Evar x ty] of the function.  [Cshmgencomplete.globals_ok]
  distinguishes two positions of a variable in a Clight statement: the
  function expression of a [Scall], and every other position, called
  the position of a value below.  The proof has three parts.

  - [evars_stmt V C s]: [V x ty] holds of every variable [Evar x ty]
    of the Clight statement [s] in the position of a value, and
    [C x ty n] holds of every variable that is the function expression
    of a [Scall] with [n] arguments.  The two clauses of the statement
    follow from this property ([evars_stmt_occurs],
    [evars_stmt_globals]).
  - [src_expr V C a]: the same property of the nodes of the CompCert C
    expression [a].  In a call [Ecall (Evalof (Evar x tyx) _) rargs _],
    the variable [x] becomes the function expression of the [Scall]
    when [tyx] is not volatile.  When [tyx] is volatile, the pass reads
    [x] into a temporary with a volatile load, where [x] stands in the
    position of a value.  The translation of a statement whose
    expressions satisfy [src_expr] satisfies [evars_stmt]
    ([transl_stmt_evars]) when [V] implies [C]: the pass turns [*&x]
    into [x] and returns the last operand of a comma expression, so a
    variable in the position of a value in the function can become the
    function expression of a [Scall].
  - The typing judgment and the clauses [runtime_unreferenced] and
    [inline_external_calls] of the predicate of CompCert C give
    [src_expr] on the body of a function ([body_src_expr]), for the
    predicates [ref_value] and [ref_callee] that the two clauses of
    the statement need. *)

Require Import Coqlib Maps Integers Floats Values AST Memory Errors.
Require Import Ctypes Cop Csyntax Clight.
Require Import SimplExpr SimplExprspec.
Require Import Completeness Cshmgencomplete SimplExprcomplete SimplLocalscomplete.
Require Ctyping.
Require Import SimplExprcomplete_temps SimplExprcomplete_support SimplExprcomplete_split.

(** * The variables of a Clight statement *)

Section EVARS.

Variable V: ident -> type -> Prop.
Variable C: ident -> type -> nat -> Prop.

(** [evars_expr a]: [V] holds of every variable of the expression [a]. *)

Fixpoint evars_expr (a: expr) : Prop :=
  match a with
  | Evar x ty => V x ty
  | Ederef a1 _ | Eaddrof a1 _ | Eunop _ a1 _ | Ecast a1 _ | Efield a1 _ _ =>
      evars_expr a1
  | Ebinop _ a1 a2 _ => evars_expr a1 /\ evars_expr a2
  | _ => True
  end.

(** [evars_callee a n]: the same for the function expression [a] of a
  call with [n] arguments.  If [a] is a variable, [C] holds of it. *)

Definition evars_callee (a: expr) (n: nat) : Prop :=
  match a with
  | Evar x ty => C x ty n
  | _ => evars_expr a
  end.

(** [evars_stmt s]: [V] holds of every variable of the statement [s]
  in the position of a value, and [C] of every variable that is the
  function expression of a [Scall]. *)

Fixpoint evars_stmt (s: statement) : Prop :=
  match s with
  | Sassign a1 a2 => evars_expr a1 /\ evars_expr a2
  | Sset _ a => evars_expr a
  | Scall _ a al => evars_callee a (length al) /\ Forall evars_expr al
  | Sbuiltin _ _ _ al => Forall evars_expr al
  | Ssequence s1 s2 | Sloop s1 s2 => evars_stmt s1 /\ evars_stmt s2
  | Sifthenelse a s1 s2 => evars_expr a /\ evars_stmt s1 /\ evars_stmt s2
  | Sreturn (Some a) => evars_expr a
  | Sswitch a ls => evars_expr a /\ evars_stmt_ls ls
  | Slabel _ s1 => evars_stmt s1
  | _ => True
  end

with evars_stmt_ls (ls: labeled_statements) : Prop :=
  match ls with
  | LSnil => True
  | LScons _ s ls' => evars_stmt s /\ evars_stmt_ls ls'
  end.

(** ** The two clauses of the statement *)

(** A variable that occurs in a statement satisfies what [V] and [C]
  have in common. *)

Section OCCURS.

Variable T: ident -> type -> Prop.
Hypothesis V_T: forall x ty, V x ty -> T x ty.
Hypothesis C_T: forall x ty n, C x ty n -> T x ty.

Lemma evars_expr_occurs:
  forall a id ty, evar_occurs_expr a id ty -> evars_expr a -> T id ty.
Proof.
  induction a; simpl; intros id ty0 OCC EV; try contradiction; eauto.
- destruct OCC; subst. auto.
- destruct EV. destruct OCC; eauto.
Qed.

Lemma evars_callee_occurs:
  forall a n id ty, evar_occurs_expr a id ty -> evars_callee a n -> T id ty.
Proof.
  intros a n id ty OCC EV.
  destruct a; try (eapply evars_expr_occurs; eauto; fail).
  simpl in *. destruct OCC; subst. eauto.
Qed.

Lemma evars_exprlist_occurs:
  forall al id ty, evar_occurs_exprlist al id ty -> Forall evars_expr al -> T id ty.
Proof.
  intros al id ty OCC ALL. unfold evar_occurs_exprlist in OCC.
  apply Exists_exists in OCC. destruct OCC as (a & IN & OCC).
  rewrite Forall_forall in ALL. eapply evars_expr_occurs; eauto.
Qed.

Lemma evars_stmt_occurs:
  forall s id ty, evar_occurs s id ty -> evars_stmt s -> T id ty
with evars_stmt_ls_occurs:
  forall ls id ty, evar_occurs_ls ls id ty -> evars_stmt_ls ls -> T id ty.
Proof.
- clear evars_stmt_occurs.
  induction s; simpl; intros id ty OCC EV; try contradiction.
  + (* Sassign *)
    destruct EV. destruct OCC; eapply evars_expr_occurs; eauto.
  + (* Sset *)
    eapply evars_expr_occurs; eauto.
  + (* Scall *)
    destruct EV. destruct OCC.
    eapply evars_callee_occurs; eauto.
    eapply evars_exprlist_occurs; eauto.
  + (* Sbuiltin *)
    eapply evars_exprlist_occurs; eauto.
  + (* Ssequence *)
    destruct EV. destruct OCC; eauto.
  + (* Sifthenelse *)
    destruct EV as (A & B & D). destruct OCC as [OCC | [OCC | OCC]]; eauto.
    eapply evars_expr_occurs; eauto.
  + (* Sloop *)
    destruct EV. destruct OCC; eauto.
  + (* Sreturn *)
    destruct o; try contradiction. eapply evars_expr_occurs; eauto.
  + (* Sswitch *)
    destruct EV. destruct OCC.
    eapply evars_expr_occurs; eauto.
    eapply evars_stmt_ls_occurs; eauto.
  + (* Slabel *)
    eauto.
- clear evars_stmt_ls_occurs.
  induction ls; simpl; intros id ty OCC EV; try contradiction.
  destruct EV. destruct OCC; eauto.
Qed.

End OCCURS.

(** The references of a statement to the global definitions. *)

Section GLOBALS.

Variable p: Clight.program.
Variable locals: list ident.
Hypothesis V_value: forall x ty, V x ty -> evar_value_ok p locals x.
Hypothesis C_callee:
  forall x ty n al, C x ty n -> length al = n -> evar_callee_ok p locals x ty al.

Lemma evars_expr_globals:
  forall a, evars_expr a -> globals_expr p locals a.
Proof.
  induction a; simpl; intros EV; auto.
- eauto.
- destruct EV; split; auto.
Qed.

Lemma evars_callee_globals:
  forall a al, evars_callee a (length al) -> globals_callee p locals a al.
Proof.
  intros a al EV.
  destruct a; try (apply evars_expr_globals; exact EV).
  simpl in *. eauto.
Qed.

Lemma evars_exprlist_globals:
  forall al, Forall evars_expr al -> Forall (globals_expr p locals) al.
Proof.
  intros al ALL. eapply Forall_impl; [ | exact ALL ]. apply evars_expr_globals.
Qed.

Lemma evars_stmt_globals:
  forall s, evars_stmt s -> globals_stmt p locals s
with evars_stmt_ls_globals:
  forall ls, evars_stmt_ls ls -> globals_stmt_ls p locals ls.
Proof.
- clear evars_stmt_globals.
  induction s; simpl; intros EV; auto.
  + (* Sassign *)
    destruct EV; split; apply evars_expr_globals; auto.
  + (* Sset *)
    apply evars_expr_globals; auto.
  + (* Scall *)
    destruct EV; split. apply evars_callee_globals; auto. apply evars_exprlist_globals; auto.
  + (* Sbuiltin *)
    apply evars_exprlist_globals; auto.
  + (* Ssequence *)
    destruct EV; split; auto.
  + (* Sifthenelse *)
    destruct EV as (A & B & D). split; [ apply evars_expr_globals; auto | split; auto ].
  + (* Sloop *)
    destruct EV; split; auto.
  + (* Sreturn *)
    destruct o; auto. apply evars_expr_globals; auto.
  + (* Sswitch *)
    destruct EV; split. apply evars_expr_globals; auto. apply evars_stmt_ls_globals; auto.
- clear evars_stmt_ls_globals.
  induction ls; simpl; intros EV; auto.
  destruct EV; split; auto.
Qed.

End GLOBALS.

(** * The variables of a CompCert C expression *)

(** [callee_var r] is the variable that the function expression [r] of
  a call names, with its type, if [r] is the value of a variable. *)

Definition callee_var (r: Csyntax.expr) : option (ident * type) :=
  match r with
  | Csyntax.Evalof (Csyntax.Evar x tyx) _ => Some (x, tyx)
  | _ => None
  end.

Lemma callee_var_inv:
  forall r x tyx, callee_var r = Some (x, tyx) ->
  exists ty, r = Csyntax.Evalof (Csyntax.Evar x tyx) ty.
Proof.
  intros r x tyx CV. destruct r; try discriminate. destruct r; try discriminate.
  simpl in CV. inv CV. eauto.
Qed.

(** [src_expr a]: [V] holds of every variable node of [a] in the
  position of a value.  For the variable that a call names as its
  function, [C] holds when the type of the variable is not volatile:
  the variable becomes the function expression of the [Scall].  [V]
  holds when the type is volatile: the pass reads the variable into a
  temporary. *)

Fixpoint src_expr (a: Csyntax.expr) {struct a} : Prop :=
  match a with
  | Csyntax.Evar x ty => V x ty
  | Csyntax.Ecall r1 rargs _ =>
      match callee_var r1 with
      | Some (x, tyx) =>
          if type_is_volatile tyx then V x tyx else C x tyx (exprlist_length rargs)
      | None => src_expr r1
      end
      /\ src_exprlist rargs
  | Csyntax.Eval _ _ | Csyntax.Esizeof _ _ | Csyntax.Ealignof _ _
  | Csyntax.Eloc _ _ _ _ => True
  | Csyntax.Efield r _ _ | Csyntax.Evalof r _ | Csyntax.Ederef r _
  | Csyntax.Eaddrof r _ | Csyntax.Eunop _ r _ | Csyntax.Ecast r _
  | Csyntax.Epostincr _ r _ | Csyntax.Eparen r _ _ =>
      src_expr r
  | Csyntax.Ebinop _ r1 r2 _ | Csyntax.Eseqand r1 r2 _ | Csyntax.Eseqor r1 r2 _
  | Csyntax.Eassign r1 r2 _ | Csyntax.Eassignop _ r1 r2 _ _
  | Csyntax.Ecomma r1 r2 _ =>
      src_expr r1 /\ src_expr r2
  | Csyntax.Econdition r1 r2 r3 _ =>
      src_expr r1 /\ src_expr r2 /\ src_expr r3
  | Csyntax.Ebuiltin _ _ rl _ => src_exprlist rl
  end

with src_exprlist (rl: Csyntax.exprlist) {struct rl} : Prop :=
  match rl with
  | Csyntax.Enil => True
  | Csyntax.Econs r1 rl' => src_expr r1 /\ src_exprlist rl'
  end.

(** * The translation *)

Section TRANSL.

Variable ce: composite_env.

(** A variable that is used for its value can become the function
  expression of a [Scall]. *)

Hypothesis V_C: forall x ty n, V x ty -> C x ty n.

Lemma evars_expr_callee:
  forall a n, evars_expr a -> evars_callee a n.
Proof.
  intros a n EV. destruct a; simpl in *; auto.
Qed.

(** ** The constructions of the pass *)

Lemma Ederef'_evars:
  forall a ty, evars_expr a -> evars_expr (Ederef' a ty).
Proof.
  intros a ty EV. unfold Ederef'. destruct a; auto.
  destruct (type_eq ty (typeof a)); auto.
Qed.

Lemma Eaddrof'_evars:
  forall a ty, evars_expr a -> evars_expr (Eaddrof' a ty).
Proof.
  intros a ty EV. unfold Eaddrof'. destruct a; auto.
  destruct (type_eq ty (typeof a)); auto.
Qed.

Lemma makeseq_rec_evars:
  forall l s, evars_stmt s -> Forall evars_stmt l -> evars_stmt (makeseq_rec s l).
Proof.
  induction l; simpl; intros s ES EL.
- auto.
- inv EL. apply IHl; simpl; auto.
Qed.

Lemma makeseq_evars:
  forall l, Forall evars_stmt l -> evars_stmt (makeseq l).
Proof.
  intros. unfold makeseq. apply makeseq_rec_evars; simpl; auto.
Qed.

Lemma makeif_evars:
  forall a s1 s2,
  evars_expr a -> evars_stmt s1 -> evars_stmt s2 -> evars_stmt (makeif a s1 s2).
Proof.
  intros a s1 s2 EA E1 E2. unfold makeif.
  destruct (eval_simpl_expr a) as [v | ]; simpl; auto.
  destruct (bool_val v (typeof a) Mem.empty) as [b | ]; simpl; auto.
  destruct b; auto.
Qed.

Lemma do_set_evars:
  forall sd a, evars_expr a -> Forall evars_stmt (do_set sd a).
Proof.
  induction sd; simpl; intros a EA.
- constructor; simpl; auto.
- constructor; simpl; auto. apply IHsd. simpl; auto.
Qed.

Lemma make_set_evars:
  forall bf t l, evars_expr l -> evars_stmt (make_set bf t l).
Proof.
  intros bf t l EL. unfold make_set.
  destruct (chunk_for_volatile_type (typeof l) bf); simpl; auto.
Qed.

Lemma make_assign_evars:
  forall bf l r, evars_expr l -> evars_expr r -> evars_stmt (make_assign bf l r).
Proof.
  intros bf l r EL ER. unfold make_assign.
  destruct (chunk_for_volatile_type (typeof l) bf); simpl; auto.
Qed.

Lemma make_assign_value_evars:
  forall bf r, evars_expr r -> evars_expr (make_assign_value bf r).
Proof.
  intros bf r ER. destruct bf; simpl; auto. unfold make_normalize.
  destruct (intsize_eq sz IBool || signedness_eq sg Unsigned); simpl; auto.
Qed.

Lemma transl_incrdecr_evars:
  forall id a ty, evars_expr a -> evars_expr (transl_incrdecr id a ty).
Proof.
  intros id a ty EA. destruct id; simpl; auto.
Qed.

Lemma transl_valof_evars:
  forall ty a g sl b g' I,
  transl_valof ce ty a g = Res (sl, b) g' I ->
  evars_expr a -> Forall evars_stmt sl /\ evars_expr b.
Proof.
  unfold transl_valof; intros ty a g sl b g' I TR EA.
  destruct (type_is_volatile ty); monInv TR.
- split. constructor. apply make_set_evars; auto. constructor. simpl; auto.
- split. constructor. auto.
Qed.

(** ** The function expression of a call *)

(** [callee_src r1 n] is what [src_expr] asks of the function
  expression [r1] of a call with [n] arguments. *)

Definition callee_src (r1: Csyntax.expr) (n: nat) : Prop :=
  match callee_var r1 with
  | Some (x, tyx) => if type_is_volatile tyx then V x tyx else C x tyx n
  | None => src_expr r1
  end.

Lemma transl_callee_evars:
  forall r1 n g sl a g' I,
  (forall dst g sl a g' I,
   transl_expr ce dst r1 g = Res (sl, a) g' I -> src_expr r1 ->
   Forall evars_stmt sl /\ evars_expr a) ->
  transl_expr ce For_val r1 g = Res (sl, a) g' I ->
  callee_src r1 n ->
  Forall evars_stmt sl /\ evars_callee a n.
Proof.
  intros r1 n g sl a g' I IH TR SRC. unfold callee_src in SRC.
  destruct (callee_var r1) as [[x tyx] | ] eqn:CV.
- (* the function is the value of a variable *)
  clear IH.
  destruct r1; try discriminate. monInv TR.
  destruct r1; try discriminate. simpl in CV. inv CV.
  monInv EQ. simpl in EQ1.
  unfold transl_valof in EQ1.
  destruct (type_is_volatile tyx); monInv EQ1; simpl.
  + (* volatile: the variable is read into a temporary *)
    split. constructor. apply make_set_evars; exact SRC. constructor. auto.
  + (* not volatile: the variable is the function expression *)
    split. constructor. exact SRC.
- (* any other expression *)
  destruct (IH _ _ _ _ _ _ TR SRC) as [A B].
  split. exact A. apply evars_expr_callee; exact B.
Qed.

(** ** Expressions *)

(** The translation of an expression that satisfies [src_expr], for any
  destination: the statements satisfy [evars_stmt] and the expression
  satisfies [evars_expr].  The tactics below treat one case of the
  induction: [evars_start] splits the hypothesis on the expression,
  [evars_inv] inverts the translation for each destination, [evars_ih]
  applies the induction hypotheses, and [evars_finish] proves the
  property of the statements and of the expression that the case
  builds. *)

Local Opaque makeif makeseq do_set make_set make_assign make_assign_value
             transl_incrdecr Ederef' Eaddrof' transl_valof.

Ltac evars_start :=
  intros;
  match goal with
  | [ S: src_expr _ |- _ ] => simpl in S
  | [ S: src_exprlist _ |- _ ] => simpl in S
  end;
  repeat match goal with [ H: _ /\ _ |- _ ] => destruct H end.

Ltac evars_inv :=
  try (match goal with [ v: val |- _ ] => destruct v end);
  match goal with
  | [ TR: transl_expr _ ?dst _ _ = Res _ _ _ |- _ ] =>
      destruct dst; first [ monInv TR | simpl in TR ]
  | [ TR: transl_exprlist _ _ _ = Res _ _ _ |- _ ] => monInv TR
  end.

Ltac evars_ih :=
  repeat match goal with
  | [ EQ: transl_expr _ _ ?r _ = Res _ _ _, S: src_expr ?r, IH: forall dst, _ |- _ ] =>
      let A := fresh "SL" in let B := fresh "EX" in
      destruct (IH _ _ _ _ _ _ EQ S) as [A B]; clear EQ
  | [ EQ: transl_exprlist _ ?rl _ = Res _ _ _, S: src_exprlist ?rl, IH: forall g, _ |- _ ] =>
      let A := fresh "SL" in let B := fresh "EX" in let L := fresh "LEN" in
      destruct (IH _ _ _ _ _ EQ S) as (A & B & L); clear EQ
  | [ EQ: transl_valof _ _ ?a _ = Res _ _ _, E: evars_expr ?a |- _ ] =>
      let A := fresh "SL" in let B := fresh "EX" in
      destruct (transl_valof_evars _ _ _ _ _ _ _ EQ E) as [A B]; clear EQ
  end.

Ltac evars_finish :=
  repeat match goal with
  | [ |- _ /\ _ ] => split
  | [ |- Forall _ (_ ++ _) ] => apply Forall_app; split
  | [ |- Forall _ (_ :: _) ] => constructor
  | [ |- Forall _ nil ] => constructor
  | [ |- evars_stmt (makeif _ _ _) ] => apply makeif_evars
  | [ |- evars_stmt (makeseq _) ] => apply makeseq_evars
  | [ |- Forall evars_stmt (do_set _ _) ] => apply do_set_evars
  | [ |- evars_stmt (make_set _ _ _) ] => apply make_set_evars
  | [ |- evars_stmt (make_assign _ _ _) ] => apply make_assign_evars
  | [ |- evars_expr (make_assign_value _ _) ] => apply make_assign_value_evars
  | [ |- evars_expr (transl_incrdecr _ _ _) ] => apply transl_incrdecr_evars
  | [ |- evars_expr (Ederef' _ _) ] => apply Ederef'_evars
  | [ |- evars_expr (Eaddrof' _ _) ] => apply Eaddrof'_evars
  | [ |- evars_expr dummy_expr ] => exact Logic.I
  | [ |- True ] => exact Logic.I
  | [ L: length ?al = ?n, B: evars_callee ?a ?n |- evars_callee ?a (length ?al) ] =>
      rewrite L; exact B
  | [ |- @eq nat _ _ ] => simpl; congruence
  | _ => assumption
  | _ => progress simpl
  end.

Lemma transl_expr_evars:
  (forall r dst g sl a g' I,
   transl_expr ce dst r g = Res (sl, a) g' I ->
   src_expr r ->
   Forall evars_stmt sl /\ evars_expr a)
  /\
  (forall rl g sl al g' I,
   transl_exprlist ce rl g = Res (sl, al) g' I ->
   src_exprlist rl ->
   Forall evars_stmt sl /\ Forall evars_expr al /\ length al = exprlist_length rl).
Proof.
  apply expr_exprlist_ind.
  (* Every case but the call. *)
  all: try (evars_start; evars_inv; evars_ih; evars_finish; fail).
  (* The call. *)
  intros r1 IH1 rl IH2 ty dst g sl a g' I TR SRC.
  change (callee_src r1 (exprlist_length rl) /\ src_exprlist rl) in SRC.
  destruct SRC as [S1 S2].
  destruct dst; monInv TR;
  match goal with
  | [ EQ: transl_expr _ For_val r1 _ = Res _ _ _ |- _ ] =>
      destruct (transl_callee_evars _ _ _ _ _ _ _ IH1 EQ S1) as [SL1 EX1]; clear EQ
  end;
  evars_ih; evars_finish.
Qed.

(** ** Statements *)

Lemma transl_expression_evars:
  forall r g s a g' I,
  transl_expression ce r g = Res (s, a) g' I -> src_expr r ->
  evars_stmt s /\ evars_expr a.
Proof.
  intros r g s a g' I TR SRC. monInv TR.
  destruct (proj1 transl_expr_evars _ _ _ _ _ _ _ EQ SRC) as [A B].
  split. apply makeseq_evars; exact A. exact B.
Qed.

Lemma transl_expr_stmt_evars:
  forall r g s g' I,
  transl_expr_stmt ce r g = Res s g' I -> src_expr r -> evars_stmt s.
Proof.
  intros r g s g' I TR SRC. monInv TR.
  destruct (proj1 transl_expr_evars _ _ _ _ _ _ _ EQ SRC) as [A B].
  apply makeseq_evars; exact A.
Qed.

Lemma transl_if_evars:
  forall r s1 s2 g s g' I,
  transl_if ce r s1 s2 g = Res s g' I -> src_expr r ->
  evars_stmt s1 -> evars_stmt s2 -> evars_stmt s.
Proof.
  intros r s1 s2 g s g' I TR SRC E1 E2. monInv TR.
  destruct (proj1 transl_expr_evars _ _ _ _ _ _ _ EQ SRC) as [A B].
  apply makeseq_evars. apply Forall_app; split. exact A.
  constructor. apply makeif_evars; auto. constructor.
Qed.

Local Opaque transl_expression transl_expr_stmt transl_if.

Ltac evars_expression :=
  match goal with
  | [ EQ: transl_expression _ ?r _ = Res _ _ _, S: src_expr ?r |- _ ] =>
      let A := fresh "ES" in let B := fresh "EA" in
      destruct (transl_expression_evars _ _ _ _ _ _ EQ S) as [A B]; clear EQ
  end.

Ltac evars_if :=
  match goal with
  | [ EQ: transl_if _ ?r Sskip Sbreak _ = Res _ _ _, S: src_expr ?r |- _ ] =>
      let A := fresh "ES" in
      assert (A := transl_if_evars _ _ _ _ _ _ _ EQ S Logic.I Logic.I); clear EQ
  end.

Ltac evars_test :=
  match goal with
  | [ EQ: (if ?b then _ else _) _ = Res _ _ _ |- _ ] => destruct b; monInv EQ
  end.

Lemma transl_stmt_evars:
  forall s g ts g' I,
  transl_stmt ce s g = Res ts g' I -> stmt_exprs src_expr s -> evars_stmt ts
with transl_lblstmt_evars:
  forall ls g tls g' I,
  transl_lblstmt ce ls g = Res tls g' I -> lblstmts_exprs src_expr ls ->
  evars_stmt_ls tls.
Proof.
- clear transl_stmt_evars.
  induction s; simpl; intros until I; intros TR SRC.
  + (* Sskip *)
    monInv TR. exact Logic.I.
  + (* Sdo *)
    eapply transl_expr_stmt_evars; eauto.
  + (* Ssequence *)
    monInv TR. destruct SRC as [S1 S2]. simpl. split; eauto.
  + (* Sifthenelse *)
    monInv TR. destruct SRC as (S0 & S1 & S2). evars_expression.
    evars_test; simpl; repeat split; eauto.
  + (* Swhile *)
    monInv TR. destruct SRC as [S0 S1]. evars_if.
    simpl; repeat split; eauto.
  + (* Sdowhile *)
    monInv TR. destruct SRC as [S0 S1]. evars_if.
    simpl; repeat split; eauto.
  + (* Sfor *)
    monInv TR. destruct SRC as (S1 & S0 & S2 & S3). evars_if.
    evars_test; simpl; repeat split; eauto.
  + (* Sbreak *)
    monInv TR. exact Logic.I.
  + (* Scontinue *)
    monInv TR. exact Logic.I.
  + (* Sreturn *)
    destruct o; monInv TR.
    * evars_expression. simpl; split; auto.
    * exact Logic.I.
  + (* Sswitch *)
    monInv TR. destruct SRC as [S0 S1]. evars_expression.
    simpl; repeat split; eauto.
  + (* Slabel *)
    monInv TR. simpl; eauto.
  + (* Sgoto *)
    monInv TR. exact Logic.I.
- clear transl_lblstmt_evars.
  induction ls; simpl; intros until I; intros TR SRC; monInv TR; simpl.
  + exact Logic.I.
  + destruct SRC as [S1 S2]. split; eauto.
Qed.

End TRANSL.

End EVARS.

(** * The body of a function of a well-formed program *)

(** ** Traversals of two predicates *)

Lemma expr_nodes_and:
  forall (P Q: Csyntax.expr -> Prop),
  (forall a, expr_nodes P a -> expr_nodes Q a -> expr_nodes (fun a => P a /\ Q a) a)
  /\ (forall al, exprlist_nodes P al -> exprlist_nodes Q al ->
                 exprlist_nodes (fun a => P a /\ Q a) al).
Proof.
  intros P Q. apply expr_exprlist_ind; simpl; intros; tauto.
Qed.

Lemma stmt_exprs_impl2:
  forall (P Q R: Csyntax.expr -> Prop), (forall a, P a -> Q a -> R a) ->
  forall s, stmt_exprs P s -> stmt_exprs Q s -> stmt_exprs R s
with lblstmts_exprs_impl2:
  forall (P Q R: Csyntax.expr -> Prop), (forall a, P a -> Q a -> R a) ->
  forall ls, lblstmts_exprs P ls -> lblstmts_exprs Q ls -> lblstmts_exprs R ls.
Proof.
- intros P Q R HR; destruct s; simpl; intros HP HQ; try exact Logic.I;
  try (destruct o; [ | exact Logic.I ]);
  repeat (match goal with [ H: _ /\ _ |- _ ] => destruct H end);
  repeat split; eauto.
- intros P Q R HR; destruct ls; simpl; intros HP HQ.
  + exact Logic.I.
  + destruct HP; destruct HQ; split; eauto.
Qed.

Lemma body_nodes_and:
  forall (P Q: Csyntax.expr -> Prop) (f: Csyntax.function),
  body_nodes P f -> body_nodes Q f -> body_nodes (fun a => P a /\ Q a) f.
Proof.
  unfold body_nodes; intros P Q f HP HQ.
  eapply stmt_exprs_impl2; [ | exact HP | exact HQ ].
  exact (proj1 (expr_nodes_and P Q)).
Qed.

(** ** From the clause on the external functions that the compiler inlines *)

(** The clause [inline_external_calls] treats the function of a call
  as [src_expr] does. *)

Remark inline_calls_expr_call:
  forall p f r1 rargs ty,
  inline_calls_expr p f (Csyntax.Ecall r1 rargs ty) =
  (match callee_var r1 with
   | Some (x, tyx) =>
       ~ In x (locals f) -> is_inline_external p x ->
       inline_external p x tyx (exprlist_length rargs)
   | None => inline_calls_expr p f r1
   end
   /\ inline_calls_exprlist p f rargs).
Proof.
  intros. destruct r1; try reflexivity. destruct r1; reflexivity.
Qed.

Section SOURCE.

Variable p: Csyntax.program.
Variable f: Csyntax.function.
Variable N: Csyntax.expr -> Prop.
Variable V: ident -> type -> Prop.
Variable C: ident -> type -> nat -> Prop.

(** [N] is a property of every node of the body.  It gives [V] for a
  variable that names no inlined external function, and [V] or [C],
  according to its type, for the variable that a call names as its
  function. *)

Hypothesis N_value:
  forall x ty, N (Csyntax.Evar x ty) ->
  (~ In x (locals f) -> ~ is_inline_external p x) ->
  V x ty.

Hypothesis N_callee:
  forall x ty n, N (Csyntax.Evar x ty) ->
  (~ In x (locals f) -> is_inline_external p x -> inline_external p x ty n) ->
  if type_is_volatile ty then V x ty else C x ty n.

Lemma inline_calls_src_expr:
  (forall a, expr_nodes N a -> inline_calls_expr p f a -> src_expr V C a)
  /\ (forall al, exprlist_nodes N al -> inline_calls_exprlist p f al ->
                 src_exprlist V C al).
Proof.
  apply expr_exprlist_ind.
  all: try (intros; simpl in *; tauto).
- (* Evar *)
  intros x ty NODES INL. simpl in *. apply N_value; tauto.
- (* Ecall *)
  intros r1 IH1 rl IH2 ty NODES INL.
  rewrite inline_calls_expr_call in INL. destruct INL as [INL1 INL2].
  simpl in NODES. destruct NODES as (N0 & N1 & N2).
  change (callee_src V C r1 (exprlist_length rl) /\ src_exprlist V C rl).
  split; [ | auto ].
  unfold callee_src. destruct (callee_var r1) as [[x tyx] | ] eqn:CV.
  + destruct (callee_var_inv _ _ _ CV) as (ty0 & E). subst r1.
    simpl in N1. apply N_callee; tauto.
  + auto.
Qed.

Lemma body_src_expr:
  body_nodes N f -> inline_external_calls p f ->
  stmt_exprs (src_expr V C) (Csyntax.fn_body f).
Proof.
  unfold body_nodes, inline_external_calls. intros NODES INL.
  eapply stmt_exprs_impl2; [ | exact NODES | exact INL ].
  exact (proj1 inline_calls_src_expr).
Qed.

End SOURCE.

(** ** The variables of the body *)

(** [ref_node p f a]: the node [a] of the body of [f] is well typed and
  is no reference to a known function of the run-time library. *)

Definition ref_node (p: Csyntax.program) (f: Csyntax.function) (a: Csyntax.expr) : Prop :=
  typed_node p.(prog_comp_env) (global_types p)
             (Csyntax.fn_params f ++ Csyntax.fn_vars f) a
  /\ evar_not_runtime p f a.

(** [decl_type f x ty]: if [x] is a parameter or a local variable of
  [f], its declared type is [ty]. *)

Definition decl_type (f: Csyntax.function) (x: ident) (ty: type) : Prop :=
  forall ty', In (x, ty') (Csyntax.fn_params f ++ Csyntax.fn_vars f) -> ty = ty'.

(** What the statement asks of a variable [Evar x ty] of the
  translation of [f] in the image [p'] of the program: in the position
  of a value, and as the function expression of a call with [n]
  arguments. *)

Definition ref_value (p': Clight.program) (f: Csyntax.function)
                     (x: ident) (ty: type) : Prop :=
  decl_type f x ty /\ evar_value_ok p' (locals f) x.

Definition ref_callee (p': Clight.program) (f: Csyntax.function)
                      (x: ident) (ty: type) (n: nat) : Prop :=
  decl_type f x ty
  /\ forall al, length al = n -> evar_callee_ok p' (locals f) x ty al.

Lemma ref_value_callee:
  forall p' f x ty n, ref_value p' f x ty -> ref_callee p' f x ty n.
Proof.
  intros p' f x ty n [DT VO]. split; auto.
  intros al LEN NL. destruct (VO NL) as [GU NI]. split; auto.
  intros ef targs tres cc D INL. rewrite (NI _ _ _ _ D) in INL. discriminate.
Qed.

Section REFERENCES.

Variable p: Csyntax.program.
Variable p': Clight.program.
Hypothesis TP: transl_program p = OK p'.
Hypothesis EXT: SimplExprcomplete.externals_well_declared p.

Variable f: Csyntax.function.
Hypothesis NOREP: names_norepet f.

(** A use of a parameter or of a local variable has the type of the
  declaration. *)

Lemma ref_node_decl_type:
  forall x ty, ref_node p f (Csyntax.Evar x ty) -> decl_type f x ty.
Proof.
  intros x ty [TN RT] ty' IN.
  eapply evar_local_type; eauto.
  apply typed_node_evar; exact TN.
Qed.

(** Any other variable names a definition of the image, which is no
  known function of the run-time library. *)

Lemma ref_node_usable:
  forall x ty, ref_node p f (Csyntax.Evar x ty) -> ~ In x (locals f) ->
  Cshmgencomplete.global_usable p' x.
Proof.
  intros x ty [TN RT] NL. split.
- eapply transl_program_global_defined; eauto.
  unfold global_defined. left.
  eapply evar_global_defined; eauto. apply typed_node_evar; exact TN.
- intros KR. simpl in RT. destruct RT as [L | NR].
  + contradiction.
  + elim NR. eapply transl_program_known_runtime_inv; eauto.
Qed.

(** A variable in the position of a value. *)

Lemma ref_node_value:
  forall x ty, ref_node p f (Csyntax.Evar x ty) ->
  (~ In x (locals f) -> ~ is_inline_external p x) ->
  ref_value p' f x ty.
Proof.
  intros x ty RN NI. split.
- apply ref_node_decl_type; auto.
- intros NL. split.
  + eapply ref_node_usable; eauto.
  + intros ef targs tres cc D.
    destruct (ef_inline ef) eqn:INL; auto.
    elim (NI NL). exists ef, targs, tres, cc. split; auto.
    eapply transl_program_defmap_external_inv; eauto.
Qed.

(** The variable that a call names as its function.  An external
  function that the compiler inlines has a function type, which is not
  volatile. *)

Lemma ref_node_callee:
  forall x ty n, ref_node p f (Csyntax.Evar x ty) ->
  (~ In x (locals f) -> is_inline_external p x -> inline_external p x ty n) ->
  if type_is_volatile ty then ref_value p' f x ty else ref_callee p' f x ty n.
Proof.
  intros x ty n RN IE.
  destruct (type_is_volatile ty) eqn:VOL.
- apply ref_node_value; auto. intros NL II.
  destruct (IE NL II) as (ef & targs & tres & cc & D & INL & E & L).
  subst ty. simpl in VOL. discriminate.
- split.
  + apply ref_node_decl_type; auto.
  + intros al LEN NL. split.
    * eapply ref_node_usable; eauto.
    * intros ef targs tres cc D INL.
      assert (D': (prog_defmap p)!x = Some (Gfun (External ef targs tres cc)))
        by (eapply transl_program_defmap_external_inv; eauto).
      destruct (IE NL) as (ef1 & targs1 & tres1 & cc1 & D1 & INL1 & E & L).
      { exists ef, targs, tres, cc; auto. }
      rewrite D' in D1. inv D1.
      exists targs1, tres1, cc1.
      split. reflexivity.
      split. congruence.
      symmetry. eapply EXT. exact (in_prog_defmap p _ D').
Qed.

End REFERENCES.

(** * The statement *)

Theorem globals_statement_holds: globals_statement.
Proof.
  unfold globals_statement. intros p p' id f tf WF TP IN TF.
  destruct (transl_function_inv _ f tf TF) as (g & tbody & g' & i & TS & NIL & E).
  pose proof WF as (WT & WFF & EXT & HELP & PUB & INIT & CNT).
  pose proof (WFF id f IN) as WFf.
  assert (NOREP: names_norepet f) by exact (wf_names_norepet _ _ WFf).
  assert (NODES: body_nodes (ref_node p f) f).
  { apply body_nodes_and.
    eapply wf_program_typed_nodes; eauto.
    exact (wf_runtime_unreferenced _ _ WFf). }
  assert (SRC: stmt_exprs (src_expr (ref_value p' f) (ref_callee p' f)) (Csyntax.fn_body f)).
  { eapply body_src_expr.
    - intros x ty RN NI. eapply ref_node_value; eauto.
    - intros x ty n RN IE. eapply ref_node_callee; eauto.
    - exact NODES.
    - exact (wf_inline_external_calls _ _ WFf). }
  assert (EV: evars_stmt (ref_value p' f) (ref_callee p' f) tbody).
  { eapply transl_stmt_evars; eauto. intros; apply ref_value_callee; auto. }
  subst tf. unfold evar_types_agree, globals_ok. simpl. split.
- intros x ty ty' OCC INx.
  assert (DT: decl_type f x ty).
  { refine (evars_stmt_occurs (ref_value p' f) (ref_callee p' f) (decl_type f)
                               _ _ tbody x ty OCC EV).
    - intros x0 ty0 [A B]; exact A.
    - intros x0 ty0 n [A B]; exact A. }
  rewrite (DT ty' INx). reflexivity.
- refine (evars_stmt_globals (ref_value p' f) (ref_callee p' f) p' _ _ _ tbody EV).
  + intros x ty [A B]; exact B.
  + intros x ty n al [A B] LEN. apply B; auto.
Qed.
