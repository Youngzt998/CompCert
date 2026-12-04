(** Completeness of the pass [Deadcode]: the typing invariant of the
  neededness analysis.

  In a function that a typing environment [env] types, every register
  to which the result of [Deadcode.analyze] gives a need of the form
  [I m] has the type [Tint] ([analyze_respects_type]).  The pass
  replaces an operation or a load whose result has such a need by the
  operation [Ointconst Int.zero], whose typing rule asks that the
  result register has the type [Tint].

  The result of the analysis is a result of the solver or, when the
  solver returns none, the result [Deadcode.na_all f]:
  - the invariant holds of the least element of the lattice and is
    preserved by the least upper bound and by the transfer function of
    a well-typed function ([transfer_respects_type]), so that the
    theorem [fixpoint_invariant] of the solver gives it for a result
    of the solver;
  - no register has a need of the form [I m] in [Deadcode.na_all f]
    ([Deadcodeproof.ne_all_no_int]).

  The transfer function gives the need [All] to the arguments of an
  instruction, except to the arguments of an operation or of a
  condition and to the value that a store or a volatile store writes.
  The need of such an argument has the form [I m] for an argument of
  type [Tint] alone ([needs_of_operation_typed],
  [needs_of_condition_typed], [store_argument_type],
  [store_argument_xtype]).  For an operation, this holds when the need
  of the result has the form [I m] for a result of type [Tint] alone,
  which is the invariant at the result register. *)

From Coq Require Import FunInd.
Require Import Coqlib Maps Integers Lattice AST Builtins.
Require Import Op Registers RTL RTLtyping.
Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.
Require Import Deadcode Deadcodeproof.
Require Import Deadcodecomplete_support.

(** * The least upper bound of two needs *)

(** If the least upper bound of two needs has the form [I m], one of
  them has this form. *)

Lemma nlub_int:
  forall x y m, nlub x y = I m -> (exists m1, x = I m1) \/ (exists m2, y = I m2).
Proof.
  intros x y m LUB. destruct x, y; simpl in LUB; try discriminate; eauto.
Qed.

(** The need of a register in the least upper bound of two
  environments is the least upper bound of its two needs. *)

Lemma nreg_lub:
  forall x y r, nreg (NE.lub x y) r = nlub (nreg x r) (nreg y r).
Proof.
  intros x y r. unfold nreg, NE.lub.
  match goal with
  | [ |- NE.get r (NE.combine ?F x y) = _ ] =>
      assert (E := NE.gcombine_bot F x y r (eq_refl _))
  end.
  unfold NVal.eq in E. rewrite E. unfold NE.get.
  destruct (x!r) as [u | ]; destruct (y!r) as [v | ]; auto.
  destruct u; auto.
Qed.

(** * Environments of needs that respect the types *)

(** The functions that the transfer function applies to an environment
  of needs preserve the invariant, under a condition on the need that
  they add. *)

Section NEEDS.

Variable env: regenv.

Lemma need_respects_type_bot:
  need_respects_type env NE.bot.
Proof.
  intros r m N. unfold nreg in N. rewrite NE.get_bot in N. discriminate.
Qed.

Lemma need_respects_type_lub:
  forall x y,
  need_respects_type env x -> need_respects_type env y ->
  need_respects_type env (NE.lub x y).
Proof.
  intros x y TX TY r m N. rewrite nreg_lub in N.
  destruct (nlub_int _ _ _ N) as [[m1 E] | [m2 E]]; eauto.
Qed.

Lemma need_respects_type_set:
  forall r nv ne,
  need_respects_type env ne ->
  (forall m, nv = I m -> env r = Tint) ->
  need_respects_type env (NE.set r nv ne).
Proof.
  intros r nv ne T NV r' m N. unfold nreg in N.
  rewrite NE.gsspec in N. destruct (peq r' r); subst; eauto.
Qed.

Lemma kill_respects_type:
  forall r ne, need_respects_type env ne -> need_respects_type env (kill r ne).
Proof.
  intros r ne T. apply need_respects_type_set; auto. intros; discriminate.
Qed.

Lemma add_need_all_respects_type:
  forall r ne, need_respects_type env ne -> need_respects_type env (add_need_all r ne).
Proof.
  intros r ne T. apply need_respects_type_set; auto. intros; discriminate.
Qed.

Lemma add_needs_all_respects_type:
  forall rl ne, need_respects_type env ne -> need_respects_type env (add_needs_all rl ne).
Proof.
  induction rl as [ | r rl IH]; simpl; intros ne T.
- exact T.
- apply add_need_all_respects_type. apply IH; exact T.
Qed.

Lemma add_need_respects_type:
  forall r nv ne,
  need_respects_type env ne ->
  (forall m, nv = I m -> env r = Tint) ->
  need_respects_type env (add_need r nv ne).
Proof.
  intros r nv ne T NV. apply need_respects_type_set; auto.
  intros m LUB. destruct (nlub_int _ _ _ LUB) as [[m1 E] | [m2 E]]; eauto.
Qed.

Lemma add_ros_need_all_respects_type:
  forall ros ne,
  need_respects_type env ne -> need_respects_type env (add_ros_need_all ros ne).
Proof.
  intros ros ne T. destruct ros; simpl; auto using add_need_all_respects_type.
Qed.

Lemma add_opt_need_all_respects_type:
  forall o ne,
  need_respects_type env ne -> need_respects_type env (add_opt_need_all o ne).
Proof.
  intros o ne T. destruct o; simpl; auto using add_need_all_respects_type.
Qed.

Lemma kill_builtin_res_respects_type:
  forall res ne,
  need_respects_type env ne -> need_respects_type env (kill_builtin_res res ne).
Proof.
  intros res ne T. destruct res; simpl; auto using kill_respects_type.
Qed.

End NEEDS.

(** * The needs of the arguments of an instruction *)

(** [needs_typed nvl tyl]: in the list [nvl] of the needs of the
  arguments of an instruction, a need of the form [I m] is at the
  position of an argument of type [Tint] in the list [tyl] of the
  types of these arguments.  [add_needs] gives the need [All] to the
  arguments in excess of the needs and ignores the needs in excess of
  the arguments, so the two lists may have different lengths. *)

Inductive needs_typed: list nval -> list typ -> Prop :=
  | needs_typed_nil: forall tyl,
      needs_typed nil tyl
  | needs_typed_excess: forall nvl,
      needs_typed nvl nil
  | needs_typed_cons: forall nv nvl ty tyl,
      (forall m, nv = I m -> ty = Tint) -> needs_typed nvl tyl ->
      needs_typed (nv :: nvl) (ty :: tyl).

Lemma add_needs_respects_type:
  forall env rl nvl ne,
  need_respects_type env ne -> needs_typed nvl (map env rl) ->
  need_respects_type env (add_needs rl nvl ne).
Proof.
  induction rl as [ | r rl IH]; intros nvl ne T NT; simpl.
- exact T.
- destruct nvl as [ | nv nvl].
  + apply (add_needs_all_respects_type env (r :: rl)). exact T.
  + inv NT. apply add_need_respects_type; auto.
Qed.

(** The needs of the arguments of a condition. *)

Lemma needs_of_condition_typed:
  forall c, needs_typed (needs_of_condition c) (type_of_condition c).
Proof.
  intros c. destruct c; simpl; try (apply needs_typed_nil);
  unfold op1; (apply needs_typed_cons; [ intros; reflexivity | apply needs_typed_nil ]).
Qed.

(** The needs of the arguments of an operation whose result has the
  need [nv], when [nv] has the form [I m] for a result of type [Tint]
  alone.  The tactic [need_int] proves that the need of one argument
  has the form [I m] for an argument of type [Tint] alone: the
  argument has the type [Tint], or the argument has the type of the
  result and the need of the result, or the form of the need of the
  argument follows from the form of [nv]. *)

Ltac need_int RES :=
  let m := fresh "m" in
  let EQ := fresh "EQ" in
  intros m EQ;
  first
  [ reflexivity
  | exact (RES m EQ)
  | match goal with
    | [ nv: nval |- _ ] =>
        destruct nv; simpl in EQ; try discriminate EQ;
        (exploit RES; [ reflexivity | intros; discriminate ])
    end ].

Lemma needs_of_operation_typed:
  forall op nv,
  (forall m, nv = I m -> snd (type_of_operation op) = Tint) ->
  needs_typed (needs_of_operation op nv) (fst (type_of_operation op)).
Proof.
  intros op nv RES.
  destruct op; simpl in *;
  try (match goal with [ a: addressing |- _ ] => destruct a; simpl end);
  unfold op1, op2;
  repeat (first [ apply needs_of_condition_typed
                | apply needs_typed_nil
                | apply needs_typed_excess
                | apply needs_typed_cons; [ need_int RES | ] ]).
Qed.

(** The need of the value that a store writes. *)

Lemma store_argument_type:
  forall chunk m, store_argument chunk = I m -> type_of_chunk chunk = Tint.
Proof.
  intros chunk m SA. destruct chunk; simpl in SA; try discriminate; reflexivity.
Qed.

Lemma store_argument_xtype:
  forall chunk m, store_argument chunk = I m -> proj_xtype (xtype_of_chunk chunk) = Tint.
Proof.
  intros chunk m SA. destruct chunk; simpl in SA; try discriminate; reflexivity.
Qed.

(** * Builtins *)

Section BUILTINS.

Variable env: regenv.

(** [transfer_builtin_arg nv na a] gives the need [nv] to the argument
  [a] of a builtin when [a] is a register, and the need [All] to the
  registers that [a] contains otherwise. *)

Lemma transfer_builtin_arg_respects_type:
  forall a nv na,
  need_respects_type env (fst na) ->
  (forall m, nv = I m -> type_of_builtin_arg env a = Tint) ->
  need_respects_type env (fst (transfer_builtin_arg nv na a)).
Proof.
  induction a as [ x | n | n | n | n | chunk ofs | ofs | chunk id ofs | id ofs
                 | hi IHhi lo IHlo | a1 IHa1 a2 IHa2 ];
  intros nv [ne nm] T NV; simpl in *; auto.
- (* BA *)
  apply add_need_respects_type; auto.
- (* BA_splitlong *)
  apply IHlo. apply IHhi. exact T. intros; discriminate. intros; discriminate.
- (* BA_addptr *)
  apply IHa2. apply IHa1. exact T. intros; discriminate. intros; discriminate.
Qed.

Lemma transfer_builtin_args_respects_type:
  forall al na,
  need_respects_type env (fst na) ->
  need_respects_type env (fst (transfer_builtin_args na al)).
Proof.
  unfold transfer_builtin_args. induction al as [ | a al IH]; simpl; intros na T.
- exact T.
- apply IH. apply transfer_builtin_arg_respects_type. exact T. intros; discriminate.
Qed.

(** The transfer function of a builtin gives a need other than [All]
  to one argument: the second argument of a volatile store, which
  receives [store_argument chunk]. *)

Lemma transfer_builtin_respects_type:
  forall app ef args res ne nm,
  need_respects_type env ne ->
  (forall chunk a1 a2 m,
     ef = EF_vstore chunk -> args = a1 :: a2 :: nil ->
     store_argument chunk = I m -> type_of_builtin_arg env a2 = Tint) ->
  need_respects_type env (fst (transfer_builtin app ef args res ne nm)).
Proof.
  intros app ef args res ne nm T VSTORE.
  assert (KILL: forall nm': nmem,
                need_respects_type env (fst (kill_builtin_res res ne, nm'))).
  { intros nm'. simpl. apply kill_builtin_res_respects_type. exact T. }
  assert (SAME: forall nm': nmem, need_respects_type env (fst (ne, nm'))).
  { intros nm'. exact T. }
  functional induction (transfer_builtin app ef args res ne nm);
  auto using transfer_builtin_args_respects_type.
- (* EF_vload *)
  apply transfer_builtin_arg_respects_type; auto. intros; discriminate.
- (* EF_vstore *)
  apply transfer_builtin_arg_respects_type.
  + apply transfer_builtin_arg_respects_type; auto.
    intros m SA. eapply VSTORE; eauto.
  + intros; discriminate.
Qed.

End BUILTINS.

(** * The transfer function *)

(** In a volatile store that is well typed, the second argument has
  the type of the chunk. *)

Lemma wt_vstore_argument:
  forall f env chunk a1 a2 res s,
  wt_instr f env (Ibuiltin (EF_vstore chunk) (a1 :: a2 :: nil) res s) ->
  type_of_builtin_arg env a2 = proj_xtype (xtype_of_chunk chunk).
Proof.
  intros f env chunk a1 a2 res s WTI. inv WTI.
  match goal with
  | [ H: map (type_of_builtin_arg env) (a1 :: a2 :: nil) = _ |- _ ] =>
      simpl in H; inv H; auto
  end.
Qed.

(** The transfer function of a well-typed function preserves the
  invariant. *)

Lemma transfer_respects_type:
  forall f env dm approx pc na,
  wt_function f env ->
  need_respects_type env (fst na) ->
  need_respects_type env (fst (transfer f dm approx pc na)).
Proof.
  intros f env dm approx pc [ne nm] WT T. simpl in T. unfold transfer.
  destruct ((fn_code f)!pc) as [i | ] eqn:CODE.
  2: { simpl. apply need_respects_type_bot. }
  assert (WTI: wt_instr f env i) by (exact (wt_instrs _ _ WT pc i CODE)).
  destruct i as [s | op args res s | chunk addr args dst s | chunk addr args src s
                | sg ros args res s | sg ros args | ef args res s
                | cond args s1 s2 | arg tbl | optarg]; simpl.
- (* Inop *)
  exact T.
- (* Iop *)
  destruct (is_dead (nreg ne res)). exact T.
  destruct (is_int_zero (nreg ne res)); simpl. apply kill_respects_type; exact T.
  apply add_needs_respects_type. apply kill_respects_type; exact T.
  inv WTI.
  + (* a move *)
    simpl. unfold op1. apply needs_typed_cons; [ | apply needs_typed_nil ].
    intros m N.
    match goal with [ H: env res = env _ |- _ ] => rewrite <- H end.
    apply T with m; exact N.
  + (* another operation *)
    match goal with [ H: map env args = _ |- _ ] => rewrite H end.
    apply needs_of_operation_typed.
    intros m N.
    match goal with [ H: env res = _ |- _ ] => rewrite <- H end.
    apply T with m; exact N.
- (* Iload *)
  destruct (is_dead (nreg ne dst)). exact T.
  destruct (is_int_zero (nreg ne dst)); simpl. apply kill_respects_type; exact T.
  apply add_needs_all_respects_type. apply kill_respects_type; exact T.
- (* Istore *)
  destruct (nmem_contains _ _ _); simpl.
  2: exact T.
  apply add_needs_all_respects_type. apply add_need_respects_type. exact T.
  intros m SA. inv WTI.
  match goal with [ H: env src = _ |- _ ] => rewrite H end.
  apply store_argument_type with m; exact SA.
- (* Icall *)
  destruct (is_known_runtime_function dm ros).
  + destruct (is_dead (nreg ne res)). exact T.
    simpl. apply add_needs_all_respects_type. apply add_ros_need_all_respects_type.
    apply kill_respects_type; exact T.
  + simpl. apply add_needs_all_respects_type. apply add_ros_need_all_respects_type.
    apply kill_respects_type; exact T.
- (* Itailcall *)
  apply add_needs_all_respects_type. apply add_ros_need_all_respects_type.
  apply need_respects_type_bot.
- (* Ibuiltin *)
  apply transfer_builtin_respects_type. exact T.
  intros chunk a1 a2 m EF ARGS SA. subst ef args.
  rewrite (wt_vstore_argument _ _ _ _ _ _ _ WTI).
  apply store_argument_xtype with m; exact SA.
- (* Icond *)
  destruct (peq s1 s2). exact T.
  simpl. apply add_needs_respects_type. exact T.
  inv WTI.
  match goal with [ H: map env args = _ |- _ ] => rewrite H end.
  apply needs_of_condition_typed.
- (* Ijumptable *)
  apply add_need_all_respects_type; exact T.
- (* Ireturn *)
  apply add_opt_need_all_respects_type; exact T.
Qed.

(** * The analysis *)

(** The typing invariant of the analysis. *)

Theorem analyze_respects_type:
  forall f env dm approx pc,
  wt_function f env ->
  need_respects_type env (fst (analyze f dm approx)!!pc).
Proof.
  intros f env dm approx pc WT. unfold analyze.
  destruct (DS.fixpoint (fn_code f) successors_instr (transfer f dm approx))
    as [an | ] eqn:FIX.
- (* a result of the solver *)
  apply (DS.fixpoint_invariant _ (fn_code f) successors_instr (transfer f dm approx)
           (fun na => need_respects_type env (fst na))); auto.
  + simpl. apply need_respects_type_bot.
  + intros x y TX TY. simpl. apply need_respects_type_lub; auto.
  + intros pc' x TX. apply transfer_respects_type; auto.
- (* the result [na_all f] *)
  rewrite PMap.gi. intros r m N. elim (ne_all_no_int f r m). exact N.
Qed.
