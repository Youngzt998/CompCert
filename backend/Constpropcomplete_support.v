(** Completeness of the pass [Constprop]: shared definitions and lemmas.

  The pass rewrites an instruction according to the abstract state that
  [ValueAnalysis.analyze] gives for its node.  The image of a
  well-formed program is well formed because every abstract state of
  the analysis satisfies two invariants, which this file defines:
  - kinds: an abstract value is exact if [const_for_result] can turn
    it into a constant, and its kind is the result type of this
    constant; the value of a register is inexact or has the type of
    the register, and a content of an abstract memory block is inexact
    or has the type of its chunk;
  - identifiers: every identifier of an abstract pointer of the state
    satisfies a predicate [P], which is [global_usable p] in the final
    use.

  The file also holds what the proofs of the completeness of [Constprop]
  share:
  - the kind of the join of two values, of a loaded value, of the
    result of a builtin function and of the constant written for an
    exact value;
  - the two invariants for the operations on abstract environments
    ([AE.set], [AE.lub], [eforget], [einit_regs]) and on abstract
    memory blocks and memories (stores, joins, initial memories);
  - the reduction of the two invariants of [analyze] to the transfer
    function, through the lemma [fixpoint_invariant] of the solver;
  - the two invariants for the read-only memory [romem_for p];
  - facts on the rewriting: the fields and the code of the image of a
    function, the nodes that [successor] returns, the conditions and
    the operations that the strength reductions return, and the clause
    [Tailcallcomplete.wf_instr] for the image of an instruction.

  Three names are defined both in [Asmgencomplete] and in
  [Tailcallcomplete]: [wf_instr], [wf_function] and [wf_program].  The
  files of this proof write them with the name of their module. *)

Require Import Coqlib Maps Integers Floats Lattice Kildall.
Require Import AST Linking Values Builtins.
Require Compopts Machregs Conventions1.
Require Import Op Registers RTL RTLtyping.
Require Import Liveness ValueDomain ValueAOp ValueAnalysis.
Require Import ConstpropOp Constprop.
Require Import Completeness Asmgencomplete Tailcallcomplete.

(** * The two invariants *)

(** ** Kinds *)

(** The kind of an exact abstract value: the result type of the
  constant that [const_for_result] writes for it.  An inexact value has
  no kind. *)

Definition aval_kind (v: aval) : option typ :=
  match v with
  | I _ | IU _ => Some Tint
  | L _ => Some Tlong
  | F _ => Some Tfloat
  | FS _ => Some Tsingle
  | Ptr (Gl _ _) | Ptr (Stk _) => Some Tlong
  | _ => None
  end.

(** An abstract value has the type [ty] if it is inexact or its kind
  is [ty]. *)

Definition aval_has_type (v: aval) (ty: typ) : Prop :=
  match aval_kind v with Some ty' => ty' = ty | None => True end.

(** The value of every register has the type of the register. *)

Definition aenv_typed (env: regenv) (ae: aenv) : Prop :=
  forall r, aval_has_type (AE.get r ae) (env r).

(** Every content of a block has the type of its chunk. *)

Definition ablock_typed (ab: ablock) : Prop :=
  forall i chunk av,
  ZTree.get i ab.(ab_contents) = Some (ACval chunk av) ->
  aval_has_type av (type_of_chunk chunk).

Definition amem_typed (am: amem) : Prop :=
  ablock_typed am.(am_stack)
  /\ (forall id ab, am.(am_glob)!id = Some ab -> ablock_typed ab).

Definition romem_typed (rm: romem) : Prop :=
  forall id ab, rm!id = Some ab -> ablock_typed ab.

Definition va_typed (env: regenv) (x: VA.t) : Prop :=
  match x with
  | VA.Bot => True
  | VA.State ae am => aenv_typed env ae /\ amem_typed am
  end.

(** ** Identifiers *)

(** The identifier of an abstract pointer, if it has one, satisfies [P]. *)

Definition aptr_ids (P: ident -> Prop) (p: aptr) : Prop :=
  match p with Gl id _ | Glo id => P id | _ => True end.

Definition aval_ids (P: ident -> Prop) (v: aval) : Prop :=
  match v with
  | Uns p _ | Sgn p _ | Num p | Ptr p | Ifptr p => aptr_ids P p
  | _ => True
  end.

Definition aenv_ids (P: ident -> Prop) (ae: aenv) : Prop :=
  forall r, aval_ids P (AE.get r ae).

(** The identifiers of the contents and of the summary of a block. *)

Definition ablock_ids (P: ident -> Prop) (ab: ablock) : Prop :=
  (forall i chunk av,
     ZTree.get i ab.(ab_contents) = Some (ACval chunk av) -> aval_ids P av)
  /\ aptr_ids P ab.(ab_summary).

(** The identifiers that are keys of [am_glob] are not constrained:
  no function of the analysis turns a key into a value. *)

Definition amem_ids (P: ident -> Prop) (am: amem) : Prop :=
  ablock_ids P am.(am_stack)
  /\ (forall id ab, am.(am_glob)!id = Some ab -> ablock_ids P ab)
  /\ aptr_ids P am.(am_nonstack)
  /\ aptr_ids P am.(am_top).

Definition romem_ids (P: ident -> Prop) (rm: romem) : Prop :=
  forall id ab, rm!id = Some ab -> ablock_ids P ab.

Definition va_ids (P: ident -> Prop) (x: VA.t) : Prop :=
  match x with
  | VA.Bot => True
  | VA.State ae am => aenv_ids P ae /\ amem_ids P am
  end.

(** The identifiers that the instructions of a function name satisfy [P]. *)

Definition instr_globals_ok (P: ident -> Prop) (f: function) : Prop :=
  forall pc i, f.(fn_code)!pc = Some i ->
  forall id, In id (instr_globals i) -> P id.

(** * Tactics *)

(** Pointers have 64 bits. *)

Lemma ptr64_true: Archi.ptr64 = true.
Proof. exact (eq_refl true). Qed.

(** [khammer] proves a statement on kinds by cases: it destructs the
  innermost scrutinee of the goal (a [match] whose scrutinee is not
  itself a [match]), simplifies, and repeats.  [ihammer] does the same
  for a statement on identifiers. *)

Ltac kunfold :=
  try (unfold vlub_int, of_optbool, ntop2, ntop1, ntop, uns1, uns, sgn, provenance,
              poffset, padd, psub, plub, int_provenance, long_provenance, Vtop,
              aval_has_type, aval_kind in *).

Ltac khammer :=
  kunfold;
  repeat rewrite ptr64_true in *;
  repeat (match goal with
          | |- context [match ?x with _ => _ end] =>
               lazymatch x with
               | match _ with _ => _ end => fail
               | _ => destruct x eqn:?
               end
          end; simpl in *; kunfold; repeat rewrite ptr64_true in *); auto; try congruence.

Ltac iunfold :=
  try (unfold aval_ids, aptr_ids, vlub_int, of_optbool, ntop2, ntop1, ntop, uns1, uns, sgn,
              provenance, poffset, padd, psub, plub, int_provenance, long_provenance, Vtop in *).

Ltac ihammer :=
  iunfold;
  repeat rewrite ptr64_true in *;
  repeat (match goal with
          | |- context [match ?x with _ => _ end] =>
               lazymatch x with
               | match _ with _ => _ end => fail
               | _ => destruct x eqn:?
               end
          end; simpl in *; try subst; iunfold; repeat rewrite ptr64_true in *);
  auto; try tauto; try congruence.

(** * Kinds of abstract values *)

Lemma aval_has_type_inexact:
  forall v ty, aval_kind v = None -> aval_has_type v ty.
Proof.
  unfold aval_has_type; intros. rewrite H. auto.
Qed.

Lemma aval_has_type_exact:
  forall v ty ty', aval_has_type v ty -> aval_kind v = Some ty' -> ty' = ty.
Proof.
  unfold aval_has_type; intros. rewrite H0 in H. auto.
Qed.

Lemma aval_has_type_bot: forall ty, aval_has_type Vbot ty.
Proof. intros; exact Logic.I. Qed.

Lemma aval_has_type_top: forall ty, aval_has_type Vtop ty.
Proof. intros; exact Logic.I. Qed.

Lemma aval_has_type_ntop: forall ty, aval_has_type ntop ty.
Proof. intros; exact Logic.I. Qed.

Lemma aval_has_type_ifptr: forall p ty, aval_has_type (Ifptr p) ty.
Proof. intros; exact Logic.I. Qed.

(** [uns] and [sgn] give integers or inexact values. *)

Lemma uns_type: forall p n, aval_has_type (uns p n) Tint.
Proof. intros; khammer. Qed.

Lemma sgn_type: forall p n, aval_has_type (sgn p n) Tint.
Proof. intros; khammer. Qed.

(** The join keeps the type. *)

Lemma vlub_type:
  forall v w ty, aval_has_type v ty -> aval_has_type w ty -> aval_has_type (vlub v w) ty.
Proof.
  intros v w ty. destruct v; destruct w; simpl; intros; khammer.
Qed.

(** [vnormalize] gives a value of the type of the chunk, for the
  chunks of [wf_chunk]. *)

Lemma vnormalize_type_chunk:
  forall chunk v, wf_chunk chunk -> aval_has_type (vnormalize chunk v) (type_of_chunk chunk).
Proof.
  intros chunk v [A B]. destruct chunk; try congruence; destruct v; simpl; khammer.
Qed.

(** [vnormalize] of an inexact value is inexact, for every chunk. *)

Lemma vnormalize_inexact:
  forall chunk v, aval_kind v = None -> aval_kind (vnormalize chunk v) = None.
Proof.
  intros chunk v. destruct chunk; destruct v; simpl; khammer.
Qed.

(** The two results of [EF_vload] are inexact. *)

Lemma vload_inexact_strict:
  forall chunk v, aval_kind (vlub v (vnormalize chunk (Ifptr Glob))) = None.
Proof.
  intros. destruct chunk; destruct v; simpl; khammer.
Qed.

Lemma vload_inexact_lax:
  forall chunk, aval_kind (vnormalize chunk Vtop) = None.
Proof.
  intros. destruct chunk; simpl; khammer.
Qed.

(** [select] keeps the type of its arms. *)

Lemma add_undef_type:
  forall ty x, aval_has_type x ty -> aval_has_type (add_undef x) ty.
Proof. intros; unfold add_undef; destruct x; simpl in *; khammer. Qed.

Lemma vnormalize_type_type:
  forall ty x, aval_has_type x ty -> aval_has_type (vnormalize_type ty x) ty.
Proof.
  intros. unfold vnormalize_type, add_undef. destruct x; destruct ty; simpl in *; khammer.
Qed.

Lemma select_type:
  forall ab v w ty,
  aval_has_type v ty -> aval_has_type w ty ->
  aval_has_type (select ab v w ty) ty.
Proof.
  intros. unfold select. destruct ab; simpl.
- khammer.
- destruct b; apply vnormalize_type_type; auto.
- destruct b; apply add_undef_type; apply vnormalize_type_type; auto.
- apply add_undef_type; apply vnormalize_type_type; apply vlub_type; auto.
Qed.

(** The values of the parameters of a function are inexact. *)

Lemma of_xtype_inexact: forall t p, aval_kind (of_xtype t p) = None.
Proof. destruct t; reflexivity. Qed.

(** ** The constant written for an exact value *)

(** The constant has the kind of the value and no argument, is not
  [Omove] and satisfies [wf_operation]. *)

Lemma const_for_result_facts:
  forall a cop,
  const_for_result a = Some cop ->
  cop <> Omove
  /\ fst (type_of_operation cop) = nil
  /\ aval_kind a = Some (snd (type_of_operation cop))
  /\ wf_operation cop.
Proof.
  unfold const_for_result, Olea_ptr; intros; rewrite ptr64_true in *.
  destruct a; try discriminate;
  repeat match goal with
  | H: (if ?x then _ else _) = Some _ |- _ => destruct x eqn:?; try discriminate
  | H: match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate
  end; inv H; simpl; auto; repeat split; try congruence.
Qed.

(** The identifiers of the constant are identifiers of the value. *)

Lemma const_for_result_ids:
  forall P a cop,
  const_for_result a = Some cop -> aval_ids P a ->
  forall id, In id (globals_operation cop) -> P id.
Proof.
  unfold const_for_result, Olea_ptr; intros; rewrite ptr64_true in *.
  destruct a; try discriminate;
  repeat match goal with
  | H: (if ?x then _ else _) = Some _ |- _ => destruct x eqn:?; try discriminate
  | H: match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate
  end; inv H; simpl in *; intuition congruence.
Qed.

(** ** Builtin functions *)

(** No builtin function of the two tables has a result of type
  [Xany32] or [Xany64]. *)

Lemma lookup_builtin_in:
  forall (A: Type) (sig_of: A -> signature) name sg (l: list (string * A)) b,
  lookup_builtin sig_of name sg l = Some b -> In (name, b) l.
Proof.
  induction l as [ | [n b'] l IH]; simpl; intros.
- discriminate.
- destruct (string_dec name n && signature_eq sg (sig_of b')) eqn:E.
  + InvBooleans. inv H. subst. auto.
  + right. eauto.
Qed.

Lemma builtin_result_not_any:
  forall name sg bf,
  lookup_builtin_function name sg = Some bf ->
  sig_res sg <> Xany32 /\ sig_res sg <> Xany64.
Proof.
  intros name sg bf LK.
  generalize (lookup_builtin_function_sig _ _ _ LK). intros SG. subst sg.
  unfold lookup_builtin_function in LK.
  destruct (lookup_builtin standard_builtin_sig name (builtin_function_sig bf)
                           standard_builtin_table) as [bs|] eqn:E1.
- inv LK. apply lookup_builtin_in in E1. simpl in E1.
  repeat (destruct E1 as [E1 | E1]; [inv E1; simpl; split; congruence | ]). contradiction.
- destruct (lookup_builtin platform_builtin_sig name (builtin_function_sig bf)
                           platform_builtin_table) as [bp|] eqn:E2; try discriminate.
  inv LK. apply lookup_builtin_in in E2. simpl in E2.
  repeat (destruct E2 as [E2 | E2]; [inv E2; simpl; split; congruence | ]). contradiction.
Qed.

Lemma aval_of_val_kind:
  forall t v a,
  t <> Xany32 -> t <> Xany64 ->
  Val.has_rettype v t -> aval_of_val v = Some a ->
  aval_kind a = Some (proj_xtype t).
Proof.
  intros t v a N1 N2 RT AV. generalize ptr64_true; intros P64.
  destruct v; simpl in AV; inv AV; destruct t; simpl in RT; try contradiction; simpl; auto;
  try congruence; unfold Tptr; rewrite P64; auto.
Qed.

(** The value that [eval_static_builtin_function] returns is exact and
  has the result type of the signature of the builtin function. *)

Lemma eval_static_builtin_function_type:
  forall ae am rm name sg bf args a,
  lookup_builtin_function name sg = Some bf ->
  eval_static_builtin_function ae am rm bf args = Some a ->
  aval_kind a = Some (proj_sig_res sg).
Proof.
  intros. unfold eval_static_builtin_function in H0.
  destruct (builtin_function_sem bf (map val_of_aval (map (abuiltin_arg ae am rm) args)))
    as [v|] eqn:SEM; try discriminate.
  destruct (builtin_result_not_any _ _ _ H) as [N1 N2].
  generalize (lookup_builtin_function_sig _ _ _ H). intros SG.
  generalize (bs_well_typed _ (builtin_function_sem bf)
                            (map val_of_aval (map (abuiltin_arg ae am rm) args))).
  rewrite SEM. simpl. intros RT.
  rewrite SG in RT.
  unfold proj_sig_res. eapply aval_of_val_kind; eauto.
Qed.

(** This value holds no identifier. *)

Lemma eval_static_builtin_function_ids:
  forall P ae am rm bf args a,
  eval_static_builtin_function ae am rm bf args = Some a -> aval_ids P a.
Proof.
  intros. unfold eval_static_builtin_function in H.
  destruct (builtin_function_sem bf (map val_of_aval (map (abuiltin_arg ae am rm) args)))
    as [v|]; try discriminate.
  destruct v; simpl in H; inv H; exact Logic.I.
Qed.

(** The types of the signatures of [EF_vstore] and of [EF_vload]. *)

Lemma vstore_arg_type:
  forall chunk, proj_sig_args (ef_sig (EF_vstore chunk)) = Tptr :: type_of_chunk chunk :: nil.
Proof. destruct chunk; reflexivity. Qed.

Lemma vload_res_type:
  forall chunk, proj_sig_res (ef_sig (EF_vload chunk)) = type_of_chunk chunk.
Proof. destruct chunk; reflexivity. Qed.

(** ** Loads *)

(** A content read under a compatible chunk has the type of the chunk
  of the load. *)

Lemma chunk_compat_type:
  forall c c', chunk_compat c c' = true -> type_of_chunk c = type_of_chunk c'.
Proof. destruct c; destruct c'; simpl; intros; congruence. Qed.

(** For a chunk of [wf_chunk], a load has the type of the chunk, for
  every memory. *)

Lemma ablock_load_type:
  forall chunk ab i,
  wf_chunk chunk -> aval_has_type (ablock_load chunk ab i) (type_of_chunk chunk).
Proof.
  intros. unfold ablock_load. destruct (ZTree.get i (ab_contents ab)) as [[chunk' av]|].
  destruct (chunk_compat chunk chunk'); apply vnormalize_type_chunk; auto.
  apply vnormalize_type_chunk; auto.
Qed.

Lemma load_type:
  forall chunk rm am p,
  wf_chunk chunk -> aval_has_type (load chunk rm am p) (type_of_chunk chunk).
Proof.
  intros. unfold load, ablock_load_anywhere.
  destruct p; try (apply ablock_load_type; auto; fail);
  try (apply vnormalize_type_chunk; auto; fail).
- destruct (Compopts.va_strict tt); unfold aval_has_type, aval_kind; simpl; auto.
- destruct (rm!id) as [ab|]. apply ablock_load_type; auto.
  destruct ((am_glob am)!id) as [ab|]. apply ablock_load_type; auto.
  apply vnormalize_type_chunk; auto.
- destruct (rm!id) as [ab|]. apply vnormalize_type_chunk; auto.
  destruct ((am_glob am)!id) as [ab|]; apply vnormalize_type_chunk; auto.
Qed.

Lemma loadv_type:
  forall chunk rm am a,
  wf_chunk chunk -> aval_has_type (loadv chunk rm am a) (type_of_chunk chunk).
Proof.
  intros. unfold loadv. apply load_type; auto.
Qed.

(** Under [Many32] and [Many64], [vnormalize] keeps an exact value.  A
  load under one of these chunks from a block whose contents have the
  types of their chunks is inexact. *)

Lemma ablock_load_many_inexact:
  forall chunk ab i,
  (chunk = Many32 \/ chunk = Many64) ->
  ablock_typed ab ->
  aval_kind (ablock_load chunk ab i) = None.
Proof.
  intros chunk ab i C TY. unfold ablock_load.
  destruct (ZTree.get i (ab_contents ab)) as [[chunk' av]|] eqn:G.
- destruct (chunk_compat chunk chunk') eqn:CC.
  + assert (chunk' = chunk) by (destruct C; subst; destruct chunk'; simpl in CC; congruence).
    subst chunk'. specialize (TY _ _ _ G). apply vnormalize_inexact.
    destruct C; subst chunk; destruct av; simpl in TY |- *; auto; try discriminate;
    destruct p; simpl in TY |- *; auto; discriminate.
  + apply vnormalize_inexact. destruct C; subst; reflexivity.
- apply vnormalize_inexact. destruct C; subst; reflexivity.
Qed.

(** * Identifiers of abstract values *)

Lemma plub_ids: forall P p q, aptr_ids P p -> aptr_ids P q -> aptr_ids P (plub p q).
Proof. intros; destruct p; destruct q; ihammer. Qed.

Lemma vlub_ids: forall P v w, aval_ids P v -> aval_ids P w -> aval_ids P (vlub v w).
Proof. intros; destruct v; destruct w; simpl; ihammer. Qed.

Lemma vplub_ids: forall P v p, aval_ids P v -> aptr_ids P p -> aptr_ids P (vplub v p).
Proof. intros; destruct v; simpl in *; auto using plub_ids. Qed.

Lemma poffset_ids: forall P p, aptr_ids P p -> aptr_ids P (poffset p).
Proof. intros; destruct p; simpl in *; auto. Qed.

Lemma provenance_ids: forall P v, aval_ids P v -> aptr_ids P (provenance v).
Proof. intros; destruct v; simpl in *; auto using poffset_ids. Qed.

Lemma aptr_of_aval_ids: forall P v, aval_ids P v -> aptr_ids P (aptr_of_aval v).
Proof.
  intros; destruct v; simpl in *; auto;
  unfold int_provenance, long_provenance;
  repeat match goal with |- context [if ?x then _ else _] => destruct x end; simpl; auto.
Qed.

Lemma vnormalize_ids: forall P chunk v, aval_ids P v -> aval_ids P (vnormalize chunk v).
Proof.
  intros. destruct chunk; destruct v; simpl in *; ihammer.
Qed.

Lemma of_xtype_ids: forall P t p, aptr_ids P p -> aval_ids P (of_xtype t p).
Proof. intros; destruct t; simpl; auto. Qed.

(** * Abstract environments *)

(** The lemmas of this part read an environment after a write, after
  a join, after [eforget] and at the entry of a function, for a
  property [Q q v] of the value [v] of the register [q]. *)

Lemma AE_get_top: forall q, AE.get q AE.top = Vtop.
Proof. intros. apply AE.get_top. Qed.

Lemma AE_get_set:
  forall (Q: reg -> aval -> Prop) r v ae,
  (forall q, Q q Vbot) -> (forall q, Q q Vtop) -> Q r v ->
  (forall q, Q q (AE.get q ae)) ->
  forall q, Q q (AE.get q (AE.set r v ae)).
Proof.
  intros Q r v ae BOT TOP QV QA q. unfold AE.set, AE.get. destruct ae as [ | m].
- apply BOT.
- destruct (AVal.beq v AVal.bot). apply BOT.
  destruct (AVal.beq v AVal.top) eqn:T.
  + rewrite PTree.grspec. destruct (PTree.elt_eq q r). apply TOP.
    specialize (QA q). simpl in QA. exact QA.
  + rewrite PTree.gsspec. destruct (peq q r). subst q; exact QV.
    specialize (QA q). simpl in QA. exact QA.
Qed.

Lemma AE_get_lub:
  forall (Q: reg -> aval -> Prop) x y,
  (forall q v w, Q q v -> Q q w -> Q q (vlub v w)) -> (forall q, Q q Vtop) ->
  (forall q, Q q (AE.get q x)) -> (forall q, Q q (AE.get q y)) ->
  forall q, Q q (AE.get q (AE.lub x y)).
Proof.
  intros Q x y LUB TOP QX QY q.
  specialize (QX q); specialize (QY q).
  destruct x as [ | m]; destruct y as [ | n]; simpl in *; auto.
  generalize (AE.gcombine_top
      (fun a b => match a, b with Some u, Some v => AE.opt_lub u v | _, _ => None end)
      m n q (eq_refl _)).
  unfold AVal.eq. intros E. simpl in E. rewrite E.
  destruct (m!q) as [u|]; destruct (n!q) as [v|]; try (apply TOP).
  unfold AE.opt_lub. destruct (AVal.beq (AVal.lub u v) AVal.top).
  apply TOP. apply LUB; auto.
Qed.

Lemma AE_get_eforget:
  forall (Q: reg -> aval -> Prop) rl ae,
  (forall q, Q q Vbot) -> (forall q, Q q Vtop) ->
  (forall q, Q q (AE.get q ae)) ->
  forall q, Q q (AE.get q (eforget rl ae)).
Proof.
  induction rl as [ | r1 rl IH]; simpl; intros ae BOT TOP QA; auto.
  apply IH; auto. apply AE_get_set; auto.
Qed.

Lemma AE_get_einit_regs:
  forall (Q: reg -> aval -> Prop),
  (forall q, Q q Vbot) -> (forall q, Q q Vtop) ->
  (forall q, Q q (Ifptr Nonstack)) -> (forall q t, Q q (of_xtype t Nonstack)) ->
  forall rl tl q, Q q (AE.get q (einit_regs rl tl)).
Proof.
  intros Q BOT TOP NS OX. induction rl as [ | r1 rl IH]; intros tl q; simpl.
- apply TOP.
- destruct tl as [ | t1 tl].
  + apply AE_get_set; auto.
  + apply AE_get_set; auto;
    destruct (Conventions1.parameter_needs_normalization t1); auto.
Qed.

(** ** The kind invariant *)

Lemma aenv_typed_set:
  forall env r v ae,
  aenv_typed env ae -> aval_has_type v (env r) -> aenv_typed env (AE.set r v ae).
Proof.
  intros env r v ae TY V. red.
  apply (AE_get_set (fun q a => aval_has_type a (env q))); auto; intros; exact Logic.I.
Qed.

Lemma aenv_typed_lub:
  forall env x y, aenv_typed env x -> aenv_typed env y -> aenv_typed env (AE.lub x y).
Proof.
  intros env x y TX TY. red.
  apply (AE_get_lub (fun q a => aval_has_type a (env q))); auto.
- intros; apply vlub_type; auto.
- intros; exact Logic.I.
Qed.

Lemma aenv_typed_eforget:
  forall env rl ae, aenv_typed env ae -> aenv_typed env (eforget rl ae).
Proof.
  intros env rl ae TY. red.
  apply (AE_get_eforget (fun q a => aval_has_type a (env q))); auto; intros; exact Logic.I.
Qed.

Lemma aenv_typed_einit_regs:
  forall env rl tl, aenv_typed env (einit_regs rl tl).
Proof.
  intros env rl tl. red.
  apply (AE_get_einit_regs (fun q a => aval_has_type a (env q))); intros; try exact Logic.I.
  apply aval_has_type_inexact. apply of_xtype_inexact.
Qed.

Lemma aenv_typed_top: forall env, aenv_typed env AE.top.
Proof.
  intros env r. rewrite AE_get_top. exact Logic.I.
Qed.

(** ** The identifier invariant *)

Lemma aenv_ids_set:
  forall P r v ae,
  aenv_ids P ae -> aval_ids P v -> aenv_ids P (AE.set r v ae).
Proof.
  intros P r v ae A V. red.
  apply (AE_get_set (fun q a => aval_ids P a)); auto; intros; exact Logic.I.
Qed.

Lemma aenv_ids_lub:
  forall P x y, aenv_ids P x -> aenv_ids P y -> aenv_ids P (AE.lub x y).
Proof.
  intros P x y AX AY. red.
  apply (AE_get_lub (fun q a => aval_ids P a)); auto.
- intros; apply vlub_ids; auto.
- intros; exact Logic.I.
Qed.

Lemma aenv_ids_eforget:
  forall P rl ae, aenv_ids P ae -> aenv_ids P (eforget rl ae).
Proof.
  intros P rl ae A. red.
  apply (AE_get_eforget (fun q a => aval_ids P a)); auto; intros; exact Logic.I.
Qed.

Lemma aenv_ids_einit_regs:
  forall P rl tl, aenv_ids P (einit_regs rl tl).
Proof.
  intros P rl tl. red.
  apply (AE_get_einit_regs (fun q a => aval_ids P a)); intros; try exact Logic.I.
  apply of_xtype_ids. exact Logic.I.
Qed.

Lemma aenv_ids_top: forall P, aenv_ids P AE.top.
Proof.
  intros P r. rewrite AE_get_top. exact Logic.I.
Qed.

(** * Abstract memory blocks and memories *)

(** ** The kind invariant *)

Lemma ablock_init_typed: forall p, ablock_typed (ablock_init p).
Proof.
  intros p i chunk av G. simpl in G. rewrite ZTree.gempty in G. discriminate.
Qed.

Lemma ablock_store_typed:
  forall chunk ab i av,
  ablock_typed ab -> aval_has_type av (type_of_chunk chunk) ->
  ablock_typed (ablock_store chunk ab i av).
Proof.
  intros chunk ab i av TY V j chunk' av' G.
  destruct (ablock_store_contents _ _ _ _ _ _ _ G) as [(A & B & C) | (A & B)].
- subst. exact V.
- eapply TY; eauto.
Qed.

Lemma ablock_store_anywhere_typed:
  forall chunk ab av, ablock_typed (ablock_store_anywhere chunk ab av).
Proof.
  intros. apply ablock_init_typed.
Qed.

Lemma ablock_storebytes_typed:
  forall ab p ofs sz, ablock_typed ab -> ablock_typed (ablock_storebytes ab p ofs sz).
Proof.
  intros ab p ofs sz TY j chunk' av' G.
  destruct (ablock_storebytes_contents _ _ _ _ _ _ _ G) as [A B].
  eapply TY; eauto.
Qed.

Lemma ablock_storebytes_anywhere_typed:
  forall ab p, ablock_typed (ablock_storebytes_anywhere ab p).
Proof.
  intros. apply ablock_init_typed.
Qed.

Lemma blub_typed:
  forall x y, ablock_typed x -> ablock_typed y -> ablock_typed (blub x y).
Proof.
  intros x y TX TY i chunk av G. unfold blub in G; simpl in G.
  rewrite ZTree.gcombine in G by auto.
  destruct (ZTree.get i (ab_contents x)) as [[c1 v1]|] eqn:GX; simpl in G; try discriminate.
  destruct (ZTree.get i (ab_contents y)) as [[c2 v2]|] eqn:GY; simpl in G; try discriminate.
  destruct (chunk_eq c1 c2); inv G.
  apply vlub_type. eapply TX; eauto. eapply TY; eauto.
Qed.

Lemma minit_typed: forall p, amem_typed (minit p).
Proof.
  intros; split; simpl. apply ablock_init_typed.
  intros id ab G. rewrite PTree.gempty in G; discriminate.
Qed.

Lemma mfunction_entry_typed: amem_typed mfunction_entry.
Proof.
  split; simpl. apply ablock_init_typed.
  intros id ab G. rewrite PTree.gempty in G; discriminate.
Qed.

Lemma mlub_typed:
  forall x y, amem_typed x -> amem_typed y -> amem_typed (mlub x y).
Proof.
  intros x y [SX GX] [SY GY]. split; simpl.
- apply blub_typed; auto.
- intros id ab G. rewrite PTree.gcombine in G by auto.
  destruct ((am_glob x)!id) as [b1|] eqn:E1; simpl in G; try discriminate.
  destruct ((am_glob y)!id) as [b2|] eqn:E2; simpl in G; inv G.
  apply blub_typed; eauto.
Qed.

Lemma va_typed_lub:
  forall env x y, va_typed env x -> va_typed env y -> va_typed env (VA.lub x y).
Proof.
  intros env x y TX TY. destruct x as [ | ae1 am1]; destruct y as [ | ae2 am2]; simpl in *; auto.
  destruct TX; destruct TY. split. apply aenv_typed_lub; auto. apply mlub_typed; auto.
Qed.

(** ** The identifier invariant *)

Lemma ablock_init_ids: forall P p, aptr_ids P p -> ablock_ids P (ablock_init p).
Proof.
  intros P p A; split; simpl; auto.
  intros i chunk av G. rewrite ZTree.gempty in G. discriminate.
Qed.

Lemma ablock_store_ids:
  forall P chunk ab i av,
  ablock_ids P ab -> aval_ids P av -> ablock_ids P (ablock_store chunk ab i av).
Proof.
  intros P chunk ab i av [C S] V. split.
- intros j chunk' av' G.
  destruct (ablock_store_contents _ _ _ _ _ _ _ G) as [(A & B & D) | (A & B)].
  + subst. exact V.
  + eapply C; eauto.
- simpl. apply vplub_ids; auto.
Qed.

Lemma ablock_store_anywhere_ids:
  forall P chunk ab av,
  ablock_ids P ab -> aval_ids P av -> ablock_ids P (ablock_store_anywhere chunk ab av).
Proof.
  intros P chunk ab av [C S] V. apply ablock_init_ids. apply vplub_ids; auto.
Qed.

Lemma ablock_storebytes_ids:
  forall P ab p ofs sz,
  ablock_ids P ab -> aptr_ids P p -> ablock_ids P (ablock_storebytes ab p ofs sz).
Proof.
  intros P ab p ofs sz [C S] A. split.
- intros j chunk' av' G.
  destruct (ablock_storebytes_contents _ _ _ _ _ _ _ G) as [B D].
  eapply C; eauto.
- simpl. apply plub_ids; auto.
Qed.

Lemma ablock_storebytes_anywhere_ids:
  forall P ab p,
  ablock_ids P ab -> aptr_ids P p -> ablock_ids P (ablock_storebytes_anywhere ab p).
Proof.
  intros P ab p [C S] A. apply ablock_init_ids. apply plub_ids; auto.
Qed.

Lemma blub_ids:
  forall P x y, ablock_ids P x -> ablock_ids P y -> ablock_ids P (blub x y).
Proof.
  intros P x y [CX SX] [CY SY]. split.
- intros i chunk av G. unfold blub in G; simpl in G.
  rewrite ZTree.gcombine in G by auto.
  destruct (ZTree.get i (ab_contents x)) as [[c1 v1]|] eqn:GX; simpl in G; try discriminate.
  destruct (ZTree.get i (ab_contents y)) as [[c2 v2]|] eqn:GY; simpl in G; try discriminate.
  destruct (chunk_eq c1 c2); inv G.
  apply vlub_ids. eapply CX; eauto. eapply CY; eauto.
- simpl. apply plub_ids; auto.
Qed.

Lemma minit_ids: forall P p, aptr_ids P p -> amem_ids P (minit p).
Proof.
  intros P p A. split; [ | split; [ | split]]; simpl; auto.
- apply ablock_init_ids; auto.
- intros id ab G. rewrite PTree.gempty in G; discriminate.
Qed.

Lemma mfunction_entry_ids: forall P, amem_ids P mfunction_entry.
Proof.
  intros P. split; [ | split; [ | split]]; simpl; auto.
- apply ablock_init_ids. exact Logic.I.
- intros id ab G. rewrite PTree.gempty in G; discriminate.
Qed.

Lemma mlub_ids:
  forall P x y, amem_ids P x -> amem_ids P y -> amem_ids P (mlub x y).
Proof.
  intros P x y (SX & GX & NX & TX) (SY & GY & NY & TY).
  split; [ | split; [ | split]]; simpl.
- apply blub_ids; auto.
- intros id ab G. rewrite PTree.gcombine in G by auto.
  destruct ((am_glob x)!id) as [b1|] eqn:E1; simpl in G; try discriminate.
  destruct ((am_glob y)!id) as [b2|] eqn:E2; simpl in G; inv G.
  apply blub_ids; eauto.
- apply plub_ids; auto.
- apply plub_ids; auto.
Qed.

Lemma va_ids_lub:
  forall P x y, va_ids P x -> va_ids P y -> va_ids P (VA.lub x y).
Proof.
  intros P x y IX IY. destruct x as [ | ae1 am1]; destruct y as [ | ae2 am2]; simpl in *; auto.
  destruct IX; destruct IY. split. apply aenv_ids_lub; auto. apply mlub_ids; auto.
Qed.

(** * The solution of the analysis *)

(** A property of abstract states holds of every state of the
  solution of the analysis if it holds of the empty state, of the
  state at the entry of the function and of the state that [analyze]
  takes when the solver gives up, and if the join and the transfer
  function preserve it. *)

Lemma analyze_invariant:
  forall (Q: VA.t -> Prop) rm f,
  Q VA.Bot ->
  (forall x y, Q x -> Q y -> Q (VA.lub x y)) ->
  Q (VA.State (einit_regs (fn_params f) (sig_args (fn_sig f))) mfunction_entry) ->
  Q (VA.State AE.top mtop) ->
  (forall lu pc i x, (fn_code f)!pc = Some i -> Q x -> Q (transfer' f lu rm pc x)) ->
  forall pc, Q (analyze rm f)!!pc.
Proof.
  intros Q rm f BOT LUB ENTRY TOP TR pc. unfold analyze.
  destruct (DS.fixpoint (fn_code f) successors_instr
              (transfer' f (last_uses f) rm) (fn_entrypoint f)
              (VA.State (einit_regs (fn_params f) (sig_args (fn_sig f))) mfunction_entry))
    as [res | ] eqn:FIX.
- refine (DS.fixpoint_invariant _ _ _ _ _ Q BOT LUB _ ENTRY res pc FIX).
  intros pc' i x CODE QX. eapply TR; eauto.
- rewrite PMap.gi. exact TOP.
Qed.

(** The kind invariant holds of every state of the solution if the
  transfer function preserves it at every node of the function. *)

Lemma analyze_typed:
  forall rm f env,
  (forall pc i ae am,
     (fn_code f)!pc = Some i -> aenv_typed env ae -> amem_typed am ->
     va_typed env (transfer f rm pc ae am)) ->
  forall pc, va_typed env (analyze rm f)!!pc.
Proof.
  intros rm f env TR. apply analyze_invariant.
- exact Logic.I.
- apply va_typed_lub.
- split. apply aenv_typed_einit_regs. apply mfunction_entry_typed.
- split. apply aenv_typed_top. apply minit_typed.
- intros lu pc i x CODE TX. unfold transfer'.
  destruct x as [ | ae am]. exact Logic.I.
  destruct TX as [TE TM]. generalize (TR pc i ae am CODE TE TM).
  destruct (transfer f rm pc ae am) as [ | ae' am']. auto.
  intros [TE' TM']. split; auto.
  destruct (lu!pc); auto. apply aenv_typed_eforget; auto.
Qed.

(** The same, for the identifier invariant. *)

Lemma analyze_ids:
  forall (P: ident -> Prop) rm f,
  (forall pc i ae am,
     (fn_code f)!pc = Some i -> aenv_ids P ae -> amem_ids P am ->
     va_ids P (transfer f rm pc ae am)) ->
  forall pc, va_ids P (analyze rm f)!!pc.
Proof.
  intros P rm f TR. apply analyze_invariant.
- exact Logic.I.
- apply va_ids_lub.
- split. apply aenv_ids_einit_regs. apply mfunction_entry_ids.
- split. apply aenv_ids_top. apply minit_ids. exact Logic.I.
- intros lu pc i x CODE IX. unfold transfer'.
  destruct x as [ | ae am]. exact Logic.I.
  destruct IX as [IE IM]. generalize (TR pc i ae am CODE IE IM).
  destruct (transfer f rm pc ae am) as [ | ae' am']. auto.
  intros [IE' IM']. split; auto.
  destruct (lu!pc); auto. apply aenv_ids_eforget; auto.
Qed.

(** * The read-only memory *)

(** Every block of [romem_for p] is the block built from the
  initializer of a variable of [p]. *)

Lemma romem_for_prop:
  forall (Q: ablock -> Prop) (p: program),
  (forall id v, In (id, Gvar v) (prog_defs p) ->
     Q (store_init_data_list (ablock_init Pbot) 0 (gvar_init v))) ->
  forall id ab, (romem_for p)!id = Some ab -> Q ab.
Proof.
  intros Q p HQ. unfold romem_for.
  assert (REC: forall l rm,
            (forall id v, In (id, Gvar v) l ->
               Q (store_init_data_list (ablock_init Pbot) 0 (gvar_init v))) ->
            (forall id ab, rm!id = Some ab -> Q ab) ->
            forall id ab, (fold_left alloc_global l rm)!id = Some ab -> Q ab).
  { induction l as [ | [id1 g] l IH]; simpl; intros rm HL HR; auto.
    apply IH.
    - intros; eapply HL; eauto.
    - intros id ab. destruct g as [fd | v].
      + rewrite PTree.grspec. destruct (PTree.elt_eq id id1); try discriminate. apply HR.
      + destruct (gvar_readonly v && negb (gvar_volatile v)
                  && definitive_initializer (gvar_init v)).
        * rewrite PTree.gsspec. destruct (peq id id1); intros E.
          inv E. eapply HL; eauto.
          eapply HR; eauto.
        * rewrite PTree.grspec. destruct (PTree.elt_eq id id1); try discriminate. apply HR. }
  apply REC; auto. intros id ab E. rewrite PTree.gempty in E; discriminate.
Qed.

(** The contents of these blocks have the types of their chunks. *)

Lemma store_init_data_typed:
  forall ab p i, ablock_typed ab -> ablock_typed (store_init_data ab p i).
Proof.
  intros ab p i TY. destruct i; simpl; auto; apply ablock_store_typed; auto;
  try (unfold Mptr; rewrite ptr64_true);
  match goal with
  | |- context [Compopts.propagate_float_constants tt] =>
      destruct (Compopts.propagate_float_constants tt)
  | _ => idtac
  end; reflexivity.
Qed.

Lemma store_init_data_list_typed:
  forall il ab p, ablock_typed ab -> ablock_typed (store_init_data_list ab p il).
Proof.
  induction il as [ | i il IH]; simpl; intros; auto using store_init_data_typed.
Qed.

Lemma romem_for_typed: forall p, romem_typed (romem_for p).
Proof.
  intros p. red. apply romem_for_prop. intros.
  apply store_init_data_list_typed. apply ablock_init_typed.
Qed.

(** The identifiers of these blocks are those that the initializers
  name. *)

Lemma store_init_data_ids:
  forall P ab p i,
  ablock_ids P ab ->
  (forall symb ofs, i = Init_addrof symb ofs -> P symb) ->
  ablock_ids P (store_init_data ab p i).
Proof.
  intros P ab p i A S. destruct i; simpl; auto; apply ablock_store_ids; auto;
  match goal with
  | |- context [Compopts.propagate_float_constants tt] =>
      destruct (Compopts.propagate_float_constants tt)
  | _ => idtac
  end; try exact Logic.I.
  simpl. eapply S; eauto.
Qed.

Lemma store_init_data_list_ids:
  forall P il ab p,
  ablock_ids P ab ->
  (forall symb ofs, In (Init_addrof symb ofs) il -> P symb) ->
  ablock_ids P (store_init_data_list ab p il).
Proof.
  induction il as [ | i il IH]; simpl; intros ab p A S; auto.
  apply IH.
- apply store_init_data_ids; auto.
  intros symb ofs E. apply S with ofs. left; exact E.
- intros symb ofs IN. apply S with ofs. right; exact IN.
Qed.

Lemma romem_for_ids:
  forall (P: ident -> Prop) (p: program),
  (forall id v symb ofs,
     In (id, Gvar v) (prog_defs p) -> In (Init_addrof symb ofs) (gvar_init v) -> P symb) ->
  romem_ids P (romem_for p).
Proof.
  intros P p INIT. red. apply romem_for_prop. intros id v IN.
  apply store_init_data_list_ids. apply ablock_init_ids; exact Logic.I.
  intros; eapply INIT; eauto.
Qed.

(** * The rewriting *)

(** ** The image of a function *)

(** An instruction of the image of a function is the image of the
  instruction of the function at the same node. *)

Lemma transf_function_code:
  forall rm f pc i',
  (fn_code (transf_function rm f))!pc = Some i' ->
  exists i, (fn_code f)!pc = Some i /\ i' = transf_instr f (analyze rm f) rm pc i.
Proof.
  intros rm f pc i' H. simpl in H. rewrite PTree.gmap in H.
  destruct ((fn_code f)!pc) as [i | ]; simpl in H; inv H.
  exists i; auto.
Qed.

(** A node of a function is a node of its image. *)

Lemma transf_function_valid_successor:
  forall rm f s, valid_successor f s -> valid_successor (transf_function rm f) s.
Proof.
  intros rm f s [i A]. red. simpl. rewrite PTree.gmap. rewrite A. simpl. eauto.
Qed.

(** ** Successors *)

(** [successor] returns a node of the code of a well-typed function. *)

Lemma successor_rec_valid:
  forall f env n ae pc,
  wt_function f env -> valid_successor f pc -> valid_successor f (successor_rec n f ae pc).
Proof.
  induction n as [ | n IH]; simpl; intros ae pc WT VS; auto.
  destruct (fn_code f)!pc as [i|] eqn:C; auto.
  destruct i; auto.
- apply IH; auto. exploit (wt_instrs f env WT); eauto. intros WTI; inv WTI; auto.
- destruct (resolve_branch (eval_static_condition c (aregs ae l))) as [b|]; auto.
  apply IH; auto. exploit (wt_instrs f env WT); eauto. intros WTI; inv WTI. destruct b; auto.
Qed.

Lemma successor_valid:
  forall f env ae pc,
  wt_function f env -> valid_successor f pc -> valid_successor f (successor f ae pc).
Proof.
  intros. unfold successor. eapply successor_rec_valid; eauto.
Qed.

(** ** Strength reduction *)

(** [cond_strength_reduction] keeps [sel_condition_supported] and the
  typing of the condition. *)

Lemma cond_sr_supported:
  forall c args vl,
  sel_condition_supported c ->
  sel_condition_supported (fst (cond_strength_reduction c args vl)).
Proof.
  intros. unfold cond_strength_reduction.
  destruct (cond_strength_reduction_match c args vl); simpl; auto.
Qed.

Lemma cond_sr_typed:
  forall (env: regenv) c args vl,
  map env args = type_of_condition c ->
  map env (snd (cond_strength_reduction c args vl))
  = type_of_condition (fst (cond_strength_reduction c args vl)).
Proof.
  intros. unfold cond_strength_reduction.
  destruct (cond_strength_reduction_match c args vl); simpl in *; auto; inv H; auto.
Qed.

(** [op_strength_reduction] keeps [wf_operation]. *)

Lemma addr_sr_32_wf:
  forall addr args vl,
  wf_operation (Olea addr) ->
  wf_operation (Olea (fst (addr_strength_reduction_32 addr args vl))).
Proof.
  intros. unfold addr_strength_reduction_32. rewrite ptr64_true.
  unfold addr_strength_reduction_32_generic.
  destruct (addr_strength_reduction_32_generic_match addr args vl); simpl; auto.
Qed.

Ltac sr_helpers :=
  unfold make_cast8signed, make_cast8unsigned, make_cast16signed, make_cast16unsigned,
         make_addimm, make_mulimm, make_divimm, make_divuimm, make_moduimm,
         make_andimm, make_orimm, make_xorimm, make_shlimm, make_shrimm, make_shruimm,
         make_addlimm, make_mullimm, make_divlimm, make_divluimm, make_modluimm,
         make_andlimm, make_orlimm, make_xorlimm, make_shllimm, make_shrlimm, make_shrluimm,
         make_mulfimm, make_mulfsimm;
  repeat (match goal with
          | |- context [if ?x then _ else _] => destruct x
          | |- context [match ?x with _ => _ end] => destruct x
          end; simpl; auto).

Lemma op_sr_wf:
  forall op args vl,
  wf_operation op -> wf_operation (fst (op_strength_reduction op args vl)).
Proof.
  intros op args vl WF. unfold op_strength_reduction.
  destruct (op_strength_reduction_match op args vl); simpl in *; auto.
  all: try (sr_helpers; fail).
  (* Olea *)
  all: try (match goal with |- context [addr_strength_reduction_32 ?a ?l ?v] =>
         generalize (addr_sr_32_wf a l v WF);
         destruct (addr_strength_reduction_32 a l v); simpl; auto end; fail).
  (* Oleal *)
  all: try (match goal with |- context [addr_strength_reduction_64 ?a ?l ?v] =>
         destruct (addr_strength_reduction_64 a l v); simpl; auto end; fail).
  (* Ocmp *)
  all: try (unfold make_cmp;
         match goal with |- context [make_cmp_match ?c ?l ?v] =>
           destruct (make_cmp_match c l v) end;
         unfold make_cmp_imm_eq, make_cmp_imm_ne, make_cmp_base;
         repeat (match goal with |- context [if ?x then _ else _] => destruct x end; simpl; auto);
         match goal with |- context [cond_strength_reduction ?c ?l ?v] =>
           destruct (cond_strength_reduction c l v) end; simpl; auto; fail).
  (* Osel *)
  all: try (unfold make_select;
         match goal with |- context [resolve_branch ?x] =>
           destruct (resolve_branch x) end; simpl; auto;
         match goal with |- context [cond_strength_reduction ?c ?l ?v] =>
           generalize (cond_sr_supported c l v);
           destruct (cond_strength_reduction c l v) end; simpl;
         destruct WF as [A B]; intros H; split; auto; fail).
Qed.

(** ** The clause on the instructions *)

(** The image of a well-formed instruction is well formed: a constant
  and the result of a strength reduction satisfy [wf_operation], a
  load and a store keep their chunk, and a builtin keeps its result. *)

Lemma transf_instr_wf:
  forall f an rm pc i,
  Tailcallcomplete.wf_instr i -> Tailcallcomplete.wf_instr (transf_instr f an rm pc i).
Proof.
  intros f an rm pc i WF. unfold transf_instr.
  destruct (an!!pc) as [ | ae am]; auto.
  destruct i; auto.
- (* Iop *)
  simpl in WF.
  destruct (const_for_result (eval_static_operation o (aregs ae l))) as [cop | ] eqn:C.
  + simpl. eapply const_for_result_facts; eauto.
  + generalize (op_sr_wf o l (aregs ae l) WF).
    destruct (op_strength_reduction o l (aregs ae l)) as [op' args']. simpl; auto.
- (* Iload *)
  simpl in WF.
  destruct (const_for_result
              (loadv m rm am (eval_static_addressing a (aregs ae l)))) as [cop | ] eqn:C.
  + simpl. eapply const_for_result_facts; eauto.
  + destruct (addr_strength_reduction a l (aregs ae l)) as [addr' args']. simpl; auto.
- (* Istore *)
  simpl in WF.
  destruct (addr_strength_reduction a l (aregs ae l)) as [addr' args']. simpl; auto.
- (* Ibuiltin *)
  assert (DFL: Tailcallcomplete.wf_instr (Ibuiltin e (builtin_strength_reduction ae e l) b n)).
  { destruct b; simpl in *; auto. }
  destruct e; auto. destruct b; auto.
  destruct (lookup_builtin_function name sg) as [bf | ]; auto.
  destruct (eval_static_builtin_function ae am rm bf l) as [a | ]; auto.
  destruct (const_for_result a) as [cop | ] eqn:C; auto.
  simpl. eapply const_for_result_facts; eauto.
- (* Icond *)
  destruct (resolve_branch (eval_static_condition c (aregs ae l))) as [b | ].
  + destruct b; exact Logic.I.
  + destruct (cond_strength_reduction c l (aregs ae l)) as [cond' args']. exact Logic.I.
- (* Ijumptable *)
  destruct (areg ae r); auto.
  destruct (list_nth_z l (Int.unsigned n)); auto.
Qed.

(** ** Calls *)

(** An identifier that is usable is usable as the function of a call
  of any signature. *)

Lemma global_usable_call_usable:
  forall (p: program) id sg, global_usable p id -> call_usable p id sg.
Proof.
  intros p id sg [D NK]. split; auto.
  intros name sg' bf E L. elim NK. exists name, sg', bf; auto.
Qed.
