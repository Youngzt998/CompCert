(** The pass [Selection]: the address forms in the arguments of the
  builtins that it builds have valid displacements.

  Three forms of an argument of a builtin denote an address with a
  constant displacement: the sum of an argument and of an integer
  constant ([BA_addptr]), the address of a symbol at an offset
  ([BA_addrglobal]) and the address at an offset in the stack block
  ([BA_addrstack]).  They are the address forms.  Each one stands for
  an addressing mode of [Op] with this displacement
  ([addressing_of_builtin_arg]).  [displacement_ok a] is the property
  that every address form in the argument [a], at any depth, has an
  addressing mode that [Op.addressing_valid] accepts.

  The file proves the property of the results of
  [SelectOp.builtin_arg_addr], of [SelectOp.builtin_arg] and of
  [Selection.sel_builtin_arg], for all their arguments.  Theorem
  [sel_program_displacement] covers a whole program: every argument
  of every [Sbuiltin] statement in the body of every internal function
  of a program that [Selection.sel_program] returns has the property.
  The pass calls four functions that are declared without a
  definition: [Selection.compile_switch],
  [Selection.if_conversion_heuristic],
  [SelectOp.symbol_is_relocatable] and [Compopts.optim_for_size].  No
  theorem has a hypothesis on them, so the theorems hold for every
  answer of these functions.

  The property is there for the expansion of builtins.  For a volatile
  access and for a block copy of at most 32 bytes, the expansion
  writes the constant of an address form as the displacement of a
  memory operand.  It applies no test to this constant.  [Asmgen]
  tests such a displacement in its translation of the operation
  [Oleal addr]: the displacement of [addr] stays in the memory operand
  if [Op.addressing_valid] accepts [addr], and goes into a separate
  addition otherwise (lemmas [valid_addressing_not_split] and
  [invalid_addressing_split]).

  The theorems are about the programs of CminorSel that [Selection]
  returns. *)

Require Import Coqlib Maps Errors AST Integers Builtins.
Require Cminor.
Require Import Op CminorSel Cminortyping.
Require Import SelectOp SplitLong Selection.
Require Import Asmgen.
Require Import Completeness_transform.

(** * The property *)

(** The addressing mode that an address form stands for.  The
  constant of a sum is read as a signed integer. *)

Definition addressing_of_builtin_arg
    (a: AST.builtin_arg expr) : option Op.addressing :=
  match a with
  | BA_addptr _ (BA_int n) => Some (Aindexed (Int.signed n))
  | BA_addptr _ (BA_long n) => Some (Aindexed (Int64.signed n))
  | BA_addrglobal id ofs => Some (Aglobal id ofs)
  | BA_addrstack ofs => Some (Ainstack ofs)
  | _ => None
  end.

(** [displacement_ok a]: the addressing mode of every address form in
  [a], at any depth, is valid. *)

Fixpoint displacement_ok (a: AST.builtin_arg expr) : Prop :=
  match addressing_of_builtin_arg a with
  | Some addr => addressing_valid addr = true
  | None => True
  end
  /\ match a with
     | BA_splitlong a1 a2 | BA_addptr a1 a2 =>
         displacement_ok a1 /\ displacement_ok a2
     | _ => True
     end.

(** [builtins_displacement_ok s]: [displacement_ok] holds of every
  argument of every [Sbuiltin] statement in [s]. *)

Fixpoint builtins_displacement_ok (s: stmt) : Prop :=
  match s with
  | Sbuiltin _ _ al => Forall displacement_ok al
  | Sseq s1 s2 | Sifthenelse _ s1 s2 =>
      builtins_displacement_ok s1 /\ builtins_displacement_ok s2
  | Sloop s1 | Sblock s1 | Slabel _ s1 => builtins_displacement_ok s1
  | _ => True
  end.

(** * The arguments that [SelectOp] builds *)

(** An argument that is an expression holds no address form. *)

Remark displacement_ok_BA:
  forall e, displacement_ok (BA e).
Proof.
  intros; simpl; auto.
Qed.

(** A displacement that [Op.offset_in_range] accepts is the signed
  value of its 64-bit representation. *)

Remark offset_in_range_signed_repr:
  forall n, offset_in_range n = true -> Int64.signed (Int64.repr n) = n.
Proof.
  unfold offset_in_range; intros. InvBooleans.
  apply Int64.signed_repr.
  assert (Int64.min_signed <= Int.min_signed) by (compute; congruence).
  assert (Int.max_signed <= Int64.max_signed) by (compute; congruence).
  lia.
Qed.

Theorem builtin_arg_addr_displacement:
  forall addr el, displacement_ok (builtin_arg_addr addr el).
Proof.
  intros. unfold builtin_arg_addr.
  destruct (addressing_valid addr) eqn:V; cbn [negb];
  [ | apply displacement_ok_BA ].
  destruct (builtin_arg_addr_match addr el).
- (* Aindexed *)
  change (displacement_ok (BA_addptr (BA e1) (BA_long (Int64.repr n)))).
  split; [ | simpl; auto ].
  change (addressing_valid (Aindexed (Int64.signed (Int64.repr n))) = true).
  rewrite offset_in_range_signed_repr; exact V.
- (* Aglobal *)
  split; [ exact V | exact I ].
- (* Ainstack *)
  split; [ exact V | exact I ].
- (* every other case *)
  apply displacement_ok_BA.
Qed.

Theorem builtin_arg_displacement:
  forall e, displacement_ok (builtin_arg e).
Proof.
  intros. unfold builtin_arg.
  destruct (builtin_arg_match e).
- (* Ointconst *)
  simpl; auto.
- (* Olongconst *)
  simpl; auto.
- (* Olea *)
  exact (displacement_ok_BA (Eop (Olea addr) el)).
- (* Oleal *)
  exact (builtin_arg_addr_displacement addr el).
- (* Omakelong of two constants *)
  simpl; auto.
- (* Omakelong *)
  simpl; auto.
- (* Eload, Aglobal *)
  simpl; auto.
- (* Eload, Ainstack *)
  simpl; auto.
- (* every other case *)
  apply displacement_ok_BA.
Qed.

(** * The arguments that [Selection] builds *)

Theorem sel_builtin_arg_displacement:
  forall (hf: helper_functions) e c,
  displacement_ok (sel_builtin_arg e c).
Proof.
  intros. unfold sel_builtin_arg.
  destruct (builtin_arg_ok (builtin_arg (sel_expr e)) c).
- apply builtin_arg_displacement.
- apply displacement_ok_BA.
Qed.

Lemma sel_builtin_args_displacement:
  forall (hf: helper_functions) el cl,
  Forall displacement_ok (sel_builtin_args el cl).
Proof.
  induction el as [ | e el IH]; intros; simpl; constructor.
- apply sel_builtin_arg_displacement.
- apply IH.
Qed.

(** * The statements that [Selection] builds *)

(** The statement that the pass builds for a builtin is a [Sbuiltin]
  with the arguments of [sel_builtin_args], or a statement without
  [Sbuiltin]. *)

Lemma sel_builtin_displacement:
  forall (hf: helper_functions) optid ef args,
  builtins_displacement_ok (sel_builtin optid ef args).
Proof.
  intros.
  assert (D: builtins_displacement_ok (sel_builtin_default optid ef args)).
  { exact (sel_builtin_args_displacement hf args _). }
  unfold sel_builtin. destruct ef; auto.
  destruct (lookup_builtin_function name sg) as [bf | ]; auto.
  destruct optid as [id | ].
- destruct (sel_known_builtin bf (sel_exprlist args)); auto. exact I.
- exact (conj I I).
Qed.

(** The statement that an if-conversion builds is an assignment. *)

Lemma if_conversion_displacement:
  forall (hf: helper_functions) ki env cond ifso ifnot kont s,
  if_conversion ki env cond ifso ifnot kont = Some s ->
  builtins_displacement_ok s.
Proof.
  intros until s.
  assert (B: forall id a1 a2,
             if_conversion_base ki env cond id a1 a2 kont = Some s ->
             builtins_displacement_ok s).
  { unfold if_conversion_base; intros id a1 a2 E.
    destruct (select_supported (env id) && is_known ki id
              && safe_expr ki a1 && safe_expr ki a2
              && if_conversion_heuristic id cond a1 a2 (env id) kont);
    inv E. exact I. }
  unfold if_conversion.
  destruct (classify_stmt ifso) as [ | id1 a1 | ]; try discriminate;
  destruct (classify_stmt ifnot) as [ | id2 a2 | ]; try discriminate;
  eauto.
  destruct (ident_eq id1 id2); try discriminate; eauto.
Qed.

Lemma sel_stmt_displacement:
  forall (dm: PTree.t Selection.globdef) (hf: helper_functions)
         ki env s k s',
  sel_stmt dm ki env s k = OK s' -> builtins_displacement_ok s'.
Proof.
  induction s as [ | id a | chunk addr rhs | optid sg fn args
                 | sg fn args | optid ef args | s1 IH1 s2 IH2
                 | a s1 IH1 s2 IH2 | s IH | s IH | n
                 | islong a cases dfl | opta | lbl s IH | lbl ];
  simpl; intros k s' SEL.
- (* Sskip *)
  inv SEL. exact I.
- (* Sassign *)
  inv SEL. exact I.
- (* Sstore *)
  inv SEL. unfold store.
  destruct (addressing chunk (sel_expr addr)). exact I.
- (* Scall *)
  inv SEL. destruct (classify_call dm fn); try exact I.
  apply sel_builtin_displacement.
- (* Stailcall *)
  inv SEL. destruct (classify_call dm fn); exact I.
- (* Sbuiltin *)
  inv SEL. apply sel_builtin_displacement.
- (* Sseq *)
  monadInv SEL. simpl. eauto.
- (* Sifthenelse *)
  destruct (if_conversion ki env a s1 s2 k) eqn:IC.
  + inv SEL. eapply if_conversion_displacement; eauto.
  + monadInv SEL. simpl. eauto.
- (* Sloop *)
  monadInv SEL. simpl. eauto.
- (* Sblock *)
  monadInv SEL. simpl. eauto.
- (* Sexit *)
  inv SEL. exact I.
- (* Sswitch *)
  destruct islong.
  + destruct (sel_switch_tree Int64.modulus dfl cases); inv SEL.
    exact I.
  + destruct (sel_switch_tree Int.modulus dfl cases); inv SEL.
    exact I.
- (* Sreturn *)
  destruct opta; inv SEL; exact I.
- (* Slabel *)
  monadInv SEL. simpl. eauto.
- (* Sgoto *)
  inv SEL. exact I.
Qed.

(** * The programs that [Selection] returns *)

Lemma sel_function_displacement:
  forall (dm: PTree.t Selection.globdef) (hf: helper_functions) f tf,
  sel_function dm hf f = OK tf ->
  builtins_displacement_ok (CminorSel.fn_body tf).
Proof.
  unfold sel_function; intros dm hf f tf SEL. monadInv SEL. simpl.
  eapply sel_stmt_displacement; eauto.
Qed.

Theorem sel_program_displacement:
  forall (p: Cminor.program) (tp: CminorSel.program),
  sel_program p = OK tp ->
  forall id f,
  In (id, Gfun (Internal f)) (prog_defs tp) ->
  builtins_displacement_ok (CminorSel.fn_body f).
Proof.
  unfold sel_program; intros p tp SEL id f IN. monadInv SEL.
  apply transform_partial_program_rel in EQ0.
  destruct (program_rel_internal_inv EQ0 _ _ IN) as (f0 & _ & SF).
  eapply sel_function_displacement; eauto.
Qed.

(** * The test of [Asmgen] on a displacement *)

(** [Asmgen.transl_op] translates the operation [Oleal addr] with
  [transl_addressing], then [normalize_addrmode_64]. *)

(** For a valid addressing mode, [normalize_addrmode_64] returns the
  memory operand itself and [None]. *)

Lemma valid_addressing_not_split:
  forall addr args am,
  transl_addressing addr args = OK am ->
  addressing_valid addr = true ->
  normalize_addrmode_64 am = (am, None).
Proof.
  intros addr args am TR V.
  destruct addr; simpl in TR;
  repeat (destruct args as [ | ? args]; try discriminate);
  monadInv TR; cbv beta iota delta [addressing_valid Archi.ptr64] in V;
  unfold normalize_addrmode_64; rewrite V; reflexivity.
Qed.

(** For an addressing mode that is not valid, [normalize_addrmode_64]
  returns a memory operand and a constant to add to its address. *)

Lemma invalid_addressing_split:
  forall addr args am,
  transl_addressing addr args = OK am ->
  addressing_valid addr = false ->
  exists am' delta, normalize_addrmode_64 am = (am', Some delta).
Proof.
  intros addr args am TR V.
  destruct addr; simpl in TR;
  repeat (destruct args as [ | ? args]; try discriminate);
  monadInv TR; cbv beta iota delta [addressing_valid Archi.ptr64] in V;
  unfold normalize_addrmode_64; rewrite V;
  cbv beta iota delta [Archi.ptr64 orb negb]; eauto.
Qed.
