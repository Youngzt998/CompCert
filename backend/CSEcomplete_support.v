(** Completeness of the pass [CSE]: shared definitions and lemmas.

  The pass computes a numbering before each instruction of a function
  ([CSE.analyze]) and rewrites the instruction according to this
  numbering ([CSE.transf_instr]): an instruction whose result is in a
  register becomes a move from this register, and an operation, an
  addressing mode or a condition is combined with the operations of
  the equations of the numbering ([CombineOp]).  The pass succeeds on
  every program, because the solver returns a result on every input.
  The image of a well-formed program is well formed because every
  numbering of the analysis satisfies two invariants, which this file
  defines:
  - typing ([numbering_typed]): the numbering is well formed in the
    sense of [CSEdomain.wf_numbering], and there is a typing of its
    value numbers that gives every register the type of its value
    number, every equation the type of its right-hand side, and the
    arguments of every operation equation the argument types of the
    operation;
  - operations ([num_ops]): the operation of every operation equation
    satisfies a predicate [Q], which is [Asmgencomplete.wf_operation]
    for the clause on instructions, and [op_globals_ok (global_usable p)]
    for the clause on identifiers.

  The file also holds what the proofs of the completeness of [CSE] share:
  - the hypotheses [get_typed] and [get_ops] under which the lemmas on
    one step of the combination are stated;
  - the lifting of a property of one step of the combination to the
    rounds of [CSE.reduce];
  - the reduction of an invariant of [CSE.analyze] to the transfer
    function, through the lemma [fixpoint_invariant] of the solver;
  - the success of the pass, the relation between a program and its
    image, and the fields and the code of the image of a function;
  - the fact on the result type of a call to a known runtime function
    that the clause [call_usable] of the predicate of RTL gives;
  - the form of the equations that the transfer function adds for a
    block copy.

  Three names are defined both in [Asmgencomplete] and in
  [Tailcallcomplete]: [wf_instr], [wf_function] and [wf_program].  The
  files of this proof write them with the name of their module.  The
  files that state facts on [SelectOp.select_swap] do not import
  [SelectOp], whose function [addressing] would hide the type
  [Op.addressing]. *)

Require Import Coqlib Maps Errors Integers Floats AST Linking Builtins.
Require Import Op Registers RTL RTLtyping.
Require Import ValueDomain ValueAnalysis CSEdomain CombineOp CSE Kildall.
Require Import Completeness Completeness_transform Asmgencomplete Tailcallcomplete.

(** * The typing invariant *)

(** The type of the value of a right-hand side. *)

Definition rhs_type (rh: rhs) : typ :=
  match rh with
  | Op op _ => snd (type_of_operation op)
  | Load chunk _ _ _ => type_of_chunk chunk
  | Builtin bf _ => proj_sig_res (builtin_function_sig bf)
  end.

(** The arguments of an operation equation have the argument types of
  its operation.  The combination reads the arguments of operation
  equations alone, so nothing is asked of the other equations. *)

Definition rhs_args_typed (tyv: valnum -> typ) (rh: rhs) : Prop :=
  match rh with
  | Op op vl => map tyv vl = fst (type_of_operation op)
  | _ => True
  end.

(** [num_typed env tyv n]: the numbering [n] is well formed, and the
  typing [tyv] of its value numbers agrees with the typing [env] of
  the registers and with the equations. *)

Record num_typed (env: regenv) (tyv: valnum -> typ) (n: numbering) : Prop :=
  mk_num_typed {
    nt_wf: wf_numbering n;
    nt_reg: forall r v, n.(num_reg)!r = Some v -> env r = tyv v;
    nt_eq: forall v str rh, In (Eq v str rh) n.(num_eqs) ->
           tyv v = rhs_type rh /\ rhs_args_typed tyv rh
  }.

Definition numbering_typed (env: regenv) (n: numbering) : Prop :=
  exists tyv, num_typed env tyv n.

(** Two typings of the value numbers that agree below a value number. *)

Definition tyv_agree (tyv1 tyv2: valnum -> typ) (upto: valnum) : Prop :=
  forall v, Plt v upto -> tyv2 v = tyv1 v.

(** A call to a known runtime function has the result type of this
  function.  [CSE.transfer] gives the result register of such a call
  the value number of a [Builtin] equation, and [CSE.transf_instr]
  replaces the call by a move from a register of this value number. *)

Definition call_result_types_ok (dm: defmap) (i: instruction) : Prop :=
  match i with
  | Icall sg ros _ _ _ =>
      forall bf, is_known_runtime_function dm ros = Some bf ->
      proj_sig_res sg = proj_sig_res (builtin_function_sig bf)
  | _ => True
  end.

(** * The invariant on the operations of the equations *)

(** The operation of every operation equation satisfies [Q]. *)

Definition num_ops (Q: operation -> Prop) (n: numbering) : Prop :=
  forall v str op vl, In (Eq v str (Op op vl)) n.(num_eqs) -> Q op.

(** Every identifier that an operation names satisfies [P]. *)

Definition op_globals_ok (P: ident -> Prop) (op: operation) : Prop :=
  forall id, In id (globals_operation op) -> P id.

(** * The equations that the combination reads *)

(** The functions of [CombineOp] read the equations through a function
  [get], which [CSE.reduce] takes to be
  [fun v => find_valnum_num v n.(num_eqs)].  The two invariants give
  the two hypotheses below on this function. *)

Definition get_typed (get: valnum -> option rhs) (tyv: valnum -> typ) : Prop :=
  forall v op vl, get v = Some (Op op vl) ->
  map tyv vl = fst (type_of_operation op) /\ tyv v = snd (type_of_operation op).

Definition get_ops (Q: operation -> Prop) (get: valnum -> option rhs) : Prop :=
  forall v op vl, get v = Some (Op op vl) -> Q op.

(** * Pointers are 64-bit integers *)

Lemma ptr64_true: Archi.ptr64 = true.
Proof.
  exact (eq_refl true).
Qed.

Lemma Tptr_long: Tptr = Tlong.
Proof.
  unfold Tptr. rewrite ptr64_true. reflexivity.
Qed.

Lemma type_of_addressing_64:
  forall a, type_of_addressing a = type_of_addressing64 a.
Proof.
  intros. unfold type_of_addressing, type_of_addressing64. rewrite Tptr_long. reflexivity.
Qed.

(** * The empty numbering *)

Lemma numbering_typed_empty:
  forall env, numbering_typed env empty_numbering.
Proof.
  intros env. exists (fun _ => Tint). constructor; simpl; intros.
- constructor; simpl; intros; try contradiction.
  rewrite PTree.gempty in H; discriminate.
- rewrite PTree.gempty in H; discriminate.
- contradiction.
Qed.

Lemma num_ops_empty:
  forall Q, num_ops Q empty_numbering.
Proof.
  red; simpl; intros; contradiction.
Qed.

(** * The equations added for a block copy *)

(** An equation that [shift_memcpy_eq] returns is a [Load] equation
  from the stack that has the value number and the chunk of its
  argument, which is a [Load] equation from the stack. *)

Lemma shift_memcpy_eq_inv:
  forall src sz delta e e',
  shift_memcpy_eq src sz delta e = Some e' ->
  exists l str chunk i vl p j,
     e = Eq l str (Load chunk (Ainstack i) vl p)
  /\ e' = Eq l str (Load chunk (Ainstack j) nil (Stk j)).
Proof.
  unfold shift_memcpy_eq; intros src sz delta e e' S. destruct e as [l str r].
  destruct r as [op vl | chunk addr vl p | bf args]; try discriminate.
  destruct addr; try discriminate.
  match type of S with (if ?c then _ else _) = _ => destruct c end; inv S.
  do 7 eexists; split; reflexivity.
Qed.

(** * The rounds of the combination *)

(** [CSE.reduce] applies a function [f] of [CombineOp] up to four
  times.  A property [Inv] of an operation (or addressing mode, or
  condition) and of its arguments, given as value numbers, that one
  step of [f] preserves holds of the result of [reduce], unless
  [reduce] returns its input. *)

Section REDUCE_INV.

Variable A: Type.
Variable f: (valnum -> option rhs) -> A -> list valnum -> option (A * list valnum).
Variable n: numbering.
Variable Inv: A -> list valnum -> Prop.

Hypothesis STEP:
  forall op args op' args',
  Inv op args ->
  f (fun v => find_valnum_num v n.(num_eqs)) op args = Some (op', args') ->
  Inv op' args'.

Lemma reduce_rec_inv:
  forall niter op args op' rl,
  Inv op args ->
  reduce_rec A f n niter op args = Some (op', rl) ->
  exists args', Inv op' args' /\ regs_valnums n args' = Some rl.
Proof.
  induction niter as [ | niter IH]; simpl; intros op args op' rl INV RED.
- discriminate.
- destruct (f (fun v => find_valnum_num v (num_eqs n)) op args) as [[op1 args1] | ] eqn:F;
  try discriminate.
  assert (INV1: Inv op1 args1) by (eapply STEP; eauto).
  destruct (reduce_rec A f n niter op1 args1) as [[op2 rl2] | ] eqn:R.
  + inv RED. eapply IH; eauto.
  + destruct (regs_valnums n args1) as [rl1 | ] eqn:RV; inv RED.
    exists args1; auto.
Qed.

Lemma reduce_inv:
  forall op rl vl op' rl',
  Inv op vl ->
  reduce A f n op rl vl = (op', rl') ->
  (op' = op /\ rl' = rl)
  \/ (exists args', Inv op' args' /\ regs_valnums n args' = Some rl').
Proof.
  unfold reduce; intros op rl vl op' rl' INV RED.
  destruct (reduce_rec A f n 4%nat op vl) as [[op1 rl1] | ] eqn:R; inv RED.
- right. eapply reduce_rec_inv; eauto.
- left; auto.
Qed.

End REDUCE_INV.

(** * The analysis *)

(** A property of numberings holds of every numbering of the solution
  of the analysis if it holds of the empty numbering and if the
  transfer function preserves it at every node of the function. *)

Lemma analyze_invariant:
  forall (P: numbering -> Prop) f dm approx approxs,
  P empty_numbering ->
  (forall pc i n, (fn_code f)!pc = Some i -> P n -> P (transfer f dm approx pc n)) ->
  analyze f dm approx = Some approxs ->
  forall pc, P approxs!!pc.
Proof.
  intros P f dm approx approxs EMPTY TR AN pc. unfold analyze in AN.
  refine (Solver.fixpoint_invariant _ _ _ _ _ P EMPTY _ approxs pc AN).
  intros pc' i x CODE PX. eapply TR; eauto.
Qed.

(** The analysis returns a result on every function. *)

Lemma analyze_defined:
  forall f dm approx, exists approxs, analyze f dm approx = Some approxs.
Proof.
  intros. unfold analyze. apply Solver.fixpoint_defined.
Qed.

(** * The pass *)

(** The pass succeeds on every function and on every program. *)

Lemma transf_function_defined:
  forall dm rm f, exists tf, transf_function dm rm f = OK tf.
Proof.
  intros. unfold transf_function.
  destruct (analyze_defined f dm (vanalyze rm f)) as [approxs EQ]. rewrite EQ. eauto.
Qed.

Lemma transf_program_succeeds:
  forall p, exists tp, transf_program p = OK tp.
Proof.
  intros. unfold transf_program, transf_fundef.
  apply transform_partial_program_succeeds. intros. apply transf_function_defined.
Qed.

(** The image of an internal function [f] of a program [p] is the
  result of [transf_function (prog_defmap p) (romem_for p) f]. *)

Lemma transf_program_rel:
  forall p tp, transf_program p = OK tp ->
  program_rel (fun f tf => transf_function (prog_defmap p) (romem_for p) f = OK tf) p tp.
Proof.
  intros p tp TR. apply transform_partial_program_rel. exact TR.
Qed.

(** The fields of the image of a function. *)

Lemma transf_function_shape:
  forall dm rm f tf, transf_function dm rm f = OK tf ->
  exists approxs,
     analyze f dm (vanalyze rm f) = Some approxs
  /\ tf = mkfunction f.(fn_sig) f.(fn_params) f.(fn_stacksize)
                     (transf_code dm approxs f.(fn_code)) f.(fn_entrypoint).
Proof.
  unfold transf_function; intros dm rm f tf TF.
  destruct (analyze f dm (vanalyze rm f)) as [approxs | ]; inv TF. eauto.
Qed.

(** The instruction of a node of the image of a function is the image
  of the instruction of this node, under the numbering of the node. *)

Lemma transf_code_inv:
  forall dm approxs c pc i',
  (transf_code dm approxs c)!pc = Some i' ->
  exists i, c!pc = Some i /\ i' = transf_instr dm approxs!!pc i.
Proof.
  unfold transf_code; intros dm approxs c pc i' CODE. rewrite PTree.gmap in CODE.
  destruct (c!pc) as [i | ]; inv CODE. exists i; auto.
Qed.

Lemma transf_code_valid_successor:
  forall dm approxs f tf s,
  fn_code tf = transf_code dm approxs (fn_code f) ->
  valid_successor f s -> valid_successor tf s.
Proof.
  unfold valid_successor, transf_code; intros dm approxs f tf s CODE [i A].
  rewrite CODE, PTree.gmap, A. simpl. eauto.
Qed.

(** * Calls to known runtime functions *)

(** The clause [call_usable] of the predicate of RTL gives a call to a
  known runtime function the result type of this function. *)

Lemma call_usable_result_types:
  forall (p: program) sg id args res s,
  call_usable p id sg ->
  call_result_types_ok (prog_defmap p) (Icall sg (inr id) args res s).
Proof.
  intros p sg id args res s [_ CU] bf KR. unfold is_known_runtime_function in KR.
  destruct ((prog_defmap p)!id) as [[[f | ef] | v] | ] eqn:D; try discriminate.
  destruct ef; try discriminate.
  rewrite (lookup_builtin_function_sig _ _ _ KR). eapply CU; eauto.
Qed.
