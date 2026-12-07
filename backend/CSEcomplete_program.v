(** Completeness of the pass [CSE]: the pass succeeds on every
  well-formed program, and the image of a well-formed program is well
  formed.

  The pass succeeds on every program: its one error is taken when the
  solver of the analysis returns no result, and the solver returns a
  result on every input ([transf_program_succeeds]).

  The pass rewrites the instruction of a node according to the
  numbering that the analysis gives for this node.  Every numbering of
  the analysis of a function of a well-formed program satisfies the
  invariants of [CSEcomplete_support]: the typing invariant
  ([CSEcomplete_typing]) and the invariant on the operations of the
  equations ([CSEcomplete_ops]), for the well-formed operations and
  for the operations that name usable identifiers.  Each clause of the
  predicate of RTL holds of the image of a program because it holds of
  the program:
  - the typing environment of a function types its image: under the
    typing invariant, it types the image of every instruction
    ([CSEcomplete_instr]);
  - the image of a well-formed instruction is well formed
    ([transf_instr_wf]), and the size of the stack block is unchanged;
  - the image of an instruction names identifiers that are usable in
    the program and calls a function that is usable in the program
    ([transf_instr_globals], [transf_instr_calls_usable]), and every
    identifier that is usable in the program is usable in its image;
  - the image has the names, the public identifiers, the entry point
    and the variables of the program, by the lemmas of
    [Completeness_transform]. *)

Require Import Coqlib Maps Errors Integers AST Linking.
Require Import Op Registers RTL RTLtyping.
Require Import ValueDomain ValueAnalysis CSEdomain CombineOp CSE.
Require Import Completeness Completeness_transform.
Require Import Asmgencomplete Tailcallcomplete.
Require Tailcallcomplete_program CSEcomplete.
Require Import CSEcomplete_support CSEcomplete_ops CSEcomplete_typing CSEcomplete_instr.

(** * The numberings of the analysis *)

(** A call of a function whose references are usable has the result
  type that the typing invariant needs. *)

Lemma references_usable_call_types:
  forall (p: program) f pc i,
  references_usable p f -> (fn_code f)!pc = Some i ->
  call_result_types_ok (prog_defmap p) i.
Proof.
  intros p f pc i RU CODE. destruct (RU pc i CODE) as [_ CU].
  destruct i as [s | op args res s | chunk addr args dst s | chunk addr args src s
                | sg [r | id] args res s | sg ros args | ef args res s
                | cond args s1 s2 | arg tbl | optarg];
  simpl; auto.
- intros bf KR. discriminate.
- exact (call_usable_result_types p sg id args res s CU).
Qed.

Section ANALYSIS.

Variable p: program.
Variable f: function.
Variable approx: PMap.t VA.t.
Variable approxs: PMap.t numbering.

Hypothesis AN: analyze f (prog_defmap p) approx = Some approxs.

(** The typing invariant. *)

Lemma analyze_typed:
  forall env,
  wt_function f env -> references_usable p f ->
  forall pc, numbering_typed env approxs!!pc.
Proof.
  intros env WT RU.
  apply (analyze_invariant (numbering_typed env) f (prog_defmap p) approx approxs); auto.
- apply numbering_typed_empty.
- intros pc i n CODE NT. apply transfer_typed with i; auto.
  + exact (wt_instrs _ _ WT pc i CODE).
  + exact (references_usable_call_types p f pc i RU CODE).
Qed.

(** The operations of the equations are well formed. *)

Lemma analyze_ops_wf:
  (forall pc i, (fn_code f)!pc = Some i -> Tailcallcomplete.wf_instr i) ->
  forall pc, num_ops wf_operation approxs!!pc.
Proof.
  intros WFI.
  apply (analyze_invariant (num_ops wf_operation) f (prog_defmap p) approx approxs); auto.
- apply num_ops_empty.
- intros pc i n CODE NO. apply transfer_ops with i; auto.
  intros op args res s E. subst i. exact (WFI pc _ CODE).
Qed.

(** The operations of the equations name usable identifiers. *)

Lemma analyze_ops_globals:
  references_usable p f ->
  forall pc, num_ops (op_globals_ok (global_usable p)) approxs!!pc.
Proof.
  intros RU.
  apply (analyze_invariant (num_ops (op_globals_ok (global_usable p))) f
           (prog_defmap p) approx approxs); auto.
- apply num_ops_empty.
- intros pc i n CODE NO. apply transfer_ops with i; auto.
  intros op args res s E. subst i. exact (proj1 (RU pc _ CODE)).
Qed.

End ANALYSIS.

(** * The image of a function *)

Section FUNCTION.

Variable p: program.
Variable f tf: function.

Hypothesis TF: transf_function (prog_defmap p) (romem_for p) f = OK tf.

(** The image of a well-formed function whose references are usable
  is well formed. *)

Lemma transf_function_wf:
  Tailcallcomplete.wf_function f ->
  references_usable p f ->
  Tailcallcomplete.wf_function tf.
Proof.
  intros WF RU.
  destruct (transf_function_shape _ _ _ _ TF) as (approxs & AN & E).
  destruct (Tailcallcomplete.wf_typing _ WF) as [env WT].
  assert (VS: forall s, valid_successor f s -> valid_successor tf s).
  { intros s. apply transf_code_valid_successor with (prog_defmap p) approxs.
    subst tf; reflexivity. }
  constructor.
- (* typing *)
  exists env. constructor.
  + subst tf; simpl. exact (wt_params _ _ WT).
  + subst tf; simpl. exact (wt_norepet _ _ WT).
  + intros pc i' CODE'.
    assert (CODE'': (transf_code (prog_defmap p) approxs (fn_code f))!pc = Some i').
    { subst tf; exact CODE'. }
    destruct (transf_code_inv _ _ _ _ _ CODE'') as (i & CODE & EI). subst i'.
    apply Tailcallcomplete_program.wt_instr_transfer with f.
    * subst tf; reflexivity.
    * exact VS.
    * apply transf_instr_wt.
      exact (analyze_typed p f _ approxs AN env WT RU pc).
      exact (references_usable_call_types p f pc i RU CODE).
      exact (wt_instrs _ _ WT pc i CODE).
  + replace (fn_entrypoint tf) with (fn_entrypoint f) by (subst tf; reflexivity).
    apply VS. exact (wt_entrypoint _ _ WT).
- (* instructions *)
  intros pc i' CODE'.
  assert (CODE'': (transf_code (prog_defmap p) approxs (fn_code f))!pc = Some i').
  { subst tf; exact CODE'. }
  destruct (transf_code_inv _ _ _ _ _ CODE'') as (i & CODE & EI). subst i'.
  apply transf_instr_wf.
  + exact (analyze_ops_wf p f _ approxs AN (Tailcallcomplete.wf_instrs _ WF) pc).
  + exact (Tailcallcomplete.wf_instrs _ WF pc i CODE).
- (* stack size *)
  subst tf; simpl. exact (Tailcallcomplete.wf_stacksize _ WF).
Qed.

(** The image of a function names identifiers that are usable in the
  program, and calls functions that are usable in the program. *)

Lemma transf_function_references:
  references_usable p f ->
  references_usable p tf.
Proof.
  intros RU pc i' CODE'.
  destruct (transf_function_shape _ _ _ _ TF) as (approxs & AN & E).
  assert (CODE'': (transf_code (prog_defmap p) approxs (fn_code f))!pc = Some i').
  { subst tf; exact CODE'. }
  destruct (transf_code_inv _ _ _ _ _ CODE'') as (i & CODE & EI). subst i'.
  destruct (RU pc i CODE) as [G C].
  split.
- apply transf_instr_globals; auto.
  exact (analyze_ops_globals p f _ approxs AN RU pc).
- apply transf_instr_calls_usable; auto.
Qed.

End FUNCTION.

(** * The image of a program *)

(** The image of a well-formed program is well formed. *)

Theorem transf_program_wf:
  forall p tp,
  transf_program p = OK tp ->
  Tailcallcomplete.wf_program p -> Tailcallcomplete.wf_program tp.
Proof.
  intros p tp TR (WFF & PUB & INIT & CNT).
  assert (REL := transf_program_rel p tp TR).
  split; [ | split; [ | split]].
- intros id tf IN.
  destruct (program_rel_internal_inv REL _ _ IN) as (f & INF & TF).
  destruct (WFF _ _ INF) as [WF RU]. split.
  + exact (transf_function_wf p f tf TF WF RU).
  + intros pc i CODE.
    destruct (transf_function_references p f tf TF RU pc i CODE) as [G C]. split.
    * intros id' IN'. apply (program_rel_global_usable REL). apply G; auto.
    * apply Tailcallcomplete_program.instr_calls_usable_transfer with p; auto.
      intros id' sg. apply (program_rel_call_usable REL).
- exact (program_rel_public_defined REL PUB).
- exact (program_rel_init_refs_ok REL INIT).
- exact (program_rel_defs_count_bounded REL CNT).
Qed.

(** The statement of [CSEcomplete]. *)

Theorem transf_program_complete_proved: CSEcomplete.transf_program_complete.
Proof.
  intros p WF. destruct (transf_program_succeeds p) as [tp TR].
  exists tp. split. exact TR. exact (transf_program_wf p tp TR WF).
Qed.
