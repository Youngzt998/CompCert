(** Completeness of the pass [Deadcode]: shared definitions and lemmas.

  The pass computes, for each node of a function, the needs of the
  registers and of the memory after the instruction of this node
  ([Deadcode.analyze]), and rewrites the instruction according to
  these needs ([Deadcode.transf_instr]).  The pass succeeds on every
  program, because [Deadcode.transf_function] returns a function on
  every input.  The image of a well-formed program is well formed
  because of two facts, whose definitions are in this file:
  - the image of an instruction has one of four forms
    ([transf_instr_rel]): the instruction itself, an [Inop] to one of
    its successors, the operation [Ointconst Int.zero] in place of an
    operation or of a load, and a move from the first argument of an
    operation to its result;
  - in a well-typed function, every register to which the analysis
    gives a need of the form [I m] has the type [Tint]
    ([need_respects_type]); the pass writes [Ointconst Int.zero] into
    such a register alone.

  The file also holds what the proofs of the completeness of [Deadcode]
  share:
  - the success of the pass, the relation between a program and its
    image, and the fields and the code of the image of a function;
  - the type of the operations that the pass replaces by a move;
  - the fact that the successors of a well-typed instruction are
    nodes of its function.

  [NeedDomain] and [ValueDomain] both define a constructor [I].  The
  files of this proof import [NeedDomain] after [ValueDomain], as
  [Deadcode] does, so that [I] is the constructor of
  [NeedDomain.nval]. *)

Require Import Coqlib Maps Errors Integers Lattice AST Linking Builtins.
Require Import Op Registers RTL RTLtyping.
Require Import ValueDomain ValueAnalysis NeedDomain NeedOp Deadcode.
Require Import Completeness Completeness_transform.

(** * The typing invariant of the analysis *)

(** [need_respects_type env ne]: every register to which the
  environment of needs [ne] gives a need of the form [I m] has the
  type [Tint] in the typing environment [env]. *)

Definition need_respects_type (env: regenv) (ne: nenv) : Prop :=
  forall r m, nreg ne r = I m -> env r = Tint.

(** * The image of an instruction *)

(** [transf_instr_rel ne i i']: the instruction [i'] is a possible
  image of the instruction [i] when [ne] gives the needs of the
  registers after [i].  The relation records, for the operation
  [Ointconst Int.zero], that the need of the result register has the
  form [I m], and for a move, that [operation_is_redundant] holds of
  the operation and of the need of its result.  The typing of the
  image rests on these two facts. *)

Inductive transf_instr_rel (ne: nenv) : instruction -> instruction -> Prop :=
  | transf_instr_rel_same: forall i,
      transf_instr_rel ne i i
  | transf_instr_rel_nop: forall i s,
      In s (successors_instr i) ->
      transf_instr_rel ne i (Inop s)
  | transf_instr_rel_op_zero: forall op args res s m,
      nreg ne res = I m ->
      transf_instr_rel ne (Iop op args res s)
                          (Iop (Ointconst Int.zero) nil res s)
  | transf_instr_rel_load_zero: forall chunk addr args dst s m,
      nreg ne dst = I m ->
      transf_instr_rel ne (Iload chunk addr args dst s)
                          (Iop (Ointconst Int.zero) nil dst s)
  | transf_instr_rel_move: forall op arg args res s,
      operation_is_redundant op (nreg ne res) = true ->
      transf_instr_rel ne (Iop op (arg :: args) res s)
                          (Iop Omove (arg :: nil) res s).

(** [is_int_zero] holds of a need of the form [I m] alone. *)

Lemma is_int_zero_inv:
  forall nv, is_int_zero nv = true -> exists m, nv = I m.
Proof.
  intros nv Z. destruct nv as [ | m | m | ]; try discriminate. exists m; auto.
Qed.

(** The image of an instruction by [transf_instr] under the result
  [an] of an analysis is related to this instruction, for the needs
  that [an] gives at the node of the instruction. *)

Lemma transf_instr_shape:
  forall dm approx an pc i,
  transf_instr_rel (fst an!!pc) i (transf_instr dm approx an pc i).
Proof.
  intros dm approx an pc i. unfold transf_instr.
  destruct i as [s | op args res s | chunk addr args dst s | chunk addr args src s
                | sg ros args res s | sg ros args | ef args res s
                | cond args s1 s2 | arg tbl | optarg];
  cbv beta iota zeta; try (apply transf_instr_rel_same).
- (* Iop *)
  destruct (is_dead _).
  { apply transf_instr_rel_nop. simpl; auto. }
  destruct (is_int_zero _) eqn:Z.
  { destruct (is_int_zero_inv _ Z) as [m N].
    apply transf_instr_rel_op_zero with m. exact N. }
  destruct (operation_is_redundant _ _) eqn:RED; try (apply transf_instr_rel_same).
  destruct args as [ | arg args]; try (apply transf_instr_rel_same).
  apply transf_instr_rel_move. exact RED.
- (* Iload *)
  destruct (is_dead _).
  { apply transf_instr_rel_nop. simpl; auto. }
  destruct (is_int_zero _) eqn:Z; try (apply transf_instr_rel_same).
  destruct (is_int_zero_inv _ Z) as [m N].
  apply transf_instr_rel_load_zero with m. exact N.
- (* Istore *)
  destruct (nmem_contains _ _ _); try (apply transf_instr_rel_same).
  apply transf_instr_rel_nop. simpl; auto.
- (* Icall *)
  destruct (is_known_runtime_function _ _); try (apply transf_instr_rel_same).
  destruct (is_dead _); try (apply transf_instr_rel_same).
  apply transf_instr_rel_nop. simpl; auto.
- (* Ibuiltin *)
  destruct ef; try (apply transf_instr_rel_same).
  + (* EF_builtin *)
    destruct (lookup_builtin_function _ _); try (apply transf_instr_rel_same).
    destruct (builtin_res_dead _ _); try (apply transf_instr_rel_same).
    apply transf_instr_rel_nop. simpl; auto.
  + (* EF_memcpy *)
    destruct args as [ | dst [ | src [ | a args]]]; try (apply transf_instr_rel_same).
    destruct (nmem_contains _ _ _); try (apply transf_instr_rel_same).
    apply transf_instr_rel_nop. simpl; auto.
- (* Icond *)
  destruct (peq s1 s2); try (apply transf_instr_rel_same).
  apply transf_instr_rel_nop. simpl; auto.
Qed.

(** * The operations that the pass replaces by a move *)

(** An operation of which [operation_is_redundant] holds has one
  argument, of the type of its result. *)

Lemma operation_is_redundant_type:
  forall op nv,
  operation_is_redundant op nv = true ->
  exists ty, type_of_operation op = (ty :: nil, ty).
Proof.
  intros op nv RED. destruct op; simpl in RED; try discriminate; simpl; eauto.
Qed.

(** * The successors of a well-typed instruction *)

(** The typing rule of an instruction asks that each of its
  successors is a node of the function. *)

Lemma wt_instr_successors:
  forall f env i s,
  wt_instr f env i -> In s (successors_instr i) -> valid_successor f s.
Proof.
  intros f env i s WT IN.
  inv WT; simpl in IN;
  repeat match goal with
         | [ H: _ \/ _ |- _ ] => destruct H
         | [ H: False |- _ ] => contradiction
         end;
  subst; auto.
Qed.

(** * The pass *)

(** The pass succeeds on every program. *)

Lemma transf_program_succeeds:
  forall p, exists tp, transf_program p = OK tp.
Proof.
  intros p. unfold transf_program, transf_fundef.
  apply transform_partial_program_succeeds.
  intros id f IN. unfold transf_function. eauto.
Qed.

(** The image of an internal function [f] of a program [p] is the
  result of [transf_function (prog_defmap p) (romem_for p) f]. *)

Lemma transf_program_rel:
  forall p tp, transf_program p = OK tp ->
  program_rel (fun f tf => transf_function (prog_defmap p) (romem_for p) f = OK tf) p tp.
Proof.
  intros p tp TR. apply transform_partial_program_rel. exact TR.
Qed.

(** The image of a function has the signature, the parameters, the
  size of the stack block and the entry point of the function. *)

Lemma transf_function_fields:
  forall dm rm f tf,
  transf_function dm rm f = OK tf ->
  fn_sig tf = fn_sig f /\ fn_params tf = fn_params f
  /\ fn_stacksize tf = fn_stacksize f /\ fn_entrypoint tf = fn_entrypoint f.
Proof.
  unfold transf_function; intros dm rm f tf TF. inv TF. simpl. auto.
Qed.

(** The instruction of a node of the image of a function is the image
  of the instruction of this node, under the result of the analysis of
  the function. *)

Lemma transf_function_code:
  forall dm rm f tf pc i',
  transf_function dm rm f = OK tf ->
  (fn_code tf)!pc = Some i' ->
  exists i,
     (fn_code f)!pc = Some i
  /\ i' = transf_instr dm (ValueAnalysis.analyze rm f)
                       (analyze f dm (ValueAnalysis.analyze rm f)) pc i.
Proof.
  unfold transf_function; intros dm rm f tf pc i' TF CODE. inv TF. simpl in CODE.
  rewrite PTree.gmap in CODE.
  destruct ((fn_code f)!pc) as [i | ]; inv CODE. exists i; auto.
Qed.

(** A node of a function is a node of its image. *)

Lemma transf_function_valid_successor:
  forall dm rm f tf s,
  transf_function dm rm f = OK tf ->
  valid_successor f s -> valid_successor tf s.
Proof.
  unfold transf_function, valid_successor; intros dm rm f tf s TF [i A]. inv TF. simpl.
  rewrite PTree.gmap, A. simpl. eauto.
Qed.
