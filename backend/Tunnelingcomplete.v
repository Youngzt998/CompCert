(** Completeness of the pass [Tunneling]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import Maps Iteration.
Require Import AST Integers Op Machregs Locations Conventions.
Require Import Bounds Stacklayout.
Require Lineartyping.
Require Import Linear LTL.
Require Import CleanupLabelscomplete.

(** * Well-formed LTL programs *)

(** LTL has no typing judgment.  Besides two clauses on the control
  flow, the predicate of well-formedness of LTL is stated on the image
  in Linear of the instructions of every block up to its first
  terminator.  On this image it reuses the type-checker of Linear
  ([Lineartyping.wt_function]), the layout of the stack frame
  ([Stacklayout.make_env] of [Bounds.function_bounds]) and the
  conditions under which [Asmgen] translates the Mach instruction that
  [Stacking] produces from a Linear instruction. *)

(** ** Control flow *)

(** The nodes that the entry point reaches through [successors_block].
  A reachable node may have no block. *)

Inductive reachable (f: function) : node -> Prop :=
  | reachable_entry:
      reachable f f.(fn_entrypoint)
  | reachable_succ: forall pc b s,
      reachable f pc -> f.(fn_code)!pc = Some b -> In s (successors_block b) ->
      reachable f s.

(** The instructions that end a block.  [successors_block] and
  [Linearize] read no instruction of a block after the first of them. *)

Definition is_terminator (i: instruction) : bool :=
  match i with
  | Lbranch _ | Lcond _ _ _ _ | Ljumptable _ _ | Ltailcall _ _ | Lreturn => true
  | _ => false
  end.

(** The instructions of a block up to its first terminator. *)

Fixpoint block_body (b: bblock) : bblock :=
  match b with
  | nil => nil
  | i :: b' => if is_terminator i then i :: nil else i :: block_body b'
  end.

(** ** Image in Linear *)

(** [linear_of_ltl_instr i] is the Linear instruction that [Linearize]
  emits for the instruction [i] of a block.  [Linearize] may omit the
  [Lgoto s] of an [Lbranch s], and for [Lcond cond args s1 s2] it emits
  [Lcond cond args s1] or [Lcond (negate_condition cond) args s2].
  The conditions of this file on a condition and its arguments hold
  of both or of none. *)

Definition linear_of_ltl_instr (i: LTL.instruction) : Linear.instruction :=
  match i with
  | LTL.Lop op args res => Linear.Lop op args res
  | LTL.Lload chunk addr args dst => Linear.Lload chunk addr args dst
  | LTL.Lgetstack sl ofs ty dst => Linear.Lgetstack sl ofs ty dst
  | LTL.Lsetstack src sl ofs ty => Linear.Lsetstack src sl ofs ty
  | LTL.Lstore chunk addr args src => Linear.Lstore chunk addr args src
  | LTL.Lcall sg ros => Linear.Lcall sg ros
  | LTL.Ltailcall sg ros => Linear.Ltailcall sg ros
  | LTL.Lbuiltin ef args res => Linear.Lbuiltin ef args res
  | LTL.Lbranch s => Linear.Lgoto s
  | LTL.Lcond cond args s1 s2 => Linear.Lcond cond args s1
  | LTL.Ljumptable arg tbl => Linear.Ljumptable arg tbl
  | LTL.Lreturn => Linear.Lreturn
  end.

(** [ltl_as_linear f] is the Linear function whose code holds the
  images of the instructions of every block of [f] up to its first
  terminator.  An instruction of the Linear code that [Linearize]
  builds from [f] is an [Llabel], an [Lgoto], an instruction of this
  code, or [Lcond (negate_condition cond) args s2] for an instruction
  [Lcond cond args s1 s2] of a block of [f]. *)

Definition ltl_as_linear (f: LTL.function) : Linear.function :=
  Linear.mkfunction f.(fn_sig) f.(fn_stacksize)
    (flat_map (fun pb => map linear_of_ltl_instr (block_body (snd pb)))
              (PTree.elements f.(fn_code))).

(** The nodes that an instruction branches to. *)

Definition instr_targets (i: instruction) : list node :=
  match i with
  | Lbranch s => s :: nil
  | Lcond _ _ s1 s2 => s1 :: s2 :: nil
  | Ljumptable _ tbl => tbl
  | _ => nil
  end.

(** The labels of the Linear code that [Linearize] builds from [f]: the
  entry point, the nodes that have a block and the targets of the
  instructions of their blocks up to the first terminator. *)

Definition ltl_labels (f: function) : list node :=
  f.(fn_entrypoint)
  :: flat_map (fun pb => fst pb :: flat_map instr_targets (block_body (snd pb)))
              (PTree.elements f.(fn_code)).

(** A bound on the length of that code: per block, one label, the
  instructions up to the first terminator and one branch; one branch
  to the entry point. *)

Definition ltl_size (f: function) : Z :=
  1 + fold_right (fun (pb: node * bblock) (n: Z) =>
                    2 + list_length_z (block_body (snd pb)) + n) 0
                 (PTree.elements f.(fn_code)).

(** ** Conditions on Linear code *)

(** The conditions that [Debugvar] and [Asmgen] need of Linear code
  are those of the predicate of Linear, defined in
  [CleanupLabelscomplete]: [CleanupLabelscomplete.wf_instr] on an
  instruction, [debug_var_count], the number of variables that the
  analysis of [Debugvar] tracks, and [code_size_fits] on the size of
  the code.  [Asmgen] receives the Mach instructions that [Stacking]
  produces from the Linear instructions. *)

(** ** Functions and programs *)

(** The clauses of the predicate.  The first two range over the
  reachable nodes.  The others range over the instructions of every
  block up to its first terminator: the enumeration that [Linearize]
  accepts may list a node that is not reachable, and [Linearize] then
  emits these instructions of its block. *)

(** Needed by [Linearize]: [enumerate_aux] reads the block of every node it reaches. *)

Definition reachable_nodes_have_blocks (f: function) : Prop :=
  forall pc, reachable f pc -> exists b, f.(fn_code)!pc = Some b.

(** Needed by [Linearize]: [enumerate_aux] reads every such block up to a terminator. *)

Definition reachable_blocks_terminated (f: function) : Prop :=
  forall pc b, reachable f pc -> f.(fn_code)!pc = Some b ->
  exists i, In i b /\ is_terminator i = true.

(** Needed by [Stacking]: the Linear code passes [Lineartyping.wt_function]. *)

Definition code_well_typed (f: function) : Prop :=
  Lineartyping.wt_function (ltl_as_linear f) = true.

(** Needed by [Stacking]: the stack frame has at most [Ptrofs.max_unsigned] bytes. *)

Definition frame_bounded (f: function) : Prop :=
  fe_size (make_env (function_bounds (ltl_as_linear f))) <= Ptrofs.max_unsigned.

(** Needed by [Asmgen]: every instruction has a translation. *)

Definition instrs_well_formed (f: function) : Prop :=
  forall pc b i, f.(fn_code)!pc = Some b -> In i (block_body b) ->
  CleanupLabelscomplete.wf_instr (linear_of_ltl_instr i).

(** Needed by [Asmgen]: the Asm code has at most [Ptrofs.max_unsigned] instructions. *)

Definition code_size_bounded (f: function) : Prop :=
  code_size_fits (1 + 2 * debug_var_count (ltl_as_linear f)) (ltl_size f).

(** Needed by [Debugvar]: its analysis ends within [PrimIter.num_iterations] steps.
  Needed by [Linearize]: its reachability analysis ends within
  [PrimIter.num_iterations] steps, since every reachable node is among
  [ltl_labels f].  When this analysis does not end, [Linearize] asks
  [enumerate_aux] for every node that has a block, and the Caml
  function that implements [enumerate_aux] lists the reachable nodes
  alone. *)

Definition debug_analysis_bounded (f: function) : Prop :=
  list_length_z (nodup peq (ltl_labels f)) * (debug_var_count (ltl_as_linear f) + 1) + 2
  <= Zpos PrimIter.num_iterations.

(** Well-formed functions and programs. *)

Definition wf_function (f: function) : Prop :=
  reachable_nodes_have_blocks f
  /\ reachable_blocks_terminated f
  /\ code_well_typed f
  /\ frame_bounded f
  /\ instrs_well_formed f
  /\ code_size_bounded f
  /\ debug_analysis_bounded f.

Definition wf_program (p: program) : Prop :=
  forall id f, In (id, Gfun (Internal f)) p.(prog_defs) -> wf_function f.

(** * Completeness of the pass *)

Require Tunneling.

(** The pass cannot fail: [Tunneling.tunnel_program] has type
  [LTL.program -> LTL.program].  The statement is that it maps a
  well-formed LTL program to a well-formed LTL program.  Every
  function that the pass calls has a definition, so the statement has
  no hypothesis. *)

Definition transf_program_complete : Prop :=
  preserves wf_program Tunneling.tunnel_program wf_program.
