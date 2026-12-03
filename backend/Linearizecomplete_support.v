(** Completeness of the pass [Linearize]: shared definitions and lemmas.

  An instruction of the Linear code that the pass builds from an LTL
  function is the image of an instruction of a block up to its first
  terminator, a label, a branch or a conditional branch.  This file
  holds what the proofs of the clauses of
  [Linearizecomplete.transf_program_complete] share:
  - the control instructions, [control_instr]: a label, a branch or a
    conditional branch.  The type-checker of Linear accepts such an
    instruction, which has no stack slot, needs no space for outgoing
    arguments and sets no debug variable;
  - facts on the definitions of [Tunnelingcomplete]: the instructions
    of a block up to its first terminator, the image in Linear of a
    function, and its labels;
  - the conditions of [Asmgencomplete] on a condition and its
    arguments hold of the negated condition;
  - the four forms of an instruction of the code that the pass builds
    from a function [f], [output_instr f]; an instruction of one of
    these forms is an instruction of [ltl_as_linear f] or a control
    instruction.

  No statement of this file names a function of the pass. *)

Require Import Coqlib Maps.
Require Import Op Bounds Lineartyping.
Require Import Linear LTL.
Require Import Asmgencomplete CleanupLabelscomplete Tunnelingcomplete.
Require Import Tunnelingcomplete_support.

(** * Control instructions *)

(** A label, a branch or a conditional branch: the instructions that
  [Linearize] adds to the images of the instructions of the blocks. *)

Definition control_instr (j: Linear.instruction) : Prop :=
  match j with
  | Linear.Llabel _ | Linear.Lgoto _ | Linear.Lcond _ _ _ => True
  | _ => False
  end.

(** The type-checker of Linear accepts a control instruction in every
  function. *)

Lemma wt_instr_control:
  forall F j, control_instr j -> wt_instr F j = true.
Proof.
  intros F j CTL. destruct j; simpl in CTL; try contradiction; reflexivity.
Qed.

(** A control instruction has no stack slot, needs no space for
  outgoing arguments and sets no debug variable. *)

Lemma slots_of_instr_control:
  forall j, control_instr j -> slots_of_instr j = nil.
Proof.
  intros j CTL. destruct j; simpl in CTL; try contradiction; reflexivity.
Qed.

Lemma outgoing_space_control:
  forall j, control_instr j -> outgoing_space j = 0.
Proof.
  intros j CTL. destruct j; simpl in CTL; try contradiction; reflexivity.
Qed.

Lemma debug_setvar_ident_control:
  forall j, control_instr j -> debug_setvar_ident j = nil.
Proof.
  intros j CTL. destruct j; simpl in CTL; try contradiction; reflexivity.
Qed.

(** * Blocks and labels *)

(** The first instruction of a block is one of its instructions up to
  its first terminator.  When the first instruction is no terminator,
  the instructions of the rest of the block up to its first
  terminator are such instructions too. *)

Lemma block_body_head:
  forall i b, In i (block_body (i :: b)).
Proof.
  intros i b. simpl. destruct (is_terminator i); simpl; auto.
Qed.

Lemma block_body_tail:
  forall i b i',
  is_terminator i = false -> In i' (block_body b) ->
  In i' (block_body (i :: b)).
Proof.
  intros i b i' NT IN. simpl. rewrite NT. simpl; auto.
Qed.

(** The image of an instruction of a block up to its first terminator
  is an instruction of the image in Linear of the function. *)

Lemma ltl_as_linear_in:
  forall f pc b i,
  f.(LTL.fn_code)!pc = Some b -> In i (block_body b) ->
  In (linear_of_ltl_instr i) (Linear.fn_code (ltl_as_linear f)).
Proof.
  intros f pc b i CODE IN. simpl. apply in_flat_map. exists (pc, b). split.
- apply PTree.elements_correct; auto.
- simpl. apply in_map; auto.
Qed.

(** The entry point of a function, a node that has a block, and a
  target of an instruction of a block up to its first terminator are
  labels of the function. *)

Lemma entrypoint_label:
  forall f, In (LTL.fn_entrypoint f) (ltl_labels f).
Proof.
  intros f. apply in_ltl_labels. auto.
Qed.

Lemma node_label:
  forall f pc b, f.(LTL.fn_code)!pc = Some b -> In pc (ltl_labels f).
Proof.
  intros f pc b CODE. apply in_ltl_labels. right; left. exists b; auto.
Qed.

Lemma target_label:
  forall f pc b i s,
  f.(LTL.fn_code)!pc = Some b -> In i (block_body b) ->
  In s (instr_targets i) ->
  In s (ltl_labels f).
Proof.
  intros f pc b i s CODE IN TGT. apply in_ltl_labels. right; right.
  exists pc, b. split; auto.
  rewrite successors_block_targets. apply in_flat_map. exists i; auto.
Qed.

(** * Negated conditions *)

(** [negate_condition] keeps the types of the arguments of a condition
  and the class of their registers. *)

Lemma wf_condition_negate:
  forall c args, wf_condition c args -> wf_condition (negate_condition c) args.
Proof.
  unfold wf_condition; intros c args [LEN CLASS]. destruct c; simpl in *; auto.
Qed.

(** * The instructions of the output *)

(** The four forms of an instruction of the code that [Linearize]
  builds from [f]: the label of a node that has a block; a branch to
  a label of [f]; the image of an instruction of a block up to its
  first terminator; for a conditional branch among these
  instructions, the conditional branch to its second successor on the
  negated condition. *)

Inductive output_instr (f: LTL.function) : Linear.instruction -> Prop :=
  | output_label: forall pc b,
      f.(LTL.fn_code)!pc = Some b ->
      output_instr f (Linear.Llabel pc)
  | output_goto: forall s,
      In s (ltl_labels f) ->
      output_instr f (Linear.Lgoto s)
  | output_image: forall pc b i,
      f.(LTL.fn_code)!pc = Some b -> In i (block_body b) ->
      output_instr f (linear_of_ltl_instr i)
  | output_negated_cond: forall pc b cond args s1 s2,
      f.(LTL.fn_code)!pc = Some b ->
      In (LTL.Lcond cond args s1 s2) (block_body b) ->
      output_instr f (Linear.Lcond (negate_condition cond) args s2).

(** An instruction of one of the four forms is an instruction of the
  image in Linear of the function or a control instruction. *)

Lemma output_instr_cases:
  forall f j,
  output_instr f j ->
  In j (Linear.fn_code (ltl_as_linear f)) \/ control_instr j.
Proof.
  intros f j OUT.
  destruct OUT
    as [pc b CODE | s IN | pc b i CODE IN | pc b cond args s1 s2 CODE IN].
- right; exact I.
- right; exact I.
- left. apply ltl_as_linear_in with pc b; auto.
- right; exact I.
Qed.
