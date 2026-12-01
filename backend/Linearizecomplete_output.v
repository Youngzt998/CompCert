(** Completeness of the pass [Linearize]: the code that the pass
  builds.

  From a function [f] and an enumeration [enum] of nodes, the pass
  builds the code
  [add_branch (fn_entrypoint f) (linearize_body f enum)].  This file
  shows two facts on this code, for every [f]:
  - for every [enum], each of its instructions has one of the four
    forms of [Linearizecomplete_support.output_instr f];
  - when [enum] has no repetition, it has at most
    [Tunnelingcomplete.ltl_size f] instructions.

  For a node of [enum] that has a block, the pass emits one label,
  then the images of the instructions of the block that precede its
  first terminator, then, for this terminator when the block has
  one: at most one branch if it is a branch; one conditional branch,
  on its condition or on the negated condition, and at most one
  branch if it is a conditional branch; its image otherwise.  A node
  of [enum] that has no block adds nothing.  No statement of this
  file names [Linearize.enumerate]. *)

Require Import Coqlib Maps.
Require Import Linear LTL.
Require Import Tunnelingcomplete.
Require Import Linearize Linearizeproof.
Require Import Linearizecomplete_support.

(** The code that the pass builds from the empty enumeration.
  [Linearizeproof.linearize_body_cons] gives the code for an
  enumeration that has a first node. *)

Remark linearize_body_nil:
  forall f, linearize_body f nil = nil.
Proof.
  reflexivity.
Qed.

(** * The forms of the instructions *)

Lemma add_branch_shape:
  forall f s k,
  In s (ltl_labels f) -> Forall (output_instr f) k ->
  Forall (output_instr f) (add_branch s k).
Proof.
  intros f s k LBL FK. unfold add_branch. destruct (starts_with s k).
- exact FK.
- constructor. apply output_goto; exact LBL. exact FK.
Qed.

(** [b0] is the block of the node [pc], and [b] is a part of [b0]:
  the instructions of [b] up to its first terminator are instructions
  of [b0] up to its first terminator. *)

Lemma linearize_block_shape:
  forall f pc b0,
  f.(LTL.fn_code)!pc = Some b0 ->
  forall b k,
  incl (block_body b) (block_body b0) ->
  Forall (output_instr f) k ->
  Forall (output_instr f) (linearize_block b k).
Proof.
  intros f pc b0 CODE. induction b as [ | i b IH]; intros k SUB FK.
- exact FK.
- assert (HEAD: In i (block_body b0)) by (apply SUB; apply block_body_head).
  assert (IMAGE: output_instr f (linear_of_ltl_instr i))
    by (apply output_image with pc b0; auto).
  assert (TARGETS: forall s, In s (instr_targets i) -> In s (ltl_labels f))
    by (intros s IN; apply target_label with pc b0 i; auto).
  assert (REST: is_terminator i = false ->
                Forall (output_instr f) (linearize_block b k)).
  { intros NT. apply IH; auto.
    intros i' IN. apply SUB. apply block_body_tail; auto. }
  destruct i; cbn [linearize_block];
  cbn [linear_of_ltl_instr] in IMAGE; cbn [is_terminator] in REST.
  + (* Lop *)
    constructor; auto.
  + (* Lload *)
    constructor; auto.
  + (* Lgetstack *)
    constructor; auto.
  + (* Lsetstack *)
    constructor; auto.
  + (* Lstore *)
    constructor; auto.
  + (* Lcall *)
    constructor; auto.
  + (* Ltailcall *)
    constructor; auto.
  + (* Lbuiltin *)
    constructor; auto.
  + (* Lbranch *)
    apply add_branch_shape; auto.
    apply TARGETS. simpl; auto.
  + (* Lcond *)
    destruct (starts_with s1 k).
    * constructor.
      -- apply output_negated_cond with pc b0 s1; auto.
      -- apply add_branch_shape; auto.
         apply TARGETS. simpl; auto.
    * constructor.
      -- exact IMAGE.
      -- apply add_branch_shape; auto.
         apply TARGETS. simpl; auto.
  + (* Ljumptable *)
    constructor; auto.
  + (* Lreturn *)
    constructor; auto.
Qed.

Lemma linearize_body_shape:
  forall f enum, Forall (output_instr f) (linearize_body f enum).
Proof.
  intros f. induction enum as [ | pc enum IH].
- rewrite linearize_body_nil. constructor.
- rewrite linearize_body_cons.
  destruct (f.(LTL.fn_code)!pc) as [b | ] eqn:CODE.
  + constructor.
    * apply output_label with b; exact CODE.
    * apply linearize_block_shape with pc b; auto. apply incl_refl.
  + exact IH.
Qed.

Theorem output_shape:
  forall f enum,
  Forall (output_instr f)
         (add_branch (LTL.fn_entrypoint f) (linearize_body f enum)).
Proof.
  intros f enum. apply add_branch_shape.
- apply entrypoint_label.
- apply linearize_body_shape.
Qed.

(** * The number of instructions *)

(** The pass adds at most one branch in front of a code, and it builds
  from a block at most one instruction more than the block has up to
  its first terminator. *)

Lemma add_branch_length:
  forall s k, list_length_z (add_branch s k) <= list_length_z k + 1.
Proof.
  intros s k. unfold add_branch. destruct (starts_with s k).
- lia.
- rewrite list_length_z_cons. lia.
Qed.

Lemma linearize_block_length:
  forall b k,
  list_length_z (linearize_block b k)
  <= list_length_z k + 1 + list_length_z (block_body b).
Proof.
  induction b as [ | i b IH]; intros k.
- cbn [linearize_block block_body].
  generalize (list_length_z_pos (@nil LTL.instruction)). lia.
- generalize (IH k) (list_length_z_pos (@nil LTL.instruction)); intros REST NIL.
  destruct i; cbn [linearize_block block_body is_terminator].
  + (* Lop *)
    rewrite ! list_length_z_cons. lia.
  + (* Lload *)
    rewrite ! list_length_z_cons. lia.
  + (* Lgetstack *)
    rewrite ! list_length_z_cons. lia.
  + (* Lsetstack *)
    rewrite ! list_length_z_cons. lia.
  + (* Lstore *)
    rewrite ! list_length_z_cons. lia.
  + (* Lcall *)
    rewrite ! list_length_z_cons. lia.
  + (* Ltailcall *)
    rewrite ! list_length_z_cons. lia.
  + (* Lbuiltin *)
    rewrite ! list_length_z_cons. lia.
  + (* Lbranch *)
    rewrite list_length_z_cons. generalize (add_branch_length s k). lia.
  + (* Lcond *)
    destruct (starts_with s1 k); rewrite ! list_length_z_cons.
    * generalize (add_branch_length s1 k). lia.
    * generalize (add_branch_length s2 k). lia.
  + (* Ljumptable *)
    rewrite ! list_length_z_cons. lia.
  + (* Lreturn *)
    rewrite ! list_length_z_cons. lia.
Qed.

(** [block_size b] is the part of a block [b] in [ltl_size]: one
  label, the instructions up to the first terminator and one branch.
  [blocks_size l] is the sum of these numbers over a list [l] of nodes
  with their blocks, so that [ltl_size f] is
  [1 + blocks_size (PTree.elements (fn_code f))]. *)

Definition block_size (b: LTL.bblock) : Z :=
  2 + list_length_z (block_body b).

Definition blocks_size (l: list (node * LTL.bblock)) : Z :=
  fold_right (fun pb n => block_size (snd pb) + n) 0 l.

Lemma ltl_size_blocks_size:
  forall f, ltl_size f = 1 + blocks_size (PTree.elements f.(LTL.fn_code)).
Proof.
  reflexivity.
Qed.

Lemma block_size_pos:
  forall b, 0 <= block_size b.
Proof.
  intros b. unfold block_size.
  generalize (list_length_z_pos (block_body b)). lia.
Qed.

Lemma blocks_size_app:
  forall l1 l2, blocks_size (l1 ++ l2) = blocks_size l1 + blocks_size l2.
Proof.
  unfold blocks_size. induction l1 as [ | pb l1 IH]; intros l2; simpl.
- auto.
- rewrite IH. lia.
Qed.

Lemma blocks_size_pos:
  forall l, 0 <= blocks_size l.
Proof.
  unfold blocks_size. induction l as [ | pb l IH]; simpl.
- lia.
- generalize (block_size_pos (snd pb)). lia.
Qed.

(** The sum over the elements of a code is the size of the block of a
  node plus the sum over the elements of the code without this
  node. *)

Lemma blocks_size_remove:
  forall (c: LTL.code) pc b,
  c!pc = Some b ->
  blocks_size (PTree.elements c)
  = block_size b + blocks_size (PTree.elements (PTree.remove pc c)).
Proof.
  intros c pc b CODE.
  destruct (PTree.elements_remove pc c CODE) as (l1 & l2 & E1 & E2).
  rewrite E1, E2, ! blocks_size_app.
  change (blocks_size ((pc, b) :: l2)) with (block_size b + blocks_size l2).
  lia.
Qed.

(** [nodes_size c l] is the sum of the sizes of the blocks that the
  nodes of the list [l] have in the code [c].  A node without a block
  counts for 0. *)

Definition node_size (c: LTL.code) (pc: node) : Z :=
  match c!pc with
  | Some b => block_size b
  | None => 0
  end.

Definition nodes_size (c: LTL.code) (l: list node) : Z :=
  fold_right (fun pc n => node_size c pc + n) 0 l.

Lemma nodes_size_remove:
  forall c pc l,
  ~ In pc l -> nodes_size (PTree.remove pc c) l = nodes_size c l.
Proof.
  unfold nodes_size. induction l as [ | pc' l IH]; simpl; intros NOTIN.
- auto.
- rewrite IH by tauto. unfold node_size.
  rewrite PTree.gro by intuition congruence. auto.
Qed.

(** The sum over a list of nodes without repetition is at most the
  sum over the elements of the code. *)

Lemma nodes_size_le:
  forall l c,
  list_norepet l -> nodes_size c l <= blocks_size (PTree.elements c).
Proof.
  induction l as [ | pc l IH]; intros c NOREPET.
- apply blocks_size_pos.
- inversion NOREPET as [ | pc0 l0 NOTIN NOREPET']; subst pc0 l0.
  change (nodes_size c (pc :: l)) with (node_size c pc + nodes_size c l).
  unfold node_size. destruct (c!pc) as [b | ] eqn:CODE.
  + rewrite (blocks_size_remove c pc b CODE).
    rewrite <- (nodes_size_remove c pc l NOTIN).
    generalize (IH (PTree.remove pc c) NOREPET'). lia.
  + generalize (IH c NOREPET'). lia.
Qed.

(** The body that the pass builds from an enumeration has at most as
  many instructions as the sum over the nodes of the enumeration. *)

Lemma linearize_body_length:
  forall f enum,
  list_length_z (linearize_body f enum) <= nodes_size f.(LTL.fn_code) enum.
Proof.
  intros f. induction enum as [ | pc enum IH].
- rewrite linearize_body_nil. change (0 <= 0). apply Z.le_refl.
- rewrite linearize_body_cons.
  change (nodes_size (LTL.fn_code f) (pc :: enum))
    with (node_size (LTL.fn_code f) pc + nodes_size (LTL.fn_code f) enum).
  unfold node_size. destruct (f.(LTL.fn_code)!pc) as [b | ].
  + rewrite list_length_z_cons. unfold block_size.
    generalize (linearize_block_length b (linearize_body f enum)). lia.
  + lia.
Qed.

Theorem output_length:
  forall f enum,
  list_norepet enum ->
  list_length_z (add_branch (LTL.fn_entrypoint f) (linearize_body f enum))
  <= ltl_size f.
Proof.
  intros f enum NOREPET.
  generalize (add_branch_length (LTL.fn_entrypoint f) (linearize_body f enum))
             (linearize_body_length f enum)
             (nodes_size_le enum f.(LTL.fn_code) NOREPET).
  rewrite ltl_size_blocks_size. lia.
Qed.
