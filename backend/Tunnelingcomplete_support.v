(** Completeness of the pass [Tunneling]: shared lemmas.

  This file holds what the proofs of the clauses of
  [Tunnelingcomplete.transf_program_complete] share:
  - two facts on the definitions of [Tunnelingcomplete]: the
    successors of a block are the targets of its instructions up to
    its first terminator, and a label of a function is its entry
    point, a node that has a block, or a successor of a block;
  - lemmas on two lists related element by element, on the number of
    distinct elements of a list, and on the elements of a tree mapped
    by [PTree.map1];
  - the image of a function by [tunnel_function]: its code, its entry
    point, and the successors of its blocks;
  - the representative of a node in the union-find structure of the
    pass: it is reachable when the node is, and it is a label when
    the node is;
  - the relation between the image in Linear of a function and the
    image in Linear of its image by the pass. *)

Require Import Coqlib Maps.
Require Import Linear LTL.
Require Import Completeness_transform.
Require Import Tunnelingcomplete.
Require Import Tunneling Tunnelingproof.

(** * Blocks and labels *)

(** The successors of a block are the targets of its instructions up
  to its first terminator. *)

Lemma successors_block_targets:
  forall b, successors_block b = flat_map instr_targets (block_body b).
Proof.
  induction b as [ | i b IH]; simpl.
- auto.
- destruct i; simpl; auto.
  symmetry; apply app_nil_r.
Qed.

(** A label of a function is its entry point, a node that has a
  block, or a successor of a block. *)

Lemma in_ltl_labels:
  forall f s,
  In s (ltl_labels f) <->
  s = fn_entrypoint f
  \/ (exists b, (fn_code f)!s = Some b)
  \/ (exists pc b, (fn_code f)!pc = Some b /\ In s (successors_block b)).
Proof.
  intros f s. unfold ltl_labels. split.
- intros [E | IN].
  + auto.
  + apply in_flat_map in IN. destruct IN as ([pc b] & IN & INS).
    apply PTree.elements_complete in IN. simpl in INS.
    destruct INS as [E | INS].
    * subst pc. right; left. exists b; auto.
    * right; right. exists pc, b. rewrite successors_block_targets. auto.
- intros [E | [(b & CODE) | (pc & b & CODE & INS)]].
  + left; auto.
  + right. apply in_flat_map. exists (s, b). split.
    apply PTree.elements_correct; auto.
    simpl; auto.
  + right. apply in_flat_map. exists (pc, b). split.
    apply PTree.elements_correct; auto.
    simpl. right. rewrite <- successors_block_targets. auto.
Qed.

(** * Lists and trees *)

(** Two lists related element by element: the images of one list by
  two functions, and three computations that give one result on the
  two lists. *)

Section LIST_FORALL2.

Variables A B: Type.
Variable R: A -> B -> Prop.

Lemma list_forall2_map:
  forall (C: Type) (g: C -> A) (h: C -> B) (l: list C),
  (forall x, R (g x) (h x)) -> list_forall2 R (map g l) (map h l).
Proof.
  intros C g h l REL. induction l; simpl; constructor; auto.
Qed.

Lemma list_forall2_forallb:
  forall (p: A -> bool) (q: B -> bool) (l: list A) (l': list B),
  (forall x y, R x y -> q y = p x) ->
  list_forall2 R l l' -> forallb q l' = forallb p l.
Proof.
  intros p q l l' EQ REL. induction REL as [ | x l y l' RXY REL IH]; simpl.
- auto.
- rewrite (EQ x y RXY), IH. auto.
Qed.

Lemma list_forall2_fold_left:
  forall (C: Type) (g: C -> A -> C) (h: C -> B -> C) (l: list A) (l': list B),
  (forall c x y, R x y -> h c y = g c x) ->
  list_forall2 R l l' -> forall c, fold_left h l' c = fold_left g l c.
Proof.
  intros C g h l l' EQ REL. induction REL as [ | x l y l' RXY REL IH]; simpl; intros c.
- auto.
- rewrite (EQ c x y RXY). apply IH.
Qed.

Lemma list_forall2_flat_map:
  forall (C: Type) (g: A -> list C) (h: B -> list C) (l: list A) (l': list B),
  (forall x y, R x y -> h y = g x) ->
  list_forall2 R l l' -> flat_map h l' = flat_map g l.
Proof.
  intros C g h l l' EQ REL. induction REL as [ | x l y l' RXY REL IH]; simpl.
- auto.
- rewrite (EQ x y RXY), IH. auto.
Qed.

End LIST_FORALL2.

(** A list has at most as many distinct elements as a list that
  contains its elements. *)

Lemma nodup_incl_length_z:
  forall (A: Type) (dec: forall x y: A, {x = y} + {x <> y}) (l l': list A),
  incl l l' ->
  list_length_z (nodup dec l) <= list_length_z (nodup dec l').
Proof.
  intros A dec l l' INCL.
  assert (LEN: (length (nodup dec l) <= length (nodup dec l'))%nat).
  { apply NoDup_incl_length. apply NoDup_nodup.
    intros x IN. apply nodup_In. apply INCL. apply nodup_In in IN. exact IN. }
  rewrite ! list_length_z_nat. lia.
Qed.

(** The elements of a tree mapped by [PTree.map1] are the elements of
  the tree, mapped, in the same order. *)

Lemma elements_map1:
  forall (A B: Type) (g: A -> B) (m: PTree.t A),
  PTree.elements (PTree.map1 g m)
  = map (fun pb => (fst pb, g (snd pb))) (PTree.elements m).
Proof.
  intros A B g m.
  assert (REL: forall i, option_rel (fun a b => b = g a) m!i (PTree.map1 g m)!i).
  { intros i. rewrite PTree.gmap1. destruct (m!i); constructor; auto. }
  generalize (@PTree.elements_canonical_order' _ _ _ _ _ REL).
  generalize (PTree.elements m) (PTree.elements (PTree.map1 g m)).
  induction 1 as [ | [i a] l [j b] l' [E1 E2] REST IH]; simpl in *.
- auto.
- subst. f_equal; auto.
Qed.

(** * The image of a function *)

(** The pass keeps the signature and the stack size of a function.
  The code and the entry point of the image are as follows. *)

Lemma tunnel_function_code:
  forall f,
  fn_code (tunnel_function f)
  = PTree.map1 (tunnel_block (record_gotos f)) (fn_code f).
Proof.
  reflexivity.
Qed.

Lemma tunnel_function_entrypoint:
  forall f,
  fn_entrypoint (tunnel_function f) = U.repr (record_gotos f) (fn_entrypoint f).
Proof.
  reflexivity.
Qed.

(** The image has a block at the nodes where the function has one:
  the image of that block. *)

Lemma tunnel_function_code_at:
  forall f pc b,
  (fn_code f)!pc = Some b ->
  (fn_code (tunnel_function f))!pc = Some (tunnel_block (record_gotos f) b).
Proof.
  intros f pc b CODE. rewrite tunnel_function_code, PTree.gmap1, CODE. reflexivity.
Qed.

Lemma tunnel_function_code_inv:
  forall f pc tb,
  (fn_code (tunnel_function f))!pc = Some tb ->
  exists b, (fn_code f)!pc = Some b /\ tb = tunnel_block (record_gotos f) b.
Proof.
  intros f pc tb CODE. rewrite tunnel_function_code, PTree.gmap1 in CODE.
  destruct ((fn_code f)!pc) as [b | ]; simpl in CODE; inv CODE.
  exists b; auto.
Qed.

(** The image of an instruction is a terminator if and only if the
  instruction is one.  The image of a block therefore has its first
  terminator where the block has it. *)

Lemma is_terminator_tunnel:
  forall u i, is_terminator (tunnel_instr u i) = is_terminator i.
Proof.
  intros u i. destruct i; simpl; auto.
  destruct (peq (U.repr u s1) (U.repr u s2)); auto.
Qed.

Lemma block_body_tunnel:
  forall u b, block_body (tunnel_block u b) = map (tunnel_instr u) (block_body b).
Proof.
  intros u. unfold tunnel_block. induction b as [ | i b IH]; simpl.
- auto.
- rewrite is_terminator_tunnel. destruct (is_terminator i); simpl; congruence.
Qed.

(** A target of the image of an instruction is the representative of
  a target of the instruction.  The same holds of the successors of
  the image of a block. *)

Lemma instr_targets_tunnel:
  forall u i t,
  In t (instr_targets (tunnel_instr u i)) ->
  exists s, In s (instr_targets i) /\ t = U.repr u s.
Proof.
  intros u i t IN. destruct i; simpl in IN; try contradiction.
- (* Lbranch *)
  destruct IN as [E | []]. exists s; simpl; auto.
- (* Lcond *)
  destruct (peq (U.repr u s1) (U.repr u s2)); simpl in IN.
  + destruct IN as [E | []]. exists s1; simpl; auto.
  + destruct IN as [E | [E | []]].
    exists s1; simpl; auto.
    exists s2; simpl; auto.
- (* Ljumptable *)
  apply list_in_map_inv in IN. destruct IN as (s & E & IN). exists s; auto.
Qed.

Lemma successors_block_tunnel:
  forall u b t,
  In t (successors_block (tunnel_block u b)) ->
  exists s, In s (successors_block b) /\ t = U.repr u s.
Proof.
  intros u b t IN.
  rewrite successors_block_targets, block_body_tunnel in IN.
  apply in_flat_map in IN. destruct IN as (ti & INI & INT).
  apply list_in_map_inv in INI. destruct INI as (i & E & INI). subst ti.
  apply instr_targets_tunnel in INT. destruct INT as (s & INS & E).
  exists s; split; auto.
  rewrite successors_block_targets. apply in_flat_map. exists i; auto.
Qed.

(** * Representatives *)

(** [Tunnelingproof.record_gotos_correct] gives the representative of
  a node [pc] in the union-find structure of the pass: it is [pc], or
  the block of [pc] starts with a branch or a conditional branch and
  it is the representative of a successor of this block, a node with
  a smaller value of [count_gotos].  A set of nodes that contains the
  successors of the blocks of its nodes therefore contains the
  representatives of its nodes. *)

Lemma repr_successors_closed:
  forall f (P: node -> Prop),
  (forall pc b s,
   P pc -> (fn_code f)!pc = Some b -> In s (successors_block b) -> P s) ->
  forall pc, P pc -> P (U.repr (record_gotos f) pc).
Proof.
  intros f P CLOSED.
  assert (REC: forall n pc,
               (count_gotos f pc < n)%nat -> P pc -> P (branch_target f pc)).
  { induction n as [ | n IH]; intros pc LT PPC.
    - lia.
    - generalize (record_gotos_correct f pc).
      destruct ((fn_code f)!pc) as [[ | [] b] | ] eqn:CODE; intros REPR;
      try (rewrite REPR; exact PPC).
      + (* the block starts with a branch *)
        destruct REPR as [REPR | [REPR LT1]].
        * rewrite REPR; exact PPC.
        * rewrite REPR. apply IH. lia.
          apply CLOSED with pc (Lbranch s :: b); simpl; auto.
      + (* the block starts with a conditional branch *)
        destruct REPR as [REPR | (REPR1 & REPR2 & LT1 & LT2)].
        * rewrite REPR; exact PPC.
        * rewrite REPR1. apply IH. lia.
          apply CLOSED with pc (Lcond cond args s1 s2 :: b); simpl; auto. }
  intros pc PPC. apply REC with (count_gotos f pc + 1)%nat; auto. lia.
Qed.

(** The representative of a reachable node is reachable. *)

Lemma repr_reachable:
  forall f pc, reachable f pc -> reachable f (U.repr (record_gotos f) pc).
Proof.
  intros f. apply repr_successors_closed.
  intros pc b s REACH CODE SUCC. apply reachable_succ with pc b; auto.
Qed.

(** The representative of a label is a label. *)

Lemma repr_label:
  forall f s, In s (ltl_labels f) -> In (U.repr (record_gotos f) s) (ltl_labels f).
Proof.
  intros f. apply repr_successors_closed with (P := fun s => In s (ltl_labels f)).
  intros pc b s LBL CODE SUCC. apply in_ltl_labels. right; right. exists pc, b; auto.
Qed.

(** * The image in Linear *)

(** [retarget j j']: the Linear instruction [j'] is [j], or [j] with
  other labels, or a branch when [j] is a conditional branch. *)

Inductive retarget: Linear.instruction -> Linear.instruction -> Prop :=
  | retarget_same: forall j,
      retarget j j
  | retarget_goto: forall s s',
      retarget (Linear.Lgoto s) (Linear.Lgoto s')
  | retarget_cond: forall cond args s s',
      retarget (Linear.Lcond cond args s) (Linear.Lcond cond args s')
  | retarget_cond_goto: forall cond args s s',
      retarget (Linear.Lcond cond args s) (Linear.Lgoto s')
  | retarget_jumptable: forall arg tbl tbl',
      retarget (Linear.Ljumptable arg tbl) (Linear.Ljumptable arg tbl').

(** The image in Linear of an instruction and the image in Linear of
  its image by the pass are related. *)

Lemma retarget_linear_of_tunnel:
  forall u i,
  retarget (linear_of_ltl_instr i) (linear_of_ltl_instr (tunnel_instr u i)).
Proof.
  intros u i. destruct i; simpl; try (constructor; fail).
  destruct (peq (U.repr u s1) (U.repr u s2)); constructor.
Qed.

(** The code of [ltl_as_linear f] and the code of
  [ltl_as_linear (tunnel_function f)] are related instruction by
  instruction. *)

Lemma ltl_as_linear_tunnel:
  forall f,
  list_forall2 retarget
    (Linear.fn_code (ltl_as_linear f))
    (Linear.fn_code (ltl_as_linear (tunnel_function f))).
Proof.
  intros f.
  change (list_forall2 retarget
            (flat_map (fun pb => map linear_of_ltl_instr (block_body (snd pb)))
                      (PTree.elements (fn_code f)))
            (flat_map (fun pb => map linear_of_ltl_instr (block_body (snd pb)))
                      (PTree.elements (fn_code (tunnel_function f))))).
  rewrite tunnel_function_code, elements_map1.
  induction (PTree.elements (fn_code f)) as [ | [pc b] l IH]; simpl.
- constructor.
- apply list_forall2_app; auto.
  rewrite block_body_tunnel, map_map.
  apply list_forall2_map. intros i. apply retarget_linear_of_tunnel.
Qed.
