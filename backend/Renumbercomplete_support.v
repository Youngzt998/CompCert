(** Completeness of the pass [Renumber]: shared lemmas.

  This file holds what the proofs of the clauses of
  [Renumbercomplete.transf_program_complete] share:
  - the numbering that the pass computes for the nodes of a function:
    it is injective, and it numbers the entry point and every
    successor of a numbered node, when they are nodes of the code;
  - the code of the image of a function by [transf_function]: it
    holds the images of the instructions of the numbered nodes, and
    nothing else;
  - the relation between the global definitions of a program and those
    of its image by [transf_program], and the conditions on
    identifiers that carry over to the image. *)

Require Import Coqlib Maps Iteration Postorder AST Linking.
Require Import RTL.
Require Import Completeness.
Require Import Renumber Renumberproof.

(** * The numbering of the nodes *)

(** [Renumberproof.pnum f] is the numbering that [transf_function]
  computes for the nodes of [f]: a node [pc] is numbered if
  [(pnum f)!pc = Some pc'], and [pc'] is its number.  The numbering
  satisfies the postcondition of the traversal.
  [Postorder.postorder_correct] keeps two consequences of this
  postcondition: the numbering is injective, and it numbers the nodes
  that the entry point reaches.  The lemmas below use the
  postcondition itself, which numbers the entry point and every
  successor of a numbered node. *)

Lemma pnum_postcondition:
  forall f, postcondition (successors_map f) (fn_entrypoint f) (pnum f).
Proof.
  intros. unfold pnum, postorder.
  apply WfIter.iterate_prop
    with (P := invariant (successors_map f) (fn_entrypoint f)).
  apply transition_spec.
  apply initial_state_spec.
Qed.

(** A node of the code is a node of the graph that the traversal
  reads, with the successors of its instruction. *)

Remark successors_map_some:
  forall f pc i,
  (fn_code f)!pc = Some i -> (successors_map f)!pc = Some (successors_instr i).
Proof.
  intros f pc i A. unfold successors_map. rewrite PTree.gmap1, A. reflexivity.
Qed.

Remark successors_map_not_none:
  forall f pc i,
  (fn_code f)!pc = Some i -> (successors_map f)!pc <> None.
Proof.
  intros f pc i A. rewrite (successors_map_some _ _ _ A). discriminate.
Qed.

Lemma pnum_inj:
  forall f pc1 pc2 pc',
  (pnum f)!pc1 = Some pc' -> (pnum f)!pc2 = Some pc' -> pc1 = pc2.
Proof.
  intros f. destruct (pnum_postcondition f) as [INJ _ _]. exact INJ.
Qed.

(** The entry point is numbered if it is a node of the code. *)

Lemma pnum_entrypoint:
  forall f i,
  (fn_code f)!(fn_entrypoint f) = Some i ->
  exists pc', (pnum f)!(fn_entrypoint f) = Some pc'.
Proof.
  intros f i A. destruct (pnum_postcondition f) as [_ ROOT _].
  assert (N: (pnum f)!(fn_entrypoint f) <> None).
  { apply ROOT. apply successors_map_not_none with i; auto. }
  destruct ((pnum f)!(fn_entrypoint f)) as [pc' | ].
- exists pc'; auto.
- congruence.
Qed.

(** A successor of a numbered node is numbered if it is a node of the
  code. *)

Lemma pnum_successor:
  forall f pc pc' i s i1,
  (fn_code f)!pc = Some i -> (pnum f)!pc = Some pc' ->
  In s (successors_instr i) -> (fn_code f)!s = Some i1 ->
  exists s', (pnum f)!s = Some s'.
Proof.
  intros f pc pc' i s i1 A N IN B.
  destruct (pnum_postcondition f) as [_ _ SUCCS].
  assert (NS: (pnum f)!s <> None).
  { apply SUCCS with pc (successors_instr i); auto.
    - apply successors_map_some; auto.
    - congruence.
    - apply successors_map_not_none with i1; auto. }
  destruct ((pnum f)!s) as [s' | ].
- exists s'; auto.
- congruence.
Qed.

(** * The image of a function *)

(** The code of the image of [f] holds the images of the instructions
  of the numbered nodes of [f], each at the number of its node, and
  nothing else.  The first lemma says that every instruction of the
  image comes from a numbered node.  The second one says that the
  instruction of every numbered node is in the image; it is
  [Renumberproof.renum_cfg_nodes] for the numbering [pnum f]. *)

Lemma transf_function_code_inv:
  forall f pc' i',
  (fn_code (transf_function f))!pc' = Some i' ->
  exists pc i,
     (fn_code f)!pc = Some i /\ (pnum f)!pc = Some pc'
  /\ i' = renum_instr (pnum f) i.
Proof.
  intros f.
  set (P := fun (c c': code) =>
              forall pc' i', c'!pc' = Some i' ->
              exists pc i,
                 c!pc = Some i /\ (pnum f)!pc = Some pc'
              /\ i' = renum_instr (pnum f) i).
  change (P (fn_code f) (renum_cfg (pnum f) (fn_code f))). unfold renum_cfg.
  apply PTree_Properties.fold_rec; unfold P.
- (* extensionality *)
  intros m m' a EXT IH pc' i' G.
  destruct (IH _ _ G) as (pc & i & A & B & C).
  exists pc, i. rewrite <- EXT. auto.
- (* base *)
  intros pc' i' G. rewrite PTree.gempty in G; discriminate.
- (* induction *)
  intros m a k v NONE FINAL IH pc' i' G.
  assert (REC: a!pc' = Some i' ->
               exists pc i,
                  (PTree.set k v m)!pc = Some i /\ (pnum f)!pc = Some pc'
               /\ i' = renum_instr (pnum f) i).
  { intros G'. destruct (IH _ _ G') as (pc & i & A & B & C).
    exists pc, i. rewrite PTree.gso by congruence. auto. }
  unfold renum_node in G. destruct ((pnum f)!k) as [k' | ] eqn:N.
  + rewrite PTree.gsspec in G. destruct (peq pc' k').
    * inv G. exists k, v. rewrite PTree.gss. auto.
    * auto.
  + auto.
Qed.

Lemma transf_function_code_at:
  forall f pc pc' i,
  (fn_code f)!pc = Some i -> (pnum f)!pc = Some pc' ->
  (fn_code (transf_function f))!pc' = Some (renum_instr (pnum f) i).
Proof.
  intros f pc pc' i A N.
  change (fn_code (transf_function f)) with (renum_cfg (pnum f) (fn_code f)).
  apply renum_cfg_nodes with pc; auto. apply pnum_inj.
Qed.

(** The typing of the image needs two consequences.  First, the entry
  point of the image holds the image of the instruction at the entry
  point of [f]. *)

Lemma transf_function_code_entrypoint:
  forall f i,
  (fn_code f)!(fn_entrypoint f) = Some i ->
  (fn_code (transf_function f))!(fn_entrypoint (transf_function f)) =
  Some (renum_instr (pnum f) i).
Proof.
  intros f i A. destruct (pnum_entrypoint _ _ A) as (pc' & N).
  change (fn_entrypoint (transf_function f))
    with (renum_pc (pnum f) (fn_entrypoint f)).
  unfold renum_pc. rewrite N.
  apply transf_function_code_at with (fn_entrypoint f); auto.
Qed.

(** Second, if a successor [s] of a numbered node of [f] is a node of
  [f], the node that [renum_pc] gives for [s] holds the image of the
  instruction at [s]. *)

Lemma transf_function_code_successor:
  forall f pc pc' i s i1,
  (fn_code f)!pc = Some i -> (pnum f)!pc = Some pc' ->
  In s (successors_instr i) -> (fn_code f)!s = Some i1 ->
  (fn_code (transf_function f))!(renum_pc (pnum f) s) =
  Some (renum_instr (pnum f) i1).
Proof.
  intros f pc pc' i s i1 A N IN B.
  destruct (pnum_successor _ _ _ _ _ _ A N IN B) as (s' & NS).
  unfold renum_pc. rewrite NS.
  apply transf_function_code_at with s; auto.
Qed.

(** * The image of a program *)

(** The image of a program has its public identifiers and its entry
  point, by computation.  Its definitions have the names of the
  definitions of the program, in the same order. *)

Lemma transf_program_names:
  forall p, prog_defs_names (transf_program p) = prog_defs_names p.
Proof.
  intros. unfold prog_defs_names, transf_program, transform_program; simpl.
  rewrite map_map. apply map_ext. intros [id [fd | v]]; auto.
Qed.

(** A definition of the image comes from a definition of the program:
  an internal function is the image of an internal function, and a
  variable is a variable of the program. *)

Lemma transf_program_internal_inv:
  forall p id tf,
  In (id, Gfun (Internal tf)) (prog_defs (transf_program p)) ->
  exists f, In (id, Gfun (Internal f)) (prog_defs p) /\ tf = transf_function f.
Proof.
  intros p id tf IN.
  unfold transf_program, transform_program in IN; simpl in IN.
  apply list_in_map_inv in IN. destruct IN as ([id1 g] & EQ & IN).
  destruct g as [[f | ef] | v]; simpl in EQ; inv EQ.
  exists f; auto.
Qed.

Lemma transf_program_var_inv:
  forall p id v,
  In (id, Gvar v) (prog_defs (transf_program p)) ->
  In (id, Gvar v) (prog_defs p).
Proof.
  intros p id v IN.
  unfold transf_program, transform_program in IN; simpl in IN.
  apply list_in_map_inv in IN. destruct IN as ([id1 g] & EQ & IN).
  destruct g as [fd | v1]; simpl in EQ; inv EQ.
  exact IN.
Qed.

(** An identifier bound to an external function in the image is bound
  to the same external function in the program. *)

Lemma transf_program_defmap_external_inv:
  forall p id ef,
  (prog_defmap (transf_program p))!id = Some (Gfun (External ef)) ->
  (prog_defmap p)!id = Some (Gfun (External ef)).
Proof.
  intros p id ef E.
  generalize (match_program_defmap _ _ _ _ _ (transf_program_match p) id).
  intros R.
  rewrite E in R. inv R.
  match goal with HM: match_globdef _ _ _ _ _ |- _ => inv HM end.
  match goal with
  | HT: External ef = transf_fundef ?fd |- _ => destruct fd; simpl in HT; inv HT
  end.
  auto.
Qed.

(** The conditions on identifiers carry over from a program to its
  image. *)

Lemma transf_program_global_defined:
  forall p id, global_defined p id -> global_defined (transf_program p) id.
Proof.
  unfold global_defined; intros p id D.
  rewrite transf_program_names. exact D.
Qed.

Lemma transf_program_known_runtime_inv:
  forall p id, known_runtime (transf_program p) id -> known_runtime p id.
Proof.
  unfold known_runtime; intros p id (name & sg & bf & A & B).
  exists name, sg, bf; split; auto.
  apply transf_program_defmap_external_inv; auto.
Qed.

Lemma transf_program_global_usable:
  forall p id, global_usable p id -> global_usable (transf_program p) id.
Proof.
  unfold global_usable; intros p id [A B]. split.
- apply transf_program_global_defined; auto.
- intro K. elim B. apply transf_program_known_runtime_inv; auto.
Qed.

Lemma transf_program_call_usable:
  forall p id sg, call_usable p id sg -> call_usable (transf_program p) id sg.
Proof.
  unfold call_usable; intros p id sg [A B]. split.
- apply transf_program_global_defined; auto.
- intros name sg' bf E L. apply B with name bf; auto.
  apply transf_program_defmap_external_inv; auto.
Qed.
