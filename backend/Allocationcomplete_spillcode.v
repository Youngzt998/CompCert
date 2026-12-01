(** Completeness of the pass [Allocation]: the code of the register
  allocation computed in Coq, the slots of the pseudo-registers and
  the size of the function.

  This file holds facts on [Spillalloc.transf_function] that the
  proofs of the clauses of the predicate of LTL share.  They add to
  those of [Allocationcomplete_blockinstrs], which gives the blocks
  of the LTL function and the kind of their instructions.
  - The signature, the stack size and the entry point of the LTL
    function, and the block of a node: the entry block at the entry
    point, which is no node of the RTL function, and the block of the
    instruction of the node at another node.
  - The instructions of the image in Linear of an LTL function
    ([Tunnelingcomplete.ltl_as_linear]): the images of the
    instructions of its blocks up to the first terminator.
  - The numbers of the pseudo-registers: they are nonnegative and
    below the length of the numbered list.  The offset of the slot of
    a pseudo-register is therefore nonnegative, even, and at most
    twice this length.
  - The size of a function ([RTLlimits.function_size]) bounds the
    weight of each of its instructions and the length of the list
    [Spillalloc.regs_of_function]. *)

Require Import Coqlib Maps AST Registers RTL Locations Conventions LTL.
Require Linear.
Require Import Completeness_transform.
Require Import Tunnelingcomplete.
Require Import RTLlimits RTLlimitscomplete_support.
Require Import Spillalloc.

(** * The LTL function *)

Lemma transf_function_sig:
  forall f env, fn_sig (fst (transf_function f env)) = RTL.fn_sig f.
Proof.
  reflexivity.
Qed.

Lemma transf_function_stacksize:
  forall f env, fn_stacksize (fst (transf_function f env)) = RTL.fn_stacksize f.
Proof.
  reflexivity.
Qed.

Lemma transf_function_entrypoint:
  forall f env,
  fn_entrypoint (fst (transf_function f env)) = Pos.succ (max_pc_function f).
Proof.
  reflexivity.
Qed.

(** The entry point is a node above the nodes of the RTL function. *)

Lemma entry_node_fresh:
  forall f, (RTL.fn_code f)!(Pos.succ (max_pc_function f)) = None.
Proof.
  intros f. destruct ((RTL.fn_code f)!(Pos.succ (max_pc_function f))) as [i | ] eqn:CODE; auto.
  generalize (max_pc_function_sound f _ _ CODE); intros LE. extlia.
Qed.

(** The block of a node: the entry block at the entry point, and the
  block of the instruction of the node at another node. *)

Lemma transf_function_code:
  forall f env pc,
  (fn_code (fst (transf_function f env)))!pc =
  if peq pc (Pos.succ (max_pc_function f))
  then Some (param_moves (number_regs (regs_of_function f)) (RTL.fn_params f)
                         (loc_parameters (RTL.fn_sig f))
             ++ Lbranch (RTL.fn_entrypoint f) :: nil)
  else option_map (transf_instr env (number_regs (regs_of_function f)) (RTL.fn_sig f))
                  (RTL.fn_code f)!pc.
Proof.
  intros f env pc. unfold transf_function; simpl.
  rewrite PTree.gsspec. destruct (peq pc (Pos.succ (max_pc_function f))); auto.
  apply PTree.gmap1.
Qed.

(** The block of an instruction of the RTL function is the block of
  its node in the LTL function. *)

Lemma transf_function_code_instr:
  forall f env pc i,
  (RTL.fn_code f)!pc = Some i ->
  (fn_code (fst (transf_function f env)))!pc
  = Some (transf_instr env (number_regs (regs_of_function f)) (RTL.fn_sig f) i).
Proof.
  intros f env pc i CODE. rewrite transf_function_code.
  destruct (peq pc (Pos.succ (max_pc_function f))) as [E | NE].
- subst pc. rewrite entry_node_fresh in CODE. discriminate.
- rewrite CODE. auto.
Qed.

(** * The image in Linear of an LTL function *)

(** An instruction of the image in Linear of the function [tf] is the
  image of an instruction of a block of [tf], up to the first
  terminator of this block. *)

Lemma in_ltl_as_linear_code:
  forall tf j,
  In j (Linear.fn_code (ltl_as_linear tf)) <->
  exists pc b i,
    (fn_code tf)!pc = Some b /\ In i (block_body b) /\ j = linear_of_ltl_instr i.
Proof.
  intros tf j. unfold ltl_as_linear; simpl. rewrite in_flat_map. split.
- intros ((pc & b) & IN & INJ). simpl in INJ.
  apply list_in_map_inv in INJ. destruct INJ as (i & E & INI).
  exists pc, b, i. split; auto. apply PTree.elements_complete; auto.
- intros (pc & b & i & CODE & INI & E). exists (pc, b). split.
  + apply PTree.elements_correct; auto.
  + simpl. subst j. apply in_map; auto.
Qed.

(** * The numbers of the pseudo-registers *)

(** The numbers that [number_regs] gives are nonnegative and below
  the length of the list. *)

Lemma number_regs_range:
  forall l r n, (number_regs l)!r = Some n -> 0 <= n < list_length_z l.
Proof.
  set (INV := fun (acc: PTree.t Z * Z) (k: Z) =>
                0 <= snd acc <= k
                /\ forall r n, (fst acc)!r = Some n -> 0 <= n < snd acc).
  assert (STEP: forall acc k x, INV acc k -> INV (number_reg acc x) (k + 1)).
  { intros acc k x (A & B). unfold number_reg.
    destruct ((fst acc)!x) as [n0 | ] eqn:G.
    - split. lia. exact B.
    - unfold INV; simpl. split. lia.
      intros r n. rewrite PTree.gsspec. destruct (peq r x).
      + intros E; inv E. lia.
      + intros G'. generalize (B r n G'). lia. }
  assert (REC: forall l acc k,
               INV acc k -> INV (fold_left number_reg l acc) (k + list_length_z l)).
  { induction l as [ | x l IH]; simpl; intros acc k I.
    - replace (k + list_length_z (@nil reg)) with k by (unfold list_length_z; simpl; lia).
      exact I.
    - rewrite list_length_z_cons.
      replace (k + (list_length_z l + 1)) with ((k + 1) + list_length_z l) by lia.
      apply IH. apply STEP; auto. }
  intros l r n G. unfold number_regs in G.
  destruct (REC l (PTree.empty Z, 0) 0) as (A & B).
  { split; simpl. lia. intros r0 n0 G0. rewrite PTree.gempty in G0. discriminate. }
  generalize (B r n G). lia.
Qed.

(** The offset of the slot of a pseudo-register is nonnegative and
  even, and the slot ends at most two words after twice the length of
  the numbered list. *)

Lemma slot_ofs_range:
  forall l r,
  0 <= slot_ofs (number_regs l) r
  /\ slot_ofs (number_regs l) r + 2 <= 2 * list_length_z l + 2.
Proof.
  intros l r. unfold slot_ofs.
  destruct ((number_regs l)!r) as [n | ] eqn:G.
- generalize (number_regs_range l r n G). lia.
- generalize (list_length_z_pos l). lia.
Qed.

Lemma slot_ofs_even:
  forall nb r, (2 | slot_ofs nb r).
Proof.
  intros nb r. unfold slot_ofs. destruct (nb!r) as [n | ].
- exists n. lia.
- exists 0. lia.
Qed.

(** * The size of a function *)

Remark list_length_z_app:
  forall (A: Type) (l1 l2: list A),
  list_length_z (l1 ++ l2) = list_length_z l1 + list_length_z l2.
Proof.
  intros A l1 l2. rewrite ! list_length_z_nat, app_length. lia.
Qed.

(** A sum grows with the weights, and it is at least the weight of
  each binding when the weights are nonnegative. *)

Remark sumw_mono:
  forall (A: Type) (w1 w2: A -> Z),
  (forall a, w1 a <= w2 a) ->
  forall l, sumw A w1 l <= sumw A w2 l.
Proof.
  intros A w1 w2 LE. induction l as [ | pi l IH]; simpl.
- lia.
- generalize (LE (snd pi)). lia.
Qed.

Remark sumw_in:
  forall (A: Type) (w: A -> Z),
  (forall a, 0 <= w a) ->
  forall l k a, In (k, a) l -> w a <= sumw A w l.
Proof.
  intros A w POS. induction l as [ | pi l IH]; simpl; intros k a IN.
- contradiction.
- destruct IN as [E | IN].
  + subst pi. simpl. generalize (sumw_pos A w POS l). lia.
  + generalize (IH k a IN) (POS (snd pi)). lia.
Qed.

(** An instruction of a function weighs at most the size of the
  function. *)

Lemma instr_weight_function_size:
  forall f pc i,
  (RTL.fn_code f)!pc = Some i -> instr_weight i <= function_size f.
Proof.
  intros f pc i CODE. unfold function_size. rewrite code_weight_sumw.
  generalize (sumw_in _ instr_weight instr_weight_pos _ pc i
                      (PTree.elements_correct _ _ CODE))
             (list_length_z_pos (RTL.fn_params f)).
  lia.
Qed.

(** An instruction reads at most as many pseudo-registers as the size
  of the function, minus one. *)

Lemma instr_uses_function_size:
  forall f pc i,
  (RTL.fn_code f)!pc = Some i ->
  list_length_z (instr_uses i) + 1 <= function_size f.
Proof.
  intros f pc i CODE. generalize (instr_weight_function_size f pc i CODE).
  unfold instr_weight. lia.
Qed.

(** The pseudo-registers of an instruction, as [regs_of_instr] lists
  them, are at most as many as the weight of the instruction. *)

Lemma regs_of_instr_length:
  forall i, list_length_z (regs_of_instr i) <= instr_weight i.
Proof.
  intros i. unfold regs_of_instr, instr_weight.
  destruct (instr_defs i); try rewrite list_length_z_cons; lia.
Qed.

(** The list [regs_of_function f] is at most as long as the size of
  [f]. *)

Lemma regs_of_function_length:
  forall f, list_length_z (regs_of_function f) <= function_size f.
Proof.
  intros f. unfold regs_of_function, function_size.
  rewrite PTree.fold_spec, code_weight_sumw.
  assert (REC: forall (l: list (positive * RTL.instruction)) (acc: list reg),
               list_length_z (fold_left (fun a p => regs_of_instr (snd p) ++ a) l acc)
               = list_length_z acc
                 + sumw _ (fun i => list_length_z (regs_of_instr i)) l).
  { induction l as [ | pi l IH]; simpl; intros acc.
    - lia.
    - rewrite IH, list_length_z_app. lia. }
  rewrite REC.
  generalize (sumw_mono _ (fun i => list_length_z (regs_of_instr i)) instr_weight
                        regs_of_instr_length (PTree.elements (RTL.fn_code f))).
  lia.
Qed.

(** The slot of a pseudo-register of the allocation computed in Coq
  ends at most two words after twice the size of the function. *)

Lemma slot_ofs_function_size:
  forall f r,
  0 <= slot_ofs (number_regs (regs_of_function f)) r
  /\ slot_ofs (number_regs (regs_of_function f)) r + 2 <= 2 * function_size f + 2.
Proof.
  intros f r.
  generalize (slot_ofs_range (regs_of_function f) r) (regs_of_function_length f). lia.
Qed.
