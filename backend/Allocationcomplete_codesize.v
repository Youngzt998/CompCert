(** Completeness of the pass [Allocation]: the size of the code of the
  register allocation computed in Coq.

  This file proves
  [Allocationcomplete_wellformed.spillalloc_code_size_bounded]: the
  LTL function that [Spillalloc.transf_function] computes from an RTL
  function [f] that is within the limits satisfies the clause
  [Tunnelingcomplete.code_size_bounded].

  The blocks of the LTL function are the block that
  [Spillalloc.transf_instr] builds for every instruction of [f] and
  the entry block.  The block of an instruction that reads [u]
  pseudo-registers has at most [2 * u + 3] instructions, and the
  entry block of a function of [p] parameters has at most
  [2 * p + 1].  The LTL function therefore has at most
  [5 * (function_size f + 1)] instructions, as
  [Tunnelingcomplete.ltl_size] counts them.  It has at most as many
  debug variables as [f]
  ([Allocationcomplete_blockinstrs.spillalloc_debug_vars]).
  [RTLlimitscomplete_bounds.wf_size_gives_code_size] gives the bound
  of the clause for these two numbers. *)

Require Import Coqlib Maps AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Import Completeness_transform.
Require Linear CleanupLabelscomplete Tunnelingcomplete.
Require Import RTLlimits RTLlimitscomplete_support RTLlimitscomplete_bounds.
Require Import Spillalloc.
Require Import Allocationcomplete_wellformed.
Require Allocationcomplete_blockinstrs.

(** * The bindings of a tree *)

(** The bindings of a tree after the addition of a binding at a key
  that the tree does not have. *)

Lemma elements_set_fresh:
  forall (A: Type) (m: PTree.t A) k v,
  m!k = None ->
  exists l1 l2,
  PTree.elements (PTree.set k v m) = l1 ++ (k, v) :: l2 /\ PTree.elements m = l1 ++ l2.
Proof.
  intros A m k v NONE.
  destruct (PTree.elements_remove k (PTree.set k v m) (PTree.gss k v m)) as (l1 & l2 & E1 & E2).
  exists l1, l2; split; auto.
  rewrite <- E2. apply PTree.elements_extensional.
  intros i. rewrite PTree.grspec. destruct (PTree.elt_eq i k).
- subst i; auto.
- rewrite PTree.gso; auto.
Qed.

(** The bindings of the image of a tree under a function. *)

Lemma elements_map1:
  forall (A B: Type) (g: A -> B) (m: PTree.t A),
  PTree.elements (PTree.map1 g m) = map (fun kv => (fst kv, g (snd kv))) (PTree.elements m).
Proof.
  intros A B g m.
  assert (F: list_forall2 (fun (i_x: positive * A) (i_y: positive * B) =>
                             fst i_x = fst i_y /\ snd i_y = g (snd i_x))
                          (PTree.elements m) (PTree.elements (PTree.map1 g m))).
  { apply PTree.elements_canonical_order' with (R := fun x y => y = g x).
    intros i. rewrite PTree.gmap1. destruct (m!i); constructor; auto. }
  revert F. generalize (PTree.elements m) (PTree.elements (PTree.map1 g m)).
  induction 1 as [ | [k x] l [k' y] l' [E1 E2] F IH]; simpl in *.
- auto.
- subst k' y. rewrite IH. auto.
Qed.

(** * The list of the blocks *)

(** The node of the entry block is no node of [f]. *)

Lemma entry_node_fresh:
  forall f, (RTL.fn_code f)!(Pos.succ (max_pc_function f)) = None.
Proof.
  intros f. destruct ((RTL.fn_code f)!(Pos.succ (max_pc_function f))) as [i|] eqn:GET; auto.
  generalize (max_pc_function_sound f _ i GET). unfold Ple. lia.
Qed.

(** The list of the blocks of the LTL function: the entry block is
  added to the list of the blocks of the instructions of [f], which
  are in the order of the instructions of [f]. *)

Lemma transf_function_elements:
  forall f env, exists l1 l2,
  PTree.elements (LTL.fn_code (fst (transf_function f env)))
  = l1 ++ (Pos.succ (max_pc_function f),
           param_moves (number_regs (regs_of_function f)) (RTL.fn_params f)
                       (loc_parameters (RTL.fn_sig f))
           ++ Lbranch (RTL.fn_entrypoint f) :: nil) :: l2
  /\ l1 ++ l2
     = map (fun pi => (fst pi,
                       transf_instr env (number_regs (regs_of_function f)) (RTL.fn_sig f) (snd pi)))
           (PTree.elements (RTL.fn_code f)).
Proof.
  intros f env. unfold transf_function; simpl.
  rewrite <- elements_map1.
  destruct (elements_set_fresh bblock
              (PTree.map1 (transf_instr env (number_regs (regs_of_function f)) (RTL.fn_sig f))
                          (RTL.fn_code f))
              (Pos.succ (max_pc_function f))
              (param_moves (number_regs (regs_of_function f)) (RTL.fn_params f)
                           (loc_parameters (RTL.fn_sig f))
               ++ Lbranch (RTL.fn_entrypoint f) :: nil))
    as (l1 & l2 & E1 & E2).
  rewrite PTree.gmap1, entry_node_fresh. auto.
  exists l1, l2; split; auto.
Qed.

(** * The lengths of the blocks *)

Remark list_length_z_nil:
  forall (A: Type), list_length_z (@nil A) = 0.
Proof.
  reflexivity.
Qed.

Remark list_length_z_app:
  forall (A: Type) (l1 l2: list A),
  list_length_z (l1 ++ l2) = list_length_z l1 + list_length_z l2.
Proof.
  induction l1 as [ | a l1 IHl1]; intros l2.
- rewrite list_length_z_nil. simpl. lia.
- change ((a :: l1) ++ l2) with (a :: (l1 ++ l2)). rewrite ! list_length_z_cons, IHl1. lia.
Qed.

(** The instructions of a block up to its first terminator. *)

Lemma block_body_length:
  forall b, list_length_z (Tunnelingcomplete.block_body b) <= list_length_z b.
Proof.
  assert (N: forall b, (length (Tunnelingcomplete.block_body b) <= length b)%nat).
  { induction b as [ | a b IHb]; simpl.
    - lia.
    - destruct (Tunnelingcomplete.is_terminator a); simpl; lia. }
  intros b. rewrite ! list_length_z_nat. generalize (N b). lia.
Qed.

Section BLOCKS.

Variable env: regenv.
Variable nb: PTree.t Z.
Variable fsig: signature.

(** The moves of a block. *)

Lemma reloads_length:
  forall rl ml, list_length_z (reloads nb rl ml) <= list_length_z rl.
Proof.
  assert (N: forall rl ml, (length (reloads nb rl ml) <= length rl)%nat).
  { induction rl as [ | r rl IHrl]; simpl; intros ml.
    - lia.
    - destruct ml as [ | [m|] ml]; simpl; try lia; generalize (IHrl ml); lia. }
  intros rl ml. rewrite ! list_length_z_nat. generalize (N rl ml). lia.
Qed.

Lemma arg_moves_length:
  forall args locs, list_length_z (arg_moves nb args locs) <= 2 * list_length_z args.
Proof.
  assert (N: forall args locs, (length (arg_moves nb args locs) <= 2 * length args)%nat).
  { induction args as [ | a args IHargs]; simpl; intros locs.
    - lia.
    - destruct locs as [ | [[m | sl ofs ty] | hi lo] locs]; simpl; try lia;
      generalize (IHargs locs); lia. }
  intros args locs. rewrite ! list_length_z_nat. generalize (N args locs). lia.
Qed.

Lemma param_moves_length:
  forall params locs, list_length_z (param_moves nb params locs) <= 2 * list_length_z params.
Proof.
  assert (N: forall params locs, (length (param_moves nb params locs) <= 2 * length params)%nat).
  { induction params as [ | p params IHparams]; simpl; intros locs.
    - lia.
    - destruct locs as [ | [[m | sl ofs ty] | hi lo] locs]; simpl; try lia;
      generalize (IHparams locs); lia. }
  intros params locs. rewrite ! list_length_z_nat. generalize (N params locs). lia.
Qed.

(** The two forms of the block of an operation: the block of a move,
  and the block of another operation. *)

Lemma transf_instr_op:
  forall op args res s,
  (exists a,
     op = Omove /\ args = a :: nil
     /\ transf_instr env nb fsig (Iop op args res s)
        = reload nb a (first_of_class (env a) int_scratch float_scratch)
          :: spill nb (first_of_class (env a) int_scratch float_scratch) res
          :: Lbranch s :: nil)
  \/ transf_instr env nb fsig (Iop op args res s)
     = (let (cargs, cres) := mregs_for_operation op in
        let excl := somes cargs ++ somes (cres :: nil) in
        let ml := scratch_regs (map env args) cargs excl in
        let mres :=
          match cres with
          | Some m => m
          | None =>
              if two_address_op op then hd AX (regs_of ml)
              else first_of_class (env res) (remove_regs excl int_scratch)
                                            (remove_regs excl float_scratch)
          end in
        reloads nb args ml ++ Lop op (regs_of ml) mres :: spill nb mres res :: Lbranch s :: nil).
Proof.
  intros op args res s.
  destruct op; try (right; reflexivity).
  destruct args as [ | a [ | b args]]; try (right; reflexivity).
  left; exists a; auto.
Qed.

(** The block of an instruction that reads [u] pseudo-registers has
  at most [2 * u + 3] instructions. *)

Ltac block_length :=
  cbv zeta;
  repeat match goal with
  | |- context [reloads nb ?rl ?ml] =>
      generalize (reloads_length rl ml); generalize (reloads nb rl ml); intros ? ?
  | |- context [arg_moves nb ?args ?locs] =>
      generalize (arg_moves_length args locs); generalize (arg_moves nb args locs); intros ? ?
  end;
  rewrite ? list_length_z_app, ? list_length_z_cons, ? list_length_z_nil in *;
  lia.

Lemma transf_instr_length:
  forall i,
  list_length_z (transf_instr env nb fsig i) <= 2 * list_length_z (instr_uses i) + 3.
Proof.
  intros i.
  destruct i as [s | op args res s | chunk addr args dst s | chunk addr args src s
                | sg ros args res s | sg ros args | ef args res s | cond args s1 s2
                | arg tbl | optarg].
- (* Inop *)
  cbn [transf_instr instr_uses]. block_length.
- (* Iop *)
  cbn [instr_uses]. generalize (list_length_z_pos args); intros POS.
  destruct (transf_instr_op op args res s) as [(a & E1 & E2 & E3) | E3]; rewrite E3.
  + subst args. block_length.
  + destruct (mregs_for_operation op) as [cargs cres]. block_length.
- (* Iload *)
  cbn [transf_instr instr_uses]. generalize (list_length_z_pos args); intros POS.
  block_length.
- (* Istore *)
  cbn [transf_instr instr_uses]. generalize (list_length_z_pos args); intros POS.
  block_length.
- (* Icall *)
  generalize (list_length_z_pos args); intros POS.
  destruct ros as [r | id]; cbn [transf_instr callee_of instr_uses]; block_length.
- (* Itailcall *)
  generalize (list_length_z_pos args); intros POS.
  destruct ros as [r | id]; cbn [transf_instr callee_of instr_uses]; block_length.
- (* Ibuiltin *)
  cbn [transf_instr instr_uses]. unfold transf_builtin.
  generalize (list_length_z_pos (params_of_builtin_args args)); intros POS.
  destruct (mregs_for_builtin ef) as [cargs cres]. destruct res; block_length.
- (* Icond *)
  cbn [transf_instr instr_uses]. generalize (list_length_z_pos args); intros POS.
  block_length.
- (* Ijumptable *)
  cbn [transf_instr instr_uses]. block_length.
- (* Ireturn *)
  destruct optarg as [r | ]; cbn [transf_instr instr_uses]; block_length.
Qed.

(** The entry block of a function of [p] parameters has at most
  [2 * p + 1] instructions. *)

Lemma entry_block_length:
  forall params locs s,
  list_length_z (param_moves nb params locs ++ Lbranch s :: nil)
  <= 2 * list_length_z params + 1.
Proof.
  intros params locs s.
  rewrite list_length_z_app, list_length_z_cons, list_length_z_nil.
  generalize (param_moves_length params locs). lia.
Qed.

End BLOCKS.

(** * The number of instructions of the LTL function *)

(** [Tunnelingcomplete.ltl_size] is one plus the sum, over the blocks
  of the code, of two plus the number of instructions of the block up
  to its first terminator. *)

Lemma ltl_size_sumw:
  forall tf,
  Tunnelingcomplete.ltl_size tf
  = 1 + sumw bblock (fun b => 2 + list_length_z (Tunnelingcomplete.block_body b))
             (PTree.elements (LTL.fn_code tf)).
Proof.
  intros tf. unfold Tunnelingcomplete.ltl_size. f_equal.
Qed.

Lemma ltl_size_pos:
  forall tf, 0 <= Tunnelingcomplete.ltl_size tf.
Proof.
  intros tf. rewrite ltl_size_sumw.
  assert (POS: 0 <= sumw bblock (fun b => 2 + list_length_z (Tunnelingcomplete.block_body b))
                         (PTree.elements (LTL.fn_code tf))).
  { apply sumw_pos. intros b.
    generalize (list_length_z_pos (Tunnelingcomplete.block_body b)). lia. }
  lia.
Qed.

(** The block of an instruction counts for at most five times the
  weight of the instruction. *)

Lemma sumw_blocks_le:
  forall env nb fsig (l: list (positive * RTL.instruction)),
  sumw bblock (fun b => 2 + list_length_z (Tunnelingcomplete.block_body b))
       (map (fun pi => (fst pi, transf_instr env nb fsig (snd pi))) l)
  <= 5 * sumw RTL.instruction instr_weight l.
Proof.
  induction l as [ | pi l IHl]; cbn [map sumw fst snd].
- lia.
- generalize (transf_instr_length env nb fsig (snd pi))
             (block_body_length (transf_instr env nb fsig (snd pi))).
  unfold instr_weight in *. lia.
Qed.

(** The LTL function has at most [5 * (function_size f + 1)]
  instructions. *)

Theorem spillalloc_ltl_size:
  forall f env,
  Tunnelingcomplete.ltl_size (fst (transf_function f env)) <= 5 * (function_size f + 1).
Proof.
  intros f env. rewrite ltl_size_sumw.
  destruct (transf_function_elements f env) as (l1 & l2 & E1 & E2). rewrite E1.
  generalize (sumw_blocks_le env (number_regs (regs_of_function f)) (RTL.fn_sig f)
                             (PTree.elements (RTL.fn_code f))).
  rewrite <- E2, <- code_weight_sumw. rewrite ! sumw_app. cbn [sumw snd].
  generalize (block_body_length
                (param_moves (number_regs (regs_of_function f)) (RTL.fn_params f)
                             (loc_parameters (RTL.fn_sig f))
                 ++ Lbranch (RTL.fn_entrypoint f) :: nil))
             (entry_block_length (number_regs (regs_of_function f)) (RTL.fn_params f)
                                 (loc_parameters (RTL.fn_sig f))
                                 (RTL.fn_entrypoint f))
             (list_length_z_pos (RTL.fn_params f)).
  unfold function_size. lia.
Qed.

(** * The clause *)

(** [CleanupLabelscomplete.code_size_fits] passes to smaller numbers. *)

Lemma code_size_fits_mono:
  forall k n k' n',
  0 <= k <= k' -> 0 <= n <= n' ->
  CleanupLabelscomplete.code_size_fits k' n' -> CleanupLabelscomplete.code_size_fits k n.
Proof.
  unfold CleanupLabelscomplete.code_size_fits; intros k n k' n' K N FITS.
  generalize callee_save_count_bound; intros (CS0 & CS1).
  assert (M1: k * n <= k' * n') by (apply Z.mul_le_mono_nonneg; lia).
  assert (M2: (1 + CleanupLabelscomplete.callee_save_count) * (k * n)
              <= (1 + CleanupLabelscomplete.callee_save_count) * (k' * n'))
    by (apply Z.mul_le_mono_nonneg_l; lia).
  lia.
Qed.

Theorem spillalloc_code_size_bounded_holds:
  spillalloc_code_size_bounded.
Proof.
  intros f env WFF LIM WT. unfold Tunnelingcomplete.code_size_bounded.
  generalize (wf_size_gives_code_size f (wfl_size _ _ LIM)).
  apply code_size_fits_mono.
- generalize (Allocationcomplete_blockinstrs.spillalloc_debug_vars f env).
  generalize (list_length_z_pos
                (nodup peq (flat_map CleanupLabelscomplete.debug_setvar_ident
                              (Linear.fn_code (Tunnelingcomplete.ltl_as_linear
                                                 (fst (transf_function f env))))))).
  unfold CleanupLabelscomplete.debug_var_count. lia.
- generalize (spillalloc_ltl_size f env) (ltl_size_pos (fst (transf_function f env))). lia.
Qed.
