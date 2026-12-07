(** Limits of the back end on RTL: the lemmas that the proofs of the
  statements of [RTLlimitscomplete] on the passes share.

  The two clauses of [RTLlimits.wf_limits_function] read three things
  of an instruction: its weight, the variable that it names if it is
  a builtin [EF_debug 2], and its signature if it is a call or a tail
  call.  [instr_limits_kept i i'] says that the instruction [i'] has
  at most the weight of the instruction [i], names no debug variable
  that [i] does not name, and satisfies the condition on its
  signature if [i] does.  This file proves:
  - [wf_limits_function_kept]: a function [f'] is within the limits
    for a budget when a function [f] is, if [f'] has the signature
    and the parameters of [f] and every instruction of [f'] is
    related by [instr_limits_kept] to an instruction of [f], at a
    node of [f] that determines the node of [f'];
  - [wf_limits_function_kept_same_node]: the same, for two
    instructions at the same node;
  - [instr_limits_kept_refl], [instr_limits_kept_least] and
    [instr_limits_kept_wt]: an instruction is related to itself;
    every instruction is related to an instruction that reads four
    registers at most, names no debug variable and satisfies the
    condition on its signature; an [Inop] and a well-typed operation,
    load, store or conditional branch are such instructions;
  - [wf_limits_program_rel]: a program [tp] is within the limits when
    a program [p] is, if the internal functions of [tp] are images of
    those of [p], as [Completeness_transform.program_rel] says, and
    the image of a function that is within the limits is within the
    limits;
  - [keeps_limits_transform_program]: [RTLlimits.keeps_limits] for a
    pass that cannot fail and that applies one function to every
    internal function. *)

Require Import Coqlib Maps Errors AST Op RTL RTLtyping.
Require Import Completeness_transform.
Require Import RTLlimits.

(** * Sums over the bindings of a tree *)

Section SUM.

Variable A: Type.
Variable w: A -> Z.

(** The sum of the weights [w] of the values of a list of bindings. *)

Fixpoint sumw (l: list (positive * A)) : Z :=
  match l with
  | nil => 0
  | pi :: l' => w (snd pi) + sumw l'
  end.

Lemma fold_left_sumw:
  forall l n,
  fold_left (fun n (pi: positive * A) => n + w (snd pi)) l n = n + sumw l.
Proof.
  induction l as [|pi l IHl]; simpl; intros n. lia. rewrite IHl. lia.
Qed.

Lemma sumw_app:
  forall l1 l2, sumw (l1 ++ l2) = sumw l1 + sumw l2.
Proof.
  induction l1 as [|pi l1 IHl1]; simpl; intros l2. auto. rewrite IHl1. lia.
Qed.

Hypothesis w_pos: forall a, 0 <= w a.

Lemma sumw_pos:
  forall l, 0 <= sumw l.
Proof.
  induction l as [|pi l IHl]; simpl. lia. generalize (w_pos (snd pi)). lia.
Qed.

(** If every binding of [l'] comes from a binding of [l] of at least
  its weight, at a key that determines the key of [l'], and the keys
  of [l'] are distinct, the sum over [l'] is at most the sum over
  [l]. *)

Lemma sumw_le:
  forall (h: positive -> option positive) (l': list (positive * A)),
  list_norepet (map fst l') ->
  forall l,
  (forall k' a', In (k', a') l' ->
   exists k a, In (k, a) l /\ h k = Some k' /\ w a' <= w a) ->
  sumw l' <= sumw l.
Proof.
  intros h. induction l' as [|[k' a'] l' IH]; simpl; intros NR l FROM.
- apply sumw_pos.
- inv NR.
  destruct (FROM k' a' (or_introl eq_refl)) as (k & a & IN & HK & W).
  destruct (in_split _ _ IN) as (l1 & l2 & EQ). subst l.
  assert (LE: sumw l' <= sumw (l1 ++ l2)).
  { apply IH; auto. intros k2' a2' IN2.
    destruct (FROM k2' a2' (or_intror IN2)) as (k2 & a2 & IN2x & HK2 & W2).
    exists k2, a2; split; auto.
    apply in_app_or in IN2x. apply in_or_app.
    destruct IN2x as [IN1 | [EQ | IN3]]; auto.
    inv EQ. assert (k' = k2') by congruence. subst k2'.
    elim H1. change k' with (fst (k', a2')). apply in_map; auto. }
  rewrite sumw_app in *. simpl. lia.
Qed.

End SUM.

Lemma list_length_z_sumw:
  forall (A: Type) (l: list (positive * A)), list_length_z l = sumw A (fun _ => 1) l.
Proof.
  induction l as [|pi l IHl].
- reflexivity.
- rewrite list_length_z_cons, IHl. cbn [sumw]. lia.
Qed.

(** * The weight of a code *)

Lemma code_weight_sumw:
  forall c, code_weight c = sumw instruction instr_weight (PTree.elements c).
Proof.
  intros. unfold code_weight. rewrite PTree.fold_spec.
  change (fold_left (fun n (pi: positive * instruction) => n + instr_weight (snd pi))
                    (PTree.elements c) 0
          = sumw instruction instr_weight (PTree.elements c)).
  rewrite fold_left_sumw. lia.
Qed.

(** The least weight of an instruction is five. *)

Lemma instr_weight_least:
  forall i, 5 <= instr_weight i.
Proof.
  intros. unfold instr_weight. lia.
Qed.

Lemma instr_weight_pos:
  forall i, 0 <= instr_weight i.
Proof.
  intros. generalize (instr_weight_least i). lia.
Qed.

(** If every instruction of the code [c'] comes from an instruction
  of the code [c] of at least its weight, at a node that determines
  the node of [c'], the weight of [c'] is at most the weight of [c]. *)

Lemma code_weight_le:
  forall (h: positive -> option positive) (c c': code),
  (forall pc' i', c'!pc' = Some i' ->
   exists pc i, c!pc = Some i /\ h pc = Some pc' /\ instr_weight i' <= instr_weight i) ->
  code_weight c' <= code_weight c.
Proof.
  intros h c c' FROM. rewrite !code_weight_sumw.
  apply sumw_le with (h := h).
- exact instr_weight_pos.
- apply PTree.elements_keys_norepet.
- intros k' a' IN. apply PTree.elements_complete in IN.
  destruct (FROM _ _ IN) as (pc & i & G & HK & W).
  exists pc, i; split; auto. apply PTree.elements_correct; auto.
Qed.

(** * The debug variables of a code *)

Lemma fold_set_in:
  forall (l: list ident) (s: PTree.t unit) v,
  (fold_left (fun s v => PTree.set v tt s) l s)!v = Some tt <-> In v l \/ s!v = Some tt.
Proof.
  induction l as [|x l IHl]; simpl; intros s v.
- tauto.
- rewrite IHl. rewrite PTree.gsspec. destruct (peq v x).
  + subst x. tauto.
  + split; intros [K | K]; auto. destruct K as [K | K]; auto. congruence.
Qed.

(** The set [debug_vars c] holds the variables that the instructions
  of [c] name. *)

Lemma debug_vars_charact:
  forall c v,
  (debug_vars c)!v = Some tt <-> exists pc i, c!pc = Some i /\ In v (debug_setvar_ident i).
Proof.
  intros c.
  set (P := fun (m: code) (s: PTree.t unit) =>
              forall v, s!v = Some tt <->
                        exists pc i, m!pc = Some i /\ In v (debug_setvar_ident i)).
  change (P c (debug_vars c)). unfold debug_vars.
  apply PTree_Properties.fold_rec; unfold P.
- intros m m' a EXT IH v. rewrite IH. split; intros (pc & i & G & IN); exists pc, i.
  + rewrite <- EXT; auto.
  + rewrite EXT; auto.
- intros v. rewrite PTree.gempty. split. discriminate.
  intros (pc & i & G & IN). rewrite PTree.gempty in G. discriminate.
- intros m a k i0 NONE FINAL IH v. rewrite fold_set_in. rewrite IH. split.
  + intros [IN | (pc & i & G & IN)].
    * exists k, i0. rewrite PTree.gss. auto.
    * exists pc, i. rewrite PTree.gso by congruence. auto.
  + intros (pc & i & G & IN). rewrite PTree.gsspec in G. destruct (peq pc k).
    * inv G. auto.
    * right. exists pc, i; auto.
Qed.

(** If every instruction of [c'] names no variable that an
  instruction of [c] does not name, [c'] has at most as many debug
  variables as [c]. *)

Lemma debug_vars_le:
  forall (c c': code),
  (forall pc' i', c'!pc' = Some i' ->
   exists pc i, c!pc = Some i /\ incl (debug_setvar_ident i') (debug_setvar_ident i)) ->
  list_length_z (PTree.elements (debug_vars c')) <= list_length_z (PTree.elements (debug_vars c)).
Proof.
  intros c c' FROM. rewrite !list_length_z_sumw.
  apply sumw_le with (h := fun v => Some v).
- intros; simpl; lia.
- apply PTree.elements_keys_norepet.
- intros v u IN. apply PTree.elements_complete in IN. destruct u.
  apply debug_vars_charact in IN. destruct IN as (pc' & i' & G' & IN').
  destruct (FROM _ _ G') as (pc & i & G & E). apply E in IN'.
  exists v, tt. split; [ | split; [reflexivity | simpl; lia]].
  apply PTree.elements_correct. apply debug_vars_charact. exists pc, i; auto.
Qed.

(** * The clause on the size *)

(** The clause on the size passes from a function to a function that
  has neither a larger size nor more debug variables. *)

Lemma wf_size_le:
  forall B f f',
  function_size f' <= function_size f ->
  debug_var_count f' <= debug_var_count f ->
  wf_size B f -> wf_size B f'.
Proof.
  unfold wf_size; intros B f f' FS DV SIZE.
  assert (FS0: 0 <= function_size f').
  { unfold function_size. rewrite code_weight_sumw.
    generalize (list_length_z_pos (fn_params f'))
               (sumw_pos _ _ instr_weight_pos (PTree.elements (fn_code f'))).
    lia. }
  assert (DV0: 0 <= debug_var_count f').
  { unfold debug_var_count.
    generalize (list_length_z_pos (PTree.elements (debug_vars (fn_code f')))). lia. }
  assert (M: (function_size f' + 1) * (debug_var_count f' + 1)
             <= (function_size f + 1) * (debug_var_count f + 1)).
  { apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

(** * A function whose instructions come from those of another *)

(** What the two clauses read of the instruction [i'] is within what
  they read of the instruction [i]: [i'] has at most the weight of
  [i], names no debug variable that [i] does not name, and satisfies
  the condition on its signature if [i] does. *)

Definition instr_limits_kept (i i': instruction) : Prop :=
  instr_weight i' <= instr_weight i
  /\ incl (debug_setvar_ident i') (debug_setvar_ident i)
  /\ (instr_sig_ok i -> instr_sig_ok i').

(** [h] maps a node of [f] to the node of [f'] that holds the image
  of its instruction, if there is one. *)

Lemma wf_limits_function_kept:
  forall (h: node -> option node) B f f',
  fn_sig f' = fn_sig f ->
  fn_params f' = fn_params f ->
  (forall pc' i', (fn_code f')!pc' = Some i' ->
   exists pc i, (fn_code f)!pc = Some i /\ h pc = Some pc' /\ instr_limits_kept i i') ->
  wf_limits_function B f -> wf_limits_function B f'.
Proof.
  intros h B f f' SIG PAR CODE [SIZE [FSIG ISIG]].
  constructor.
- apply wf_size_le with f; auto.
  + unfold function_size. rewrite PAR.
    assert (LE: code_weight (fn_code f') <= code_weight (fn_code f)).
    { apply code_weight_le with h. intros pc' i' G.
      destruct (CODE _ _ G) as (pc & i & A & HK & (W & D & S)). exists pc, i; auto. }
    lia.
  + unfold debug_var_count. apply debug_vars_le. intros pc' i' G.
    destruct (CODE _ _ G) as (pc & i & A & HK & (W & D & S)). exists pc, i; auto.
- split.
  + rewrite SIG; auto.
  + intros pc' i' G.
    destruct (CODE _ _ G) as (pc & i & A & HK & (W & D & S)). apply S. eapply ISIG; eauto.
Qed.

(** The case of a function [f'] that holds the image of an
  instruction of [f] at the node of this instruction. *)

Lemma wf_limits_function_kept_same_node:
  forall B f f',
  fn_sig f' = fn_sig f ->
  fn_params f' = fn_params f ->
  (forall pc i', (fn_code f')!pc = Some i' ->
   exists i, (fn_code f)!pc = Some i /\ instr_limits_kept i i') ->
  wf_limits_function B f -> wf_limits_function B f'.
Proof.
  intros B f f' SIG PAR CODE.
  apply wf_limits_function_kept with (h := fun pc => Some pc); auto.
  intros pc i' G. destruct (CODE pc i' G) as (i & A & K). exists pc, i; auto.
Qed.

(** * Instructions that are related *)

Lemma instr_limits_kept_refl:
  forall i, instr_limits_kept i i.
Proof.
  intros i. split. lia. split. apply incl_refl. auto.
Qed.

(** An instruction that reads four registers at most has the least
  weight.  If it names no debug variable and satisfies the condition
  on its signature, every instruction is related to it. *)

Lemma instr_limits_kept_least:
  forall i i',
  list_length_z (instr_uses i') <= 4 ->
  debug_setvar_ident i' = nil ->
  instr_sig_ok i' ->
  instr_limits_kept i i'.
Proof.
  intros i i' USES DBG SIG. split; [ | split].
- generalize (instr_weight_least i). unfold instr_weight. lia.
- rewrite DBG. apply incl_nil_l.
- auto.
Qed.

(** An addressing mode and a condition have two arguments at most,
  and an operation has four at most. *)

Lemma addressing_arity:
  forall tyA addr, list_length_z (type_of_addressing_gen tyA addr) <= 2.
Proof.
  intros tyA addr. rewrite list_length_z_nat. destruct addr; simpl; lia.
Qed.

Lemma condition_arity:
  forall cond, list_length_z (type_of_condition cond) <= 2.
Proof.
  intros cond. rewrite list_length_z_nat. destruct cond; simpl; lia.
Qed.

Lemma operation_arity:
  forall op, list_length_z (fst (type_of_operation op)) <= 4.
Proof.
  intros op.
  destruct op; simpl;
  try (rewrite list_length_z_nat; simpl; lia);
  try (generalize (addressing_arity Tint a); unfold type_of_addressing32; lia);
  try (generalize (addressing_arity Tlong a); unfold type_of_addressing64; lia).
- generalize (condition_arity cond); lia.
- rewrite !list_length_z_cons. generalize (condition_arity c); lia.
Qed.

(** A well-typed operation, load, store or conditional branch reads
  four registers at most. *)

Lemma wt_instr_uses:
  forall f env i,
  wt_instr f env i ->
  match i with
  | Iop _ _ _ _ | Iload _ _ _ _ _ | Istore _ _ _ _ _ | Icond _ _ _ _ =>
      list_length_z (instr_uses i) <= 4
  | _ => True
  end.
Proof.
  intros f env i WT. inv WT; auto; simpl.
- rewrite list_length_z_nat; simpl; lia.
- rewrite <- (list_length_z_map env args), H0. apply operation_arity.
- rewrite <- (list_length_z_map env args), H.
  generalize (addressing_arity Tptr addr). unfold type_of_addressing. lia.
- rewrite list_length_z_cons, <- (list_length_z_map env args), H.
  generalize (addressing_arity Tptr addr). unfold type_of_addressing. lia.
- rewrite <- (list_length_z_map env args), H.
  generalize (condition_arity cond). lia.
Qed.

(** Every instruction is related to an [Inop] and to a well-typed
  operation, load, store or conditional branch. *)

Lemma instr_limits_kept_wt:
  forall f env i i',
  wt_instr f env i' ->
  match i' with
  | Inop _ | Iop _ _ _ _ | Iload _ _ _ _ _ | Istore _ _ _ _ _ | Icond _ _ _ _ => True
  | _ => False
  end ->
  instr_limits_kept i i'.
Proof.
  intros f env i i' WT SHAPE. generalize (wt_instr_uses f env i' WT); intros USES.
  destruct i'; try contradiction;
  apply instr_limits_kept_least; auto; simpl; auto.
  rewrite list_length_z_nat; simpl; lia.
Qed.

(** * Programs *)

(** [tp] is a program whose definitions are the images of the
  definitions of [p], where [R] relates an internal function to its
  image. *)

Lemma wf_limits_program_rel:
  forall (R: function -> function -> Prop) B (p tp: program),
  program_rel R p tp ->
  (forall id f tf,
   In (id, Gfun (Internal f)) (prog_defs p) ->
   In (id, Gfun (Internal tf)) (prog_defs tp) ->
   R f tf ->
   wf_limits_function B f -> wf_limits_function B tf) ->
  wf_limits B p -> wf_limits B tp.
Proof.
  intros R B p tp REL FUN LIM id tf TIN.
  destruct (program_rel_internal_inv REL id tf TIN) as (f & IN & RF).
  apply (FUN id f tf IN TIN RF). apply LIM with id; auto.
Qed.

(** A pass that cannot fail and that applies the function [tf] to
  every internal function. *)

Lemma keeps_limits_transform_program:
  forall (tf: function -> function),
  (forall B f, wf_limits_function B f -> wf_limits_function B (tf f)) ->
  keeps_limits (fun p => OK (transform_program (transf_fundef tf) p)).
Proof.
  intros tf FUN B p p' WF LIM EQ. inv EQ.
  apply wf_limits_program_rel with (R := fun f f' => f' = tf f) (p := p); auto.
- apply transform_program_rel.
- intros id f f' IN TIN E LIMF. subst f'. apply FUN; auto.
Qed.
