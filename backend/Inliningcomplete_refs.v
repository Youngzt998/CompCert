(** Completeness of the pass [Inlining]: the instructions of a described
  function are well formed and name usable identifiers. *)

Require Import Coqlib Maps Errors Integers.
Require Import AST Linking.
Require Import Op Registers RTL RTLtyping.
Require Import Completeness Completeness_transform.
Require Import Asmgencomplete Tailcallcomplete.
Require Import Inlining Inliningspec Inliningcomplete.
Require Import Inliningcomplete_support.

(** The instruction at a node of a copy: it is well formed, and it
  names the identifiers and calls the functions that the instruction
  copied names and calls. *)

Lemma tr_instr_instrs_refs:
  forall (p p': program) fenv stk ctx pc i c i',
  tr_instr fenv stk ctx pc i c ->
  c!(spc ctx pc) = Some i' ->
  wf_instr i ->
  (forall id, In id (instr_globals i) -> global_usable p id) ->
  instr_calls_usable p i ->
  (forall id, global_usable p id -> global_usable p' id) ->
  (forall id sg, call_usable p id sg -> call_usable p' id sg) ->
  wf_instr i'
  /\ (forall id, In id (instr_globals i') -> global_usable p' id)
  /\ instr_calls_usable p' i'.
Proof.
  intros p p' fenv stk ctx pc i c i' TI A WF GI CI GU CU.
  inv TI;
  repeat match goal with
  | H1: ?c0 ! ?n = Some ?x, H2: ?c0 ! ?n = Some ?y |- _ =>
      assert (x = y) by congruence; clear H2; subst
  end.
- (* nop *)
  simpl; intuition.
- (* op *)
  simpl in *. unfold sop. rewrite globals_shift_stack_operation.
  split. apply wf_operation_shift; auto. split; auto.
- (* load *)
  simpl in *. unfold saddr. rewrite globals_shift_stack_addressing. auto.
- (* store *)
  simpl in *. unfold saddr. rewrite globals_shift_stack_addressing. auto.
- (* call *)
  destruct ros; simpl in *; intuition.
- (* call, expanded *)
  simpl; intuition.
- (* tail call *)
  destruct ros; simpl in *; intuition.
- (* tail call turned into a call *)
  destruct ros; simpl in *; intuition.
- (* tail call, expanded *)
  simpl; intuition.
- (* builtin *)
  split. apply wf_instr_sbuiltin.
  simpl in *. rewrite globals_sbuiltinargs. auto.
- (* cond *)
  simpl; intuition.
- (* jumptable *)
  simpl; intuition.
- (* return *)
  simpl; intuition.
- (* return, in a copy with a return point *)
  destruct rinfo as [rpc rreg]. destruct or; simpl; intuition.
Qed.

Theorem described_instrs_refs_holds:
  forall p p' env f F,
  (forall id g, In (id, Gfun (Internal g)) p.(prog_defs) ->
     (forall pc i, g.(fn_code)!pc = Some i -> wf_instr i) /\ references_usable p g) ->
  (forall id, global_usable p id -> global_usable p' id) ->
  (forall id sg, call_usable p id sg -> call_usable p' id sg) ->
  output_described p env f F ->
  (forall pc i, F.(fn_code)!pc = Some i -> wf_instr i) /\ references_usable p' F.
Proof.
  intros p p' env f F INT GU CU (SIG & CTX0 & (N & ND)).
  assert (NODE: forall pc i, F.(fn_code)!pc = Some i ->
            wf_instr i
            /\ (forall id, In id (instr_globals i) -> global_usable p' id)
            /\ instr_calls_usable p' i).
  { intros pc i A. generalize (ND pc i A); intros D.
    destruct D as [ctx h pc0 i0 i' CD LE A0 A' | pc0 a d n].
    - destruct (cd_internal _ _ _ _ _ CD) as [idh INH].
      destruct (INT idh h INH) as [WFH RUH].
      destruct (RUH pc0 i0 A0) as [GI CI].
      eapply tr_instr_instrs_refs with (p := p) (i := i0); eauto.
      eapply tr_funbody_instr; eauto. apply (cd_body _ _ _ _ _ CD).
    - simpl. split. exact I. split. intros; contradiction. exact I. }
  split.
  - intros pc i A. apply (NODE pc i A).
  - intros pc i A. destruct (NODE pc i A) as (_ & G & C). split; auto.
Qed.
