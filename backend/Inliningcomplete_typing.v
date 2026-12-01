(** Completeness of the pass [Inlining]: a described function is well
  typed by the typing environment of its description. *)

Require Import Coqlib Maps Errors Integers.
Require Import AST Linking.
Require Import Op Registers RTL RTLtyping.
Require Import Completeness Completeness_transform.
Require Import Asmgencomplete Tailcallcomplete.
Require Import Inlining Inliningspec Inliningcomplete.
Require Import Inliningcomplete_support.

(** The instruction at a node of a copy is well typed. *)

Lemma copy_node_wt:
  forall p env F ctx h pc i i',
  (forall id g, In (id, Gfun (Internal g)) p.(prog_defs) -> exists envg, wt_function g envg) ->
  copy_data p env F ctx h ->
  h.(fn_code)!pc = Some i ->
  F.(fn_code)!(spc ctx pc) = Some i' ->
  wt_instr F env i'.
Proof.
  intros p env F ctx h pc i i' TYP CD A B.
  destruct (cd_env _ _ _ _ _ CD) as (envh & WTH & AG).
  assert (MR := cd_mreg _ _ _ _ _ CD).
  assert (RI := cd_retinfo _ _ _ _ _ CD).
  assert (TB := cd_body _ _ _ _ _ CD).
  assert (TI := tr_funbody_instr _ _ _ _ _ _ _ TB A).
  assert (WTI := wt_instrs _ _ WTH pc i A).
  assert (USE: forall r, In r (instr_uses i) -> env (sreg ctx r) = envh r).
  { intros r IN. apply AG. rewrite MR. eapply max_reg_function_use; eauto. }
  assert (DEF: forall r, instr_defs i = Some r -> env (sreg ctx r) = envh r).
  { intros r IN. apply AG. rewrite MR. eapply max_reg_function_def; eauto. }
  assert (VS: forall s, valid_successor h s -> valid_successor F (spc ctx s)).
  { intros s V. eapply shifted_successor_valid; eauto. }
  assert (ENTRY: forall id g ctx',
            (funenv_program p)!id = Some g ->
            tr_funbody (funenv_program p) F.(fn_stacksize) ctx' g F.(fn_code) ->
            valid_successor F (spc ctx' g.(fn_entrypoint))).
  { intros id g ctx' FE TB'.
    destruct (TYP id g (funenv_program_internal _ _ _ FE)) as [envg WTG].
    eapply shifted_successor_valid; eauto. apply (wt_entrypoint _ _ WTG). }
  unfold retinfo_ok in RI.
  inv TI;
  repeat match goal with
  | H1: ?c0 ! ?n = Some ?x, H2: ?c0 ! ?n = Some ?y |- _ =>
      assert (x = y) by congruence; clear H2; subst
  end;
  try match goal with
  | H: retinfo ctx = _ |- _ => rewrite H in RI
  end;
  inv WTI; simpl in USE, DEF.
- (* nop *)
  apply wt_Inop; auto.
- (* move *)
  unfold sop; simpl. apply wt_Iopmove; auto.
  rewrite DEF by auto. rewrite USE by auto. auto.
- (* op *)
  apply wt_Iop; auto.
  + unfold sop. rewrite sop_move. auto.
  + unfold sop. rewrite type_shift_stack_operation.
    rewrite sregs_types with (envh := envh); auto.
  + unfold sop. rewrite type_shift_stack_operation. rewrite DEF; auto.
- (* load *)
  apply wt_Iload; auto.
  + unfold saddr. rewrite type_shift_stack_addressing.
    rewrite sregs_types with (envh := envh); auto.
  + rewrite DEF; auto.
- (* store *)
  apply wt_Istore; auto.
  + unfold saddr. rewrite type_shift_stack_addressing.
    rewrite sregs_types with (envh := envh); auto.
  + rewrite USE; auto.
- (* call *)
  apply wt_Icall; auto.
  + destruct ros; simpl in *; auto. rewrite USE; auto.
  + rewrite sregs_types with (envh := envh); auto.
    intros r IN. apply USE. destruct ros; simpl; auto.
  + rewrite DEF; auto.
- (* call, expanded *)
  apply wt_Inop. eapply tr_moves_start_defined; eauto.
  eapply (ENTRY id); eauto.
- (* tail call *)
  apply wt_Itailcall; auto.
  + destruct ros; simpl in *; auto. rewrite USE; auto.
  + rewrite sregs_types with (envh := envh); auto.
    intros r IN. apply USE. destruct ros; simpl; auto.
  + congruence.
- (* tail call turned into a call *)
  destruct RI as (RT & RL & RS).
  apply wt_Icall; auto.
  + destruct ros; simpl in *; auto. rewrite USE; auto.
  + rewrite sregs_types with (envh := envh); auto.
    intros r IN. apply USE. destruct ros; simpl; auto.
  + rewrite RT. unfold proj_sig_res. congruence.
- (* tail call, expanded *)
  apply wt_Inop. eapply tr_moves_start_defined; eauto.
  eapply (ENTRY id); eauto.
- (* builtin *)
  apply wt_Ibuiltin; auto.
  + rewrite type_sbuiltinargs with (env := envh); auto.
  + rewrite type_sbuiltinres with (env := envh); auto.
    intros r E. subst res. apply DEF; auto.
- (* cond *)
  apply wt_Icond; auto.
  rewrite sregs_types with (envh := envh); auto.
- (* jumptable *)
  apply wt_Ijumptable; auto.
  + rewrite USE; auto.
  + intros s IN. apply list_in_map_inv in IN. destruct IN as (s0 & E & IN). subst s. auto.
  + rewrite list_length_z_map. auto.
- (* return without value *)
  simpl. apply wt_Ireturn_none. congruence.
- (* return of a value *)
  simpl. apply wt_Ireturn_some with (ty := env (sreg ctx arg)); auto.
  + congruence.
  + rewrite USE by auto. unfold proj_sig_res in *. congruence.
- (* return without value, in a copy with a return point *)
  destruct rinfo as [rpc rreg]. destruct RI as (RT & RL & RS).
  simpl. apply wt_Inop; auto.
- (* return of a value, in a copy with a return point *)
  destruct rinfo as [rpc rreg]. destruct RI as (RT & RL & RS).
  simpl. apply wt_Iopmove; auto.
  rewrite USE by auto. congruence.
Qed.

Theorem described_wt_holds:
  forall p env f F,
  (forall id g, In (id, Gfun (Internal g)) p.(prog_defs) -> exists envg, wt_function g envg) ->
  output_described p env f F ->
  wt_function F env.
Proof.
  intros p env f F TYP (SIG & (ctx0 & PAR & ENT & CD) & (N & ND)).
  destruct (cd_env _ _ _ _ _ CD) as (envf & WTF & AG).
  assert (MR := cd_mreg _ _ _ _ _ CD).
  constructor.
- (* the types of the parameters *)
  rewrite PAR, SIG. rewrite sregs_types with (envh := envf).
  apply (wt_params _ _ WTF).
  intros r IN. apply AG. rewrite MR. apply max_reg_function_params; auto.
- (* the parameters are distinct *)
  rewrite PAR. apply sregs_norepet. apply (wt_norepet _ _ WTF).
- (* the instructions *)
  intros pc i A. generalize (ND pc i A); intros D.
  destruct D as [ctx h pc0 i0 i' CDH LE A0 A' | pc0 a d n TY LA LD VS].
  + eapply copy_node_wt; eauto.
  + apply wt_Iopmove; auto.
- (* the entry point *)
  rewrite ENT. eapply shifted_successor_valid.
  apply (cd_body _ _ _ _ _ CD). apply (wt_entrypoint _ _ WTF).
Qed.
