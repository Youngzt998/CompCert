(** Completeness of the pass [Inlining]: the output of the pass on a
  function is described.

  The proof follows the expansion in the state monad, as the proof of
  the relational specification in [Inliningspec] does.  For the run
  that writes one copy, it gives a typing environment that extends the
  one of the enclosing copies on the registers that the run reserves,
  and the description of every node that the run reserves or adds.
  The relation [tr_funbody] of the copy comes from [Inliningspec]; the
  new facts are the typing environment, the return points, and the
  coverage: no node of the output lies outside the copies and the
  moves. *)

Require Import Coqlib Wfsimpl Maps Errors Integers.
Require Import AST Linking.
Require Import Op Registers RTL RTLtyping.
Require Import Completeness Completeness_transform.
Require Import Asmgencomplete Tailcallcomplete.
Require Import Inlining Inliningspec Inliningcomplete.
Require Import Inliningcomplete_support.

(** * The nodes at or above the next node are empty *)

Definition code_below (s: state) : Prop :=
  forall pc, Ple s.(st_nextnode) pc -> s.(st_code)!pc = None.

Lemma set_instr_code_below:
  forall pc i s x s' I,
  set_instr pc i s = R x s' I -> Plt pc s.(st_nextnode) ->
  code_below s -> code_below s'.
Proof.
  intros pc i s x s' I SET LT CB. unfold set_instr in SET. inv SET.
  red; simpl; intros pc0 L.
  rewrite PTree.gso by extlia. apply CB; auto.
Qed.

(** * The moves from the arguments to the parameters *)

(** Every node that [add_moves] adds holds a move from an element of
  the first list to the element of the second list at the same
  position, and its successor is the node given to [add_moves] or
  another node that [add_moves] adds. *)

Lemma add_moves_nodes:
  forall srcs dsts succ s n s' I,
  add_moves srcs dsts succ s = R n s' I ->
  st_nextreg s' = st_nextreg s
  /\ (code_below s -> code_below s')
  /\ (forall pc, Ple s.(st_nextnode) pc -> Plt pc s'.(st_nextnode) ->
        exists a d m k,
          s'.(st_code)!pc = Some (Iop Omove (a :: nil) d m)
          /\ nth_error srcs k = Some a /\ nth_error dsts k = Some d
          /\ (m = succ \/ (Ple s.(st_nextnode) m /\ Plt m s'.(st_nextnode)))).
Proof.
  induction srcs as [ | s1 sl IH]; intros dsts succ s n s' I ADD.
  - simpl in ADD. unfold ret in ADD. inv ADD.
    split; auto. split; auto. intros; extlia.
  - destruct dsts as [ | d1 dl].
    + simpl in ADD. unfold ret in ADD. inv ADD.
      split; auto. split; auto. intros; extlia.
    + simpl in ADD.
      destruct (bind_inversion _ _ _ _ _ _ _ _ ADD) as (n1 & s2 & I1 & I2 & A & B).
      destruct (IH _ _ _ _ _ _ B) as (NR & CB & ND).
      assert (U: forall pc, Plt pc s2.(st_nextnode) -> s'.(st_code)!pc = s2.(st_code)!pc).
      { intros. eapply add_moves_unchanged; eauto. }
      pose proof I2 as X; destruct X as [XR XN XS].
      unfold add_instr in A. inv A. simpl in *.
      split; auto. split.
      * intros CB0. apply CB. red; simpl; intros pc L.
        rewrite PTree.gso by extlia. apply CB0. extlia.
      * intros pc L1 L2.
        destruct (peq pc (st_nextnode s)) as [E | NE].
        -- subst pc. exists s1, d1, succ, O.
           split. rewrite U by extlia. apply PTree.gss.
           simpl; auto.
        -- assert (L3: Ple (Pos.succ (st_nextnode s)) pc) by extlia.
           destruct (ND pc L3 L2) as (a & d & m & k & C1 & C2 & C3 & C4).
           exists a, d, m, (S k). split; auto. split; auto. split; auto.
           destruct C4 as [C4 | [C4 C5]].
           ++ subst m. right. split. apply Ple_refl. extlia.
           ++ right. split; extlia.
Qed.

Remark nth_error_sregs:
  forall ctx rl k a, nth_error (sregs ctx rl) k = Some a ->
  exists r, nth_error rl k = Some r /\ a = sreg ctx r.
Proof.
  unfold sregs. induction rl as [ | r rl IH]; intros k a NTH.
  - destruct k; discriminate.
  - destruct k; simpl in NTH.
    + inv NTH. exists r; auto.
    + destruct (IH _ _ NTH) as (r' & A & B). exists r'; auto.
Qed.

(** What the typing of a call and of a tail call says. *)

Remark wt_Icall_inv:
  forall f env sg ros args res s,
  wt_instr f env (Icall sg ros args res s) ->
  map env args = proj_sig_args sg /\ env res = proj_sig_res sg /\ valid_successor f s.
Proof.
  intros. inv H. auto.
Qed.

Remark wt_Itailcall_inv:
  forall f env sg ros args,
  wt_instr f env (Itailcall sg ros args) ->
  map env args = proj_sig_args sg /\ sg.(sig_res) = f.(fn_sig).(sig_res).
Proof.
  intros. inv H. auto.
Qed.

(** * The description of the nodes that a run writes *)

Section DESCRIBED.

Variable p: program.
Variable F: function.

Hypothesis TYP:
  forall id g, In (id, Gfun (Internal g)) p.(prog_defs) -> exists env, wt_function g env.

(** The hypotheses on the run that writes the copy of [h] with context
  [ctx], from the state [s] to the state [s']: those of
  [Inliningspec.expand_cfg_spec] with the code of [F] as final code,
  the emptiness of the nodes from the first node of the copy on, and
  the facts on the copy under the typing environment [env0] of the
  enclosing copies. *)

Record run_ok (ctx: context) (h: function) (s s': state) (env0: regenv) : Prop :=
  mk_run_ok {
    ro_nodes: Ple (Pos.add ctx.(dpc) (max_pc_function h)) s.(st_nextnode);
    ro_mreg: ctx.(mreg) = max_reg_function h;
    ro_regs: Ple (Pos.add ctx.(dreg) ctx.(mreg)) s.(st_nextreg);
    ro_mstk_pos: ctx.(mstk) >= 0;
    ro_mstk: ctx.(mstk) = Z.max h.(fn_stacksize) 0;
    ro_align: (Memdata.min_safe_alignment h.(fn_stacksize) | ctx.(dstk));
    ro_dstk: ctx.(dstk) >= 0;
    ro_stksize: s'.(st_stksize) <= F.(fn_stacksize);
    ro_agree: forall pc, Ple ctx.(dpc) pc -> Plt pc s'.(st_nextnode) ->
              F.(fn_code)!pc = s'.(st_code)!pc;
    ro_empty: forall pc, Ple ctx.(dpc) pc -> s.(st_code)!pc = None;
    ro_internal: exists id, In (id, Gfun (Internal h)) p.(prog_defs);
    ro_env: exists envh,
      wt_function h envh /\ (forall r, Ple r ctx.(mreg) -> env0 (sreg ctx r) = envh r);
    ro_retinfo: retinfo_ok env0 F ctx h
  }.

(** The conclusion for a run from [s] to [s']: a typing environment
  that agrees with [env0] on the registers below those that the run
  reserves, under which every node that the run adds is described. *)

Definition step_described (s s': state) (env0: regenv) : Prop :=
  code_below s'
  /\ exists env,
       (forall r, Plt r s.(st_nextreg) -> env r = env0 r)
       /\ (forall pc i, Ple s.(st_nextnode) pc -> Plt pc s'.(st_nextnode) ->
             F.(fn_code)!pc = Some i -> node_described p env F s'.(st_nextreg) pc i).

(** The conclusion for the run that writes a copy: the same, for every
  node from the first node of the copy on, with the facts on the
  copy. *)

Definition run_described (ctx: context) (h: function) (s s': state) (env0: regenv) : Prop :=
  code_below s'
  /\ exists env,
       (forall r, Plt r s.(st_nextreg) -> env r = env0 r)
       /\ copy_data p env F ctx h
       /\ (forall pc i, Ple ctx.(dpc) pc -> Plt pc s'.(st_nextnode) ->
             F.(fn_code)!pc = Some i -> node_described p env F s'.(st_nextreg) pc i).

Lemma set_instr_described:
  forall pc instr s x s' i env0,
  set_instr pc instr s = R x s' i ->
  Plt pc s.(st_nextnode) -> code_below s ->
  step_described s s' env0.
Proof.
  intros pc instr s x s' i env0 SET LT CB. split.
  - eapply set_instr_code_below; eauto.
  - exists env0. split; auto.
    unfold set_instr in SET. inv SET. simpl. intros; extlia.
Qed.

Section EXPAND_INSTR.

Variable fe: funenv.
Hypothesis FE: fenv_agree (funenv_program p) fe.

Variable rec: forall fe', (size_fenv fe' < size_fenv fe)%nat -> context -> function -> mon unit.

Hypothesis rec_unchanged:
  forall fe' (L: (size_fenv fe' < size_fenv fe)%nat) ctx f s x s' i pc,
  rec fe' L ctx f s = R x s' i ->
  Ple ctx.(dpc) s.(st_nextnode) ->
  Plt pc ctx.(dpc) ->
  s'.(st_code)!pc = s.(st_code)!pc.

Hypothesis rec_spec:
  forall fe' (L: (size_fenv fe' < size_fenv fe)%nat) ctx f s x s' i c,
  rec fe' L ctx f s = R x s' i ->
  fenv_agree (funenv_program p) fe' ->
  Ple (Pos.add ctx.(dpc) (max_pc_function f)) s.(st_nextnode) ->
  ctx.(mreg) = max_reg_function f ->
  Ple (Pos.add ctx.(dreg) ctx.(mreg)) s.(st_nextreg) ->
  ctx.(mstk) >= 0 ->
  ctx.(mstk) = Z.max (fn_stacksize f) 0 ->
  (Memdata.min_safe_alignment (fn_stacksize f) | ctx.(dstk)) ->
  ctx.(dstk) >= 0 ->
  s'.(st_stksize) <= F.(fn_stacksize) ->
  (forall pc, Ple ctx.(dpc) pc -> Plt pc s'.(st_nextnode) -> c!pc = s'.(st_code)!pc) ->
  tr_funbody (funenv_program p) F.(fn_stacksize) ctx f c.

Hypothesis rec_described:
  forall fe' (L: (size_fenv fe' < size_fenv fe)%nat) ctx h s x s' i env0,
  rec fe' L ctx h s = R x s' i ->
  fenv_agree (funenv_program p) fe' ->
  run_ok ctx h s s' env0 ->
  run_described ctx h s s' env0.

(** The expansion of a call or of a tail call of the copy of [h] with
  context [ctx] to the function [g]: the run of the copy of [g] with
  context [ctx'], the moves, and the instruction that branches to
  them. *)

Lemma inlined_described:
  forall ctx h id g (L: (size_fenv (PTree.remove id fe) < size_fenv fe)%nat) ctx' args pc
         s s3 xx s4 I4 n s5 I5 x s' I' env0,
  rec (PTree.remove id fe) L ctx' g s3 = R xx s4 I4 ->
  add_moves (sregs ctx args) (sregs ctx' g.(fn_params)) (spc ctx' g.(fn_entrypoint)) s4
    = R n s5 I5 ->
  set_instr (spc ctx pc) (Inop n) s5 = R x s' I' ->
  st_nextnode s3 = Pos.add (st_nextnode s) (max_pc_function g) ->
  st_nextreg s3 = Pos.add (st_nextreg s) (max_reg_function g) ->
  st_code s3 = st_code s ->
  fe!id = Some g ->
  copy_data p env0 F ctx h ->
  Plt (spc ctx pc) s.(st_nextnode) ->
  Ple (Pos.add ctx.(dreg) ctx.(mreg)) s.(st_nextreg) ->
  code_below s ->
  s'.(st_stksize) <= F.(fn_stacksize) ->
  (forall pc', Ple s.(st_nextnode) pc' -> Plt pc' s'.(st_nextnode) ->
     F.(fn_code)!pc' = s'.(st_code)!pc') ->
  ctx'.(dpc) = s.(st_nextnode) ->
  ctx'.(dreg) = s.(st_nextreg) ->
  ctx'.(mreg) = max_reg_function g ->
  ctx'.(mstk) = Z.max g.(fn_stacksize) 0 ->
  (Memdata.min_safe_alignment g.(fn_stacksize) | ctx'.(dstk)) ->
  ctx'.(dstk) >= 0 ->
  (forall env, (forall r, Plt r s.(st_nextreg) -> env r = env0 r) -> retinfo_ok env F ctx' g) ->
  (forall r, In r args -> Ple r ctx.(mreg)) ->
  (forall envh envg, wt_function h envh -> wt_function g envg ->
   forall k a d, nth_error args k = Some a -> nth_error g.(fn_params) k = Some d ->
   envh a = envg d) ->
  step_described s s' env0.
Proof.
  intros ctx h id g L ctx' args pc s s3 xx s4 I4 n s5 I5 x s' I' env0
         REC MOVES SET N3 R3 C3 FEID CD LT LE CB STK AGR
         Edpc Edreg Emreg Emstk Ediv Edstk RET ARGS PAIRS.
  pose proof I4 as X4; destruct X4 as [R34 N34 K34].
  pose proof I5 as X5; destruct X5 as [R45 N45 K45].
  destruct (add_moves_nodes _ _ _ _ _ _ _ MOVES) as (MR & MCB & MN).
  unfold set_instr in SET. inv SET. simpl in *.
  assert (AGR5: forall pc', Ple (st_nextnode s) pc' -> Plt pc' (st_nextnode s5) ->
                (fn_code F)!pc' = (st_code s5)!pc').
  { intros pc' L1 L2. rewrite AGR by auto. apply PTree.gso. extlia. }
  destruct (cd_env _ _ _ _ _ CD) as (envh & WTH & AGH).
  assert (ING: In (id, Gfun (Internal g)) p.(prog_defs)).
  { apply funenv_program_internal. apply FE. auto. }
  destruct (TYP id g ING) as [envg WTG].
  set (env0' := env_extend env0 (st_nextreg s) envg).
  assert (FE': fenv_agree (funenv_program p) (PTree.remove id fe)).
  { red; intros id0 f0 G0. rewrite PTree.grspec in G0.
    destruct (PTree.elt_eq id0 id); try discriminate. apply FE; auto. }
  assert (RO: run_ok ctx' g s3 s4 env0').
  { constructor.
    - rewrite Edpc, N3. apply Ple_refl.
    - exact Emreg.
    - rewrite Edreg, Emreg, R3. apply Ple_refl.
    - rewrite Emstk. lia.
    - exact Emstk.
    - exact Ediv.
    - exact Edstk.
    - lia.
    - intros pc' L1 L2. rewrite Edpc in L1. rewrite AGR5 by extlia.
      eapply add_moves_unchanged; eauto.
    - intros pc' L1. rewrite Edpc in L1. rewrite C3. apply CB; auto.
    - exists id; auto.
    - exists envg; split; auto. intros r LE'. unfold env0', sreg. rewrite Edreg.
      apply env_extend_shift.
    - apply RET. intros r LT'. unfold env0'. apply env_extend_below; auto. }
  destruct (rec_described _ L ctx' g s3 xx s4 I4 env0' REC FE' RO) as (CB4 & env & AG4 & CD' & ND4).
  split.
  - red; simpl; intros pc0 L0. rewrite PTree.gso by extlia. apply (MCB CB4); auto.
  - exists env. split.
    + intros r LT'. rewrite AG4 by extlia. unfold env0'. apply env_extend_below; auto.
    + intros pc' i' L1 L2 FC.
      destruct (plt pc' (st_nextnode s4)) as [LT4 | GE4].
      * rewrite MR. apply ND4; auto. rewrite Edpc; auto.
      * assert (L4: Ple (st_nextnode s4) pc') by extlia.
        destruct (MN pc' L4 L2) as (a & d & m & k & CODE & NA & ND' & SUCC).
        assert (i' = Iop Omove (a :: nil) d m).
        { rewrite AGR5 in FC by auto. congruence. }
        subst i'.
        destruct (nth_error_sregs _ _ _ _ NA) as (a0 & NA0 & EA). subst a.
        destruct (nth_error_sregs _ _ _ _ ND') as (d0 & ND0 & ED). subst d.
        assert (LA: Ple a0 (mreg ctx)) by (apply ARGS; eapply nth_error_In; eauto).
        assert (LD: Ple d0 (mreg ctx')).
        { rewrite Emreg. apply max_reg_function_params. eapply nth_error_In; eauto. }
        destruct (sreg_range ctx a0 LA) as [RA1 RA2].
        destruct (sreg_range ctx' d0 LD) as [RD1 RD2].
        rewrite Edreg, Emreg in RD2.
        apply nd_move.
        -- transitivity (envh a0).
           { rewrite AG4 by extlia. unfold env0'. rewrite env_extend_below by extlia.
             apply AGH; auto. }
           transitivity (envg d0).
           { eapply PAIRS; eauto. }
           { symmetry. rewrite AG4 by extlia. unfold env0'.
             replace (sreg ctx' d0) with (shiftpos d0 (st_nextreg s))
               by (unfold sreg; rewrite Edreg; auto).
             apply env_extend_shift. }
        -- simpl. extlia.
        -- simpl. extlia.
        -- destruct SUCC as [E1 | [L5 L6]].
           ++ subst m. red. eapply shifted_successor_valid.
              apply (cd_body _ _ _ _ _ CD'). apply (wt_entrypoint _ _ WTG).
           ++ destruct (MN m L5 L6) as (a2 & d2 & m2 & k2 & CODE2 & _).
              exists (Iop Omove (a2 :: nil) d2 m2). rewrite AGR5 by extlia. exact CODE2.
Qed.

(** The expansion of one instruction of the copy of [h] with context
  [ctx]. *)

Lemma expand_instr_described:
  forall ctx h pc instr s x s' i env0,
  expand_instr fe rec ctx pc instr s = R x s' i ->
  h.(fn_code)!pc = Some instr ->
  copy_data p env0 F ctx h ->
  Plt (spc ctx pc) s.(st_nextnode) ->
  Ple (Pos.add ctx.(dreg) ctx.(mreg)) s.(st_nextreg) ->
  code_below s ->
  s'.(st_stksize) <= F.(fn_stacksize) ->
  (forall pc', Ple s.(st_nextnode) pc' -> Plt pc' s'.(st_nextnode) ->
     F.(fn_code)!pc' = s'.(st_code)!pc') ->
  step_described s s' env0.
Proof.
  intros ctx h pc instr s x s' i env0 EXP CODE CD LT LE CB STK AGR.
  assert (BASE: forall instr',
            set_instr (spc ctx pc) instr' s = R x s' i -> step_described s s' env0).
  { intros instr' SET. eapply set_instr_described; eauto. }
  destruct (cd_env _ _ _ _ _ CD) as (envh & WTH & AGH).
  assert (MR := cd_mreg _ _ _ _ _ CD).
  assert (WTI := wt_instrs _ _ WTH pc instr CODE).
  assert (TB := cd_body _ _ _ _ _ CD).
  assert (STKCTX: ctx.(mstk) >= 0 /\ ctx.(dstk) >= 0).
  { inv TB. split; auto. lia. }
  destruct STKCTX as [MSTK DSTK].
  unfold expand_instr in EXP.
  destruct instr as [s0 | op args res s0 | chunk addr args dst s0 | chunk addr args src s0
                    | sg ros args res s0 | sg ros args | ef args res s0 | cond args s1 s2
                    | r tbl | or];
  eauto.
- (* call *)
  destruct (can_inline fe ros) as [ | id g P Q]; eauto.
  destruct (call_test sg g && stack_test_call ctx g) eqn:TEST; eauto.
  apply andb_prop in TEST. destruct TEST as [T1 T2]. subst ros.
  destruct (call_test_sound _ _ T1) as [TA TR].
  destruct (wt_Icall_inv _ _ _ _ _ _ _ WTI) as (TARGS & TRES & TSUCC).
  destruct (bind_inversion _ _ _ _ _ _ _ _ EXP) as (n & s5 & I5 & I6 & RUN & SET). clear EXP.
  unfold inline_function in RUN. cbv zeta in RUN.
  destruct (bind_inversion _ _ _ _ _ _ _ _ RUN) as (dpc' & s2 & i1 & i2 & A & B). clear RUN.
  destruct (bind_inversion _ _ _ _ _ _ _ _ B) as (dreg' & s3 & i3 & i4 & C & D). clear B.
  destruct (bind_inversion _ _ _ _ _ _ _ _ D) as (xx & s4 & i5 & i6 & E & G). clear D.
  unfold reserve_nodes in A. inv A. unfold reserve_regs in C. inv C.
  assert (LRES: Ple res (mreg ctx)).
  { rewrite MR. eapply max_reg_function_def; eauto. }
  destruct (sreg_range ctx res LRES) as [_ RR2].
  eapply inlined_described with (id := id) (g := g) (args := args)
    (ctx' := callcontext ctx (st_nextnode s) (st_nextreg s)
                         (max_reg_function g) (fn_stacksize g) s0 res).
  + eexact E.
  + eexact G.
  + eexact SET.
  + reflexivity.
  + reflexivity.
  + reflexivity.
  + exact Q.
  + exact CD.
  + exact LT.
  + exact LE.
  + exact CB.
  + exact STK.
  + exact AGR.
  + reflexivity.
  + reflexivity.
  + reflexivity.
  + reflexivity.
  + simpl. apply align_divides. apply Memdata.min_safe_alignment_pos.
  + simpl.
    assert (dstk ctx + mstk ctx <= align (dstk ctx + mstk ctx) (Memdata.min_safe_alignment (fn_stacksize g)))
      by (apply align_le; apply Memdata.min_safe_alignment_pos).
    lia.
  + intros env AGE. unfold retinfo_ok. simpl. split; [ | split].
    * rewrite AGE by extlia. rewrite AGH by auto. congruence.
    * extlia.
    * red. eapply shifted_successor_valid; eauto.
  + intros r0 IN. rewrite MR. eapply max_reg_function_use; eauto.
  + intros envh' envg WTH' WTG k a d NA ND.
    destruct (wt_Icall_inv _ _ _ _ _ _ _ (wt_instrs _ _ WTH' pc _ CODE)) as (TARGS' & _ & _).
    apply (TA k).
    * rewrite <- TARGS'. apply map_nth_error; auto.
    * rewrite <- (wt_params _ _ WTG). apply map_nth_error; auto.
- (* tail call *)
  destruct (can_inline fe ros) as [ | id g P Q].
  { destruct (retinfo ctx) as [[rpc rreg] | ]; eauto. }
  destruct (tailcall_test ctx sg g && stack_test_tail ctx g) eqn:TEST.
  2: { destruct (retinfo ctx) as [[rpc rreg] | ]; eauto. }
  apply andb_prop in TEST. destruct TEST as [T1 T2]. subst ros.
  destruct (tailcall_test_sound _ _ _ T1) as (TA & TR & TX).
  destruct (wt_Itailcall_inv _ _ _ _ _ WTI) as (_ & TRES).
  destruct (bind_inversion _ _ _ _ _ _ _ _ EXP) as (n & s5 & I5 & I6 & RUN & SET). clear EXP.
  unfold inline_tail_function in RUN. cbv zeta in RUN.
  destruct (bind_inversion _ _ _ _ _ _ _ _ RUN) as (dpc' & s2 & i1 & i2 & A & B). clear RUN.
  destruct (bind_inversion _ _ _ _ _ _ _ _ B) as (dreg' & s3 & i3 & i4 & C & D). clear B.
  destruct (bind_inversion _ _ _ _ _ _ _ _ D) as (xx & s4 & i5 & i6 & E & G). clear D.
  unfold reserve_nodes in A. inv A. unfold reserve_regs in C. inv C.
  eapply inlined_described with (id := id) (g := g) (args := args)
    (ctx' := tailcontext ctx (st_nextnode s) (st_nextreg s)
                         (max_reg_function g) (fn_stacksize g)).
  + eexact E.
  + eexact G.
  + eexact SET.
  + reflexivity.
  + reflexivity.
  + reflexivity.
  + exact Q.
  + exact CD.
  + exact LT.
  + exact LE.
  + exact CB.
  + exact STK.
  + exact AGR.
  + reflexivity.
  + reflexivity.
  + reflexivity.
  + reflexivity.
  + simpl. apply align_divides. apply Memdata.min_safe_alignment_pos.
  + simpl.
    assert (dstk ctx <= align (dstk ctx) (Memdata.min_safe_alignment (fn_stacksize g)))
      by (apply align_le; apply Memdata.min_safe_alignment_pos).
    lia.
  + intros env AGE. generalize (cd_retinfo _ _ _ _ _ CD). unfold retinfo_ok. simpl.
    destruct (retinfo ctx) as [[rpc rreg] | ] eqn:RI.
    * intros (RT & RL & RS). split; [ | split]; auto.
      -- rewrite AGE by extlia. rewrite RT. rewrite <- TR. unfold proj_sig_res. congruence.
      -- extlia.
    * intros RT. rewrite <- RT. rewrite <- TRES. symmetry. apply TX. auto.
  + intros r0 IN. rewrite MR. eapply max_reg_function_use; eauto.
  + intros envh' envg WTH' WTG k a d NA ND.
    destruct (wt_Itailcall_inv _ _ _ _ _ (wt_instrs _ _ WTH' pc _ CODE)) as (TARGS' & _).
    apply (TA k).
    * rewrite <- TARGS'. apply map_nth_error; auto.
    * rewrite <- (wt_params _ _ WTG). apply map_nth_error; auto.
- (* return *)
  destruct (retinfo ctx) as [[rpc rreg] | ]; eauto.
Qed.

(** The expansion of the instructions of the copy, one after the
  other. *)

Lemma iter_described:
  forall ctx h l s x s' i env0,
  mlist_iter2 (expand_instr fe rec ctx) l s = R x s' i ->
  list_norepet (map (@fst _ _) l) ->
  (forall pc instr, In (pc, instr) l -> h.(fn_code)!pc = Some instr) ->
  (forall pc instr, In (pc, instr) l -> Plt (spc ctx pc) s.(st_nextnode)) ->
  copy_data p env0 F ctx h ->
  Ple (Pos.add ctx.(dreg) ctx.(mreg)) s.(st_nextreg) ->
  code_below s ->
  s'.(st_stksize) <= F.(fn_stacksize) ->
  (forall pc', Ple s.(st_nextnode) pc' -> Plt pc' s'.(st_nextnode) ->
     F.(fn_code)!pc' = s'.(st_code)!pc') ->
  step_described s s' env0.
Proof.
  induction l as [ | [pc1 instr1] l IH];
  intros s x s' i env0 ITER NOREP CODE LT CD LE CB STK AGR.
- simpl in ITER. unfold ret in ITER. inv ITER.
  split; auto. exists env0. split; auto. intros; extlia.
- simpl in ITER.
  destruct (bind_inversion _ _ _ _ _ _ _ _ ITER) as (y & s1 & I1 & I2 & STEP & REST). clear ITER.
  simpl in NOREP. inv NOREP.
  pose proof I1 as X1; destruct X1 as [R01 N01 K01].
  pose proof I2 as X2; destruct X2 as [R12 N12 K12].
  assert (LT1: Plt (spc ctx pc1) (st_nextnode s)) by (eapply LT; left; eauto).
  assert (DPC: Ple (dpc ctx) (st_nextnode s1)).
  { generalize (shiftpos_above pc1 (dpc ctx)). unfold spc in LT1. extlia. }
  assert (UNCH: forall pc', Ple (st_nextnode s) pc' -> Plt pc' (st_nextnode s1) ->
                (st_code s')!pc' = (st_code s1)!pc').
  { intros pc' L1 L2.
    eapply iter_expand_instr_unchanged with (fe := fe) (rec := rec) (ctx := ctx) (l := l).
    - exact rec_unchanged.
    - eexact REST.
    - exact DPC.
    - exact L2.
    - intro IN. apply list_in_map_inv in IN. destruct IN as (pc0 & E0 & IN0).
      apply list_in_map_inv in IN0. destruct IN0 as ([pc2 instr2] & E2 & IN2).
      simpl in E2. subst pc0 pc'.
      assert (Plt (spc ctx pc2) (st_nextnode s)) by (eapply LT; right; eauto).
      extlia.
    - auto. }
  destruct (expand_instr_described ctx h pc1 instr1 s y s1 I1 env0 STEP)
    as (CB1 & env1 & AG1 & ND1); auto.
  { apply CODE; left; auto. }
  { lia. }
  { intros pc' L1 L2. rewrite AGR by extlia. apply UNCH; auto. }
  destruct (IH s1 x s' I2 env1 REST) as (CB2 & env2 & AG2 & ND2); auto.
  { intros pc instr IN. apply CODE; right; auto. }
  { intros pc instr IN. assert (Plt (spc ctx pc) (st_nextnode s)) by (eapply LT; right; eauto).
    extlia. }
  { apply copy_data_stable with env0; auto. intros r LT'. apply AG1. extlia. }
  { extlia. }
  { intros pc' L1 L2. apply AGR; auto. extlia. }
  split; auto. exists env2. split.
  + intros r LT'. rewrite AG2 by extlia. apply AG1; auto.
  + intros pc' i' L1 L2 FC.
    destruct (plt pc' (st_nextnode s1)) as [LT' | GE].
    * apply node_described_stable with (env1 := env1) (N1 := st_nextreg s1); auto.
    * apply ND2; auto. extlia.
Qed.

(** The run that writes a copy. *)

Lemma expand_cfg_rec_described:
  forall ctx h s x s' i env0,
  expand_cfg_rec fe rec ctx h s = R x s' i ->
  run_ok ctx h s s' env0 ->
  run_described ctx h s s' env0.
Proof.
  intros ctx h s x s' i env0 EXP RO.
  destruct RO as [RN RM RR RK1 RK2 RA RD RS RAG REM RINT RENV RRET].
  assert (TB: tr_funbody (funenv_program p) F.(fn_stacksize) ctx h F.(fn_code)).
  { eapply expand_cfg_rec_spec with (fe := fe) (rec := rec); eauto. }
  assert (CD0: copy_data p env0 F ctx h).
  { constructor; auto. }
  unfold expand_cfg_rec in EXP.
  destruct (bind_inversion _ _ _ _ _ _ _ _ EXP) as (y & s0 & I1 & I2 & REQ & FOLD). clear EXP.
  destruct (ptree_mfold_spec _ _ _ _ _ _ _ FOLD) as [I3 ITER].
  assert (S0: st_nextnode s0 = st_nextnode s /\ st_nextreg s0 = st_nextreg s
              /\ st_code s0 = st_code s).
  { unfold request_stack in REQ. inv REQ. auto. }
  destruct S0 as (S0N & S0R & S0C).
  pose proof I3 as X3; destruct X3 as [R03 N03 K03].
  assert (NOREP: list_norepet (map (@fst _ _) (PTree.elements h.(fn_code)))).
  { apply PTree.elements_keys_norepet. }
  assert (LTS: forall pc instr, In (pc, instr) (PTree.elements h.(fn_code)) ->
               Plt (spc ctx pc) (st_nextnode s0)).
  { intros pc instr IN. apply PTree.elements_complete in IN.
    assert (Ple pc (max_pc_function h)) by (eapply max_pc_function_sound; eauto).
    generalize (shiftpos_below pc (dpc ctx)). unfold spc. extlia. }
  destruct (iter_described ctx h (PTree.elements h.(fn_code)) s0 tt s' I3 env0 ITER)
    as (CB' & env & AG & ND); auto.
  { intros pc instr IN. apply PTree.elements_complete; auto. }
  { rewrite S0R. exact RR. }
  { red; intros pc L. rewrite S0C. apply REM. extlia. }
  { intros pc L1 L2. apply RAG; auto. extlia. }
  assert (CD: copy_data p env F ctx h).
  { apply copy_data_stable with env0; auto. intros r LT. apply AG. extlia. }
  split; auto. exists env. split; [ | split].
- intros r LT. apply AG. rewrite S0R. auto.
- exact CD.
- intros pc' i' L1 L2 FC.
  destruct (plt pc' (st_nextnode s)) as [LT' | GE].
  + destruct (In_dec peq pc' (map (spc ctx) (map (@fst _ _) (PTree.elements h.(fn_code)))))
      as [IN | NOTIN].
    * apply list_in_map_inv in IN. destruct IN as (pc0 & E & IN0).
      apply list_in_map_inv in IN0. destruct IN0 as ([pc1 i1] & E1 & IN1).
      simpl in E1. subst pc0 pc'.
      apply PTree.elements_complete in IN1.
      eapply nd_copy; eauto. extlia.
    * exfalso.
      assert (U: (st_code s') ! pc' = (st_code s0) ! pc').
      { eapply iter_expand_instr_unchanged with (fe := fe) (rec := rec) (ctx := ctx)
          (l := PTree.elements h.(fn_code)).
        - exact rec_unchanged.
        - eexact ITER.
        - extlia.
        - extlia.
        - exact NOTIN.
        - exact NOREP. }
      rewrite RAG in FC by auto. rewrite U, S0C in FC. rewrite REM in FC by auto.
      discriminate.
  + apply ND; auto. extlia.
Qed.

End EXPAND_INSTR.

(** The run that writes a copy, for the recursive expansion. *)

Lemma expand_cfg_described:
  forall fe ctx h s x s' i env0,
  expand_cfg fe ctx h s = R x s' i ->
  fenv_agree (funenv_program p) fe ->
  run_ok ctx h s s' env0 ->
  run_described ctx h s s' env0.
Proof.
  intros fe0; pattern fe0. apply well_founded_ind with (R := ltof _ size_fenv).
  apply well_founded_ltof.
  intros fe IH ctx h s x s' i env0 EXP FE RO.
  rewrite expand_cfg_unroll in EXP.
  eapply expand_cfg_rec_described with (fe := fe)
    (rec := fun fe' (P: (size_fenv fe' < size_fenv fe)%nat) => expand_cfg fe').
  - exact FE.
  - intros. eapply expand_cfg_unchanged; eauto.
  - intros. eapply expand_cfg_spec; eauto.
  - intros fe' L ctx0 h0 s0 x0 s0' i0 env00 EXP0 FE0 RO0.
    exact (IH fe' L ctx0 h0 s0 x0 s0' i0 env00 EXP0 FE0 RO0).
  - eexact EXP.
  - exact RO.
Qed.

End DESCRIBED.

(** * The output of the pass on a function *)

(** The function built with an environment whose functions are
  functions of the environment of the pass. *)

Lemma build_function_described:
  forall p fe id f f',
  (forall id' g, In (id', Gfun (Internal g)) p.(prog_defs) -> exists env, wt_function g env) ->
  In (id, Gfun (Internal f)) p.(prog_defs) ->
  fenv_agree (funenv_program p) fe ->
  build_function fe f = OK f' ->
  exists env, output_described p env f f'.
Proof.
  intros p fe id f f' TYP IN FE TF.
  destruct (TYP id f IN) as [envf WTF].
  unfold build_function in TF.
  destruct (expand_function fe f initstate) as [ctx0 s I] eqn:EF.
  destruct (zlt (st_stksize s) Ptrofs.max_unsigned); inv TF.
  unfold expand_function in EF. cbv zeta in EF.
  destruct (bind_inversion _ _ _ _ _ _ _ _ EF) as (dpc0 & s1 & i1 & i2 & A & B). clear EF.
  destruct (bind_inversion _ _ _ _ _ _ _ _ B) as (dreg0 & s2 & i3 & i4 & C & D). clear B.
  destruct (bind_inversion _ _ _ _ _ _ _ _ D) as (xx & s3 & i5 & i6 & E & G). clear D.
  unfold ret in G. inv G.
  unfold reserve_nodes in A. inv A. unfold reserve_regs in C. inv C.
  set (ctx := initcontext 1%positive 1%positive (max_reg_function f) (fn_stacksize f)).
  set (F := mkfunction (fn_sig f) (sregs ctx (fn_params f)) (st_stksize s) (st_code s)
                       (spc ctx (fn_entrypoint f))).
  set (s0 := mkstate (Pos.add 1%positive (max_reg_function f))
                     (Pos.add 1%positive (max_pc_function f))
                     (PTree.empty instruction) 0).
  change (exists env, output_described p env f F).
  assert (RO: run_ok p F ctx f s0 s envf).
  { constructor.
    - simpl. apply Ple_refl.
    - reflexivity.
    - simpl. apply Ple_refl.
    - simpl. lia.
    - reflexivity.
    - simpl. apply Z.divide_0_r.
    - simpl. lia.
    - simpl. lia.
    - intros; reflexivity.
    - intros. simpl. apply PTree.gempty.
    - exists id; auto.
    - exists envf; split; auto. intros r LE. unfold sreg; simpl. rewrite shiftpos_one. auto.
    - red; simpl. auto. }
  destruct (expand_cfg_described p F TYP fe ctx f s0 xx s i5 envf E FE RO)
    as (CB & env & AG & CD & ND).
  exists env. split; [reflexivity | split].
  - exists ctx. split; [reflexivity | split; [reflexivity | exact CD]].
  - exists (st_nextreg s). intros pc i FC. apply ND; auto.
    + simpl. extlia.
    + destruct (plt pc (st_nextnode s)); auto.
      assert (FC': (st_code s)!pc = Some i) by exact FC.
      rewrite CB in FC' by extlia. discriminate.
Qed.

(** The output of the pass: the function built with the environment of
  the pass, or the function built with the empty environment. *)

Theorem transf_function_described_holds:
  forall p id f f',
  (forall id' g, In (id', Gfun (Internal g)) p.(prog_defs) -> exists env, wt_function g env) ->
  In (id, Gfun (Internal f)) p.(prog_defs) ->
  transf_function (funenv_program p) f = OK f' ->
  exists env, output_described p env f f'.
Proof.
  intros p id f f' TYP IN TF.
  destruct (transf_function_inv _ _ _ TF) as [[B W] | B].
- eapply build_function_described; eauto. red; auto.
- eapply build_function_described; eauto.
  red; intros id0 g G. rewrite PTree.gempty in G; discriminate.
Qed.
