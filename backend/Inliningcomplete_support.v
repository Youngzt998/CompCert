(** Completeness of the pass [Inlining]: shared definitions and lemmas.

  The pass builds each function of its output in a state monad: it
  copies the body of the function transformed, and at each call that it
  expands it copies the body of the function called, recursively.  This
  file gives what the proofs of the clauses of
  [Tailcallcomplete.wf_program] on the output share:
  - the soundness of the tests that the pass runs before it expands a
    call, the bound on the stack block of the output and the success of
    the pass;
  - the description of the output of the pass on one function
    ([output_described]): every node of the output is a node of a copy
    of an internal function of the program, or a move from an argument
    of an expanded call to a parameter of the copy made for it;
  - the lemmas on the shifts of registers, nodes and stack offsets that
    the proofs of the clauses read. *)

Require Import Coqlib Wfsimpl Maps Errors Integers.
Require Import AST Linking.
Require Import Op Registers RTL RTLtyping.
Require Import Completeness Completeness_transform.
Require Import Asmgencomplete Tailcallcomplete.
Require Import RTLsize.
Require Import Inlining Inliningspec Inliningcomplete.

(** * Soundness of the signature tests *)

Lemma typs_prefix_eq_sound:
  forall l1 l2, typs_prefix_eq l1 l2 = true ->
  forall n t1 t2, nth_error l1 n = Some t1 -> nth_error l2 n = Some t2 -> t1 = t2.
Proof.
  induction l1 as [ | a l1]; destruct l2 as [ | b l2]; simpl; intros; try (destruct n; discriminate).
  InvBooleans. destruct n; simpl in *.
  - injection H0; injection H1; intros; subst t1 t2.
    destruct (typ_eq a b); simpl in *; congruence.
  - eauto.
Qed.

(** A call that passes its test: the types of the arguments agree with
  the types of the parameters on the positions that both lists have,
  and the two results have the same type. *)

Lemma call_test_sound:
  forall sg f, call_test sg f = true ->
  (forall n t1 t2,
     nth_error (proj_sig_args sg) n = Some t1 ->
     nth_error (proj_sig_args f.(fn_sig)) n = Some t2 -> t1 = t2)
  /\ proj_sig_res sg = proj_sig_res f.(fn_sig).
Proof.
  unfold call_test; intros. InvBooleans. split.
  intros. eapply typs_prefix_eq_sound; eauto.
  destruct (typ_eq (proj_sig_res sg) (proj_sig_res (fn_sig f))); simpl in *; congruence.
Qed.

(** A tail call that passes its test: the same agreement, and the two
  results are the same [xtype] when the copy that holds the tail call
  has no return point. *)

Lemma tailcall_test_sound:
  forall ctx sg f, tailcall_test ctx sg f = true ->
  (forall n t1 t2,
     nth_error (proj_sig_args sg) n = Some t1 ->
     nth_error (proj_sig_args f.(fn_sig)) n = Some t2 -> t1 = t2)
  /\ proj_sig_res sg = proj_sig_res f.(fn_sig)
  /\ (ctx.(retinfo) = None -> sg.(sig_res) = f.(fn_sig).(sig_res)).
Proof.
  unfold tailcall_test; intros. destruct (retinfo ctx) as [ri | ].
- destruct (call_test_sound _ _ H) as [A B]. split; auto. split; auto. congruence.
- InvBooleans.
  assert (E: sig_res sg = sig_res (fn_sig f)).
  { destruct (xtype_eq (sig_res sg) (sig_res (fn_sig f))); simpl in *; congruence. }
  split. intros. eapply typs_prefix_eq_sound; eauto.
  split. unfold proj_sig_res; congruence. auto.
Qed.

(** * The stack block stays within the bound *)

(** [st_stksize s <= Ptrofs.max_signed] is an invariant of the
  expansion: [request_stack] receives the size of the stack block of
  the function transformed or a value that [stack_test_call] or
  [stack_test_tail] compared with the bound, and the other operations
  of the monad keep [st_stksize]. *)

Lemma set_instr_stksize:
  forall pc i s x s' I, set_instr pc i s = R x s' I -> st_stksize s' = st_stksize s.
Proof.
  intros. unfold set_instr in H. inv H. auto.
Qed.

Lemma reserve_nodes_stksize:
  forall n s x s' I, reserve_nodes n s = R x s' I -> st_stksize s' = st_stksize s.
Proof.
  intros. unfold reserve_nodes in H. inv H. auto.
Qed.

Lemma reserve_regs_stksize:
  forall n s x s' I, reserve_regs n s = R x s' I -> st_stksize s' = st_stksize s.
Proof.
  intros. unfold reserve_regs in H. inv H. auto.
Qed.

Lemma add_instr_stksize:
  forall i s x s' I, add_instr i s = R x s' I -> st_stksize s' = st_stksize s.
Proof.
  intros. unfold add_instr in H. inv H. auto.
Qed.

Lemma add_moves_stksize:
  forall srcs dsts succ s x s' I,
  add_moves srcs dsts succ s = R x s' I -> st_stksize s' = st_stksize s.
Proof.
  induction srcs; destruct dsts; simpl; intros;
  try (unfold ret in H; inv H; auto; fail).
  destruct (bind_inversion _ _ _ _ _ _ _ _ H) as (y & s2 & i1 & i2 & A & B). clear H.
  rewrite (IHsrcs _ _ _ _ _ _ B). eapply add_instr_stksize; eauto.
Qed.

Lemma request_stack_stksize:
  forall sz s x s' I,
  request_stack sz s = R x s' I -> st_stksize s' = Z.max (st_stksize s) sz.
Proof.
  intros. unfold request_stack in H. inv H. auto.
Qed.

Section STACK_INVARIANT.

Variable fenv: funenv.
Variable rec: forall fenv', (size_fenv fenv' < size_fenv fenv)%nat -> context -> function -> mon unit.

Hypothesis rec_stk:
  forall fenv' L ctx f s x s' i,
  rec fenv' L ctx f s = R x s' i ->
  ctx.(dstk) + ctx.(mstk) <= Ptrofs.max_signed ->
  st_stksize s <= Ptrofs.max_signed ->
  st_stksize s' <= Ptrofs.max_signed.

Lemma inline_function_stk:
  forall ctx id f P args retpc retreg s x s' I,
  inline_function fenv rec ctx id f P args retpc retreg s = R x s' I ->
  st_stksize s <= Ptrofs.max_signed ->
  align (ctx.(dstk) + ctx.(mstk)) (Memdata.min_safe_alignment f.(fn_stacksize)) + Z.max f.(fn_stacksize) 0
    <= Ptrofs.max_signed ->
  st_stksize s' <= Ptrofs.max_signed.
Proof.
  intros. unfold inline_function in H. cbv zeta in H.
  destruct (bind_inversion _ _ _ _ _ _ _ _ H) as (dpc & s1 & i1 & i2 & A & B). clear H.
  destruct (bind_inversion _ _ _ _ _ _ _ _ B) as (dreg & s2 & i3 & i4 & C & D). clear B.
  destruct (bind_inversion _ _ _ _ _ _ _ _ D) as (xx & s3 & i5 & i6 & E & G). clear D.
  rewrite (add_moves_stksize _ _ _ _ _ _ _ G).
  eapply rec_stk. eexact E. simpl; auto.
  rewrite (reserve_regs_stksize _ _ _ _ _ C). rewrite (reserve_nodes_stksize _ _ _ _ _ A). auto.
Qed.

Lemma inline_tail_function_stk:
  forall ctx id f P args s x s' I,
  inline_tail_function fenv rec ctx id f P args s = R x s' I ->
  st_stksize s <= Ptrofs.max_signed ->
  align ctx.(dstk) (Memdata.min_safe_alignment f.(fn_stacksize)) + Z.max f.(fn_stacksize) 0
    <= Ptrofs.max_signed ->
  st_stksize s' <= Ptrofs.max_signed.
Proof.
  intros. unfold inline_tail_function in H. cbv zeta in H.
  destruct (bind_inversion _ _ _ _ _ _ _ _ H) as (dpc & s1 & i1 & i2 & A & B). clear H.
  destruct (bind_inversion _ _ _ _ _ _ _ _ B) as (dreg & s2 & i3 & i4 & C & D). clear B.
  destruct (bind_inversion _ _ _ _ _ _ _ _ D) as (xx & s3 & i5 & i6 & E & G). clear D.
  rewrite (add_moves_stksize _ _ _ _ _ _ _ G).
  eapply rec_stk. eexact E. simpl; auto.
  rewrite (reserve_regs_stksize _ _ _ _ _ C). rewrite (reserve_nodes_stksize _ _ _ _ _ A). auto.
Qed.

Lemma expand_instr_stk:
  forall ctx pc i s x s' I,
  expand_instr fenv rec ctx pc i s = R x s' I ->
  st_stksize s <= Ptrofs.max_signed ->
  st_stksize s' <= Ptrofs.max_signed.
Proof.
  intros. unfold expand_instr in H.
  destruct i as [s1 | op args res s1 | chunk addr args dst s1 | chunk addr args src s1
                 | sg ros args res s1 | sg ros args | ef args res s1 | cond args s1 s2 | r tbl | or];
  try (rewrite (set_instr_stksize _ _ _ _ _ _ H); auto; fail).
- (* call *)
  destruct (can_inline fenv ros) as [ | id f P Q].
  + rewrite (set_instr_stksize _ _ _ _ _ _ H); auto.
  + destruct (call_test sg f && stack_test_call ctx f) eqn:T.
    * apply andb_prop in T. destruct T as [T1 T2]. unfold stack_test_call in T2.
      destruct (zle (align (dstk ctx + mstk ctx) (Memdata.min_safe_alignment (fn_stacksize f))
                     + Z.max (fn_stacksize f) 0)
                    Ptrofs.max_signed) as [L|L];
      simpl in T2; try discriminate.
      destruct (bind_inversion _ _ _ _ _ _ _ _ H) as (n & s2 & i1 & i2 & A & B). clear H.
      rewrite (set_instr_stksize _ _ _ _ _ _ B).
      eapply inline_function_stk. eexact A. auto. auto.
    * rewrite (set_instr_stksize _ _ _ _ _ _ H); auto.
- (* tail call *)
  destruct (can_inline fenv ros) as [ | id f P Q].
  + destruct (retinfo ctx) as [[rpc rreg]|];
    rewrite (set_instr_stksize _ _ _ _ _ _ H); auto.
  + destruct (tailcall_test ctx sg f && stack_test_tail ctx f) eqn:T.
    * apply andb_prop in T. destruct T as [T1 T2]. unfold stack_test_tail in T2.
      destruct (zle (align (dstk ctx) (Memdata.min_safe_alignment (fn_stacksize f))
                     + Z.max (fn_stacksize f) 0)
                    Ptrofs.max_signed) as [L|L];
      simpl in T2; try discriminate.
      destruct (bind_inversion _ _ _ _ _ _ _ _ H) as (n & s2 & i1 & i2 & A & B). clear H.
      rewrite (set_instr_stksize _ _ _ _ _ _ B).
      eapply inline_tail_function_stk. eexact A. auto. auto.
    * destruct (retinfo ctx) as [[rpc rreg]|];
      rewrite (set_instr_stksize _ _ _ _ _ _ H); auto.
- (* return *)
  destruct (retinfo ctx); rewrite (set_instr_stksize _ _ _ _ _ _ H); auto.
Qed.

Lemma mlist_iter2_stk:
  forall ctx l s x s' I,
  mlist_iter2 (expand_instr fenv rec ctx) l s = R x s' I ->
  st_stksize s <= Ptrofs.max_signed ->
  st_stksize s' <= Ptrofs.max_signed.
Proof.
  induction l; simpl; intros.
  - unfold ret in H. inv H. auto.
  - destruct a as [pc i].
    destruct (bind_inversion _ _ _ _ _ _ _ _ H) as (y & s2 & i1 & i2 & A & B). clear H.
    eapply IHl. eexact B. eapply expand_instr_stk. eexact A. auto.
Qed.

Lemma expand_cfg_rec_stk:
  forall ctx f s x s' I,
  expand_cfg_rec fenv rec ctx f s = R x s' I ->
  ctx.(dstk) + ctx.(mstk) <= Ptrofs.max_signed ->
  st_stksize s <= Ptrofs.max_signed ->
  st_stksize s' <= Ptrofs.max_signed.
Proof.
  intros. unfold expand_cfg_rec in H.
  destruct (bind_inversion _ _ _ _ _ _ _ _ H) as (y & s2 & i1 & i2 & A & B). clear H.
  exploit ptree_mfold_spec; eauto. intros [I' IT].
  eapply mlist_iter2_stk. eexact IT.
  rewrite (request_stack_stksize _ _ _ _ _ A). apply Z.max_lub; auto.
Qed.

End STACK_INVARIANT.

Lemma expand_cfg_stk:
  forall fenv ctx f s x s' I,
  expand_cfg fenv ctx f s = R x s' I ->
  ctx.(dstk) + ctx.(mstk) <= Ptrofs.max_signed ->
  st_stksize s <= Ptrofs.max_signed ->
  st_stksize s' <= Ptrofs.max_signed.
Proof.
  intros fenv0; pattern fenv0. apply well_founded_ind with (R := ltof _ size_fenv).
  apply well_founded_ltof.
  intros. unfold expand_cfg in H0. rewrite unroll_Fixm in H0.
  eapply expand_cfg_rec_stk. 2: eexact H0. 2: auto. 2: auto.
  intros fenv' L ctx0 f0 s0 y0 s'0 i0 EQ B1 B2.
  exact (H fenv' L ctx0 f0 s0 y0 s'0 i0 EQ B1 B2).
Qed.

Lemma expand_function_stk:
  forall fenv f ctx s' I,
  expand_function fenv f initstate = R ctx s' I ->
  Z.max f.(fn_stacksize) 0 <= Ptrofs.max_signed ->
  st_stksize s' <= Ptrofs.max_signed.
Proof.
  intros. unfold expand_function in H. cbv zeta in H.
  destruct (bind_inversion _ _ _ _ _ _ _ _ H) as (dpc & s1 & i1 & i2 & A & B). clear H.
  destruct (bind_inversion _ _ _ _ _ _ _ _ B) as (dreg & s2 & i3 & i4 & C & D). clear B.
  destruct (bind_inversion _ _ _ _ _ _ _ _ D) as (xx & s3 & i5 & i6 & E & G). clear D.
  unfold ret in G. inv G.
  eapply expand_cfg_stk. eexact E.
  simpl. lia.
  rewrite (reserve_regs_stksize _ _ _ _ _ C). rewrite (reserve_nodes_stksize _ _ _ _ _ A).
  unfold initstate; simpl. generalize H0. apply Z.le_trans. apply Z.le_max_r.
Qed.

(** * Success of the pass *)

(** A function is built from every function whose stack block is
  within the bound of [Tailcallcomplete.wf_stacksize], for every
  environment, and the stack block of the function built is within
  this bound. *)

Theorem build_function_total:
  forall fenv f,
  f.(fn_stacksize) <= Ptrofs.max_signed ->
  exists f', build_function fenv f = OK f'
          /\ f'.(fn_stacksize) <= Ptrofs.max_signed
          /\ f'.(fn_sig) = f.(fn_sig)
          /\ f'.(fn_params) =
               sregs (initcontext 1%positive 1%positive (max_reg_function f) f.(fn_stacksize))
                     f.(fn_params).
Proof.
  intros. unfold build_function.
  destruct (expand_function fenv f initstate) as [ctx s I] eqn:E.
  assert (P: 0 <= Ptrofs.max_signed) by (vm_compute; intro; discriminate).
  assert (Q: Ptrofs.max_signed < Ptrofs.max_unsigned) by (vm_compute; reflexivity).
  assert (B: st_stksize s <= Ptrofs.max_signed).
  { eapply expand_function_stk. eexact E. apply Z.max_lub; auto. }
  destruct (zlt (st_stksize s) Ptrofs.max_unsigned); [ | extlia ].
  assert (CTX: ctx = initcontext 1%positive 1%positive (max_reg_function f) f.(fn_stacksize)).
  { unfold expand_function in E. cbv zeta in E.
    destruct (bind_inversion _ _ _ _ _ _ _ _ E) as (dpc & s1 & i1 & i2 & A & B'). clear E.
    destruct (bind_inversion _ _ _ _ _ _ _ _ B') as (dreg & s2 & i3 & i4 & C & D). clear B'.
    destruct (bind_inversion _ _ _ _ _ _ _ _ D) as (xx & s3 & i5 & i6 & E' & G). clear D.
    unfold ret in G. inv G.
    unfold reserve_nodes in A. inv A. unfold reserve_regs in C. inv C. reflexivity. }
  subst ctx. econstructor; split; eauto.
Qed.

(** The pass succeeds on every such function, for every environment:
  it returns the function built with the environment or the function
  built with the empty environment. *)

Theorem transf_function_total:
  forall fenv f,
  f.(fn_stacksize) <= Ptrofs.max_signed ->
  exists f', transf_function fenv f = OK f'
          /\ f'.(fn_stacksize) <= Ptrofs.max_signed
          /\ f'.(fn_sig) = f.(fn_sig)
          /\ f'.(fn_params) =
               sregs (initcontext 1%positive 1%positive (max_reg_function f) f.(fn_stacksize))
                     f.(fn_params).
Proof.
  intros fenv f B.
  destruct (build_function_total fenv f B) as (f1 & E1 & P1).
  unfold transf_function. rewrite E1.
  destruct (wf_size_dec size_budget f1).
- exists f1; auto.
- exact (build_function_total (PTree.empty function) f B).
Qed.

Theorem transf_program_succeeds:
  forall p,
  (forall id f, In (id, Gfun (Internal f)) p.(prog_defs) -> f.(fn_stacksize) <= Ptrofs.max_signed) ->
  exists p', transf_program p = OK p'.
Proof.
  intros. unfold transf_program.
  apply transform_partial_program_succeeds_pred
    with (P := fun f => f.(fn_stacksize) <= Ptrofs.max_signed); auto.
  intros f B. destruct (transf_function_total (funenv_program p) f B) as (f' & E & _). eauto.
Qed.

(** * The description of the output of the pass on one function *)

(** In the definitions below, [p] is the program transformed, [F] the
  function that the pass builds for one function of [p], and [env] a
  typing environment for [F].  A copy is given by its context [ctx]
  and the function [h] whose body it copies: the node [pc] of [h] is
  the node [spc ctx pc] of [F] and the register [r] of [h] is the
  register [sreg ctx r] of [F]. *)

(** The return point of a copy.  Without a return point, the copy keeps
  its returns and its tail calls, which are typed against the result
  of [F].  With a return point [(rpc, rreg)], the copy moves its
  results into [rreg] and branches to [rpc]; [rreg] is a register of
  an enclosing copy, below the registers of this copy. *)

Definition retinfo_ok (env: regenv) (F: function) (ctx: context) (h: function) : Prop :=
  match ctx.(retinfo) with
  | None => h.(fn_sig).(sig_res) = F.(fn_sig).(sig_res)
  | Some (rpc, rreg) =>
      env rreg = proj_sig_res h.(fn_sig)
      /\ Plt rreg ctx.(dreg)
      /\ valid_successor F rpc
  end.

(** The facts on a copy of [h] with context [ctx] in [F]: [h] is an
  internal function of [p]; the registers of the copy are those of
  [h], shifted, and [env] gives each of them the type that a typing
  environment of [h] gives the register of [h]; the return point is as
  above; the code of [F] holds the copy, in the sense of the relation
  [Inliningspec.tr_funbody]. *)

Record copy_data (p: program) (env: regenv) (F: function) (ctx: context) (h: function) : Prop :=
  mk_copy_data {
    cd_internal: exists id, In (id, Gfun (Internal h)) p.(prog_defs);
    cd_mreg: ctx.(mreg) = max_reg_function h;
    cd_env: exists envh,
      wt_function h envh /\ (forall r, Ple r ctx.(mreg) -> env (sreg ctx r) = envh r);
    cd_retinfo: retinfo_ok env F ctx h;
    cd_body: tr_funbody (funenv_program p) F.(fn_stacksize) ctx h F.(fn_code)
  }.

(** A node of [F] with its instruction: the node [spc ctx pc] of a
  copy, for a node [pc] of the function copied, or a move that
  [add_moves] wrote, between two registers of the same type.  [N]
  bounds the registers whose type the description reads: the
  description is kept by a change of [env] at or above [N]. *)

Inductive node_described (p: program) (env: regenv) (F: function) (N: positive)
    : node -> instruction -> Prop :=
  | nd_copy: forall ctx h pc i i',
      copy_data p env F ctx h ->
      Ple (Pos.add ctx.(dreg) ctx.(mreg)) N ->
      h.(fn_code)!pc = Some i ->
      F.(fn_code)!(spc ctx pc) = Some i' ->
      node_described p env F N (spc ctx pc) i'
  | nd_move: forall pc a d n,
      env a = env d ->
      Plt a N -> Plt d N ->
      valid_successor F n ->
      node_described p env F N pc (Iop Omove (a :: nil) d n).

(** The function [F] is described as an output of the pass on the
  function [f] of [p]: it has the signature of [f], its parameters and
  its entry point are those of a copy of [f], and every node of its
  code is described. *)

Definition output_described (p: program) (env: regenv) (f F: function) : Prop :=
  F.(fn_sig) = f.(fn_sig)
  /\ (exists ctx0,
        F.(fn_params) = sregs ctx0 f.(fn_params)
        /\ F.(fn_entrypoint) = spc ctx0 f.(fn_entrypoint)
        /\ copy_data p env F ctx0 f)
  /\ (exists N, forall pc i, F.(fn_code)!pc = Some i -> node_described p env F N pc i).

(** * Shifted registers and extension of a typing environment *)

Lemma shiftpos_one:
  forall x, shiftpos x 1%positive = x.
Proof.
  intros. unfold shiftpos. rewrite Pos.add_1_r. apply Pos.pred_succ.
Qed.

(** The registers of a copy lie in the range that [reserve_regs] gave
  it. *)

Lemma sreg_range:
  forall ctx r, Ple r ctx.(mreg) ->
  Ple ctx.(dreg) (sreg ctx r) /\ Plt (sreg ctx r) (Pos.add ctx.(dreg) ctx.(mreg)).
Proof.
  intros. unfold sreg. split.
  apply shiftpos_above.
  unfold Plt in *; unfold Ple in *; zify. rewrite shiftpos_eq. lia.
Qed.

(** [env_extend env d envh] is [env] below the register [d], and gives
  the register [shiftpos r d] the type that [envh] gives [r]. *)

Definition env_extend (env: regenv) (d: positive) (envh: regenv) : regenv :=
  fun r => if plt r d then env r else envh (Z.to_pos (Zpos r - Zpos d + 1)).

Lemma env_extend_below:
  forall env d envh r, Plt r d -> env_extend env d envh r = env r.
Proof.
  intros. unfold env_extend. destruct (plt r d); auto. contradiction.
Qed.

Lemma env_extend_shift:
  forall env d envh r, env_extend env d envh (shiftpos r d) = envh r.
Proof.
  intros. unfold env_extend. destruct (plt (shiftpos r d) d) as [L | L].
  - elim (shiftpos_not_below _ _ L).
  - f_equal. rewrite shiftpos_eq.
    replace (Zpos r + Zpos d - 1 - Zpos d + 1) with (Zpos r) by lia.
    apply Pos2Z.id.
Qed.

(** The types of a list of shifted registers. *)

Lemma sregs_types:
  forall (env envh: regenv) ctx rl,
  (forall r, In r rl -> env (sreg ctx r) = envh r) ->
  map env (sregs ctx rl) = map envh rl.
Proof.
  induction rl as [ | r rl IH]; simpl; intros AG.
  - auto.
  - rewrite AG by auto. rewrite IH; auto.
Qed.

Lemma sregs_norepet:
  forall ctx rl, list_norepet rl -> list_norepet (sregs ctx rl).
Proof.
  intros. unfold sregs. apply list_map_norepet; auto.
  intros x y _ _ NE. unfold sreg. apply shiftpos_diff; auto.
Qed.

(** * The description under a change of the typing environment *)

Lemma retinfo_ok_stable:
  forall env1 env2 F ctx h,
  (forall r, Plt r ctx.(dreg) -> env2 r = env1 r) ->
  retinfo_ok env1 F ctx h -> retinfo_ok env2 F ctx h.
Proof.
  unfold retinfo_ok; intros env1 env2 F ctx h AG RI.
  destruct (retinfo ctx) as [[rpc rreg] | ]; auto.
  destruct RI as (A & B & C). split; [ | split]; auto. rewrite AG; auto.
Qed.

Lemma copy_data_stable:
  forall p env1 env2 F ctx h,
  (forall r, Plt r (Pos.add ctx.(dreg) ctx.(mreg)) -> env2 r = env1 r) ->
  copy_data p env1 F ctx h -> copy_data p env2 F ctx h.
Proof.
  intros p env1 env2 F ctx h AG CD.
  destruct CD as [IN MR (envh & WT & EA) RI BODY].
  constructor; auto.
  - exists envh; split; auto. intros r LE. rewrite AG. auto.
    apply sreg_range; auto.
  - apply retinfo_ok_stable with env1; auto. intros r LT. apply AG. extlia.
Qed.

Lemma node_described_stable:
  forall p env1 env2 F N1 N2 pc i,
  (forall r, Plt r N1 -> env2 r = env1 r) ->
  Ple N1 N2 ->
  node_described p env1 F N1 pc i -> node_described p env2 F N2 pc i.
Proof.
  intros p env1 env2 F N1 N2 pc i AG LE ND. inv ND.
  - eapply nd_copy; eauto.
    + apply copy_data_stable with env1; auto. intros r LT. apply AG. extlia.
    + extlia.
  - apply nd_move; auto.
    + rewrite ! AG by auto. auto.
    + extlia.
    + extlia.
Qed.

(** * The functions of the environment *)

(** A function of the environment of the pass is an internal function
  of the program.  The identifier may be bound to several definitions
  in [prog_defs p]; the environment holds the last one. *)

Lemma funenv_program_internal:
  forall p id g,
  (funenv_program p)!id = Some g -> In (id, Gfun (Internal g)) p.(prog_defs).
Proof.
  intros. apply in_prog_defmap. apply funenv_program_compat. auto.
Qed.

(** [expand_cfg] is the unrolling of its own definition. *)

Lemma expand_cfg_unroll:
  forall fe ctx f,
  expand_cfg fe ctx f =
  expand_cfg_rec fe (fun fe' (P: (size_fenv fe' < size_fenv fe)%nat) => expand_cfg fe') ctx f.
Proof.
  intros. unfold expand_cfg at 1. rewrite unroll_Fixm. reflexivity.
Qed.

(** * The nodes of a copy *)

(** The relation [tr_funbody] gives the instruction at the node of the
  copy for every node of the function copied. *)

Lemma tr_funbody_instr:
  forall fenv stk ctx h c pc i,
  tr_funbody fenv stk ctx h c -> h.(fn_code)!pc = Some i ->
  tr_instr fenv stk ctx pc i c.
Proof.
  intros fenv stk ctx h c pc i TB A. inv TB. auto.
Qed.

Lemma tr_instr_defined:
  forall fenv stk ctx pc i c,
  tr_instr fenv stk ctx pc i c -> exists i', c!(spc ctx pc) = Some i'.
Proof.
  intros. inv H; eauto.
Qed.

(** A node of the function copied gives a node of the output. *)

Lemma shifted_successor_valid:
  forall fenv stk ctx h c s,
  tr_funbody fenv stk ctx h c ->
  valid_successor h s ->
  exists i, c!(spc ctx s) = Some i.
Proof.
  intros fenv stk ctx h c s TB [i A].
  eapply tr_instr_defined. eapply tr_funbody_instr; eauto.
Qed.

(** The first node of a chain of moves is defined when its last
  successor is. *)

Lemma tr_moves_start_defined:
  forall c pc1 srcs dsts pc2,
  tr_moves c pc1 srcs dsts pc2 ->
  (exists i, c!pc2 = Some i) -> exists i, c!pc1 = Some i.
Proof.
  induction 1; intros.
  - apply IHtr_moves. eauto.
  - auto.
Qed.

(** * Shifted operations, addressing modes and builtin arguments *)

(** [shift_stack_operation] keeps [Omove] and maps no other operation
  to it. *)

Lemma sop_move:
  forall d op, shift_stack_operation d op = Omove <-> op = Omove.
Proof.
  intros; destruct op; simpl; split; intros; congruence.
Qed.

(** The clause [wf_operation]: the shift changes the offset of an
  [Ainstack] alone, [wf_operation] refuses [Olea (Ainstack _)] and
  accepts every [Oleal]. *)

Lemma wf_operation_shift:
  forall d op, wf_operation op -> wf_operation (shift_stack_operation d op).
Proof.
  intros d op WF. destruct op; simpl in *; auto.
  destruct a; simpl in *; auto.
Qed.

(** A shifted builtin never has a result split in two registers. *)

Lemma wf_instr_sbuiltin:
  forall ctx ef args res s,
  wf_instr (Ibuiltin ef (map (sbuiltinarg ctx) args) (sbuiltinres ctx res) s).
Proof.
  intros. destruct res; simpl; auto.
Qed.

(** The shifts keep the global identifiers that an instruction names. *)

Lemma globals_shift_stack_addressing:
  forall d addr, globals_addressing (shift_stack_addressing d addr) = globals_addressing addr.
Proof.
  intros; destruct addr; reflexivity.
Qed.

Lemma globals_shift_stack_operation:
  forall d op, globals_operation (shift_stack_operation d op) = globals_operation op.
Proof.
  intros; destruct op; simpl; auto using globals_shift_stack_addressing.
Qed.

Lemma globals_sbuiltinarg:
  forall ctx a, globals_of_builtin_arg (sbuiltinarg ctx a) = globals_of_builtin_arg a.
Proof.
  induction a; simpl; auto. rewrite IHa1, IHa2; auto. rewrite IHa1, IHa2; auto.
Qed.

Lemma globals_sbuiltinargs:
  forall ctx al,
  globals_of_builtin_args (map (sbuiltinarg ctx) al) = globals_of_builtin_args al.
Proof.
  unfold globals_of_builtin_args. induction al as [ | a al IH]; simpl.
  - auto.
  - rewrite globals_sbuiltinarg, IH. auto.
Qed.

(** The shifts keep the types of the arguments and of the result of a
  builtin, when the typing environment of the output gives a shifted
  register the type of the register of the function copied. *)

Lemma type_sbuiltinarg:
  forall (env env': regenv) ctx a,
  (forall r, In r (params_of_builtin_arg a) -> env' (sreg ctx r) = env r) ->
  type_of_builtin_arg env' (sbuiltinarg ctx a) = type_of_builtin_arg env a.
Proof.
  induction a; simpl; intros; auto.
Qed.

Lemma type_sbuiltinargs:
  forall (env env': regenv) ctx al,
  (forall r, In r (params_of_builtin_args al) -> env' (sreg ctx r) = env r) ->
  map (type_of_builtin_arg env') (map (sbuiltinarg ctx) al) = map (type_of_builtin_arg env) al.
Proof.
  induction al as [ | a al IH]; simpl; intros AG.
  - auto.
  - rewrite type_sbuiltinarg with (env := env).
    + rewrite IH; auto. intros r IN. apply AG. apply in_or_app; auto.
    + intros r IN. apply AG. apply in_or_app; auto.
Qed.

Lemma type_sbuiltinres:
  forall (env env': regenv) ctx res,
  (forall r, res = BR r -> env' (sreg ctx r) = env r) ->
  type_of_builtin_res env' (sbuiltinres ctx res) = type_of_builtin_res env res.
Proof.
  destruct res; simpl; intros; auto.
Qed.
