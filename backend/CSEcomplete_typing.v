(** Completeness of the pass [CSE]: the typing invariant through the
  transfer function.

  Every numbering of the analysis satisfies [numbering_typed env],
  where [env] types the function: the transfer function keeps the
  invariant at a node whose instruction is typed by [env] and, if it
  is a call to a known runtime function, has the result type of this
  function ([transfer_typed]).

  The lemmas follow those of [CSEproof] on the satisfiability of
  numberings, with the typing [tyv] of the value numbers in the place
  of the valuation:
  - a value number given to a register has the type of the register
    ([valnum_reg_typed], [valnum_regs_typed]); a fresh value number
    extends the typing, which is unchanged below [num_next];
  - [add_rhs] gives a register the number of an equation whose
    right-hand side has the type of the register, or a fresh number
    with a new equation;
  - the other operations on numberings remove equations, forget the
    number of a register, or add [Load] equations that have the number
    and the chunk of an existing one.

  The file also gives what the rewriting of an instruction reads of a
  typed numbering: the type of a register of a value number
  ([reg_valnum_typed], [regs_valnums_typed]), of a register that holds
  a right-hand side ([find_rhs_typed]), and the hypothesis [get_typed]
  for the equations ([num_typed_get]). *)

Require Import Coqlib Maps Errors Integers AST Builtins.
Require Import Op Registers RTL RTLtyping.
Require Import ValueDomain ValueAnalysis CSEdomain CombineOp CSE CSEproof.
Require Import CSEcomplete_support.

(** * Typings of the value numbers *)

(** Two compatible right-hand sides have the same type. *)

Lemma rhs_compat_type:
  forall rh rh', rhs_compat rh rh' -> rhs_type rh' = rhs_type rh.
Proof.
  destruct 1; reflexivity.
Qed.

(** Two typings that agree below [upto] agree on a right-hand side
  and on an equation whose value numbers are below [upto]. *)

Lemma rhs_args_typed_exten:
  forall tyv1 tyv2 upto rh,
  tyv_agree tyv1 tyv2 upto -> wf_rhs upto rh ->
  rhs_args_typed tyv1 rh -> rhs_args_typed tyv2 rh.
Proof.
  intros tyv1 tyv2 upto rh AG WR TA. destruct rh; simpl in *; auto.
  rewrite <- TA. apply list_map_exten. intros x IN. symmetry. apply AG. apply WR. exact IN.
Qed.

Lemma eq_typed_exten:
  forall tyv1 tyv2 upto v str rh,
  tyv_agree tyv1 tyv2 upto ->
  wf_equation upto (Eq v str rh) ->
  tyv1 v = rhs_type rh /\ rhs_args_typed tyv1 rh ->
  tyv2 v = rhs_type rh /\ rhs_args_typed tyv2 rh.
Proof.
  intros tyv1 tyv2 upto v str rh AG [A B] [C D]. split.
- rewrite AG by auto. exact C.
- eapply rhs_args_typed_exten; eauto.
Qed.

(** * The value numbers given to registers *)

Lemma valnum_reg_typed:
  forall env tyv n r n' v,
  num_typed env tyv n ->
  valnum_reg n r = (n', v) ->
  exists tyv',
     num_typed env tyv' n'
  /\ tyv' v = env r
  /\ tyv_agree tyv tyv' n.(num_next)
  /\ Plt v n'.(num_next)
  /\ Ple n.(num_next) n'.(num_next).
Proof.
  unfold valnum_reg; intros env tyv n r n' v NT VR.
  assert (WF := nt_wf _ _ _ NT).
  destruct (num_reg n)!r as [v' | ] eqn:NR.
- inv VR. exists tyv; splitall.
  + auto.
  + symmetry. eapply nt_reg; eauto.
  + red; auto.
  + eauto with cse.
  + apply Ple_refl.
- inv VR; simpl.
  set (tyv' := fun vn => if peq vn n.(num_next) then env r else tyv vn).
  assert (AG: tyv_agree tyv tyv' n.(num_next)).
  { red; intros. unfold tyv'. apply peq_false. apply Plt_ne; auto. }
  exists tyv'; splitall.
  + constructor; simpl.
    * constructor; simpl.
      { intros e IN. apply wf_equation_incr with (num_next n). eauto with cse. extlia. }
      { intros r0 v0 G. rewrite PTree.gsspec in G. destruct (peq r0 r).
        inv G; extlia.
        apply Plt_trans_succ; eauto with cse. }
      { intros r0 v0 IN. rewrite PMap.gsspec in IN. destruct (peq v0 (num_next n)).
        replace r0 with r by (simpl in IN; intuition). rewrite PTree.gss. subst; auto.
        exploit wf_num_val; eauto with cse. intro G.
        rewrite PTree.gso by congruence. auto. }
    * intros r0 v0 G. unfold tyv'. rewrite PTree.gsspec in G. destruct (peq r0 r).
      inv G. rewrite peq_true; auto.
      rewrite peq_false. eapply nt_reg; eauto. apply Plt_ne; eauto with cse.
    * intros v0 str rh IN. eapply eq_typed_exten; eauto.
      eapply (wf_num_eqs _ WF); eauto. eapply nt_eq; eauto.
  + unfold tyv'. rewrite peq_true; auto.
  + auto.
  + extlia.
  + extlia.
Qed.

Lemma valnum_regs_typed:
  forall env rl tyv n n' vl,
  num_typed env tyv n ->
  valnum_regs n rl = (n', vl) ->
  exists tyv',
     num_typed env tyv' n'
  /\ map tyv' vl = map env rl
  /\ tyv_agree tyv tyv' n.(num_next)
  /\ (forall v, In v vl -> Plt v n'.(num_next))
  /\ Ple n.(num_next) n'.(num_next).
Proof.
  induction rl as [ | r rl IH]; simpl; intros tyv n n' vl NT VR.
- inv VR. exists tyv; splitall; auto. red; auto. simpl; tauto. apply Ple_refl.
- destruct (valnum_reg n r) as [n1 v1] eqn:V1.
  destruct (valnum_regs n1 rl) as [n2 vs] eqn:V2.
  inv VR.
  destruct (valnum_reg_typed _ _ _ _ _ _ NT V1) as (tyv2 & A & B & C & D & E).
  destruct (IH _ _ _ _ A V2) as (tyv3 & P & Q & R & S & T).
  exists tyv3; splitall.
  + auto.
  + simpl; f_equal; auto. rewrite R; auto.
  + red; intros. transitivity (tyv2 v); auto. apply R. extlia.
  + simpl; intros v [EQ | IN]; auto. subst v1; extlia.
  + extlia.
Qed.

Lemma valnum_builtin_arg_typed:
  forall env a tyv n n' a',
  num_typed env tyv n ->
  valnum_builtin_arg n a = (n', a') ->
  exists tyv',
     num_typed env tyv' n'
  /\ tyv_agree tyv tyv' n.(num_next)
  /\ (forall vn, In vn (params_of_builtin_arg a') -> Plt vn n'.(num_next))
  /\ Ple n.(num_next) n'.(num_next).
Proof.
  induction a; simpl; intros tyv nb nb' a' NT VB.
2-9: inv VB; exists tyv; simpl; intuition auto using Ple_refl; red; auto.
- destruct (valnum_reg nb x) as [n1 vn] eqn:VR. inv VB.
  destruct (valnum_reg_typed _ _ _ _ _ _ NT VR) as (tyv2 & A & B & C & D & E).
  exists tyv2; splitall; simpl; auto. intuition congruence.
- destruct (valnum_builtin_arg nb a1) as [n1 a1'] eqn:VB1.
  destruct (valnum_builtin_arg n1 a2) as [n2 a2'] eqn:VB2.
  inv VB.
  destruct (IHa1 _ _ _ _ NT VB1) as (tyv2 & A & C & D & E).
  destruct (IHa2 _ _ _ _ A VB2) as (tyv3 & P & R & S & T).
  exists tyv3; splitall; simpl; auto.
  + red; intros. transitivity (tyv2 v). apply R. extlia. apply C. auto.
  + intros vn IN. rewrite in_app_iff in IN. destruct IN as [IN | IN]; auto. apply D in IN. extlia.
  + extlia.
- destruct (valnum_builtin_arg nb a1) as [n1 a1'] eqn:VB1.
  destruct (valnum_builtin_arg n1 a2) as [n2 a2'] eqn:VB2.
  inv VB.
  destruct (IHa1 _ _ _ _ NT VB1) as (tyv2 & A & C & D & E).
  destruct (IHa2 _ _ _ _ A VB2) as (tyv3 & P & R & S & T).
  exists tyv3; splitall; simpl; auto.
  + red; intros. transitivity (tyv2 v). apply R. extlia. apply C. auto.
  + intros vn IN. rewrite in_app_iff in IN. destruct IN as [IN | IN]; auto. apply D in IN. extlia.
  + extlia.
Qed.

Lemma valnum_builtin_args_typed:
  forall env al tyv n n' al',
  num_typed env tyv n ->
  valnum_builtin_args n al = (n', al') ->
  exists tyv',
     num_typed env tyv' n'
  /\ tyv_agree tyv tyv' n.(num_next)
  /\ (forall vn, In vn (params_of_builtin_args al') -> Plt vn n'.(num_next))
  /\ Ple n.(num_next) n'.(num_next).
Proof.
  induction al as [ | a al IH]; simpl; intros tyv n n' al' NT VB.
- inv VB. exists tyv; splitall; auto. red; auto. simpl; tauto. apply Ple_refl.
- destruct (valnum_builtin_arg n a) as [n1 a1'] eqn:V1.
  destruct (valnum_builtin_args n1 al) as [n2 al''] eqn:V2.
  inv VB.
  destruct (valnum_builtin_arg_typed _ _ _ _ _ _ NT V1) as (tyv2 & A & C & D & E).
  destruct (IH _ _ _ _ A V2) as (tyv3 & P & R & S & T).
  exists tyv3; splitall.
  + auto.
  + red; intros. transitivity (tyv2 v); auto. apply R. extlia.
  + simpl; intros vn IN. rewrite in_app_iff in IN. destruct IN as [IN | IN]; auto.
    apply D in IN. extlia.
  + extlia.
Qed.

(** * What the rewriting reads of a typed numbering *)

Lemma reg_valnum_typed:
  forall env tyv n v r,
  num_typed env tyv n -> reg_valnum n v = Some r -> env r = tyv v.
Proof.
  unfold reg_valnum; intros env tyv n v r NT RV.
  destruct (num_val n)#v as [ | r1 rl] eqn:E; inv RV.
  eapply nt_reg; eauto. eapply wf_num_val. eapply nt_wf; eauto.
  rewrite E; auto with coqlib.
Qed.

Lemma regs_valnums_typed:
  forall env tyv n,
  num_typed env tyv n ->
  forall vl rl, regs_valnums n vl = Some rl -> map env rl = map tyv vl.
Proof.
  intros env tyv n NT. induction vl as [ | v vl IH]; simpl; intros rl RV.
- inv RV; auto.
- destruct (reg_valnum n v) as [r1 | ] eqn:RV1; try discriminate.
  destruct (regs_valnums n vl) as [rl1 | ] eqn:RVL; inv RV.
  simpl; f_equal. eapply reg_valnum_typed; eauto. eauto.
Qed.

(** A register that [find_rhs] returns for a right-hand side has the
  type of this right-hand side. *)

Lemma find_rhs_typed:
  forall env tyv n rh r,
  num_typed env tyv n -> find_rhs n rh = Some r -> env r = rhs_type rh.
Proof.
  unfold find_rhs; intros env tyv n rh r NT F.
  destruct (find_valnum_rhs' rh (num_eqs n)) as [vres | ] eqn:E; try discriminate.
  destruct (find_valnum_rhs'_charact _ _ _ E) as (strict & rh' & IN & COMPAT).
  rewrite (reg_valnum_typed _ _ _ _ _ NT F).
  destruct (nt_eq _ _ _ NT _ _ _ IN) as [A _]. rewrite A. apply rhs_compat_type; auto.
Qed.

(** The operation equations of a typed numbering, as the combination
  reads them. *)

Lemma num_typed_get:
  forall env tyv n,
  num_typed env tyv n -> get_typed (fun v => find_valnum_num v n.(num_eqs)) tyv.
Proof.
  intros env tyv n NT v op vl F. apply find_valnum_num_charact in F.
  destruct (nt_eq _ _ _ NT _ _ _ F) as [A B]. simpl in A, B. auto.
Qed.

(** * The operations on numberings *)

Lemma add_rhs_typed:
  forall env tyv n rd rh,
  num_typed env tyv n ->
  wf_rhs n.(num_next) rh ->
  env rd = rhs_type rh ->
  rhs_args_typed tyv rh ->
  numbering_typed env (add_rhs n rd rh).
Proof.
  unfold add_rhs; intros env tyv n rd rh NT WR TY TA.
  assert (WF := nt_wf _ _ _ NT).
  destruct (find_valnum_rhs rh n.(num_eqs)) as [vres | ] eqn:FIND.
- (* A value number exists already *)
  destruct (find_valnum_rhs_charact _ _ _ FIND) as (rh' & IN & COMPAT).
  destruct (wf_num_eqs _ WF _ IN) as [A B].
  destruct (nt_eq _ _ _ NT _ _ _ IN) as [C D].
  exists tyv; constructor; simpl.
  + constructor; simpl.
    * eauto with cse.
    * intros r v G. rewrite PTree.gsspec in G. destruct (peq r rd).
      inv G. auto.
      eauto with cse.
    * intros r v IN'. eapply update_reg_charact; eauto with cse.
  + intros r v G. rewrite PTree.gsspec in G. destruct (peq r rd).
    inv G. rewrite C, TY. symmetry. apply rhs_compat_type; auto.
    eapply nt_reg; eauto.
  + intros v str rh0 IN'. eapply nt_eq; eauto.
- (* Assigning a new value number *)
  set (tyv2 := fun v => if peq v n.(num_next) then rhs_type rh else tyv v).
  assert (AG: tyv_agree tyv tyv2 n.(num_next)).
  { red; intros. unfold tyv2. apply peq_false. apply Plt_ne; auto. }
  exists tyv2; constructor; simpl.
  + constructor; simpl.
    * intros e [EQ | IN].
      subst e. simpl; split. extlia.
      red; intros. apply Plt_trans_succ; eauto.
      apply wf_equation_incr with (num_next n). eauto with cse. extlia.
    * intros r v G. rewrite PTree.gsspec in G. destruct (peq r rd).
      inv G. extlia.
      apply Plt_trans_succ; eauto with cse.
    * intros r v IN. apply update_reg_charact; eauto with cse.
  + intros r v G. rewrite PTree.gsspec in G. unfold tyv2. destruct (peq r rd).
    inv G. rewrite peq_true; auto.
    rewrite peq_false. eapply nt_reg; eauto.
    apply Plt_ne; eauto with cse.
  + intros v str rh0 [EQ | IN].
    * inv EQ. split. unfold tyv2; rewrite peq_true; auto.
      eapply rhs_args_typed_exten; eauto.
    * eapply eq_typed_exten; eauto. eapply (wf_num_eqs _ WF); eauto. eapply nt_eq; eauto.
Qed.

Lemma add_op_typed:
  forall f env n op args dst s,
  numbering_typed env n ->
  wt_instr f env (Iop op args dst s) ->
  numbering_typed env (add_op n dst op args).
Proof.
  unfold add_op; intros f env n op args dst s [tyv NT] WT.
  destruct (is_move_operation op args) as [src | ] eqn:ISMOVE.
- (* special case for moves *)
  destruct (is_move_operation_correct _ _ ISMOVE) as [A B]; subst op args.
  assert (TY: env dst = env src) by (inv WT; congruence).
  destruct (valnum_reg n src) as [n1 vsrc] eqn:VN.
  destruct (valnum_reg_typed _ _ _ _ _ _ NT VN) as (tyv2 & A & B & C & D & E).
  assert (WF1 := nt_wf _ _ _ A).
  exists tyv2; constructor; simpl.
  + constructor; simpl.
    * eauto with cse.
    * intros r v G. rewrite PTree.gsspec in G. destruct (peq r dst).
      inv G. auto.
      eauto with cse.
    * intros r v IN. eapply update_reg_charact; eauto with cse.
  + intros r v G. rewrite PTree.gsspec in G. destruct (peq r dst).
    inv G. congruence.
    eapply nt_reg; eauto.
  + intros v str rh IN. eapply nt_eq; eauto.
- (* general case *)
  assert (TY: map env args = fst (type_of_operation op) /\ env dst = snd (type_of_operation op)).
  { inv WT. simpl in ISMOVE; discriminate. auto. }
  destruct TY as [TY1 TY2].
  destruct (valnum_regs n args) as [n1 vl] eqn:VN.
  destruct (valnum_regs_typed _ _ _ _ _ _ NT VN) as (tyv2 & A & B & C & D & E).
  apply add_rhs_typed with tyv2.
  + exact A.
  + exact D.
  + exact TY2.
  + simpl. congruence.
Qed.

Lemma add_load_typed:
  forall env n dst chunk addr args p,
  numbering_typed env n ->
  env dst = type_of_chunk chunk ->
  numbering_typed env (add_load n dst chunk addr args p).
Proof.
  unfold add_load; intros env n dst chunk addr args p [tyv NT] TY.
  destruct (valnum_regs n args) as [n1 vl] eqn:VN.
  destruct (valnum_regs_typed _ _ _ _ _ _ NT VN) as (tyv2 & A & B & C & D & E).
  apply add_rhs_typed with tyv2.
- exact A.
- exact D.
- exact TY.
- exact Logic.I.
Qed.

Lemma add_builtin_typed:
  forall env n res bf args,
  numbering_typed env n ->
  (forall rd, res = BR rd -> env rd = proj_sig_res (builtin_function_sig bf)) ->
  numbering_typed env (add_builtin n res bf args).
Proof.
  unfold add_builtin; intros env n res bf args NT TY.
  destruct res as [rd | | hi lo]; auto.
  destruct NT as [tyv NT].
  destruct (valnum_builtin_args n args) as [n1 args1] eqn:VB.
  destruct (valnum_builtin_args_typed _ _ _ _ _ _ NT VB) as (tyv2 & A & C & D & E).
  apply add_rhs_typed with tyv2.
- exact A.
- exact D.
- simpl. apply TY; auto.
- exact Logic.I.
Qed.

Lemma set_unknown_typed:
  forall env n r, numbering_typed env n -> numbering_typed env (set_unknown n r).
Proof.
  intros env n r [tyv NT]. assert (WF := nt_wf _ _ _ NT).
  exists tyv; constructor; simpl.
- constructor; simpl.
  + eauto with cse.
  + intros r0 v G. rewrite PTree.grspec in G. destruct (PTree.elt_eq r0 r).
    discriminate.
    eauto with cse.
  + intros r0 v IN. exploit forget_reg_charact; eauto with cse. intros [A B].
    rewrite PTree.gro; eauto with cse.
- intros r0 v G. rewrite PTree.grspec in G. destruct (PTree.elt_eq r0 r).
  discriminate.
  eapply nt_reg; eauto.
- intros v str rh IN. eapply nt_eq; eauto.
Qed.

Lemma set_res_unknown_typed:
  forall env n res, numbering_typed env n -> numbering_typed env (set_res_unknown n res).
Proof.
  intros env n res NT. destruct res; simpl; auto. apply set_unknown_typed; auto.
Qed.

Lemma kill_equations_num_typed:
  forall env tyv pred n, num_typed env tyv n -> num_typed env tyv (kill_equations pred n).
Proof.
  intros env tyv pred n NT. assert (WF := nt_wf _ _ _ NT).
  constructor; simpl.
- constructor; simpl; eauto with cse.
  intros e IN. destruct e. exploit kill_eqs_charact; eauto. intros [A B]. eauto with cse.
- intros r v G. eapply nt_reg; eauto.
- intros v str rh IN. exploit kill_eqs_charact; eauto. intros [A B]. eapply nt_eq; eauto.
Qed.

Lemma kill_equations_typed:
  forall env pred n, numbering_typed env n -> numbering_typed env (kill_equations pred n).
Proof.
  intros env pred n [tyv NT]. exists tyv. apply kill_equations_num_typed; auto.
Qed.

Lemma add_store_result_typed:
  forall env app n chunk addr rargs rsrc,
  numbering_typed env n ->
  env rsrc = type_of_chunk chunk ->
  numbering_typed env (add_store_result app n chunk addr rargs rsrc).
Proof.
  unfold add_store_result; intros env app n chunk addr rargs rsrc NT TY.
  destruct (vincl (avalue app rsrc) (store_normalized_range chunk)); auto.
  destruct NT as [tyv NT].
  destruct (valnum_reg n rsrc) as [n1 vsrc] eqn:VR1.
  destruct (valnum_regs n1 rargs) as [n2 vargs] eqn:VR2.
  destruct (valnum_reg_typed _ _ _ _ _ _ NT VR1) as (tyv2 & A & B & C & D & E).
  destruct (valnum_regs_typed _ _ _ _ _ _ A VR2) as (tyv3 & P & Q & R & S & T).
  assert (WF2 := nt_wf _ _ _ P).
  exists tyv3. constructor; simpl.
- constructor; simpl; eauto with cse.
  intros e [EQ | IN]; eauto with cse. subst e. split.
  eapply Pos.lt_le_trans; eauto.
  red; simpl; intros. auto.
- intros r v G. eapply nt_reg; eauto.
- intros v str rh [EQ | IN].
  + inv EQ. split; [ | exact Logic.I]. simpl. rewrite R by auto. congruence.
  + eapply nt_eq; eauto.
Qed.

(** An equation added for a block copy has the value number and the
  chunk of an equation of the numbering before the copy. *)

Lemma add_memcpy_typed:
  forall env tyv n1 n2 asrc adst sz,
  num_typed env tyv n1 -> num_typed env tyv n2 ->
  Ple (num_next n1) (num_next n2) ->
  num_typed env tyv (add_memcpy n1 n2 asrc adst sz).
Proof.
  intros env tyv n1 n2 asrc adst sz NT1 NT2 LE. unfold add_memcpy.
  destruct asrc; auto; destruct adst; auto.
  assert (WF1 := nt_wf _ _ _ NT1). assert (WF2 := nt_wf _ _ _ NT2).
  constructor; simpl.
- constructor; simpl; eauto with cse.
  intros e IN. destruct (add_memcpy_eqs_charact _ _ _ _ _ _ IN) as [X | (e0 & X & Y)].
  eauto with cse.
  apply wf_equation_incr with (num_next n1); auto.
  eapply shift_memcpy_eq_wf; eauto with cse.
- intros r v G. eapply nt_reg; eauto.
- intros v str rh IN. destruct (add_memcpy_eqs_charact _ _ _ _ _ _ IN) as [X | (e0 & X & Y)].
  eapply nt_eq; eauto.
  destruct (shift_memcpy_eq_inv _ _ _ _ _ Y) as (l & str0 & chunk & i & vl & p & j & E0 & E').
  subst e0. inv E'.
  destruct (nt_eq _ _ _ NT1 _ _ _ X) as [T1 _].
  split. exact T1. exact Logic.I.
Qed.

(** * The transfer function *)

(** The transfer function keeps the typing invariant at a node whose
  instruction is typed and, if it is a call to a known runtime
  function, has the result type of this function. *)

Theorem transfer_typed:
  forall f dm approx env pc i n,
  (fn_code f)!pc = Some i ->
  wt_instr f env i ->
  call_result_types_ok dm i ->
  numbering_typed env n ->
  numbering_typed env (transfer f dm approx pc n).
Proof.
  intros f dm approx env pc i n CODE WT CR NT. unfold transfer. rewrite CODE.
  destruct i; auto.
- (* Iop *)
  eapply add_op_typed; eauto.
- (* Iload *)
  apply add_load_typed; auto. inv WT; auto.
- (* Istore *)
  apply add_store_result_typed. apply kill_equations_typed; auto. inv WT; auto.
- (* Icall *)
  destruct (is_known_runtime_function dm s0) as [bf | ] eqn:KR.
  + apply add_builtin_typed. apply kill_equations_typed; auto.
    intros rd E; inv E. simpl in CR. rewrite <- (CR bf KR). inv WT; auto.
  + apply numbering_typed_empty.
- (* Itailcall *)
  apply numbering_typed_empty.
- (* Ibuiltin *)
  destruct e; try (apply numbering_typed_empty); try (apply set_res_unknown_typed; auto).
  + destruct (lookup_builtin_function name sg) as [bf | ] eqn:LK.
    * apply add_builtin_typed; auto.
      intros rd E; subst b. rewrite (lookup_builtin_function_sig _ _ _ LK).
      inv WT. auto.
    * apply set_res_unknown_typed. apply kill_equations_typed; auto.
  + apply kill_equations_typed; auto.
  + destruct l as [ | dst [ | src [ | ]]]; try (apply numbering_typed_empty).
    apply set_res_unknown_typed. destruct NT as [tyv NT]. exists tyv.
    apply add_memcpy_typed; auto.
    apply kill_equations_num_typed; auto.
    simpl. apply Ple_refl.
Qed.
