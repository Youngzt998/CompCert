(** Completeness of the pass [CSE]: the operations of the equations.

  The transfer function of the analysis adds an operation equation
  only for the operation of an [Iop] instruction.  A property [Q] of
  operations that holds of the operations of the instructions of a
  function therefore holds of the operation of every operation
  equation of every numbering of the analysis ([num_ops Q]).

  With [Q := Asmgencomplete.wf_operation], the invariant gives the
  clause on instructions for the image of an instruction
  ([transf_instr_wf]).  With [Q := op_globals_ok P], it gives the
  clause on identifiers ([transf_instr_globals]): an identifier that
  the image of an instruction names is named by the instruction or by
  the operation of an equation.  The image of a call is the call or a
  move ([transf_instr_calls_usable]). *)

Require Import Coqlib Maps Errors AST Integers Builtins.
Require Import Op Registers RTL ValueDomain ValueAnalysis CSEdomain Kildall.
Require Import CombineOp CSE CSEproof.
Require Import Completeness Asmgencomplete Tailcallcomplete.
Require Import CSEcomplete_support CSEcomplete_combine.

(** * The equations that the operations on numberings keep *)

(** The numbers given to registers and to the arguments of a builtin
  leave the equations unchanged. *)

Lemma valnum_reg_eqs:
  forall n r n' v, valnum_reg n r = (n', v) -> num_eqs n' = num_eqs n.
Proof.
  unfold valnum_reg; intros n r n' v VR. destruct ((num_reg n)!r); inv VR; auto.
Qed.

Lemma valnum_regs_eqs:
  forall rl n n' vl, valnum_regs n rl = (n', vl) -> num_eqs n' = num_eqs n.
Proof.
  induction rl as [ | r rl IH]; simpl; intros n n' vl VR.
- inv VR; auto.
- destruct (valnum_reg n r) as [n1 v1] eqn:A. destruct (valnum_regs n1 rl) as [n2 vl2] eqn:B.
  inv VR. rewrite (IH _ _ _ B). eapply valnum_reg_eqs; eauto.
Qed.

Lemma valnum_builtin_arg_eqs:
  forall a n n' a', valnum_builtin_arg n a = (n', a') -> num_eqs n' = num_eqs n.
Proof.
  induction a; simpl; intros nb nb' a' VB; try (inv VB; reflexivity).
- destruct (valnum_reg nb x) as [n1 v] eqn:V. inv VB. eapply valnum_reg_eqs; eauto.
- destruct (valnum_builtin_arg nb a1) as [n1 v1] eqn:A1.
  destruct (valnum_builtin_arg n1 a2) as [n2 v2] eqn:A2. inv VB.
  rewrite (IHa2 _ _ _ A2). eapply IHa1; eauto.
- destruct (valnum_builtin_arg nb a1) as [n1 v1] eqn:A1.
  destruct (valnum_builtin_arg n1 a2) as [n2 v2] eqn:A2. inv VB.
  rewrite (IHa2 _ _ _ A2). eapply IHa1; eauto.
Qed.

Lemma valnum_builtin_args_eqs:
  forall al n n' al', valnum_builtin_args n al = (n', al') -> num_eqs n' = num_eqs n.
Proof.
  induction al as [ | a al IH]; simpl; intros n n' al' VB.
- inv VB; auto.
- destruct (valnum_builtin_arg n a) as [n1 v1] eqn:A.
  destruct (valnum_builtin_args n1 al) as [n2 vl2] eqn:B. inv VB.
  rewrite (IH _ _ _ B). eapply valnum_builtin_arg_eqs; eauto.
Qed.

(** * The invariant through the transfer function *)

Section NUM_OPS.

Variable Q: operation -> Prop.

Lemma num_ops_same_eqs:
  forall n n', num_eqs n' = num_eqs n -> num_ops Q n -> num_ops Q n'.
Proof.
  unfold num_ops; intros n n' E NO v str op vl IN. rewrite E in IN. eauto.
Qed.

Lemma add_rhs_ops:
  forall n rd rh,
  num_ops Q n -> (forall op vl, rh = Op op vl -> Q op) ->
  num_ops Q (add_rhs n rd rh).
Proof.
  unfold add_rhs, num_ops; intros n rd rh NO QR v str op vl IN.
  destruct (find_valnum_rhs rh (num_eqs n)); simpl in IN.
- eauto.
- destruct IN as [E | IN]. inv E; eauto. eauto.
Qed.

Lemma add_op_ops:
  forall n rd op rs, num_ops Q n -> Q op -> num_ops Q (add_op n rd op rs).
Proof.
  unfold add_op; intros n rd op rs NO QO. destruct (is_move_operation op rs).
- destruct (valnum_reg n r) as [n1 v] eqn:V.
  apply num_ops_same_eqs with n; auto. simpl. eapply valnum_reg_eqs; eauto.
- destruct (valnum_regs n rs) as [n1 vs] eqn:V. apply add_rhs_ops.
  + apply num_ops_same_eqs with n; auto. eapply valnum_regs_eqs; eauto.
  + intros op0 vl0 E. inv E. auto.
Qed.

Lemma add_load_ops:
  forall n rd chunk addr rs p, num_ops Q n -> num_ops Q (add_load n rd chunk addr rs p).
Proof.
  unfold add_load; intros n rd chunk addr rs p NO.
  destruct (valnum_regs n rs) as [n1 vs] eqn:V. apply add_rhs_ops.
- apply num_ops_same_eqs with n; auto. eapply valnum_regs_eqs; eauto.
- intros; discriminate.
Qed.

Lemma add_builtin_ops:
  forall n dst bf args, num_ops Q n -> num_ops Q (add_builtin n dst bf args).
Proof.
  unfold add_builtin; intros n dst bf args NO. destruct dst; auto.
  destruct (valnum_builtin_args n args) as [n1 args1] eqn:V. apply add_rhs_ops.
- apply num_ops_same_eqs with n; auto. eapply valnum_builtin_args_eqs; eauto.
- intros; discriminate.
Qed.

Lemma set_res_unknown_ops:
  forall n res, num_ops Q n -> num_ops Q (set_res_unknown n res).
Proof.
  unfold set_res_unknown; intros n res NO. destruct res; auto.
Qed.

Lemma kill_equations_ops:
  forall pred n, num_ops Q n -> num_ops Q (kill_equations pred n).
Proof.
  unfold kill_equations, num_ops; simpl; intros pred n NO v str op vl IN.
  destruct (kill_eqs_charact _ _ _ _ _ IN) as [_ IN']. eauto.
Qed.

Lemma add_store_result_ops:
  forall app n chunk addr rargs rsrc,
  num_ops Q n -> num_ops Q (add_store_result app n chunk addr rargs rsrc).
Proof.
  unfold add_store_result; intros app n chunk addr rargs rsrc NO.
  destruct (vincl (avalue app rsrc) (store_normalized_range chunk)); auto.
  destruct (valnum_reg n rsrc) as [n1 vsrc] eqn:V1.
  destruct (valnum_regs n1 rargs) as [n2 vargs] eqn:V2.
  red; simpl; intros v str op vl IN. destruct IN as [E | IN]. discriminate.
  rewrite (valnum_regs_eqs _ _ _ _ V2), (valnum_reg_eqs _ _ _ _ V1) in IN. eauto.
Qed.

Lemma add_memcpy_eqs_ops:
  forall src sz delta eqs1 eqs2,
  (forall v str op vl, In (Eq v str (Op op vl)) eqs2 -> Q op) ->
  forall v str op vl, In (Eq v str (Op op vl)) (add_memcpy_eqs src sz delta eqs1 eqs2) -> Q op.
Proof.
  induction eqs1 as [ | e eqs1 IH]; simpl; intros eqs2 NO v str op vl IN.
- eauto.
- destruct (shift_memcpy_eq src sz delta e) as [e' | ] eqn:S.
  + destruct (shift_memcpy_eq_inv _ _ _ _ _ S) as (l & str' & chunk & i & vl' & p & j & E0 & E').
    subst e'. destruct IN as [E | IN]. discriminate. eapply IH; eauto.
  + eapply IH; eauto.
Qed.

Lemma add_memcpy_ops:
  forall n1 n2 asrc adst sz, num_ops Q n2 -> num_ops Q (add_memcpy n1 n2 asrc adst sz).
Proof.
  unfold add_memcpy; intros n1 n2 asrc adst sz NO. destruct asrc; auto. destruct adst; auto.
  red; simpl. apply add_memcpy_eqs_ops. exact NO.
Qed.

(** The transfer function keeps the invariant at a node whose
  instruction, if it is an [Iop], has an operation that satisfies [Q]. *)

Theorem transfer_ops:
  forall f dm approx pc i n,
  (fn_code f)!pc = Some i ->
  (forall op args res s, i = Iop op args res s -> Q op) ->
  num_ops Q n ->
  num_ops Q (transfer f dm approx pc n).
Proof.
  intros f dm approx pc i n CODE QI NO. unfold transfer. rewrite CODE.
  destruct i; auto.
- apply add_op_ops; auto. eapply QI; eauto.
- apply add_load_ops; auto.
- apply add_store_result_ops. apply kill_equations_ops; auto.
- destruct (is_known_runtime_function dm s0).
  + apply add_builtin_ops. apply kill_equations_ops; auto.
  + apply num_ops_empty.
- apply num_ops_empty.
- destruct e; try (apply num_ops_empty); try (apply set_res_unknown_ops; auto).
  + destruct (lookup_builtin_function name sg).
    * apply add_builtin_ops; auto.
    * apply set_res_unknown_ops. apply kill_equations_ops; auto.
  + apply kill_equations_ops; auto.
  + destruct l as [ | dst [ | src [ | ]]]; try (apply num_ops_empty).
    apply set_res_unknown_ops. apply add_memcpy_ops. apply kill_equations_ops; auto.
Qed.

(** The equations that [CSE.reduce] reads after the numbers of the
  arguments are computed. *)

Lemma num_ops_get:
  forall n, num_ops Q n -> get_ops Q (fun v => find_valnum_num v n.(num_eqs)).
Proof.
  intros n NO v op vl F. apply find_valnum_num_charact in F. eapply NO; eauto.
Qed.

Lemma valnum_regs_ops_get:
  forall n rl n1 vl,
  num_ops Q n -> valnum_regs n rl = (n1, vl) ->
  get_ops Q (fun v => find_valnum_num v n1.(num_eqs)).
Proof.
  intros n rl n1 vl NO VR. apply num_ops_get.
  apply num_ops_same_eqs with n; auto. eapply valnum_regs_eqs; eauto.
Qed.

End NUM_OPS.

(** * The clause on instructions *)

(** The image of a well-formed instruction, under a numbering whose
  equations have well-formed operations, is well formed. *)

Theorem transf_instr_wf:
  forall dm n i,
  num_ops wf_operation n ->
  Tailcallcomplete.wf_instr i ->
  Tailcallcomplete.wf_instr (transf_instr dm n i).
Proof.
  intros dm n i NO WF. destruct i; simpl; auto.
- (* Iop *)
  destruct (is_trivial_op o). exact WF.
  destruct (valnum_regs n l) as [n1 vl] eqn:VR.
  destruct (find_rhs n1 (Op o vl)). exact Logic.I.
  destruct (reduce _ combine_op n1 o l vl) as [op' args'] eqn:R. simpl.
  assert (GO := valnum_regs_ops_get _ _ _ _ _ NO VR).
  assert (STEP: forall op0 args0 op1 args1,
            wf_operation op0 ->
            combine_op (fun v => find_valnum_num v (num_eqs n1)) op0 args0 = Some (op1, args1) ->
            wf_operation op1).
  { intros op0 args0 op1 args1 WF0 C. eapply combine_op_wf; eauto. }
  destruct (reduce_inv _ combine_op n1 (fun op _ => wf_operation op) STEP _ _ _ _ _ WF R)
    as [[E1 E2] | (vargs & WF' & _)].
  + subst op'. exact WF.
  + exact WF'.
- (* Iload *)
  destruct (valnum_regs n l) as [n1 vl] eqn:VR.
  destruct (find_rhs n1 (Load m a vl ValueDomain.Ptop)). exact Logic.I.
  destruct (reduce _ combine_addr n1 a l vl) as [addr' args']. exact WF.
- (* Istore *)
  destruct (valnum_regs n l) as [n1 vl] eqn:VR.
  destruct (reduce _ combine_addr n1 a l vl) as [addr' args']. exact WF.
- (* Icall *)
  destruct (is_known_runtime_function dm s0); auto.
  destruct (valnum_builtin_args n (map (@BA _) l)) as [n1 args'].
  destruct (find_rhs n1 (Builtin b args')); simpl; auto.
- (* Ibuiltin *)
  destruct e; auto. destruct b; auto.
  destruct (lookup_builtin_function name sg); auto.
  destruct (valnum_builtin_args n l) as [n1 args'].
  destruct (find_rhs n1 (Builtin b args')); simpl; auto.
- (* Icond *)
  destruct (valnum_regs n l) as [nn vl].
  destruct (combine_cond' c vl); simpl; auto.
  destruct (reduce _ combine_cond nn c l vl); simpl; auto.
Qed.

(** * The clause on identifiers *)

(** Every identifier that an addressing mode names satisfies [P]. *)

Definition addr_globals_ok (P: ident -> Prop) (addr: addressing) : Prop :=
  forall id, In id (globals_addressing addr) -> P id.

Lemma combine_addr_step:
  forall P n,
  get_ops (op_globals_ok P) (fun v => find_valnum_num v (num_eqs n)) ->
  forall addr0 args0 addr1 args1,
  addr_globals_ok P addr0 ->
  combine_addr (fun v => find_valnum_num v (num_eqs n)) addr0 args0 = Some (addr1, args1) ->
  addr_globals_ok P addr1.
Proof.
  intros P n GO addr0 args0 addr1 args1 G0 C. red. eapply combine_addr_globals; eauto.
Qed.

(** The image of an instruction whose identifiers satisfy [P], under a
  numbering whose equations name identifiers that satisfy [P], names
  identifiers that satisfy [P]. *)

Theorem transf_instr_globals:
  forall (P: ident -> Prop) dm n i,
  num_ops (op_globals_ok P) n ->
  (forall id, In id (instr_globals i) -> P id) ->
  forall id, In id (instr_globals (transf_instr dm n i)) -> P id.
Proof.
  intros P dm n i NO GI. destruct i; simpl; auto.
- (* Iop *)
  destruct (is_trivial_op o). exact GI.
  destruct (valnum_regs n l) as [n1 vl] eqn:VR.
  destruct (find_rhs n1 (Op o vl)). simpl; contradiction.
  destruct (reduce _ combine_op n1 o l vl) as [op' args'] eqn:R. simpl.
  assert (GO := valnum_regs_ops_get _ _ _ _ _ NO VR).
  assert (STEP: forall op0 args0 op1 args1,
            op_globals_ok P op0 ->
            combine_op (fun v => find_valnum_num v (num_eqs n1)) op0 args0 = Some (op1, args1) ->
            op_globals_ok P op1).
  { intros op0 args0 op1 args1 G0 C. eapply combine_op_globals; eauto. }
  destruct (reduce_inv _ combine_op n1 (fun op _ => op_globals_ok P op) STEP _ _ _ _ _ GI R)
    as [[E1 E2] | (vargs & G' & _)].
  + subst op'. exact GI.
  + exact G'.
- (* Iload *)
  destruct (valnum_regs n l) as [n1 vl] eqn:VR.
  destruct (find_rhs n1 (Load m a vl ValueDomain.Ptop)). simpl; contradiction.
  destruct (reduce _ combine_addr n1 a l vl) as [addr' args'] eqn:R. simpl.
  assert (GO := valnum_regs_ops_get _ _ _ _ _ NO VR).
  destruct (reduce_inv _ combine_addr n1 (fun addr _ => addr_globals_ok P addr)
              (combine_addr_step _ _ GO) _ _ _ _ _ GI R)
    as [[E1 E2] | (vargs & G' & _)].
  + subst addr'. exact GI.
  + exact G'.
- (* Istore *)
  destruct (valnum_regs n l) as [n1 vl] eqn:VR.
  destruct (reduce _ combine_addr n1 a l vl) as [addr' args'] eqn:R. simpl.
  assert (GO := valnum_regs_ops_get _ _ _ _ _ NO VR).
  destruct (reduce_inv _ combine_addr n1 (fun addr _ => addr_globals_ok P addr)
              (combine_addr_step _ _ GO) _ _ _ _ _ GI R)
    as [[E1 E2] | (vargs & G' & _)].
  + subst addr'. exact GI.
  + exact G'.
- (* Icall *)
  destruct (is_known_runtime_function dm s0); auto.
  destruct (valnum_builtin_args n (map (@BA _) l)) as [n1 args'].
  destruct (find_rhs n1 (Builtin b args')); simpl; auto.
- (* Ibuiltin *)
  destruct e; auto. destruct b; auto.
  destruct (lookup_builtin_function name sg); auto.
  destruct (valnum_builtin_args n l) as [n1 args'].
  destruct (find_rhs n1 (Builtin b args')); simpl; auto.
  intros; contradiction.
- (* Icond *)
  destruct (valnum_regs n l) as [nn vl].
  destruct (combine_cond' c vl); simpl; auto.
  destruct (reduce _ combine_cond nn c l vl); simpl; auto.
Qed.

(** The image of a call is the call or a move, and the image of a tail
  call is the tail call. *)

Theorem transf_instr_calls_usable:
  forall (p: program) dm n i,
  instr_calls_usable p i -> instr_calls_usable p (transf_instr dm n i).
Proof.
  intros p dm n i CU. destruct i; simpl; auto.
- destruct (is_trivial_op o); auto.
  destruct (valnum_regs n l) as [n1 vl].
  destruct (find_rhs n1 (Op o vl)); auto.
  destruct (reduce _ combine_op n1 o l vl); auto.
- destruct (valnum_regs n l) as [n1 vl].
  destruct (find_rhs n1 (Load m a vl ValueDomain.Ptop)); auto.
  destruct (reduce _ combine_addr n1 a l vl); auto.
- destruct (valnum_regs n l) as [n1 vl].
  destruct (reduce _ combine_addr n1 a l vl); auto.
- destruct (is_known_runtime_function dm s0); auto.
  destruct (valnum_builtin_args n (map (@BA _) l)) as [n1 args'].
  destruct (find_rhs n1 (Builtin b args')); simpl; auto.
- destruct e; auto. destruct b; auto.
  destruct (lookup_builtin_function name sg); auto.
  destruct (valnum_builtin_args n l) as [n1 args'].
  destruct (find_rhs n1 (Builtin b args')); simpl; auto.
- destruct (valnum_regs n l) as [nn vl].
  destruct (combine_cond' c vl); simpl; auto.
  destruct (reduce _ combine_cond nn c l vl); simpl; auto.
Qed.
