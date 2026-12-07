(** Completeness of the pass [RTLgen]: the translation of a well-typed
  function is well typed. *)

Require Import Coqlib Maps Integers AST.
Require Errors.
Require Import Op Registers CminorSel RTL RTLgen RTLgenspec RTLtyping.
Require Import Completeness Asmgencomplete RTLgencomplete.
Require Import RTLgencomplete_support.

(** * Typing of an instruction apart from its successors *)

(** [wt_instr_ns sg env i]: the instruction [i] is well typed in every
  function of signature [sg] in which its successors are valid. *)

Definition wt_instr_ns (sg: signature) (env: regenv) (i: instruction) : Prop :=
  forall f: RTL.function, fn_sig f = sg ->
  (forall s, In s (successors_instr i) -> valid_successor f s) ->
  wt_instr f env i.

(** * Partial assignments of types to registers *)

(** The types of the registers are chosen as the registers are
  created.  A partial assignment [te] records the choices made so
  far; it grows along the translation. *)

Definition tenv : Type := PTree.t typ.

Definition te_incl (te te': tenv) : Prop :=
  forall r t, te!r = Some t -> te'!r = Some t.

(** The assignment [env] agrees with [te]. *)

Definition te_sat (te: tenv) (env: regenv) : Prop :=
  forall r t, te!r = Some t -> env r = t.

(** The registers [rl] have the types [tl]. *)

Definition typed_regs (te: tenv) (rl: list reg) (tl: list typ) : Prop :=
  list_forall2 (fun r t => te!r = Some t) rl tl.

Lemma te_incl_refl:
  forall te, te_incl te te.
Proof.
  red; auto.
Qed.

Lemma te_incl_trans:
  forall te1 te2 te3, te_incl te1 te2 -> te_incl te2 te3 -> te_incl te1 te3.
Proof.
  unfold te_incl; auto.
Qed.

Lemma te_get_incl:
  forall te te' r t, te_incl te te' -> te!r = Some t -> te'!r = Some t.
Proof.
  unfold te_incl; auto.
Qed.

Lemma te_sat_incl:
  forall te te' env, te_incl te te' -> te_sat te' env -> te_sat te env.
Proof.
  unfold te_incl, te_sat; auto.
Qed.

Lemma typed_regs_incl:
  forall te te' rl tl, te_incl te te' -> typed_regs te rl tl -> typed_regs te' rl tl.
Proof.
  unfold typed_regs; intros. eapply list_forall2_imply; eauto.
Qed.

Lemma typed_regs_sat:
  forall te env rl tl, typed_regs te rl tl -> te_sat te env -> List.map env rl = tl.
Proof.
  unfold typed_regs; induction 1; simpl; intros; auto. f_equal; auto.
Qed.

Lemma typed_regs_nth:
  forall te rl tl, typed_regs te rl tl ->
  forall n r t, nth_error rl n = Some r -> nth_error tl n = Some t -> te!r = Some t.
Proof.
  unfold typed_regs; induction 1; intros n r t E1 E2.
  - destruct n; discriminate.
  - destruct n; simpl in *.
    + inv E1; inv E2; auto.
    + eauto.
Qed.

Lemma list_forall2_app_inv_l:
  forall (A B: Type) (P: A -> B -> Prop) (l1 l2: list A) (l: list B),
  list_forall2 P (l1 ++ l2) l ->
  exists la lb, l = la ++ lb /\ list_forall2 P l1 la /\ list_forall2 P l2 lb.
Proof.
  induction l1; simpl; intros.
  - exists nil, l. split; auto. split; auto. constructor.
  - inv H. edestruct IHl1 as (la & lb & E & F1 & F2); [eassumption |]. subst.
    exists (b1 :: la), lb. split; auto. split; auto. constructor; auto.
Qed.

Lemma map_type_of_BA:
  forall env (rl: list reg),
  List.map (type_of_builtin_arg env) (List.map (@BA reg) rl) = List.map env rl.
Proof.
  induction rl; simpl; congruence.
Qed.

Lemma transl_jumptable_length_z:
  forall nexits tbl s tbl' s' i,
  transl_jumptable nexits tbl s = OK tbl' s' i ->
  list_length_z tbl' = list_length_z tbl.
Proof.
  induction tbl; simpl; intros; monadInv H.
  - auto.
  - rewrite ! list_length_z_cons. erewrite IHtbl; eauto.
Qed.

Section TYPING.

(** [sg] is the signature of the function that is translated, and
  [envc] types its variables. *)

Variable sg: signature.
Variable envc: ident -> typ.

(** ** The instructions that the pass builds *)

Lemma wt_ns_nop:
  forall env n, wt_instr_ns sg env (Inop n).
Proof.
  intros; red; intros. apply wt_Inop. apply H0; simpl; auto.
Qed.

Lemma wt_ns_move:
  forall env r1 r n, env r = env r1 -> wt_instr_ns sg env (Iop Omove (r1 :: nil) r n).
Proof.
  intros; red; intros. apply wt_Iopmove; auto. apply H1; simpl; auto.
Qed.

Lemma wt_ns_op:
  forall env op rl r n,
  op <> Omove -> List.map env rl = fst (type_of_operation op) ->
  env r = snd (type_of_operation op) ->
  wt_instr_ns sg env (Iop op rl r n).
Proof.
  intros; red; intros. apply wt_Iop; auto. apply H3; simpl; auto.
Qed.

Lemma wt_ns_load:
  forall env chunk addr rl r n,
  List.map env rl = type_of_addressing addr -> env r = type_of_chunk chunk ->
  wt_instr_ns sg env (Iload chunk addr rl r n).
Proof.
  intros; red; intros. apply wt_Iload; auto. apply H2; simpl; auto.
Qed.

Lemma wt_ns_store:
  forall env chunk addr rl r n,
  List.map env rl = type_of_addressing addr -> env r = type_of_chunk chunk ->
  wt_instr_ns sg env (Istore chunk addr rl r n).
Proof.
  intros; red; intros. apply wt_Istore; auto. apply H2; simpl; auto.
Qed.

Lemma wt_ns_call:
  forall env sg' ros rl r n,
  match ros with inl rf => env rf = Tptr | inr _ => True end ->
  List.map env rl = proj_sig_args sg' -> env r = proj_sig_res sg' ->
  wt_instr_ns sg env (Icall sg' ros rl r n).
Proof.
  intros; red; intros. apply wt_Icall; auto. apply H3; simpl; auto.
Qed.

Lemma wt_ns_tailcall:
  forall env sg' ros rl,
  match ros with inl rf => env rf = Tptr | inr _ => True end ->
  List.map env rl = proj_sig_args sg' ->
  sig_res sg' = sig_res sg -> Conventions.tailcall_possible sg' ->
  wt_instr_ns sg env (Itailcall sg' ros rl).
Proof.
  intros; red; intros. apply wt_Itailcall; auto. rewrite H3; auto.
Qed.

Lemma wt_ns_builtin:
  forall env ef args res n,
  match ef with
  | EF_annot _ _ _ | EF_debug _ _ _ => True
  | _ => List.map (type_of_builtin_arg env) args = proj_sig_args (ef_sig ef)
  end ->
  type_of_builtin_res env res = proj_sig_res (ef_sig ef) ->
  wt_instr_ns sg env (Ibuiltin ef args res n).
Proof.
  intros; red; intros. apply wt_Ibuiltin; auto. apply H2; simpl; auto.
Qed.

Lemma wt_ns_cond:
  forall env c rl n1 n2,
  List.map env rl = type_of_condition c -> wt_instr_ns sg env (Icond c rl n1 n2).
Proof.
  intros; red; intros. apply wt_Icond; auto; apply H1; simpl; auto.
Qed.

Lemma wt_ns_jumptable:
  forall env r tbl,
  env r = Tint -> list_length_z tbl * 4 <= Int.max_unsigned ->
  wt_instr_ns sg env (Ijumptable r tbl).
Proof.
  intros; red; intros. apply wt_Ijumptable; auto.
Qed.

Lemma wt_ns_return:
  forall env r, env r = proj_sig_res sg -> wt_instr_ns sg env (Ireturn (ret_reg sg r)).
Proof.
  intros; red; intros f SG SUCC. unfold ret_reg.
  destruct (xtype_eq (sig_res sg) Xvoid).
  - apply wt_Ireturn_none. rewrite SG; auto.
  - apply wt_Ireturn_some with (ty := env r); auto.
    rewrite SG; auto. rewrite SG; auto.
Qed.

(** ** The invariant *)

(** The registers of the mapping have the types of the variables and
  of the let-bound values. *)

Definition map_wt (te: tenv) (mp: mapping) (le: list typ) : Prop :=
  (forall id r, (map_vars mp)!id = Some r -> te!r = Some (envc id))
  /\ typed_regs te (map_letvars mp) le.

Lemma map_wt_incl:
  forall te te' mp le, te_incl te te' -> map_wt te mp le -> map_wt te' mp le.
Proof.
  intros te te' mp le I [A B]. split.
  - intros; apply I; eauto.
  - eapply typed_regs_incl; eauto.
Qed.

Lemma map_wt_letvar:
  forall te mp le r t,
  map_wt te mp le -> te!r = Some t -> map_wt te (add_letvar mp r) (t :: le).
Proof.
  intros te mp le r t [A B] R. split; simpl; auto. constructor; auto.
Qed.

(** [tinv te s]: the registers that [te] types are registers of the
  state [s], and the instructions of [s] are well typed, apart from
  their successors, for every assignment that agrees with [te]. *)

Definition tinv (te: tenv) (s: state) : Prop :=
  (forall r t, te!r = Some t -> Plt r (st_nextreg s))
  /\ (forall pc i, (st_code s)!pc = Some i ->
      forall env, te_sat te env -> wt_instr_ns sg env i).

Lemma tinv_new_reg:
  forall s r s' i te t,
  new_reg s = OK r s' i -> tinv te s ->
  te_incl te (PTree.set r t te) /\ tinv (PTree.set r t te) s'
  /\ (PTree.set r t te)!r = Some t.
Proof.
  intros s r s' i te t NR [V C].
  destruct (new_reg_inv _ _ _ _ NR) as (A1 & A2 & A3 & A4). subst r.
  assert (I: te_incl te (PTree.set (st_nextreg s) t te)).
  { intros r0 t0 E. rewrite PTree.gso; auto.
    apply Plt_ne. eapply V; eauto. }
  split; auto. split.
  - split.
    + intros r0 t0. rewrite PTree.gsspec. destruct (peq r0 (st_nextreg s)); intros E.
      * subst r0. rewrite A2. apply Plt_succ.
      * rewrite A2. apply Plt_trans_succ. eapply V; eauto.
    + intros pc ins AT env SAT. rewrite A4 in AT. eapply C; eauto.
      eapply te_sat_incl; eauto.
  - apply PTree.gss.
Qed.

Lemma tinv_add_instr:
  forall ins s n s' i te,
  add_instr ins s = OK n s' i -> tinv te s ->
  (forall env, te_sat te env -> wt_instr_ns sg env ins) ->
  tinv te s'.
Proof.
  intros ins s n s' i te AI [V C] INS.
  destruct (add_instr_inv _ _ _ _ _ AI) as (A1 & A2 & A3 & A4).
  split.
  - intros. rewrite A3. eauto.
  - intros pc ins' AT env SAT. rewrite A4, PTree.gsspec in AT.
    destruct (peq pc (st_nextnode s)).
    + inv AT. auto.
    + eauto.
Qed.

Lemma tinv_update_instr:
  forall n ins s u s' i te,
  update_instr n ins s = OK u s' i -> tinv te s ->
  (forall env, te_sat te env -> wt_instr_ns sg env ins) ->
  tinv te s'.
Proof.
  intros n ins s u s' i te UI [V C] INS.
  destruct (update_instr_inv _ _ _ _ _ _ UI) as (A1 & A2 & A3 & A4 & A5).
  split.
  - intros. rewrite A4. eauto.
  - intros pc ins' AT env SAT. rewrite A5, PTree.gsspec in AT.
    destruct (peq pc n).
    + inv AT. auto.
    + eauto.
Qed.

Lemma tinv_reserve_instr:
  forall s n s' i te, reserve_instr s = OK n s' i -> tinv te s -> tinv te s'.
Proof.
  intros s n s' i te RI [V C].
  destruct (reserve_instr_inv _ _ _ _ RI) as (A1 & A2 & A3 & A4).
  split.
  - intros. rewrite A3. eauto.
  - intros pc ins AT env SAT. rewrite A4 in AT. eauto.
Qed.

Local Hint Resolve te_incl_refl te_incl_trans te_get_incl typed_regs_incl
  map_wt_incl map_wt_letvar: rtlgt.

(** [use L] applies the lemma or induction hypothesis [L] to the
  computation of the context that it describes, from the invariant of
  the state where this computation starts. *)

Ltac use L :=
  exploit L;
  [eassumption | eassumption | eauto 6 with rtlgt .. | intros (?te & ?INCL & ?T)].

Ltac use3 L :=
  exploit L;
  [eassumption | eassumption | eauto 6 with rtlgt .. | intros (?te & ?INCL & ?T & ?R)].

(** [regs_sat] shows that the registers of a list have their types in
  an assignment that agrees with the current partial assignment. *)

Ltac regs_sat := eapply typed_regs_sat; [ | eassumption ]; eauto 6 with rtlgt.

(** [finish] concludes with the assignment of the final state. *)

Ltac finish := eexists; split; [ | eassumption ]; eauto 8 with rtlgt.

(** ** Registers *)

Lemma add_move_wt:
  forall rs rd nd s ns s' i te t,
  add_move rs rd nd s = OK ns s' i -> te!rs = Some t -> te!rd = Some t ->
  tinv te s -> tinv te s'.
Proof.
  unfold add_move; intros. destruct (Reg.eq rs rd).
  - monadInv H. auto.
  - eapply tinv_add_instr; eauto. intros env SAT. apply wt_ns_move.
    rewrite (SAT _ _ H0), (SAT _ _ H1). auto.
Qed.

Lemma alloc_reg_wt:
  forall mp a s r s' i le t te,
  alloc_reg mp a s = OK r s' i -> tinv te s ->
  wt_expr envc le a t -> map_wt te mp le ->
  exists te', te_incl te te' /\ tinv te' s' /\ te'!r = Some t.
Proof.
  intros mp a s r s' i le t te AR T WT M.
  destruct a; simpl in AR;
  try (destruct (tinv_new_reg _ _ _ _ te t AR T) as (I1 & T1 & R1);
       exists (PTree.set r t te); auto; fail).
  - destruct (find_var_inv _ _ _ _ _ _ AR) as [V E]. subst s'. inv WT.
    exists te. split. apply te_incl_refl. split; auto. apply (proj1 M); auto.
  - destruct (find_letvar_inv _ _ _ _ _ _ AR) as [V E]. subst s'. inv WT.
    exists te. split. apply te_incl_refl. split; auto.
    eapply typed_regs_nth; eauto. apply (proj2 M).
Qed.

Lemma alloc_regs_wt:
  forall al mp s rl s' i le tl te,
  alloc_regs mp al s = OK rl s' i -> tinv te s ->
  wt_exprlist envc le al tl -> map_wt te mp le ->
  exists te', te_incl te te' /\ tinv te' s' /\ typed_regs te' rl tl.
Proof.
  induction al; simpl; intros mp s rl s' i le tl te AR T WT M; monadInv AR; inv WT.
  - exists te. split. apply te_incl_refl. split; auto. constructor.
  - use3 alloc_reg_wt. use3 IHal.
    eexists; split; [| split; [eassumption |]]; eauto with rtlgt.
    constructor; eauto with rtlgt.
Qed.

Lemma alloc_optreg_wt:
  forall mp optid s r s' i le t te,
  alloc_optreg mp optid s = OK r s' i -> tinv te s ->
  match optid with Some id => envc id = t | None => True end ->
  map_wt te mp le ->
  exists te', te_incl te te' /\ tinv te' s' /\ te'!r = Some t.
Proof.
  intros mp optid s r s' i le t te AR T O M. destruct optid; simpl in AR.
  - destruct (find_var_inv _ _ _ _ _ _ AR) as [V E]. subst s'.
    exists te. split. apply te_incl_refl. split; auto. rewrite <- O. apply (proj1 M); auto.
  - destruct (tinv_new_reg _ _ _ _ te t AR T) as (I1 & T1 & R1).
    exists (PTree.set r t te); auto.
Qed.

(** ** Expressions *)

(** The translation of an instruction that has an expression list as
  arguments: the registers of the arguments, the instruction, the
  code of the arguments. *)

Lemma args_instr_wt:
  forall al,
  (forall mp rl nd s ns s' i le tl te,
     transl_exprlist mp al rl nd s = OK ns s' i -> tinv te s ->
     wt_exprlist envc le al tl -> map_wt te mp le -> typed_regs te rl tl ->
     exists te', te_incl te te' /\ tinv te' s') ->
  forall mp s rl s1 i1 ins no s2 i2 ns s' i3 le tl te,
  alloc_regs mp al s = OK rl s1 i1 ->
  add_instr ins s1 = OK no s2 i2 ->
  transl_exprlist mp al rl no s2 = OK ns s' i3 ->
  wt_exprlist envc le al tl -> map_wt te mp le -> tinv te s ->
  (forall env, te_sat te env -> List.map env rl = tl -> wt_instr_ns sg env ins) ->
  exists te', te_incl te te' /\ tinv te' s'.
Proof.
  intros al IH mp s rl s1 i1 ins no s2 i2 ns s' i3 le tl te AR AI TL WT M T INS.
  destruct (alloc_regs_wt _ _ _ _ _ _ _ _ _ AR T WT M) as (te1 & I1 & T1 & R1).
  assert (T2: tinv te1 s2).
  { eapply tinv_add_instr; eauto. intros env SAT. apply INS.
    eapply te_sat_incl; eauto. eapply typed_regs_sat; eauto. }
  destruct (IH _ _ _ _ _ _ _ _ _ _ TL T2 WT (map_wt_incl _ _ _ _ I1 M) R1)
    as (te2 & I2 & T3).
  exists te2; split; auto. eapply te_incl_trans; eauto.
Qed.

Lemma transl_expr_wt:
  (forall a mp rd nd s ns s' i le t te,
     transl_expr mp a rd nd s = OK ns s' i -> tinv te s ->
     wt_expr envc le a t -> map_wt te mp le -> te!rd = Some t ->
     exists te', te_incl te te' /\ tinv te' s')
  /\ (forall al mp rl nd s ns s' i le tl te,
     transl_exprlist mp al rl nd s = OK ns s' i -> tinv te s ->
     wt_exprlist envc le al tl -> map_wt te mp le -> typed_regs te rl tl ->
     exists te', te_incl te te' /\ tinv te' s')
  /\ (forall c mp nt nf s ns s' i le te,
     transl_condexpr mp c nt nf s = OK ns s' i -> tinv te s ->
     wt_condexpr envc le c -> map_wt te mp le ->
     exists te', te_incl te te' /\ tinv te' s').
Proof.
  apply expr_exprlist_condexpr_ind.
- (* Evar *)
  intros id mp rd nd s ns s' i le t te TR T WT M RD. monadInv TR. inv WT.
  match goal with
  | H: find_var _ _ _ = OK _ _ _ |- _ =>
      destruct (find_var_inv _ _ _ _ _ _ H) as [V E]; subst
  end.
  exists te. split. apply te_incl_refl.
  eapply add_move_wt; eauto. apply (proj1 M); auto.
- (* Eop *)
  intros op al IHal mp rd nd s ns s' i le t te TR T WT M RD. monadInv TR. inv WT.
  + (* a move *)
    assert (WTL: wt_exprlist envc le (Econs a Enil) (t :: nil)).
    { constructor; [assumption | constructor]. }
    eapply args_instr_wt with (tl := t :: nil); eauto.
    intros env SAT TY.
    match goal with
    | TY: List.map env ?x = _ |- _ =>
        destruct x as [| r [| r' x']]; simpl in TY; try discriminate
    end.
    apply wt_ns_move. rewrite (SAT _ _ RD). congruence.
  + (* another operation *)
    eapply args_instr_wt; eauto.
    intros env SAT TY. apply wt_ns_op; auto.
- (* Eload *)
  intros chunk addr al IHal mp rd nd s ns s' i le t te TR T WT M RD. monadInv TR. inv WT.
  eapply args_instr_wt; eauto.
  intros env SAT TY. apply wt_ns_load; auto.
- (* Econdition *)
  intros c IHc b1 IHb1 b2 IHb2 mp rd nd s ns s' i le t te TR T WT M RD.
  monadInv TR. inv WT.
  use IHb2. use IHb1. use IHc. finish.
- (* Elet *)
  intros b IHb c IHc mp rd nd s ns s' i le t te TR T WT M RD.
  monadInv TR. inv WT.
  match goal with
  | H: new_reg _ = OK _ _ _, W: wt_expr envc le b ?t1 |- _ =>
      destruct (tinv_new_reg _ _ _ _ te t1 H T) as (I0 & T0 & R0)
  end.
  use IHc. use IHb. finish.
- (* Eletvar *)
  intros n mp rd nd s ns s' i le t te TR T WT M RD. monadInv TR. inv WT.
  match goal with
  | H: find_letvar _ _ _ = OK _ _ _ |- _ =>
      destruct (find_letvar_inv _ _ _ _ _ _ H) as [V E]; subst
  end.
  exists te. split. apply te_incl_refl.
  eapply add_move_wt; eauto. eapply typed_regs_nth; eauto. apply (proj2 M).
- (* Ebuiltin *)
  intros ef al IHal mp rd nd s ns s' i le t te TR T WT M RD. monadInv TR. inv WT.
  match goal with
  | H: match ef with _ => _ end |- _ => rename H into EFT
  end.
  eapply args_instr_wt; eauto.
  intros env SAT TY. apply wt_ns_builtin.
  + destruct ef; try exact I; rewrite map_type_of_BA, TY; exact EFT.
  + simpl. apply SAT; auto.
- (* Eexternal *)
  intros id sg' al IHal mp rd nd s ns s' i le t te TR T WT M RD. monadInv TR. inv WT.
  eapply args_instr_wt; eauto.
  intros env SAT TY. apply wt_ns_call; simpl; auto.
- (* Enil *)
  intros mp rl nd s ns s' i le tl te TR T WT M R.
  destruct rl; simpl in TR; monadInv TR.
  exists te. split; auto. apply te_incl_refl.
- (* Econs *)
  intros a IHa al IHal mp rl nd s ns s' i le tl te TR T WT M R.
  destruct rl as [| r rl]; simpl in TR; monadInv TR. inv WT.
  unfold typed_regs in R; inv R.
  use IHal. use IHa. finish.
- (* CEcond *)
  intros cond al IHal mp nt nf s ns s' i le te TR T WT M. monadInv TR. inv WT.
  eapply args_instr_wt; eauto.
  intros env SAT TY. apply wt_ns_cond; auto.
- (* CEcondition *)
  intros c1 IHc1 c2 IHc2 c3 IHc3 mp nt nf s ns s' i le te TR T WT M.
  monadInv TR. inv WT.
  use IHc3. use IHc2. use IHc1. finish.
- (* CElet *)
  intros b IHb c IHc mp nt nf s ns s' i le te TR T WT M.
  monadInv TR. inv WT.
  match goal with
  | H: new_reg _ = OK _ _ _, W: wt_expr envc le b ?t1 |- _ =>
      destruct (tinv_new_reg _ _ _ _ te t1 H T) as (I0 & T0 & R0)
  end.
  use IHc. use IHb. finish.
Qed.

Lemma transl_exitexpr_wt:
  forall x mp nexits s ns s' i le te,
  transl_exitexpr mp x nexits s = OK ns s' i -> tinv te s ->
  wt_exitexpr envc le x -> map_wt te mp le ->
  exists te', te_incl te te' /\ tinv te' s'.
Proof.
  destruct transl_expr_wt as (TE & TEL & TC).
  induction x as [n | a tbl | c x1 IHx1 x2 IHx2 | a x1 IHx1];
  intros mp nexits s ns s' i le te TR T WT M; simpl in TR; inv WT.
- (* XEexit *)
  destruct (transl_exit_charact _ _ _ _ _ _ TR) as [_ E]. subst s'.
  exists te. split; auto. apply te_incl_refl.
- (* XEjumptable *)
  monadInv TR.
  use3 alloc_reg_wt.
  match goal with
  | H: transl_jumptable _ _ _ = OK _ _ _ |- _ =>
      generalize (transl_jumptable_length_z _ _ _ _ _ _ H); intro LEN;
      destruct (transl_jumptable_charact _ _ _ _ _ _ H) as [_ E]; subst
  end.
  match goal with
  | H: add_instr _ ?s1 = OK _ ?s2 _, T1: tinv ?te1 ?s1 |- _ =>
      assert (T2: tinv te1 s2)
  end.
  { eapply tinv_add_instr; eauto. intros env SAT. apply wt_ns_jumptable.
    apply SAT; auto. rewrite LEN; auto. }
  use TE. finish.
- (* XEcondition *)
  monadInv TR. use IHx2. use IHx1. use TC. finish.
- (* XElet *)
  monadInv TR.
  match goal with
  | H: new_reg _ = OK _ _ _, W: wt_expr envc le a ?t1 |- _ =>
      destruct (tinv_new_reg _ _ _ _ te t1 H T) as (I0 & T0 & R0)
  end.
  use IHx1. use TE. finish.
Qed.

(** ** The arguments and the result of a builtin *)

(** Every register of [rl] has the type of the expression of [l] at
  the same position. *)

Definition leaves_typed (env: regenv) (l: list expr) (rl: list reg) : Prop :=
  list_forall2 (fun e r => forall t, wt_expr envc nil e t -> env r = t) l rl.

Lemma leaves_typed_intro:
  forall env l tl rl,
  wt_exprlist envc nil (exprlist_of_expr_list l) tl -> List.map env rl = tl ->
  leaves_typed env l rl.
Proof.
  induction l; simpl; intros tl rl WT E.
  - revert E. inv WT. intros E. destruct rl; try discriminate. constructor.
  - revert E. inv WT. intros E.
    destruct rl as [| r rl]; try discriminate. simpl in E. inv E.
    constructor.
    + intros t WT'. eapply wt_expr_det; eauto.
    + eapply IHl; eauto.
Qed.

Lemma convert_builtin_arg_type:
  forall env a t rl rest,
  wt_builtin_arg envc a t -> leaves_typed env (params_of_builtin_arg a) rl ->
  type_of_builtin_arg env (fst (convert_builtin_arg a (rl ++ rest))) = t.
Proof.
  intros env a t rl rest [_ WT] LT. destruct a; simpl in *; try congruence.
  - unfold leaves_typed in LT; inv LT.
    match goal with H: list_forall2 _ nil _ |- _ => inv H end.
    simpl. auto.
  - destruct (convert_builtin_arg a1 (rl ++ rest)) as [hi' rl1].
    destruct (convert_builtin_arg a2 rl1) as [lo' rl2]. simpl. congruence.
  - destruct (convert_builtin_arg a1 (rl ++ rest)) as [hi' rl1].
    destruct (convert_builtin_arg a2 rl1) as [lo' rl2]. simpl. congruence.
Qed.

Lemma convert_builtin_args_wt:
  forall env args tys,
  list_forall2 (wt_builtin_arg envc) args tys ->
  forall rl, leaves_typed env (params_of_builtin_args args) rl ->
  List.map (type_of_builtin_arg env) (convert_builtin_args args rl) = tys.
Proof.
  induction 1; simpl; intros rl LT.
  - auto.
  - apply list_forall2_app_inv_l in LT. destruct LT as (la & lb & E & LT1 & LT2). subst rl.
    generalize (convert_builtin_arg_type env a1 b1 la lb H LT1).
    generalize (convert_builtin_arg_shape a1 la lb (eq_sym (list_forall2_length LT1))).
    destruct (convert_builtin_arg a1 (la ++ lb)) as [a1' rest]. simpl.
    intros SH TY. subst rest. f_equal; auto.
Qed.

Lemma convert_builtin_res_wt:
  forall mp ef res s res' s' i le te,
  convert_builtin_res mp (sig_res (ef_sig ef)) res s = OK res' s' i -> tinv te s ->
  match res with BR id => envc id = proj_sig_res (ef_sig ef) | _ => True end ->
  map_wt te mp le ->
  exists te', te_incl te te' /\ tinv te' s'
    /\ (forall env, te_sat te' env ->
        type_of_builtin_res env res' = proj_sig_res (ef_sig ef)).
Proof.
  intros mp ef res s res' s' i le te CR T RES M. destruct res; simpl in CR.
  - monadInv CR.
    match goal with
    | H: find_var _ _ _ = OK _ _ _ |- _ =>
        destruct (find_var_inv _ _ _ _ _ _ H) as [V E]; subst
    end.
    exists te. split. apply te_incl_refl. split; auto.
    intros env SAT. simpl. rewrite <- RES. apply SAT. apply (proj1 M); auto.
  - destruct (xtype_eq (sig_res (ef_sig ef)) Xvoid); monadInv CR.
    + exists te. split. apply te_incl_refl. split; auto.
      intros env SAT. simpl. unfold proj_sig_res. rewrite e. reflexivity.
    + match goal with
      | H: new_reg _ = OK ?r _ _ |- _ =>
          destruct (tinv_new_reg _ _ _ _ te (proj_sig_res (ef_sig ef)) H T)
            as (I1 & T1 & R1);
          exists (PTree.set r (proj_sig_res (ef_sig ef)) te)
      end.
      split; auto. split; auto. intros env SAT. simpl. apply SAT; auto.
  - monadInv CR.
Qed.

(** ** Statements *)

Lemma transl_stmt_wt:
  forall s mp nd nexits ngoto nret rret st ns st' incr te,
  transl_stmt mp s nd nexits ngoto nret rret st = OK ns st' incr -> tinv te st ->
  wt_stmt envc (sig_res sg) s -> map_wt te mp nil ->
  (forall r, rret = Some r -> te!r = Some (proj_xtype (sig_res sg))) ->
  exists te', te_incl te te' /\ tinv te' st'.
Proof.
  destruct transl_expr_wt as (TE & TEL & TC).
  generalize transl_exitexpr_wt; intro TX.
  induction s as [ | id a | chunk addr al b | optid sg' fn cl | sg' fn cl | res ef args
                 | s1 IHs1 s2 IHs2 | c s1 IHs1 s2 IHs2 | s1 IHs1 | s1 IHs1 | n | x | oa
                 | lbl s1 IHs1 | lbl ];
  intros mp nd nexits ngoto nret rret st ns st' incr te TR T WT M RRET;
  simpl in TR; inv WT.
- (* Sskip *)
  monadInv TR. exists te. split; auto. apply te_incl_refl.
- (* Sassign *)
  monadInv TR.
  match goal with
  | H: find_var _ _ _ = OK _ _ _ |- _ =>
      destruct (find_var_inv _ _ _ _ _ _ H) as [V E]; subst;
      generalize ((proj1 M) _ _ V); intro RV
  end.
  use TE. finish.
- (* Sstore *)
  monadInv TR.
  use3 alloc_regs_wt. use3 alloc_reg_wt.
  match goal with
  | H: add_instr _ ?s1 = OK _ ?s2 _, T1: tinv ?te1 ?s1 |- _ =>
      assert (TADD: tinv te1 s2)
  end.
  { eapply tinv_add_instr; eauto. intros env SAT. apply wt_ns_store.
    regs_sat. apply SAT; auto. }
  use TE. use TEL. finish.
- (* Scall *)
  destruct fn as [b | id]; monadInv TR.
  + use3 alloc_reg_wt. use3 alloc_regs_wt. use3 alloc_optreg_wt.
    match goal with
    | H: add_instr _ ?s1 = OK _ ?s2 _, T1: tinv ?te1 ?s1 |- _ =>
        assert (TADD: tinv te1 s2)
    end.
    { eapply tinv_add_instr; eauto. intros env SAT. apply wt_ns_call.
      apply SAT; eauto with rtlgt.
      regs_sat. apply SAT; auto. }
    use TEL. use TE. finish.
  + use3 alloc_regs_wt. use3 alloc_optreg_wt.
    match goal with
    | H: add_instr _ ?s1 = OK _ ?s2 _, T1: tinv ?te1 ?s1 |- _ =>
        assert (TADD: tinv te1 s2)
    end.
    { eapply tinv_add_instr; eauto. intros env SAT. apply wt_ns_call.
      simpl; auto.
      regs_sat. apply SAT; auto. }
    use TEL. finish.
- (* Stailcall *)
  destruct fn as [b | id]; monadInv TR.
  + use3 alloc_reg_wt. use3 alloc_regs_wt.
    match goal with
    | H: add_instr _ ?s1 = OK _ ?s2 _, T1: tinv ?te1 ?s1 |- _ =>
        assert (TADD: tinv te1 s2)
    end.
    { eapply tinv_add_instr; eauto. intros env SAT.
      apply wt_ns_tailcall; simpl; auto;
      first [regs_sat | apply SAT; eauto with rtlgt]. }
    use TEL. use TE. finish.
  + use3 alloc_regs_wt.
    match goal with
    | H: add_instr _ ?s1 = OK _ ?s2 _, T1: tinv ?te1 ?s1 |- _ =>
        assert (TADD: tinv te1 s2)
    end.
    { eapply tinv_add_instr; eauto. intros env SAT.
      apply wt_ns_tailcall; simpl; auto. regs_sat. }
    use TEL. finish.
- (* Sbuiltin *)
  monadInv TR.
  match goal with
  | H: match ef with _ => _ end |- _ => rename H into ARGS
  end.
  assert (PARAMS: Forall (fun e => exists t, wt_expr envc nil e t)
                         (params_of_builtin_args args)).
  { destruct ef; eauto using wt_builtin_args_params. }
  destruct (wt_exprlist_of_expr_list _ _ PARAMS) as [tl WTL].
  use3 alloc_regs_wt. use3 convert_builtin_res_wt.
  match goal with
  | H: add_instr _ ?s1 = OK _ ?s2 _, T1: tinv ?te1 ?s1 |- _ =>
      assert (TADD: tinv te1 s2)
  end.
  { eapply tinv_add_instr; eauto. intros env SAT. apply wt_ns_builtin; auto.
    match goal with
    | |- context [convert_builtin_args args ?rargs] =>
        assert (ARGSTY: forall tys, list_forall2 (wt_builtin_arg envc) args tys ->
                  List.map (type_of_builtin_arg env) (convert_builtin_args args rargs) = tys)
    end.
    { intros tys LF. eapply convert_builtin_args_wt; eauto.
      eapply leaves_typed_intro; eauto.
      regs_sat. }
    destruct ef; try (exact Logic.I); apply ARGSTY; exact ARGS. }
  use TEL. finish.
- (* Sseq *)
  monadInv TR. use IHs2. use IHs1. finish.
- (* Sifthenelse *)
  destruct (more_likely c s1 s2); monadInv TR.
  + use IHs2. use IHs1. use TC. finish.
  + use IHs1. use IHs2. use TC. finish.
- (* Sloop *)
  monadInv TR.
  match goal with
  | H: reserve_instr st = OK _ ?s0 _ |- _ =>
      assert (TRES: tinv te s0) by (eapply tinv_reserve_instr; eauto)
  end.
  use IHs1.
  match goal with
  | H: update_instr _ _ ?s1 = OK _ ?s2 _, T1: tinv ?te1 ?s1 |- _ =>
      assert (TUPD: tinv te1 s2)
        by (eapply tinv_update_instr; eauto; intros; apply wt_ns_nop)
  end.
  match goal with
  | H: add_instr _ ?s1 = OK _ ?s2 _, T1: tinv ?te1 ?s1 |- _ =>
      assert (TADD: tinv te1 s2)
        by (eapply tinv_add_instr; eauto; intros; apply wt_ns_nop)
  end.
  finish.
- (* Sblock *)
  use IHs1. finish.
- (* Sexit *)
  destruct (transl_exit_charact _ _ _ _ _ _ TR) as [_ E]. subst st'.
  exists te. split; auto. apply te_incl_refl.
- (* Sswitch *)
  use TX. finish.
- (* Sreturn None *)
  monadInv TR. exists te. split; auto. apply te_incl_refl.
- (* Sreturn Some *)
  destruct rret as [r |]; [| monadInv TR].
  generalize (RRET r eq_refl); intro RR.
  use TE. finish.
- (* Slabel *)
  monadInv TR. destruct (ngoto!lbl); monadInv EQ0.
  match goal with
  | H: handle_error _ _ _ = OK _ _ _ |- _ =>
      destruct (handle_error_update_instr_inv _ _ _ _ _ _ _ H) as [incr' UPD]; clear H
  end.
  use IHs1.
  match goal with
  | H: update_instr _ _ ?s1 = OK _ ?s2 _, T1: tinv ?te1 ?s1 |- _ =>
      assert (TUPD: tinv te1 s2)
        by (eapply tinv_update_instr; eauto; intros; apply wt_ns_nop)
  end.
  finish.
- (* Sgoto *)
  destruct (ngoto!lbl); monadInv TR. exists te. split; auto. apply te_incl_refl.
Qed.

(** ** The registers of the parameters and of the variables *)

Lemma add_vars_wt:
  forall names mp s rl mp' s' i te,
  add_vars mp names s = OK (rl, mp') s' i -> tinv te s ->
  (forall id r, (map_vars mp)!id = Some r -> te!r = Some (envc id)) ->
  exists te', te_incl te te' /\ tinv te' s'
    /\ (forall id r, (map_vars mp')!id = Some r -> te'!r = Some (envc id))
    /\ typed_regs te' rl (List.map envc names).
Proof.
  induction names; simpl; intros mp s rl mp' s' i te AV T MV.
  - monadInv AV. exists te. split. apply te_incl_refl. split; auto. split; auto.
    constructor.
  - monadInv AV. unfold add_var in EQ1. monadInv EQ1.
    destruct (IHnames _ _ _ _ _ _ _ EQ T MV) as (te1 & I1 & T1 & MV1 & R1).
    match goal with
    | H: new_reg _ = OK ?r _ _ |- _ =>
        destruct (tinv_new_reg _ _ _ _ te1 (envc a) H T1) as (I2 & T2 & R2);
        exists (PTree.set r (envc a) te1)
    end.
    split. eapply te_incl_trans; eauto. split; auto. split.
    + intros id r. simpl. rewrite PTree.gsspec. destruct (peq id a); intros E.
      * inv E. auto.
      * apply I2. eapply MV1; eauto.
    + constructor; auto. eapply typed_regs_incl; eauto.
Qed.

End TYPING.

(** * The translation of a function *)

Theorem transl_function_wt_holds:
  forall (f: CminorSel.function) (tf: RTL.function),
  RTLgencomplete.wt_function f ->
  RTLgen.transl_function f = Errors.OK tf ->
  (forall pc i, tf.(RTL.fn_code)!pc = Some i ->
     forall s, In s (RTL.successors_instr i) -> RTLtyping.valid_successor tf s) ->
  RTLtyping.valid_successor tf tf.(RTL.fn_entrypoint) ->
  exists env, RTLtyping.wt_function tf env.
Proof.
  intros f tf (envc & PARAMS & WTB) TR SUCCS ENTRY.
  destruct (transl_function_shape f tf TR) as (nentry & rparams & s & inc & TF & E).
  destruct (transl_fun_shape _ _ _ _ _ _ TF)
    as (ngoto & s1 & i1 & map1 & s2 & i2 & rvars & map2 & s3 & i3 & rret & s4 & i4
        & nret & s5 & i5 & i6 & RL & AV1 & AV2 & NR & AI & TS).
  set (sg := CminorSel.fn_sig f) in *.
  assert (T1: tinv sg (PTree.empty typ) s1).
  { destruct (reserve_labels_spec _ _ _ _ _ _ RL) as (C & _). split.
    - intros r t X. rewrite PTree.gempty in X. discriminate.
    - intros pc i X. rewrite C in X. simpl in X. rewrite PTree.gempty in X. discriminate. }
  destruct (add_vars_wt sg envc _ _ _ _ _ _ _ _ AV1 T1) as (te2 & I2 & T2 & MV2 & R2).
  { intros id r X. simpl in X. rewrite PTree.gempty in X. discriminate. }
  destruct (add_vars_wt sg envc _ _ _ _ _ _ _ _ AV2 T2 MV2) as (te3 & I3 & T3 & MV3 & R3).
  destruct (tinv_new_reg sg _ _ _ _ te3 (proj_sig_res sg) NR T3) as (I4 & T4 & R4).
  set (te4 := PTree.set rret (proj_sig_res sg) te3) in *.
  assert (T5: tinv sg te4 s5).
  { eapply tinv_add_instr; eauto. intros env SAT. apply wt_ns_return. apply SAT; auto. }
  assert (M: map_wt envc te4 map2 nil).
  { split.
    - intros; apply I4; eauto.
    - destruct (add_vars_shape _ _ _ _ _ _ _ AV1) as (_ & _ & _ & _ & _ & _ & L1).
      destruct (add_vars_shape _ _ _ _ _ _ _ AV2) as (_ & _ & _ & _ & _ & _ & L2).
      rewrite L2, L1. simpl. constructor. }
  destruct (transl_stmt_wt sg envc _ _ _ _ _ _ _ _ _ _ _ te4 TS T5 WTB M)
    as (te5 & I5 & T6).
  { intros r X. unfold ret_reg in X.
    destruct (xtype_eq (sig_res sg) Xvoid); inv X. exact R4. }
  set (env := fun r => match te5!r with Some t => t | None => Tint end).
  assert (SAT: te_sat te5 env).
  { red; intros. unfold env. rewrite H. auto. }
  exists env. subst tf. constructor; simpl.
  - rewrite <- PARAMS. eapply typed_regs_sat; [| eexact SAT].
    eapply typed_regs_incl; [| eexact R2].
    eapply te_incl_trans; [eexact I3 |]. eapply te_incl_trans; [eexact I4 | exact I5].
  - eapply add_vars_shape; eauto.
  - intros pc instr AT. destruct T6 as [_ CW]. apply (CW pc instr AT env SAT); auto.
    exact (SUCCS pc instr AT).
  - exact ENTRY.
Qed.
