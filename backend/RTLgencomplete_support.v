(** Completeness of the pass [RTLgen]: shared definitions and lemmas.

  This file holds what the proofs of the properties of the translation
  share: induction schemes for the expressions of CminorSel and for
  their typing, lemmas on the traversals of [RTLgencomplete], the
  effect on the state of each operation of the monad of [RTLgen], a
  relation between two states that bounds the instructions added from
  one to the other, and lemmas on the conversion of the arguments of
  builtins, on the shape of a translated function, on
  [reserve_labels], on [add_vars] and on the typing of expressions. *)

Require Import Coqlib Maps Integers AST.
Require Errors.
Require Import Op Registers CminorSel RTL RTLgen RTLgenspec.
Require Import Completeness Asmgencomplete RTLgencomplete.

(** * Induction schemes *)

(** Mutual induction over expressions, expression lists and
  conditional expressions. *)

Scheme expr_ind2 := Induction for expr Sort Prop
  with exprlist_ind2 := Induction for exprlist Sort Prop
  with condexpr_ind2 := Induction for condexpr Sort Prop.

Combined Scheme expr_exprlist_condexpr_ind
  from expr_ind2, exprlist_ind2, condexpr_ind2.

(** Mutual induction over the typing judgments of [RTLgencomplete]. *)

Scheme wt_expr_ind2 := Minimality for wt_expr Sort Prop
  with wt_exprlist_ind2 := Minimality for wt_exprlist Sort Prop
  with wt_condexpr_ind2 := Minimality for wt_condexpr Sort Prop.

Combined Scheme wt_expr_exprlist_condexpr_ind
  from wt_expr_ind2, wt_exprlist_ind2, wt_condexpr_ind2.

(** * The traversals of a function body *)

(** The conjunction of two traversals is the traversal of the
  conjunctions. *)

Lemma all_expr_conj:
  forall (Q1 Q2: expr -> Prop),
  (forall a, all_expr Q1 a -> all_expr Q2 a ->
             all_expr (fun a => Q1 a /\ Q2 a) a)
  /\ (forall al, all_exprlist Q1 al -> all_exprlist Q2 al ->
                 all_exprlist (fun a => Q1 a /\ Q2 a) al)
  /\ (forall c, all_condexpr Q1 c -> all_condexpr Q2 c ->
                all_condexpr (fun a => Q1 a /\ Q2 a) c).
Proof.
  intros Q1 Q2. apply expr_exprlist_condexpr_ind; simpl; intros; intuition auto.
Qed.

Lemma all_exitexpr_conj:
  forall (Q1 Q2: expr -> Prop) (Qx1 Qx2: nat -> exitexpr -> Prop) k x,
  all_exitexpr Q1 Qx1 k x -> all_exitexpr Q2 Qx2 k x ->
  all_exitexpr (fun a => Q1 a /\ Q2 a) (fun k x => Qx1 k x /\ Qx2 k x) k x.
Proof.
  intros Q1 Q2 Qx1 Qx2 k.
  destruct (all_expr_conj Q1 Q2) as (CE & CEL & CC).
  induction x; simpl; intros; intuition auto.
Qed.

Lemma all_stmt_conj:
  forall (Q1 Q2: expr -> Prop) (Qx1 Qx2: nat -> exitexpr -> Prop)
         (Qs1 Qs2: nat -> stmt -> Prop) k s,
  all_stmt Q1 Qx1 Qs1 k s -> all_stmt Q2 Qx2 Qs2 k s ->
  all_stmt (fun a => Q1 a /\ Q2 a) (fun k x => Qx1 k x /\ Qx2 k x)
           (fun k s => Qs1 k s /\ Qs2 k s) k s.
Proof.
  intros Q1 Q2 Qx1 Qx2 Qs1 Qs2 k s. revert k.
  destruct (all_expr_conj Q1 Q2) as (CE & CEL & CC).
  generalize (all_exitexpr_conj Q1 Q2 Qx1 Qx2); intro CX.
  induction s; simpl; intros k A B; destruct A as [A1 A2]; destruct B as [B1 B2];
  (split; [auto |]); auto.
  - intuition auto.
  - destruct s0; intuition auto.
  - destruct s0; intuition auto.
  - revert A2 B2. generalize (params_of_builtin_args l).
    induction l0; intros A2 B2; constructor; inv A2; inv B2; auto.
  - intuition auto.
  - intuition auto.
  - destruct o; auto.
Qed.

(** A property of the identifiers that a statement names holds of the
  identifiers that each of its statements and expressions names. *)

Lemma all_expr_globals:
  forall (R: ident -> Prop),
  (forall a, (forall id, In id (globals_expr a) -> R id) ->
     all_expr (fun a => forall id, In id (globals_expr a) -> R id) a)
  /\ (forall al, (forall id, In id (globals_exprlist al) -> R id) ->
     all_exprlist (fun a => forall id, In id (globals_expr a) -> R id) al)
  /\ (forall c, (forall id, In id (globals_condexpr c) -> R id) ->
     all_condexpr (fun a => forall id, In id (globals_expr a) -> R id) c).
Proof.
  intros R. apply expr_exprlist_condexpr_ind; simpl; intros;
  try (split; [assumption |]);
  repeat match goal with
  | |- _ /\ _ => split
  | |- True => exact I
  | H: forall id, In id (_ ++ _) -> R id |- _ =>
      generalize (fun id I => H id (in_or_app _ _ id (or_introl I)));
      generalize (fun id I => H id (in_or_app _ _ id (or_intror I)));
      clear H; intros
  end; auto.
Qed.

Lemma all_exitexpr_globals:
  forall (R: ident -> Prop) k x,
  (forall id, In id (globals_exitexpr x) -> R id) ->
  all_exitexpr (fun a => forall id, In id (globals_expr a) -> R id)
               (fun _ _ => True) k x.
Proof.
  intros R k. destruct (all_expr_globals R) as (GE & GEL & GC).
  induction x; simpl; intros;
  repeat match goal with
  | |- _ /\ _ => split
  | |- True => exact I
  | H: forall id, In id (_ ++ _) -> R id |- _ =>
      generalize (fun id I => H id (in_or_app _ _ id (or_introl I)));
      generalize (fun id I => H id (in_or_app _ _ id (or_intror I)));
      clear H; intros
  end; auto.
Qed.

Lemma all_stmt_globals:
  forall (R: ident -> Prop) s k,
  (forall id, In id (globals_stmt s) -> R id) ->
  all_stmt (fun a => forall id, In id (globals_expr a) -> R id)
           (fun _ _ => True)
           (fun _ s' => forall id, In id (globals_stmt s') -> R id) k s.
Proof.
  intros R. destruct (all_expr_globals R) as (GE & GEL & GC).
  generalize (all_exitexpr_globals R); intro GX.
  induction s; intros k H; simpl; (split; [exact H |]); simpl in H;
  try (destruct s0); try (destruct o); simpl in H;
  repeat match goal with
  | |- _ /\ _ => split
  | |- True => exact I
  | H: forall id, In id (_ ++ _) -> R id |- _ =>
      generalize (fun id I => H id (in_or_app _ _ id (or_introl I)));
      generalize (fun id I => H id (in_or_app _ _ id (or_intror I)));
      clear H; intros
  end; auto.
  (* Sbuiltin *)
  clear H0. revert H. generalize (params_of_builtin_args l).
  induction l0; simpl; intros H; constructor.
  - apply GE. intros; apply H; apply in_or_app; auto.
  - apply IHl0. intros; apply H; apply in_or_app; auto.
Qed.

(** The traversal of the expression list that [RTLgen] builds from
  the arguments of a builtin. *)

Lemma exprlist_of_expr_list_all:
  forall (Q: expr -> Prop) l,
  Forall (all_expr Q) l -> all_exprlist Q (exprlist_of_expr_list l).
Proof.
  induction 1; simpl; auto.
Qed.

(** * The operations of the monad *)

(** The effect of each operation on the three components of the
  state. *)

Lemma add_instr_inv:
  forall i s n s' incr, add_instr i s = OK n s' incr ->
  n = st_nextnode s
  /\ st_nextnode s' = Pos.succ (st_nextnode s)
  /\ st_nextreg s' = st_nextreg s
  /\ st_code s' = PTree.set (st_nextnode s) i (st_code s).
Proof.
  intros. monadInv H. simpl. auto.
Qed.

Lemma reserve_instr_inv:
  forall s n s' incr, reserve_instr s = OK n s' incr ->
  n = st_nextnode s
  /\ st_nextnode s' = Pos.succ (st_nextnode s)
  /\ st_nextreg s' = st_nextreg s
  /\ st_code s' = st_code s.
Proof.
  intros. monadInv H. simpl. auto.
Qed.

Lemma new_reg_inv:
  forall s r s' incr, new_reg s = OK r s' incr ->
  r = st_nextreg s
  /\ st_nextreg s' = Pos.succ (st_nextreg s)
  /\ st_nextnode s' = st_nextnode s
  /\ st_code s' = st_code s.
Proof.
  intros. monadInv H. simpl. auto.
Qed.

Lemma update_instr_inv:
  forall n i s u s' incr, update_instr n i s = OK u s' incr ->
  Plt n (st_nextnode s) /\ (st_code s)!n = None
  /\ st_nextnode s' = st_nextnode s
  /\ st_nextreg s' = st_nextreg s
  /\ st_code s' = PTree.set n i (st_code s).
Proof.
  intros. unfold update_instr in H.
  destruct (plt n (st_nextnode s)); try discriminate.
  destruct (check_empty_node s n); try discriminate.
  inv H. simpl. auto.
Qed.

Lemma check_empty_node_left:
  forall s n, (st_code s)!n = None -> exists E, check_empty_node s n = left E.
Proof.
  intros s n. unfold check_empty_node.
  destruct ((st_code s)!n); intros.
  - discriminate.
  - eauto.
Qed.

(** [update_instr] succeeds on a reserved node that is still empty. *)

Lemma update_instr_ok:
  forall n i s, Plt n (st_nextnode s) -> (st_code s)!n = None ->
  exists s' incr, update_instr n i s = OK tt s' incr.
Proof.
  intros. unfold update_instr.
  destruct (plt n (st_nextnode s)); [| contradiction].
  destruct (check_empty_node_left s n H0) as [E C]. rewrite C. eauto.
Qed.

Lemma find_var_inv:
  forall map id s r s' incr, find_var map id s = OK r s' incr ->
  (map_vars map)!id = Some r /\ s' = s.
Proof.
  unfold find_var; intros. destruct ((map_vars map)!id); monadInv H. auto.
Qed.

Lemma find_letvar_inv:
  forall map n s r s' incr, find_letvar map n s = OK r s' incr ->
  nth_error (map_letvars map) n = Some r /\ s' = s.
Proof.
  unfold find_letvar; intros.
  destruct (nth_error (map_letvars map) n); monadInv H. auto.
Qed.

(** The operations that create registers leave the code and the next
  node unchanged. *)

Definition same_nodes (s s': state) : Prop :=
  st_code s' = st_code s /\ st_nextnode s' = st_nextnode s.

Lemma same_nodes_refl: forall s, same_nodes s s.
Proof.
  intros; split; auto.
Qed.

Lemma same_nodes_trans:
  forall s1 s2 s3, same_nodes s1 s2 -> same_nodes s2 s3 -> same_nodes s1 s3.
Proof.
  unfold same_nodes; intros. destruct H, H0. split; congruence.
Qed.

Lemma new_reg_same_nodes:
  forall s r s' incr, new_reg s = OK r s' incr -> same_nodes s s'.
Proof.
  intros. destruct (new_reg_inv _ _ _ _ H) as (A & B & C & D). split; auto.
Qed.

Lemma alloc_reg_same_nodes:
  forall map a s r s' incr, alloc_reg map a s = OK r s' incr -> same_nodes s s'.
Proof.
  intros. destruct a; simpl in H;
  try (eapply new_reg_same_nodes; eauto; fail).
  - destruct (find_var_inv _ _ _ _ _ _ H); subst. apply same_nodes_refl.
  - destruct (find_letvar_inv _ _ _ _ _ _ H); subst. apply same_nodes_refl.
Qed.

Lemma alloc_regs_same_nodes:
  forall map al s rl s' incr, alloc_regs map al s = OK rl s' incr -> same_nodes s s'.
Proof.
  induction al; simpl; intros; monadInv H.
  - apply same_nodes_refl.
  - eapply same_nodes_trans. eapply alloc_reg_same_nodes; eauto. eauto.
Qed.

Lemma alloc_optreg_same_nodes:
  forall map dest s r s' incr, alloc_optreg map dest s = OK r s' incr -> same_nodes s s'.
Proof.
  intros. destruct dest; simpl in H.
  - destruct (find_var_inv _ _ _ _ _ _ H); subst. apply same_nodes_refl.
  - eapply new_reg_same_nodes; eauto.
Qed.

(** The result of a builtin is converted to [BR_none] or to one
  register. *)

Lemma convert_builtin_res_inv:
  forall map ty res s res' s' incr,
  convert_builtin_res map ty res s = OK res' s' incr ->
  same_nodes s s' /\ (res' = BR_none \/ exists r, res' = BR r).
Proof.
  intros. destruct res; simpl in H.
  - monadInv H. destruct (find_var_inv _ _ _ _ _ _ EQ); subst.
    split. apply same_nodes_refl. right; eauto.
  - destruct (xtype_eq ty Xvoid); monadInv H.
    + split. apply same_nodes_refl. auto.
    + split. eapply new_reg_same_nodes; eauto. right; eauto.
  - monadInv H.
Qed.

Lemma find_var_same_nodes:
  forall map id s r s' incr, find_var map id s = OK r s' incr -> same_nodes s s'.
Proof.
  intros. destruct (find_var_inv _ _ _ _ _ _ H); subst. apply same_nodes_refl.
Qed.

Lemma find_letvar_same_nodes:
  forall map n s r s' incr, find_letvar map n s = OK r s' incr -> same_nodes s s'.
Proof.
  intros. destruct (find_letvar_inv _ _ _ _ _ _ H); subst. apply same_nodes_refl.
Qed.

Lemma convert_builtin_res_same_nodes:
  forall map ty res s res' s' incr,
  convert_builtin_res map ty res s = OK res' s' incr -> same_nodes s s'.
Proof.
  intros. eapply convert_builtin_res_inv; eauto.
Qed.

Lemma transl_exit_same_nodes:
  forall nexits n s ne s' incr,
  transl_exit nexits n s = OK ne s' incr -> same_nodes s s'.
Proof.
  intros. destruct (transl_exit_charact _ _ _ _ _ _ H); subst. apply same_nodes_refl.
Qed.

Lemma transl_jumptable_same_nodes:
  forall nexits tbl s nl s' incr,
  transl_jumptable nexits tbl s = OK nl s' incr -> same_nodes s s'.
Proof.
  intros. destruct (transl_jumptable_charact _ _ _ _ _ _ H); subst. apply same_nodes_refl.
Qed.

(** The node of a label is filled by [update_instr], whose failure is
  turned into another error. *)

Lemma handle_error_update_instr_inv:
  forall n i msg s u s' incr,
  handle_error (update_instr n i) (error msg) s = OK u s' incr ->
  exists incr', update_instr n i s = OK u s' incr'.
Proof.
  unfold handle_error; intros.
  destruct (update_instr n i s) as [m | u0 s0 i0] eqn:U.
  - discriminate.
  - inv H. eauto.
Qed.

Global Hint Resolve same_nodes_refl new_reg_same_nodes alloc_reg_same_nodes
  alloc_regs_same_nodes alloc_optreg_same_nodes find_var_same_nodes
  find_letvar_same_nodes convert_builtin_res_same_nodes
  transl_exit_same_nodes transl_jumptable_same_nodes: rtlgc.

(** * The instructions added between two states *)

(** [code_delta P s s']: every instruction of the code of [s'] is an
  instruction of the code of [s] at the same node or satisfies [P]. *)

Definition code_delta (P: instruction -> Prop) (s s': state) : Prop :=
  forall pc i, (st_code s')!pc = Some i -> (st_code s)!pc = Some i \/ P i.

Lemma code_delta_refl:
  forall P s, code_delta P s s.
Proof.
  red; auto.
Qed.

Lemma code_delta_trans:
  forall P s1 s2 s3, code_delta P s1 s2 -> code_delta P s2 s3 -> code_delta P s1 s3.
Proof.
  unfold code_delta; intros. destruct (H0 _ _ H1); auto.
Qed.

Lemma code_delta_same_nodes:
  forall P s s', same_nodes s s' -> code_delta P s s'.
Proof.
  intros P s s' [A B]. red; intros. rewrite A in H. auto.
Qed.

Lemma code_delta_add_instr:
  forall (P: instruction -> Prop) i s n s' incr,
  add_instr i s = OK n s' incr -> P i -> code_delta P s s'.
Proof.
  intros. destruct (add_instr_inv _ _ _ _ _ H) as (A & B & C & D).
  red; intros. rewrite D, PTree.gsspec in H1.
  destruct (peq pc (st_nextnode s)); auto. inv H1; auto.
Qed.

Lemma code_delta_update_instr:
  forall (P: instruction -> Prop) n i s u s' incr,
  update_instr n i s = OK u s' incr -> P i -> code_delta P s s'.
Proof.
  intros. destruct (update_instr_inv _ _ _ _ _ _ H) as (A & B & C & D & E).
  red; intros. rewrite E, PTree.gsspec in H1.
  destruct (peq pc n); auto. inv H1; auto.
Qed.

Lemma code_delta_reserve_instr:
  forall P s n s' incr, reserve_instr s = OK n s' incr -> code_delta P s s'.
Proof.
  intros. destruct (reserve_instr_inv _ _ _ _ H) as (A & B & C & D).
  red; intros. rewrite D in H0. auto.
Qed.

Lemma code_delta_add_move:
  forall (P: instruction -> Prop) rs rd nd s ns s' incr,
  add_move rs rd nd s = OK ns s' incr ->
  P (Iop Omove (rs :: nil) rd nd) -> code_delta P s s'.
Proof.
  unfold add_move; intros. destruct (Reg.eq rs rd).
  - monadInv H. apply code_delta_refl.
  - eapply code_delta_add_instr; eauto.
Qed.

Global Hint Resolve code_delta_refl code_delta_same_nodes code_delta_add_instr
  code_delta_update_instr code_delta_reserve_instr code_delta_add_move: rtlgc.

(** [delta_chain] cuts a goal [code_delta P s s'] along the successful
  computations of the context that lead from [s] to [s'], one goal
  per computation. *)

Ltac delta_chain :=
  match goal with
  | |- code_delta _ ?s ?s => apply code_delta_refl
  | H: ?m ?s = OK _ ?s1 _ |- code_delta _ ?s ?s' =>
      tryif constr_eq s s1 then fail else
      first [ constr_eq s1 s'
            | apply code_delta_trans with s1; [ | delta_chain ] ]
  | _ => idtac
  end.

(** [split_hyps] destructs the conjunctions of the context. *)

Ltac split_hyps :=
  repeat match goal with
  | H: _ /\ _ |- _ => destruct H
  end.

(** * The arguments of builtins *)

Lemma globals_map_BA:
  forall (rl: list reg), globals_of_builtin_args (List.map (@BA reg) rl) = nil.
Proof.
  induction rl; simpl; auto.
Qed.

Lemma globals_convert_builtin_arg:
  forall (a: builtin_arg expr) (rl: list reg),
  globals_of_builtin_arg (fst (convert_builtin_arg a rl)) = globals_of_builtin_arg a.
Proof.
  induction a; simpl; intros; auto.
- destruct rl; auto.
- destruct (convert_builtin_arg a1 rl) as [hi' rl1] eqn:E1.
  destruct (convert_builtin_arg a2 rl1) as [lo' rl2] eqn:E2.
  simpl. rewrite <- (IHa1 rl), <- (IHa2 rl1), E1, E2. auto.
- destruct (convert_builtin_arg a1 rl) as [hi' rl1] eqn:E1.
  destruct (convert_builtin_arg a2 rl1) as [lo' rl2] eqn:E2.
  simpl. rewrite <- (IHa1 rl), <- (IHa2 rl1), E1, E2. auto.
Qed.

Lemma globals_convert_builtin_args:
  forall (args: list (builtin_arg expr)) (rl: list reg),
  globals_of_builtin_args (convert_builtin_args args rl) = globals_of_builtin_args args.
Proof.
  induction args; simpl; intros; auto.
  destruct (convert_builtin_arg a rl) as [a' rl1] eqn:E. simpl.
  rewrite <- (globals_convert_builtin_arg a rl), E. simpl. rewrite IHargs. auto.
Qed.

(** The conversion of one argument consumes one register per
  expression of the argument. *)

Lemma convert_builtin_arg_shape:
  forall (a: builtin_arg expr) (rl rest: list reg),
  length rl = length (params_of_builtin_arg a) ->
  snd (convert_builtin_arg a (rl ++ rest)) = rest.
Proof.
  assert (TWO: forall a1 a2: builtin_arg expr,
    (forall rl rest: list reg, length rl = length (params_of_builtin_arg a1) ->
                     snd (convert_builtin_arg a1 (rl ++ rest)) = rest) ->
    (forall rl rest: list reg, length rl = length (params_of_builtin_arg a2) ->
                     snd (convert_builtin_arg a2 (rl ++ rest)) = rest) ->
    forall rl rest: list reg,
    length rl = length (params_of_builtin_arg a1 ++ params_of_builtin_arg a2) ->
    snd (convert_builtin_arg a2 (snd (convert_builtin_arg a1 (rl ++ rest)))) = rest).
  { intros a1 a2 IH1 IH2 rl rest LEN. rewrite app_length in LEN.
    set (n1 := length (params_of_builtin_arg a1)) in *.
    assert (SPLIT: rl = firstn n1 rl ++ skipn n1 rl) by (rewrite firstn_skipn; auto).
    assert (L1: length (firstn n1 rl) = n1) by (rewrite firstn_length; apply Nat.min_l; lia).
    assert (L2: length (skipn n1 rl) = length (params_of_builtin_arg a2))
      by (rewrite skipn_length; lia).
    rewrite SPLIT, <- app_assoc. rewrite (IH1 _ _ L1). apply IH2; auto. }
  induction a; intros rl rest LEN; simpl in LEN; simpl;
  try (destruct rl; [reflexivity | discriminate]).
  - destruct rl as [| r rl']; try discriminate. destruct rl'; try discriminate. reflexivity.
  - generalize (TWO a1 a2 IHa1 IHa2 rl rest LEN).
    destruct (convert_builtin_arg a1 (rl ++ rest)) as [a1' rl1]. simpl.
    destruct (convert_builtin_arg a2 rl1) as [a2' rl2]. simpl. auto.
  - generalize (TWO a1 a2 IHa1 IHa2 rl rest LEN).
    destruct (convert_builtin_arg a1 (rl ++ rest)) as [a1' rl1]. simpl.
    destruct (convert_builtin_arg a2 rl1) as [a2' rl2]. simpl. auto.
Qed.

(** * The shape of a translated function *)

Lemma transl_function_shape:
  forall f tf, RTLgen.transl_function f = Errors.OK tf ->
  exists nentry rparams s i,
     transl_fun f init_state = OK (nentry, rparams) s i
  /\ tf = RTL.mkfunction f.(CminorSel.fn_sig) rparams f.(CminorSel.fn_stackspace)
                         s.(st_code) nentry.
Proof.
  unfold RTLgen.transl_function; intros.
  destruct (transl_fun f init_state) as [msg | [nentry rparams] s i] eqn:E; inv H.
  exists nentry, rparams, s, i; auto.
Qed.

Lemma transl_fun_shape:
  forall f s0 nentry rparams s i,
  transl_fun f s0 = OK (nentry, rparams) s i ->
  exists ngoto s1 i1 map1 s2 i2 rvars map2 s3 i3 rret s4 i4 nret s5 i5 i6,
     reserve_labels f.(fn_body) (PTree.empty node) s0 = OK ngoto s1 i1
  /\ add_vars init_mapping f.(CminorSel.fn_params) s1 = OK (rparams, map1) s2 i2
  /\ add_vars map1 f.(CminorSel.fn_vars) s2 = OK (rvars, map2) s3 i3
  /\ new_reg s3 = OK rret s4 i4
  /\ add_instr (Ireturn (ret_reg f.(CminorSel.fn_sig) rret)) s4 = OK nret s5 i5
  /\ transl_stmt map2 f.(fn_body) nret nil ngoto nret
                 (ret_reg f.(CminorSel.fn_sig) rret) s5 = OK nentry s i6.
Proof.
  unfold transl_fun; intros. monadInv H.
  exists x, s1, INCR, x1, s2, INCR1, x2, x3, s3, INCR3, x4, s4, INCR5, x5, s5, INCR7, INCR9.
  repeat split; auto.
Qed.

(** * [reserve_labels] *)

Lemma reserve_labels_ok:
  forall s lm st, exists lm' st' i, reserve_labels s lm st = OK lm' st' i.
Proof.
  induction s; simpl; intros; try (eexists; eexists; eexists; reflexivity).
  - destruct (IHs2 lm st) as (lm1 & st1 & i1 & E1).
    destruct (IHs1 lm1 st1) as (lm2 & st2 & i2 & E2).
    unfold bind. rewrite E1, E2. eauto.
  - destruct (IHs2 lm st) as (lm1 & st1 & i1 & E1).
    destruct (IHs1 lm1 st1) as (lm2 & st2 & i2 & E2).
    unfold bind. rewrite E1, E2. eauto.
  - eauto.
  - eauto.
  - destruct (IHs lm st) as (lm1 & st1 & i1 & E1).
    unfold bind. rewrite E1. unfold alloc_label, bind, reserve_instr, ret. eauto.
Qed.

(** The labels of the map that [reserve_labels] returns: those of the
  statement and those of the initial map. *)

Lemma reserve_labels_domain:
  forall s lm st lm' st' i,
  reserve_labels s lm st = OK lm' st' i ->
  forall lbl, (lm'!lbl <> None <-> In lbl (labels_of s) \/ lm!lbl <> None).
Proof.
  induction s; intros lm st lm' st' inc H lbl; simpl in H; simpl;
  try match type of H with ret _ _ = _ => inv H; tauto end.
- monadInv H. rewrite (IHs1 _ _ _ _ _ EQ0), (IHs2 _ _ _ _ _ EQ). rewrite in_app_iff. tauto.
- monadInv H. rewrite (IHs1 _ _ _ _ _ EQ0), (IHs2 _ _ _ _ _ EQ). rewrite in_app_iff. tauto.
- eauto.
- eauto.
- monadInv H. unfold alloc_label in EQ0. monadInv EQ0.
  rewrite PTree.gsspec. destruct (peq lbl l).
  + subst. split; intros; [left; left; auto | congruence].
  + rewrite (IHs _ _ _ _ _ EQ). intuition congruence.
Qed.

(** [reserve_labels] leaves the code and the registers unchanged, keeps
  the entries of the other labels, and gives every label of the
  statement a node between the next node of the initial state and that
  of the final state; when the statement defines no label twice, two
  of its labels have different nodes. *)

Lemma reserve_labels_spec:
  forall s lm st lm' st' i,
  reserve_labels s lm st = OK lm' st' i ->
  st_code st' = st_code st /\ st_nextreg st' = st_nextreg st
  /\ (forall lbl, ~ In lbl (labels_of s) -> lm'!lbl = lm!lbl)
  /\ (forall lbl, In lbl (labels_of s) ->
        exists n, lm'!lbl = Some n /\ Ple (st_nextnode st) n /\ Plt n (st_nextnode st'))
  /\ (list_norepet (labels_of s) ->
      forall lbl1 lbl2 n, In lbl1 (labels_of s) -> In lbl2 (labels_of s) ->
      lm'!lbl1 = Some n -> lm'!lbl2 = Some n -> lbl1 = lbl2).
Proof.
  assert (SEQ: forall s1 s2,
    (forall lm st lm' st' i, reserve_labels s1 lm st = OK lm' st' i ->
       st_code st' = st_code st /\ st_nextreg st' = st_nextreg st
       /\ (forall lbl, ~ In lbl (labels_of s1) -> lm'!lbl = lm!lbl)
       /\ (forall lbl, In lbl (labels_of s1) ->
             exists n, lm'!lbl = Some n /\ Ple (st_nextnode st) n /\ Plt n (st_nextnode st'))
       /\ (list_norepet (labels_of s1) ->
           forall lbl1 lbl2 n, In lbl1 (labels_of s1) -> In lbl2 (labels_of s1) ->
           lm'!lbl1 = Some n -> lm'!lbl2 = Some n -> lbl1 = lbl2)) ->
    (forall lm st lm' st' i, reserve_labels s2 lm st = OK lm' st' i ->
       st_code st' = st_code st /\ st_nextreg st' = st_nextreg st
       /\ (forall lbl, ~ In lbl (labels_of s2) -> lm'!lbl = lm!lbl)
       /\ (forall lbl, In lbl (labels_of s2) ->
             exists n, lm'!lbl = Some n /\ Ple (st_nextnode st) n /\ Plt n (st_nextnode st'))
       /\ (list_norepet (labels_of s2) ->
           forall lbl1 lbl2 n, In lbl1 (labels_of s2) -> In lbl2 (labels_of s2) ->
           lm'!lbl1 = Some n -> lm'!lbl2 = Some n -> lbl1 = lbl2)) ->
    forall lm st lm1 st1 i1 lm' st' i,
    reserve_labels s2 lm st = OK lm1 st1 i1 ->
    reserve_labels s1 lm1 st1 = OK lm' st' i ->
    st_code st' = st_code st /\ st_nextreg st' = st_nextreg st
    /\ (forall lbl, ~ In lbl (labels_of s1 ++ labels_of s2) -> lm'!lbl = lm!lbl)
    /\ (forall lbl, In lbl (labels_of s1 ++ labels_of s2) ->
          exists n, lm'!lbl = Some n /\ Ple (st_nextnode st) n /\ Plt n (st_nextnode st'))
    /\ (list_norepet (labels_of s1 ++ labels_of s2) ->
        forall lbl1 lbl2 n, In lbl1 (labels_of s1 ++ labels_of s2) ->
        In lbl2 (labels_of s1 ++ labels_of s2) ->
        lm'!lbl1 = Some n -> lm'!lbl2 = Some n -> lbl1 = lbl2)).
  { intros s1 s2 IH1 IH2 lm st lm1 st1 i1 lm' st' i E2 E1.
    destruct (IH2 _ _ _ _ _ E2) as (C2 & R2 & O2 & N2 & J2).
    destruct (IH1 _ _ _ _ _ E1) as (C1 & R1 & O1 & N1 & J1).
    assert (LE1: Ple (st_nextnode st) (st_nextnode st1)) by (inversion i1; auto).
    assert (LE2: Ple (st_nextnode st1) (st_nextnode st')) by (inversion i; auto).
    assert (NODE: forall lbl, In lbl (labels_of s1 ++ labels_of s2) ->
              (In lbl (labels_of s1) /\
               exists n, lm'!lbl = Some n /\ Ple (st_nextnode st1) n /\ Plt n (st_nextnode st'))
              \/ (~ In lbl (labels_of s1) /\ In lbl (labels_of s2) /\
                  exists n, lm'!lbl = Some n /\ Ple (st_nextnode st) n /\ Plt n (st_nextnode st1))).
    { intros lbl IN. destruct (in_dec peq lbl (labels_of s1)) as [I1 | I1].
      - left; split; auto.
      - right. apply in_app_or in IN. destruct IN as [IN | IN]; [contradiction |].
        split; auto. split; auto. rewrite (O1 _ I1). auto. }
    split; [congruence | split; [congruence | split; [| split]]].
    - intros lbl NI. rewrite O1, O2; auto.
      intro; apply NI; apply in_or_app; auto.
      intro; apply NI; apply in_or_app; auto.
    - intros lbl IN. destruct (NODE lbl IN) as [(I1 & n & A & B & C) | (I1 & I2 & n & A & B & C)];
      exists n; split; auto; split; extlia.
    - intros NR lbl1 lbl2 n IN1 IN2 A1 A2.
      apply list_norepet_app in NR. destruct NR as (NR1 & NR2 & DISJ).
      destruct (NODE lbl1 IN1) as [(I1 & n1 & B1 & P1 & D1) | (I1 & I1' & n1 & B1 & P1 & D1)];
      destruct (NODE lbl2 IN2) as [(I2 & n2 & B2 & P2 & D2) | (I2 & I2' & n2 & B2 & P2 & D2)];
      rewrite A1 in B1; inv B1; rewrite A2 in B2; inv B2.
      + eapply J1; eauto.
      + extlia.
      + extlia.
      + rewrite (O1 _ I1) in A1. rewrite (O1 _ I2) in A2. eapply J2; eauto. }
  induction s; intros lm st lm' st' inc H; simpl in H; simpl;
  try (monadInv H; repeat split; auto; intros; contradiction).
- (* Sseq *)
  monadInv H. eapply SEQ; eauto.
- (* Sifthenelse *)
  monadInv H. eapply SEQ; eauto.
- (* Sloop *)
  eauto.
- (* Sblock *)
  eauto.
- (* Slabel *)
  monadInv H. unfold alloc_label in EQ0. monadInv EQ0.
  destruct (IHs _ _ _ _ _ EQ) as (C & R & O & N & J).
  destruct (reserve_instr_inv _ _ _ _ EQ1) as (A1 & A2 & A3 & A4).
  assert (LE: Ple (st_nextnode st) (st_nextnode s0)) by (inversion INCR; auto).
  split; [congruence | split; [congruence | split; [| split]]].
  + intros lbl NI. rewrite PTree.gso. apply O. intro; apply NI; auto.
    intro; subst; apply NI; auto.
  + intros lbl IN. rewrite PTree.gsspec. destruct (peq lbl l).
    * exists x0. split; auto. subst x0. split; extlia.
    * destruct IN as [IN | IN]; [congruence |].
      destruct (N _ IN) as (n1 & B1 & B2 & B3). exists n1. split; auto. split; extlia.
  + intros NR lbl1 lbl2 n IN1 IN2 B1 B2. inv NR.
    rewrite PTree.gsspec in B1, B2.
    destruct (peq lbl1 l); destruct (peq lbl2 l); try congruence.
    * inv B1. destruct IN2 as [IN2 | IN2]; [congruence |].
      destruct (N _ IN2) as (n1 & D1 & D2 & D3). rewrite B2 in D1; inv D1. extlia.
    * inv B2. destruct IN1 as [IN1 | IN1]; [congruence |].
      destruct (N _ IN1) as (n1 & D1 & D2 & D3). rewrite B1 in D1; inv D1. extlia.
    * destruct IN1 as [IN1 | IN1]; [congruence |].
      destruct IN2 as [IN2 | IN2]; [congruence |].
      eapply J; eauto.
Qed.

(** * [add_vars] *)

Lemma add_vars_ok:
  forall names map st,
  exists rl map' st' i, add_vars map names st = OK (rl, map') st' i.
Proof.
  induction names; simpl; intros.
  - unfold ret. eauto.
  - destruct (IHnames map st) as (rl & map1 & st1 & i1 & E1).
    unfold bind2, bind. rewrite E1. simpl. unfold add_var, bind, new_reg, ret. simpl. eauto.
Qed.

(** [add_vars] returns as many registers as names, pairwise distinct
  and created by this call; it enters every name in the map, keeps the
  other entries and the let-bound registers, and leaves the code and
  the next node unchanged. *)

Lemma add_vars_shape:
  forall names map st rl map' st' i,
  add_vars map names st = OK (rl, map') st' i ->
  length rl = length names
  /\ list_norepet rl
  /\ (forall r, In r rl -> Ple st.(st_nextreg) r /\ Plt r st'.(st_nextreg))
  /\ (forall id, In id names -> exists r, map'.(map_vars)!id = Some r /\ In r rl)
  /\ (forall id, ~ In id names -> map'.(map_vars)!id = map.(map_vars)!id)
  /\ same_nodes st st'
  /\ map'.(map_letvars) = map.(map_letvars).
Proof.
  induction names; simpl; intros.
  - inv H. simpl.
    repeat split; intros; auto using list_norepet_nil; try contradiction.
  - monadInv H.
    destruct (IHnames _ _ _ _ _ _ EQ) as (L & NR & RANGE & IN & NOTIN & SN & LET).
    unfold add_var in EQ1. monadInv EQ1.
    destruct (new_reg_inv _ _ _ _ EQ0) as (A1 & A2 & A3 & A4).
    assert (LE: Ple (st_nextreg st) (st_nextreg s)) by (inversion INCR; auto).
    simpl in *.
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    + congruence.
    + constructor; auto. intro. exploit RANGE; eauto. intros [A B]. extlia.
    + intros r [E | IN'].
      * subst r. split; extlia.
      * exploit RANGE; eauto. intros [A B]. split; extlia.
    + intros. rewrite PTree.gsspec. destruct (peq id a).
      * subst. eauto.
      * destruct H; try congruence. exploit IN; eauto. intros (r & A & B). eauto.
    + intros. rewrite PTree.gso. apply NOTIN; tauto. intro; subst; apply H; auto.
    + destruct SN. split; congruence.
    + auto.
Qed.

(** * Typing *)

(** An expression has at most one type. *)

Lemma wt_expr_det:
  forall env le a t1 t2,
  RTLgencomplete.wt_expr env le a t1 -> RTLgencomplete.wt_expr env le a t2 ->
  t1 = t2.
Proof.
  intros env.
  assert (ALL:
       (forall le a t1, wt_expr env le a t1 ->
        forall t2, wt_expr env le a t2 -> t1 = t2)
    /\ (forall le al tl1, wt_exprlist env le al tl1 ->
        forall tl2, wt_exprlist env le al tl2 -> tl1 = tl2)
    /\ (forall le c, wt_condexpr env le c -> True)).
  { apply wt_expr_exprlist_condexpr_ind; intros; auto.
    - inv H. auto.
    - inv H1; auto. congruence.
    - inv H2; auto. congruence.
    - inv H1; auto.
    - inv H5; auto.
    - inv H3. exploit H0; eauto. intros; subst. eauto.
    - inv H0. congruence.
    - inv H2; auto.
    - inv H1; auto.
    - inv H. auto.
    - inv H3. f_equal; eauto. }
  intros. destruct ALL as (A & _ & _). eauto.
Qed.

(** The expressions of the arguments of a well-typed builtin are well
  typed, and so is the expression list that [RTLgen] builds from
  them. *)

Lemma wt_builtin_args_params:
  forall env args tys, list_forall2 (wt_builtin_arg env) args tys ->
  Forall (fun e => exists t, wt_expr env nil e t) (params_of_builtin_args args).
Proof.
  induction 1; simpl.
  - constructor.
  - apply Forall_app. split; auto. apply H.
Qed.

Lemma wt_exprlist_of_expr_list:
  forall env l, Forall (fun e => exists t, wt_expr env nil e t) l ->
  exists tl, wt_exprlist env nil (exprlist_of_expr_list l) tl.
Proof.
  induction 1; simpl.
  - eexists; constructor.
  - destruct H as [t WT]. destruct IHForall as [tl WTL].
    exists (t :: tl). constructor; auto.
Qed.
