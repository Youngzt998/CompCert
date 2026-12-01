(** Completeness of the pass [RTLgen]: the translation of a function
  succeeds. *)

Require Import Coqlib Maps Integers AST.
Require Errors.
Require Import Op Registers CminorSel RTL RTLgen RTLgenspec.
Require Import Completeness Asmgencomplete RTLgencomplete.
Require Import RTLgencomplete_support.

(** * Computations that succeed *)

(** [frame W s s']: from [s] to [s'] the next node does not decrease,
  and a node below the next node of [s] holds the same instruction,
  or none, in the two states, unless it satisfies [W]. *)

Definition frame (W: node -> Prop) (s s': state) : Prop :=
  Ple (st_nextnode s) (st_nextnode s')
  /\ forall pc, Plt pc (st_nextnode s) -> (st_code s')!pc = (st_code s)!pc \/ W pc.

Lemma frame_refl:
  forall W s, frame W s s.
Proof.
  intros; split. apply Ple_refl. auto.
Qed.

Lemma frame_same_nodes:
  forall W s s', same_nodes s s' -> frame W s s'.
Proof.
  intros W s s' [A B]. split. rewrite B; apply Ple_refl. intros; left; congruence.
Qed.

(** [succeeds W m s R]: the computation [m] succeeds from the state
  [s]; it writes the nodes that [W] allows, and its result and its
  final state satisfy [R]. *)

Definition succeeds {A: Type} (W: node -> Prop) (m: mon A) (s: state)
                    (R: A -> state -> Prop) : Prop :=
  exists a s' i, m s = OK a s' i /\ frame W s s' /\ R a s'.

(** No node is written. *)

Definition nowrite (pc: node) : Prop := False.

Lemma succeeds_ret:
  forall (A: Type) (W: node -> Prop) (a: A) s (R: A -> state -> Prop),
  R a s -> succeeds W (ret a) s R.
Proof.
  intros. exists a, s, (state_incr_refl s).
  split. reflexivity. split. apply frame_refl. auto.
Qed.

Lemma succeeds_bind:
  forall (A B: Type) (W W1 W2: node -> Prop) (f: mon A) (g: A -> mon B) s
         (R1: A -> state -> Prop) (R2: B -> state -> Prop),
  succeeds W1 f s R1 ->
  (forall a s1, R1 a s1 -> frame W1 s s1 -> succeeds W2 (g a) s1 R2) ->
  (forall pc, W1 pc -> W pc) ->
  (forall pc, W2 pc -> Plt pc (st_nextnode s) -> W pc) ->
  succeeds W (bind f g) s R2.
Proof.
  intros until R2. intros (a & s1 & i1 & E1 & F1 & HR1) G SUB1 SUB2.
  destruct (G a s1 HR1 F1) as (b & s2 & i2 & E2 & F2 & HR2).
  exists b, s2, (state_incr_trans s s1 s2 i1 i2).
  split. unfold bind. rewrite E1, E2. reflexivity.
  split; auto.
  destruct F1 as [L1 C1]. destruct F2 as [L2 C2]. split. extlia.
  intros pc LT. destruct (C1 pc LT) as [X | X]; auto.
  destruct (C2 pc) as [Y | Y]. extlia. left; congruence. right; apply SUB2; auto.
Qed.

Lemma succeeds_bind0:
  forall (A B: Type) (f: mon A) (g: A -> mon B) s
         (R1: A -> state -> Prop) (R2: B -> state -> Prop),
  succeeds nowrite f s R1 ->
  (forall a s1, R1 a s1 -> succeeds nowrite (g a) s1 R2) ->
  succeeds nowrite (bind f g) s R2.
Proof.
  intros. eapply succeeds_bind with (W1 := nowrite) (W2 := nowrite); eauto.
Qed.

Lemma succeeds_weaken:
  forall (A: Type) (W W': node -> Prop) (m: mon A) s (R R': A -> state -> Prop),
  succeeds W m s R ->
  (forall pc, W pc -> W' pc) -> (forall a s', R a s' -> R' a s') ->
  succeeds W' m s R'.
Proof.
  intros until R'. intros (a & s' & i & E & [L C] & HR) SUB IMP.
  exists a, s', i. split; auto. split; auto.
  split; auto. intros pc LT. destruct (C pc LT); auto.
Qed.

Lemma succeeds_nowrite:
  forall (A: Type) (W: node -> Prop) (m: mon A) s (R: A -> state -> Prop),
  succeeds nowrite m s R -> succeeds W m s R.
Proof.
  intros. eapply succeeds_weaken; eauto. intros pc [].
Qed.

(** The operations of the monad. *)

Lemma add_instr_succeeds:
  forall i s, succeeds nowrite (add_instr i) s (fun _ _ => True).
Proof.
  intros. unfold succeeds, add_instr. do 3 eexists. split. reflexivity.
  split; auto. split; simpl. apply Ple_succ.
  intros. left. apply PTree.gso. apply Plt_ne; auto.
Qed.

Lemma new_reg_succeeds:
  forall s, succeeds nowrite new_reg s (fun _ _ => True).
Proof.
  intros. unfold succeeds, new_reg. do 3 eexists. split. reflexivity.
  split; auto. apply frame_same_nodes. split; auto.
Qed.

Lemma reserve_instr_succeeds:
  forall s,
  succeeds nowrite reserve_instr s
    (fun n s1 => n = st_nextnode s /\ st_nextnode s1 = Pos.succ (st_nextnode s)
                 /\ st_code s1 = st_code s).
Proof.
  intros. unfold succeeds, reserve_instr. do 3 eexists. split. reflexivity.
  split; auto. split; simpl. apply Ple_succ. auto.
Qed.

Lemma update_instr_frame:
  forall (W: node -> Prop) n i s u s' incr,
  update_instr n i s = OK u s' incr -> W n -> frame W s s'.
Proof.
  intros. destruct (update_instr_inv _ _ _ _ _ _ H) as (A & B & C & D & E).
  split. rewrite C; apply Ple_refl.
  intros pc LT. rewrite E, PTree.gsspec. destruct (peq pc n); auto. subst; auto.
Qed.

Lemma update_instr_succeeds:
  forall (W: node -> Prop) n i s,
  Plt n (st_nextnode s) -> (st_code s)!n = None -> W n ->
  succeeds W (update_instr n i) s (fun _ _ => True).
Proof.
  intros. destruct (update_instr_ok n i s H H0) as (s' & incr & E).
  exists tt, s', incr. split; auto. split; auto. eapply update_instr_frame; eauto.
Qed.

Lemma handle_update_instr_succeeds:
  forall (W: node -> Prop) n i msg s,
  Plt n (st_nextnode s) -> (st_code s)!n = None -> W n ->
  succeeds W (handle_error (update_instr n i) (error msg)) s (fun _ _ => True).
Proof.
  intros. destruct (update_instr_ok n i s H H0) as (s' & incr & E).
  exists tt, s', incr. split. unfold handle_error. rewrite E. reflexivity.
  split; auto. eapply update_instr_frame; eauto.
Qed.

Lemma find_var_succeeds:
  forall map id s, (map_vars map)!id <> None ->
  succeeds nowrite (find_var map id) s (fun _ _ => True).
Proof.
  intros. unfold find_var. destruct ((map_vars map)!id); [| congruence].
  apply succeeds_ret; auto.
Qed.

Lemma find_letvar_succeeds:
  forall map n s, (n < length (map_letvars map))%nat ->
  succeeds nowrite (find_letvar map n) s (fun _ _ => True).
Proof.
  intros. unfold find_letvar. destruct (nth_error (map_letvars map) n) eqn:E.
  - apply succeeds_ret; auto.
  - apply nth_error_None in E. lia.
Qed.

Lemma add_move_succeeds:
  forall rs rd nd s, succeeds nowrite (add_move rs rd nd) s (fun _ _ => True).
Proof.
  intros. unfold add_move. destruct (Reg.eq rs rd).
  - apply succeeds_ret; auto.
  - apply add_instr_succeeds.
Qed.

Lemma transl_exit_succeeds:
  forall nexits n s, (n < length nexits)%nat ->
  succeeds nowrite (transl_exit nexits n) s (fun _ _ => True).
Proof.
  intros. unfold transl_exit. destruct (nth_error nexits n) eqn:E.
  - apply succeeds_ret; auto.
  - apply nth_error_None in E. lia.
Qed.

Lemma transl_jumptable_succeeds:
  forall nexits tbl s, Forall (fun n => (n < length nexits)%nat) tbl ->
  succeeds nowrite (transl_jumptable nexits tbl) s (fun _ _ => True).
Proof.
  induction tbl; simpl; intros.
  - apply succeeds_ret; auto.
  - inv H.
    eapply succeeds_bind0. apply transl_exit_succeeds; auto. intros n1 s1 _.
    eapply succeeds_bind0. apply IHtbl; auto. intros nl s2 _.
    apply succeeds_ret; auto.
Qed.

(** Composition of computations whose results are known. *)

Lemma bind_ok:
  forall (A B: Type) (f: mon A) (g: A -> mon B) s a s1 i1 b s2,
  f s = OK a s1 i1 -> (exists i2, g a s1 = OK b s2 i2) ->
  exists i, bind f g s = OK b s2 i.
Proof.
  intros. destruct H0 as [i2 E2]. exists (state_incr_trans s s1 s2 i1 i2).
  unfold bind. rewrite H, E2. reflexivity.
Qed.

Lemma new_reg_ok:
  forall s, exists r s' i, new_reg s = OK r s' i.
Proof.
  intros. unfold new_reg. do 3 eexists. reflexivity.
Qed.

Lemma add_instr_ok:
  forall ins s, exists n s' i, add_instr ins s = OK n s' i.
Proof.
  intros. unfold add_instr. do 3 eexists. reflexivity.
Qed.

(** * The translation of expressions and statements *)

Section SUCCEEDS.

(** [f] is the function that is translated and [envc] types its
  variables. *)

Variable f: CminorSel.function.
Variable envc: ident -> typ.

(** The mapping has a register for every parameter and variable of
  [f] and as many let-bound registers as the typing has let-bound
  types. *)

Definition map_ok (map: mapping) (le: list typ) : Prop :=
  (forall id, bound_var f id -> (map_vars map)!id <> None)
  /\ length (map_letvars map) = length le.

Lemma map_ok_letvar:
  forall map le r t, map_ok map le -> map_ok (add_letvar map r) (t :: le).
Proof.
  intros map le r t [A B]. split; simpl; auto.
Qed.

Lemma wt_Eop_inv:
  forall le op al t, wt_expr envc le (Eop op al) t ->
  exists tl, wt_exprlist envc le al tl.
Proof.
  intros. inv H.
  - eexists. econstructor; eauto. constructor.
  - eauto.
Qed.

Lemma alloc_reg_succeeds:
  forall map a le t s,
  wt_expr envc le a t -> all_expr (expr_ok f) a -> map_ok map le ->
  succeeds nowrite (alloc_reg map a) s (fun _ _ => True).
Proof.
  intros map a le t s WT A [MV ML].
  destruct a; simpl; try (apply new_reg_succeeds).
  - simpl in A. destruct A as [A _]. apply find_var_succeeds. apply MV; exact A.
  - inv WT. apply find_letvar_succeeds. rewrite ML. apply nth_error_Some. congruence.
Qed.

Lemma alloc_regs_succeeds:
  forall al map le tl s,
  wt_exprlist envc le al tl -> all_exprlist (expr_ok f) al -> map_ok map le ->
  succeeds nowrite (alloc_regs map al) s (fun rl _ => length rl = length_exprlist al).
Proof.
  induction al; intros map le tl s WT A M; simpl.
  - apply succeeds_ret; auto.
  - inv WT. simpl in A. destruct A as [A1 A2].
    eapply succeeds_bind0. eapply alloc_reg_succeeds; eauto. intros r s1 _.
    eapply succeeds_bind0. eapply IHal; eauto. intros rl s2 LEN.
    apply succeeds_ret. simpl. congruence.
Qed.

Lemma alloc_optreg_succeeds:
  forall map optid le s,
  match optid with Some id => bound_var f id | None => True end ->
  map_ok map le ->
  succeeds nowrite (alloc_optreg map optid) s (fun _ _ => True).
Proof.
  intros map optid le s B [MV ML]. destruct optid; simpl.
  - apply find_var_succeeds. auto.
  - apply new_reg_succeeds.
Qed.

Lemma convert_builtin_res_succeeds:
  forall map ty res le s,
  match res with BR id => bound_var f id | BR_none => True | BR_splitlong _ _ => False end ->
  map_ok map le ->
  succeeds nowrite (convert_builtin_res map ty res) s (fun _ _ => True).
Proof.
  intros map ty res le s B [MV ML]. destruct res; simpl.
  - eapply succeeds_bind0. apply find_var_succeeds; auto. intros r s1 _.
    apply succeeds_ret; auto.
  - destruct (xtype_eq ty Xvoid).
    + apply succeeds_ret; auto.
    + eapply succeeds_bind0. apply new_reg_succeeds. intros r s1 _.
      apply succeeds_ret; auto.
  - contradiction.
Qed.

(** The translation of a well-typed expression whose variables are
  bound succeeds and writes no existing node. *)

Lemma transl_expr_succeeds:
  (forall a map rd nd le t s,
     wt_expr envc le a t -> all_expr (expr_ok f) a -> map_ok map le ->
     succeeds nowrite (transl_expr map a rd nd) s (fun _ _ => True))
  /\ (forall al map rl nd le tl s,
     wt_exprlist envc le al tl -> all_exprlist (expr_ok f) al -> map_ok map le ->
     length rl = length_exprlist al ->
     succeeds nowrite (transl_exprlist map al rl nd) s (fun _ _ => True))
  /\ (forall c map nt nf le s,
     wt_condexpr envc le c -> all_condexpr (expr_ok f) c -> map_ok map le ->
     succeeds nowrite (transl_condexpr map c nt nf) s (fun _ _ => True)).
Proof.
  apply expr_exprlist_condexpr_ind.
- (* Evar *)
  intros id map rd nd le t s WT A M. simpl in A. destruct A as [A _]. simpl.
  eapply succeeds_bind0. apply find_var_succeeds. apply (proj1 M); exact A.
  intros r s1 _. apply add_move_succeeds.
- (* Eop *)
  intros op al IHal map rd nd le t s WT A M. simpl in A. destruct A as [A1 A2].
  destruct (wt_Eop_inv _ _ _ _ WT) as [tl WTL]. simpl.
  eapply succeeds_bind0. eapply alloc_regs_succeeds; eauto. intros rl s1 LEN.
  eapply succeeds_bind0. apply add_instr_succeeds. intros no s2 _.
  eapply IHal; eauto.
- (* Eload *)
  intros chunk addr al IHal map rd nd le t s WT A M. simpl in A. destruct A as [A1 A2].
  inv WT. simpl.
  eapply succeeds_bind0. eapply alloc_regs_succeeds; eauto. intros rl s1 LEN.
  eapply succeeds_bind0. apply add_instr_succeeds. intros no s2 _.
  eapply IHal; eauto.
- (* Econdition *)
  intros c IHc b1 IHb1 b2 IHb2 map rd nd le t s WT A M.
  simpl in A. destruct A as (A1 & A2 & A3 & A4). inv WT. simpl.
  eapply succeeds_bind0. eapply IHb2; eauto. intros nfalse s1 _.
  eapply succeeds_bind0. eapply IHb1; eauto. intros ntrue s2 _.
  eapply IHc; eauto.
- (* Elet *)
  intros b IHb c IHc map rd nd le t s WT A M.
  simpl in A. destruct A as (A1 & A2 & A3). inv WT. simpl.
  eapply succeeds_bind0. apply new_reg_succeeds. intros r s1 _.
  eapply succeeds_bind0. eapply IHc; eauto. apply map_ok_letvar; eauto. intros nc s2 _.
  eapply IHb; eauto.
- (* Eletvar *)
  intros n map rd nd le t s WT A M. inv WT. simpl.
  eapply succeeds_bind0. apply find_letvar_succeeds.
  rewrite (proj2 M). apply nth_error_Some. congruence.
  intros r s1 _. apply add_move_succeeds.
- (* Ebuiltin *)
  intros ef al IHal map rd nd le t s WT A M. simpl in A. destruct A as [A1 A2].
  inv WT. simpl.
  eapply succeeds_bind0. eapply alloc_regs_succeeds; eauto. intros rl s1 LEN.
  eapply succeeds_bind0. apply add_instr_succeeds. intros no s2 _.
  eapply IHal; eauto.
- (* Eexternal *)
  intros id sg al IHal map rd nd le t s WT A M. simpl in A. destruct A as [A1 A2].
  inv WT. simpl.
  eapply succeeds_bind0. eapply alloc_regs_succeeds; eauto. intros rl s1 LEN.
  eapply succeeds_bind0. apply add_instr_succeeds. intros no s2 _.
  eapply IHal; eauto.
- (* Enil *)
  intros map rl nd le tl s WT A M LEN. destruct rl; simpl in LEN; try discriminate.
  simpl. apply succeeds_ret; auto.
- (* Econs *)
  intros a IHa al IHal map rl nd le tl s WT A M LEN.
  destruct rl as [| r rl]; simpl in LEN; try discriminate.
  simpl in A. destruct A as [A1 A2]. inv WT. simpl.
  eapply succeeds_bind0. eapply IHal; eauto. intros no s1 _.
  eapply IHa; eauto.
- (* CEcond *)
  intros cond al IHal map nt nf le s WT A M. simpl in A. inv WT. simpl.
  eapply succeeds_bind0. eapply alloc_regs_succeeds; eauto. intros rl s1 LEN.
  eapply succeeds_bind0. apply add_instr_succeeds. intros no s2 _.
  eapply IHal; eauto.
- (* CEcondition *)
  intros c1 IHc1 c2 IHc2 c3 IHc3 map nt nf le s WT A M.
  simpl in A. destruct A as (A1 & A2 & A3). inv WT. simpl.
  eapply succeeds_bind0. eapply IHc3; eauto. intros nc s1 _.
  eapply succeeds_bind0. eapply IHc2; eauto. intros nb s2 _.
  eapply IHc1; eauto.
- (* CElet *)
  intros b IHb c IHc map nt nf le s WT A M.
  simpl in A. destruct A as (A1 & A2). inv WT. simpl.
  eapply succeeds_bind0. apply new_reg_succeeds. intros r s1 _.
  eapply succeeds_bind0. eapply IHc; eauto. apply map_ok_letvar; eauto. intros nc s2 _.
  eapply IHb; eauto.
Qed.

Lemma transl_exitexpr_succeeds:
  forall x map nexits le s,
  wt_exitexpr envc le x ->
  all_exitexpr (expr_ok f) exit_ok (length nexits) x ->
  map_ok map le ->
  succeeds nowrite (transl_exitexpr map x nexits) s (fun _ _ => True).
Proof.
  destruct transl_expr_succeeds as (TE & TEL & TC).
  induction x as [n | a tbl | c x1 IHx1 x2 IHx2 | a x1 IHx1];
  intros map nexits le s WT A M; inv WT; simpl in A; destruct A as [OKX A]; simpl.
- (* XEexit *)
  apply transl_exit_succeeds. exact OKX.
- (* XEjumptable *)
  eapply succeeds_bind0. eapply alloc_reg_succeeds; eauto. intros r s1 _.
  eapply succeeds_bind0. apply transl_jumptable_succeeds. exact OKX. intros tbl' s2 _.
  eapply succeeds_bind0. apply add_instr_succeeds. intros n1 s3 _.
  eapply TE; eauto.
- (* XEcondition *)
  destruct A as (A1 & A2 & A3).
  eapply succeeds_bind0. eapply IHx2; eauto. intros nc s1 _.
  eapply succeeds_bind0. eapply IHx1; eauto. intros nb s2 _.
  eapply TC; eauto.
- (* XElet *)
  destruct A as (A1 & A2).
  eapply succeeds_bind0. apply new_reg_succeeds. intros r s1 _.
  eapply succeeds_bind0. eapply IHx1; eauto. apply map_ok_letvar; eauto. intros n1 s2 _.
  eapply TE; eauto.
Qed.

(** ** Statements *)

(** [ngoto] maps every label of the body of [f] to a node, and two
  labels to different nodes. *)

Variable ngoto: labelmap.

Hypothesis NGOTO_DOM:
  forall lbl, In lbl (labels_of (fn_body f)) -> ngoto!lbl <> None.

Hypothesis NGOTO_INJ:
  forall lbl1 lbl2 n, ngoto!lbl1 = Some n -> ngoto!lbl2 = Some n -> lbl1 = lbl2.

(** The nodes of the labels of a statement. *)

Definition label_node (s: stmt) (pc: node) : Prop :=
  exists lbl, In lbl (labels_of s) /\ ngoto!lbl = Some pc.

(** The node of the label is reserved and holds no instruction. *)

Definition pending (st: state) (lbl: Cminor.label) : Prop :=
  exists n, ngoto!lbl = Some n /\ Plt n (st_nextnode st) /\ (st_code st)!n = None.

Lemma pending_frame:
  forall W st st' lbl,
  frame W st st' -> pending st lbl -> (forall n, ngoto!lbl = Some n -> ~ W n) ->
  pending st' lbl.
Proof.
  intros W st st' lbl [LE C] (n & G & LT & E) NW. exists n. split; auto. split. extlia.
  destruct (C n LT) as [X | X]. congruence. elim (NW n G X).
Qed.

Lemma label_node_other:
  forall s lbl n, ngoto!lbl = Some n -> ~ In lbl (labels_of s) -> ~ label_node s n.
Proof.
  intros s lbl n G NI (lbl' & IN & G'). assert (lbl' = lbl) by eauto. subst; auto.
Qed.

(** The translation of a statement succeeds and writes, among the
  existing nodes, those of its labels alone.  The function has the
  result type [sig_res (fn_sig f)]; the labels of the statement are
  pairwise distinct and their nodes are reserved and empty. *)

Lemma transl_stmt_succeeds:
  forall s map nd nexits nret rret st,
  wt_stmt envc (sig_res (CminorSel.fn_sig f)) s ->
  all_stmt (expr_ok f) exit_ok (stmt_ok f) (length nexits) s ->
  map_ok map nil ->
  (sig_res (CminorSel.fn_sig f) <> Xvoid -> exists r, rret = Some r) ->
  list_norepet (labels_of s) ->
  (forall lbl, In lbl (labels_of s) -> pending st lbl) ->
  succeeds (label_node s) (transl_stmt map s nd nexits ngoto nret rret) st
           (fun _ _ => True).
Proof.
  destruct transl_expr_succeeds as (TE & TEL & TC).
  generalize transl_exitexpr_succeeds; intro TX.
  induction s as [ | id a | chunk addr al b | optid sg fn cl | sg fn cl | res ef args
                 | s1 IHs1 s2 IHs2 | c s1 IHs1 s2 IHs2 | s1 IHs1 | s1 IHs1 | n | x | oa
                 | lbl s1 IHs1 | lbl ];
  intros map nd nexits nret rret st WT A M RRET NOREP PEND;
  inv WT; simpl in A; destruct A as [OKS A]; simpl.
- (* Sskip *)
  apply succeeds_ret; auto.
- (* Sassign *)
  apply succeeds_nowrite.
  eapply succeeds_bind0. apply find_var_succeeds. apply (proj1 M); exact OKS.
  intros r s1 _. eapply TE; eauto.
- (* Sstore *)
  destruct A as [A1 A2]. apply succeeds_nowrite.
  eapply succeeds_bind0. eapply alloc_regs_succeeds; eauto. intros rl s1 LENRL.
  eapply succeeds_bind0. eapply alloc_reg_succeeds; eauto. intros r s2 _.
  eapply succeeds_bind0. apply add_instr_succeeds. intros no s3 _.
  eapply succeeds_bind0. eapply TE; eauto. intros ns s4 _.
  eapply TEL; eauto.
- (* Scall *)
  apply succeeds_nowrite. destruct fn as [b | id]; simpl.
  + destruct A as [A1 A2].
    eapply succeeds_bind0. eapply alloc_reg_succeeds; eauto. intros rf s1 _.
    eapply succeeds_bind0. eapply alloc_regs_succeeds; eauto. intros rargs s2 LENRL.
    eapply succeeds_bind0. eapply alloc_optreg_succeeds; eauto. intros r s3 _.
    eapply succeeds_bind0. apply add_instr_succeeds. intros n1 s4 _.
    eapply succeeds_bind0. eapply TEL; eauto. intros n2 s5 _.
    eapply TE; eauto.
  + eapply succeeds_bind0. eapply alloc_regs_succeeds; eauto. intros rargs s2 LENRL.
    eapply succeeds_bind0. eapply alloc_optreg_succeeds; eauto. intros r s3 _.
    eapply succeeds_bind0. apply add_instr_succeeds. intros n1 s4 _.
    eapply TEL; eauto.
- (* Stailcall *)
  apply succeeds_nowrite. destruct fn as [b | id]; simpl.
  + destruct A as [A1 A2].
    eapply succeeds_bind0. eapply alloc_reg_succeeds; eauto. intros rf s1 _.
    eapply succeeds_bind0. eapply alloc_regs_succeeds; eauto. intros rargs s2 LENRL.
    eapply succeeds_bind0. apply add_instr_succeeds. intros n1 s4 _.
    eapply succeeds_bind0. eapply TEL; eauto. intros n2 s5 _.
    eapply TE; eauto.
  + eapply succeeds_bind0. eapply alloc_regs_succeeds; eauto. intros rargs s2 LENRL.
    eapply succeeds_bind0. apply add_instr_succeeds. intros n1 s4 _.
    eapply TEL; eauto.
- (* Sbuiltin *)
  assert (PARAMS: Forall (fun e => exists t, wt_expr envc nil e t)
                         (params_of_builtin_args args)).
  { destruct ef; eauto using wt_builtin_args_params. }
  destruct (wt_exprlist_of_expr_list _ _ PARAMS) as [tl WTL].
  apply exprlist_of_expr_list_all in A.
  apply succeeds_nowrite.
  eapply succeeds_bind0. eapply alloc_regs_succeeds; eauto. intros rargs s1 LENRL.
  eapply succeeds_bind0. eapply convert_builtin_res_succeeds; eauto. intros res' s2 _.
  eapply succeeds_bind0. apply add_instr_succeeds. intros n1 s3 _.
  eapply TEL; eauto.
- (* Sseq *)
  destruct A as [A1 A2]. simpl in NOREP, PEND.
  apply list_norepet_app in NOREP. destruct NOREP as (NR1 & NR2 & DISJ).
  eapply succeeds_bind.
  + eapply IHs2; eauto. intros; apply PEND; apply in_or_app; auto.
  + intros ns s' _ F. eapply IHs1; eauto.
    intros lbl IN. eapply pending_frame; eauto. apply PEND; apply in_or_app; auto.
    intros n0 G. eapply label_node_other; eauto.
    intro IN2. exact (DISJ _ _ IN IN2 eq_refl).
  + intros pc (lbl & IN & G). exists lbl; split; auto. simpl; apply in_or_app; auto.
  + intros pc (lbl & IN & G) _. exists lbl; split; auto. simpl; apply in_or_app; auto.
- (* Sifthenelse *)
  destruct A as (A1 & A2 & A3). simpl in NOREP, PEND.
  apply list_norepet_app in NOREP. destruct NOREP as (NR1 & NR2 & DISJ).
  destruct (more_likely c s1 s2).
  + eapply succeeds_bind with (W2 := label_node s1).
    * eapply IHs2; eauto. intros; apply PEND; apply in_or_app; auto.
    * intros nfalse s' _ F.
      eapply succeeds_bind with (W2 := nowrite).
      -- eapply IHs1; eauto.
         intros lbl IN. eapply pending_frame; eauto. apply PEND; apply in_or_app; auto.
         intros n0 G. eapply label_node_other; eauto.
         intro IN2. exact (DISJ _ _ IN IN2 eq_refl).
      -- intros ntrue s'' _ F'. eapply TC; eauto.
      -- auto.
      -- intros pc [].
    * intros pc (lbl & IN & G). exists lbl; split; auto. simpl; apply in_or_app; auto.
    * intros pc (lbl & IN & G) _. exists lbl; split; auto. simpl; apply in_or_app; auto.
  + eapply succeeds_bind with (W2 := label_node s2).
    * eapply IHs1; eauto. intros; apply PEND; apply in_or_app; auto.
    * intros ntrue s' _ F.
      eapply succeeds_bind with (W2 := nowrite).
      -- eapply IHs2; eauto.
         intros lbl IN. eapply pending_frame; eauto. apply PEND; apply in_or_app; auto.
         intros n0 G. eapply label_node_other; eauto.
         intro IN1. exact (DISJ _ _ IN1 IN eq_refl).
      -- intros nfalse s'' _ F'. eapply TC; eauto.
      -- auto.
      -- intros pc [].
    * intros pc (lbl & IN & G). exists lbl; split; auto. simpl; apply in_or_app; auto.
    * intros pc (lbl & IN & G) _. exists lbl; split; auto. simpl; apply in_or_app; auto.
- (* Sloop *)
  simpl in NOREP, PEND.
  eapply succeeds_bind with (W1 := nowrite)
                            (W2 := fun pc => label_node s1 pc \/ pc = st_nextnode st).
  + apply reserve_instr_succeeds.
  + intros n1 s' (E1 & E2 & E3) F. subst n1.
    assert (EMPTY: (st_code s')!(st_nextnode st) = None).
    { rewrite E3. destruct (st_wf st (st_nextnode st)) as [X | X]; auto.
      elim (Plt_strict _ X). }
    eapply succeeds_bind with (W1 := label_node s1) (W2 := fun pc => pc = st_nextnode st).
    * eapply IHs1; eauto.
      intros lbl IN. destruct (PEND lbl IN) as (n0 & G & LT & E).
      exists n0. split; auto. split. rewrite E2. extlia. rewrite E3; auto.
    * intros n2 s'' _ F2.
      eapply succeeds_bind with (W1 := fun pc => pc = st_nextnode st) (W2 := nowrite).
      -- apply update_instr_succeeds.
         ++ destruct F2 as [L2 _]. rewrite E2 in L2. extlia.
         ++ destruct F2 as [_ C2]. destruct (C2 (st_nextnode st)) as [X | X].
            rewrite E2. apply Plt_succ.
            congruence.
            destruct X as (lbl & IN & G). destruct (PEND lbl IN) as (n0 & G' & LT & E).
            rewrite G in G'; inv G'. elim (Plt_strict _ LT).
         ++ reflexivity.
      -- intros xx s3 _ F3. apply add_instr_succeeds.
      -- auto.
      -- intros pc [].
    * intros pc LN; left; exact LN.
    * intros pc E _; right; exact E.
  + intros pc [].
  + intros pc [LN | E] LT. exact LN. subst pc. elim (Plt_strict _ LT).
- (* Sblock *)
  eapply IHs1; eauto.
- (* Sexit *)
  apply succeeds_nowrite. apply transl_exit_succeeds. exact OKS.
- (* Sswitch *)
  apply succeeds_nowrite. eapply TX; eauto.
- (* Sreturn None *)
  apply succeeds_ret; auto.
- (* Sreturn Some *)
  destruct (RRET OKS) as [r E]. subst rret.
  apply succeeds_nowrite. eapply TE; eauto.
- (* Slabel *)
  simpl in NOREP, PEND. inv NOREP.
  destruct (PEND lbl (or_introl eq_refl)) as (n0 & G & LT & E).
  eapply succeeds_bind with (W2 := fun pc => pc = n0).
  + eapply IHs1; eauto.
  + intros ns s' _ F. rewrite G.
    eapply succeeds_bind with (W1 := fun pc => pc = n0) (W2 := nowrite).
    * apply handle_update_instr_succeeds.
      -- destruct F as [L _]. extlia.
      -- destruct F as [_ C]. destruct (C n0 LT) as [X | X]. congruence.
         elim (label_node_other s1 lbl n0 G); auto.
      -- reflexivity.
    * intros xx s'' _ F'. apply succeeds_ret; auto.
    * auto.
    * intros pc [].
  + intros pc (lbl' & IN & G'). exists lbl'; split; simpl; auto.
  + intros pc EQ _. subst pc. exists lbl; split; simpl; auto.
- (* Sgoto *)
  generalize (NGOTO_DOM lbl OKS). destruct (ngoto!lbl); intros.
  + apply succeeds_ret; auto.
  + congruence.
Qed.

End SUCCEEDS.

(** * The translation of a function *)

Theorem transl_function_succeeds_holds:
  forall f: CminorSel.function,
  RTLgencomplete.wt_function f ->
  all_stmt (expr_ok f) exit_ok (stmt_ok f) O f.(CminorSel.fn_body) ->
  list_norepet (labels_of f.(CminorSel.fn_body)) ->
  exists tf, RTLgen.transl_function f = Errors.OK tf.
Proof.
  intros f (envc & PARAMS & WTB) BODY NOREP.
  destruct (reserve_labels_ok (fn_body f) (PTree.empty node) init_state)
    as (ngoto & s1 & i1 & RL).
  destruct (add_vars_ok (CminorSel.fn_params f) init_mapping s1)
    as (rparams & map1 & s2 & i2 & AV1).
  destruct (add_vars_ok (CminorSel.fn_vars f) map1 s2)
    as (rvars & map2 & s3 & i3 & AV2).
  destruct (new_reg_ok s3) as (rret & s4 & i4 & NR).
  destruct (add_instr_ok (Ireturn (ret_reg (CminorSel.fn_sig f) rret)) s4)
    as (nret & s5 & i5 & AI).
  destruct (reserve_labels_spec _ _ _ _ _ _ RL) as (C1 & _ & O1 & N1 & J1).
  destruct (add_vars_shape _ _ _ _ _ _ _ AV1) as (_ & _ & _ & IN1 & _ & [SC2 SN2] & LET1).
  destruct (add_vars_shape _ _ _ _ _ _ _ AV2) as (_ & _ & _ & IN2 & NOTIN2 & [SC3 SN3] & LET2).
  destruct (new_reg_inv _ _ _ _ NR) as (_ & _ & SN4 & SC4).
  destruct (add_instr_inv _ _ _ _ _ AI) as (_ & SN5 & _ & SC5).
  assert (DOM: forall lbl, In lbl (labels_of (fn_body f)) -> ngoto!lbl <> None).
  { intros lbl IN. destruct (N1 lbl IN) as (n & G & _). congruence. }
  assert (INJ: forall lbl1 lbl2 n,
               ngoto!lbl1 = Some n -> ngoto!lbl2 = Some n -> lbl1 = lbl2).
  { intros lbl1 lbl2 n G1 G2.
    assert (IN: forall lbl, ngoto!lbl = Some n -> In lbl (labels_of (fn_body f))).
    { intros lbl G. destruct (in_dec peq lbl (labels_of (fn_body f))) as [I | I]; auto.
      rewrite (O1 lbl I), PTree.gempty in G. discriminate. }
    eapply J1; eauto. }
  assert (M: map_ok f map2 nil).
  { split.
    - intros id B. destruct (in_dec peq id (CminorSel.fn_vars f)) as [V | V].
      + destruct (IN2 id V) as (r & E & _). congruence.
      + rewrite (NOTIN2 id V). destruct B as [B | B]; [| contradiction].
        destruct (IN1 id B) as (r & E & _). congruence.
    - rewrite LET2, LET1. reflexivity. }
  assert (PEND: forall lbl, In lbl (labels_of (fn_body f)) -> pending ngoto s5 lbl).
  { intros lbl IN. destruct (N1 lbl IN) as (n & G & LE & LT).
    exists n. split; auto.
    assert (LT4: Plt n (st_nextnode s4)) by (rewrite SN4, SN3, SN2; auto).
    split. rewrite SN5. extlia.
    rewrite SC5, PTree.gso by (apply Plt_ne; auto).
    rewrite SC4, SC3, SC2, C1. apply PTree.gempty. }
  assert (RRET: sig_res (CminorSel.fn_sig f) <> Xvoid ->
                exists r, ret_reg (CminorSel.fn_sig f) rret = Some r).
  { intros. unfold ret_reg. destruct (xtype_eq (sig_res (CminorSel.fn_sig f)) Xvoid).
    contradiction. eauto. }
  destruct (transl_stmt_succeeds f envc ngoto DOM INJ (fn_body f) map2 nret nil nret
              (ret_reg (CminorSel.fn_sig f) rret) s5 WTB BODY M RRET NOREP PEND)
    as (nentry & s6 & i6 & TS & _ & _).
  assert (TF: exists i, transl_fun f init_state = OK (nentry, rparams) s6 i).
  { unfold transl_fun, bind2.
    eapply bind_ok. eexact RL.
    eapply bind_ok. eexact AV1. simpl.
    eapply bind_ok. eexact AV2. simpl.
    eapply bind_ok. eexact NR.
    eapply bind_ok. eexact AI.
    eapply bind_ok. eexact TS.
    exists (state_incr_refl s6). reflexivity. }
  destruct TF as [i TF].
  unfold RTLgen.transl_function. rewrite TF. eauto.
Qed.
