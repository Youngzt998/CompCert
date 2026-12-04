(** Completeness of the pass [SimplExpr]: the temporaries of the
  translation of a function.

  [SimplExpr.transl_function] translates the body of a function from
  the generator [initial_generator tt], tests with [temps_fresh] that
  no parameter and no local variable is among the temporaries of this
  translation, and translates the body again from the generator that
  starts at [first_temp f] when the test fails.  This file proves:

  - a computation of the monad that succeeds reaches its final
    generator by calls of [gensym] ([gen_steps]), so the trail of
    declarations only grows, and the temporaries declared from a
    generator without trail are the identifiers between the two
    generators, pairwise distinct;
  - the success of the translation of a statement does not depend on
    the generator it starts from ([transl_stmt_outcome]), hence
    [transl_function] succeeds as soon as the translation of the body
    succeeds from one generator ([transl_function_succeeds]);
  - in both branches of [transl_function], the result is built from a
    translation of the body that starts from a generator without trail
    ([transl_function_inv]), and its temporaries are disjoint from its
    parameters and from its local variables
    ([transl_function_temps_disjoint]). *)

Require Import Coqlib Maps Integers Floats Values AST Memory Errors.
Require Import Ctypes Cop Csyntax Clight.
Require Import SimplExpr SimplExprspec SimplLocalscomplete.

(** * [first_temp f] is above every parameter and local variable *)

Definition raise_above := fun (n: ident) (v: ident * type) => Pos.max n (Pos.succ (fst v)).

Lemma fold_raise_above_ge:
  forall l n, Ple n (fold_left raise_above l n).
Proof.
  induction l; simpl; intros.
  apply Ple_refl.
  apply Ple_trans with (raise_above n a). unfold raise_above; apply Pos.le_max_l. apply IHl.
Qed.

Lemma fold_raise_above_elt:
  forall l n v, In v l -> Plt (fst v) (fold_left raise_above l n).
Proof.
  induction l; simpl; intros.
  contradiction.
  destruct H. subst a.
  apply Plt_Ple_trans with (raise_above n v). unfold raise_above.
  apply Pos.lt_le_trans with (Pos.succ (fst v)). apply Plt_succ. apply Pos.le_max_r.
  apply fold_raise_above_ge.
  apply IHl; auto.
Qed.

Lemma first_temp_above:
  forall f x,
  In x (var_names (f.(Csyntax.fn_params) ++ f.(Csyntax.fn_vars))) ->
  Plt x (first_temp f).
Proof.
  unfold first_temp, var_names; intros.
  exploit list_in_map_inv; eauto. intros [v [A B]]. subst x.
  apply fold_raise_above_elt; auto.
Qed.

Lemma first_temp_ge_first_unused:
  forall f, Ple (first_unused_ident tt) (first_temp f).
Proof.
  intros. unfold first_temp. apply fold_raise_above_ge.
Qed.

(** * The temporaries generated between two generators *)

(** [gen_steps g g']: the generator [g'] is reached from [g] by calls
  of [gensym]. *)

Inductive gen_steps (g: generator) : generator -> Prop :=
  | gen_steps_refl:
      gen_steps g g
  | gen_steps_gensym: forall g' ty,
      gen_steps g g' ->
      gen_steps g (mkgenerator (Pos.succ (gen_next g')) ((gen_next g', ty) :: gen_trail g')).

Lemma gen_steps_trans:
  forall g1 g2 g3, gen_steps g1 g2 -> gen_steps g2 g3 -> gen_steps g1 g3.
Proof.
  induction 2. auto. apply gen_steps_gensym; auto.
Qed.

Lemma gen_steps_le:
  forall g g', gen_steps g g' -> Ple (gen_next g) (gen_next g').
Proof.
  induction 1; simpl. apply Ple_refl. eapply Ple_trans. eauto. apply Ple_succ.
Qed.

(** Every declaration that [g'] adds to the trail of [g] is in the
  interval from [gen_next g], included, to [gen_next g'], excluded. *)

Lemma gen_steps_trail_within:
  forall g g', gen_steps g g' ->
  forall id ty, In (id, ty) (gen_trail g') -> In (id, ty) (gen_trail g) \/ within id g g'.
Proof.
  induction 1; simpl; intros id ty0 IN.
- auto.
- destruct IN as [E | IN].
  + inv E. right; split; simpl. eapply gen_steps_le; eauto. apply Plt_succ.
  + destruct (IHgen_steps _ _ IN) as [A | [A B]]; auto.
    right; split; simpl; auto. eapply Plt_trans; eauto. apply Plt_succ.
Qed.

(** Conversely, every identifier of this interval is declared in the
  trail of [g']. *)

Lemma gen_steps_within_trail:
  forall g g', gen_steps g g' ->
  forall id, within id g g' -> In id (var_names (gen_trail g')).
Proof.
  unfold var_names; induction 1; simpl; intros id [A B].
- elim (Plt_strict id). eapply Plt_Ple_trans; eauto.
- simpl in B. destruct (Plt_succ_inv _ _ B) as [C | C].
  + right. apply IHgen_steps. split; auto.
  + left; auto.
Qed.

Lemma gen_steps_trail_incl:
  forall g g', gen_steps g g' -> incl (gen_trail g) (gen_trail g').
Proof.
  induction 1; simpl. apply incl_refl. apply incl_tl; auto.
Qed.

(** The number of declarations that [g'] adds to the trail of [g] is
  the length of the interval. *)

Lemma gen_steps_count:
  forall g g', gen_steps g g' ->
  Zpos (gen_next g') + Z.of_nat (length (gen_trail g)) =
  Zpos (gen_next g) + Z.of_nat (length (gen_trail g')).
Proof.
  induction 1; simpl gen_next; simpl gen_trail.
- auto.
- rewrite Pos2Z.inj_succ. simpl length. rewrite Nat2Z.inj_succ. lia.
Qed.

(** [trail_wf g]: the identifiers that the generator [g] has declared
  are below its next identifier and pairwise distinct.  Calls of
  [gensym] keep this property, and a generator without trail has it. *)

Definition trail_wf (g: generator) : Prop :=
  (forall id, In id (var_names (gen_trail g)) -> Plt id (gen_next g))
  /\ list_norepet (var_names (gen_trail g)).

Lemma trail_wf_nil:
  forall g, gen_trail g = nil -> trail_wf g.
Proof.
  intros g NIL. unfold trail_wf. rewrite NIL. split.
  intros id IN; contradiction.
  constructor.
Qed.

Lemma gen_steps_trail_wf:
  forall g g', gen_steps g g' -> trail_wf g -> trail_wf g'.
Proof.
  induction 1; intros WF.
- auto.
- destruct (IHgen_steps WF) as [A B]. split; simpl.
  + intros id [E | IN].
    * subst id. apply Plt_succ.
    * apply Plt_trans_succ. auto.
  + constructor; auto. intro IN. apply A in IN. exact (Plt_strict _ IN).
Qed.

(** Every computation of the monad that succeeds reaches its final
  generator by calls of [gensym]. *)

Section STEPS.

Variable ce: composite_env.

Definition steps {A: Type} (m: mon A) : Prop :=
  forall g a g' I, m g = Res a g' I -> gen_steps g g'.

Lemma ret_steps: forall (A: Type) (x: A), steps (ret x).
Proof.
  unfold steps, ret; intros. inv H. apply gen_steps_refl.
Qed.

Lemma error_steps: forall (A: Type) msg, steps (@error A msg).
Proof.
  unfold steps, error; intros. discriminate.
Qed.

Lemma gensym_steps: forall ty, steps (gensym ty).
Proof.
  unfold steps, gensym; intros. inv H. apply gen_steps_gensym. apply gen_steps_refl.
Qed.

Lemma bind_steps: forall (A B: Type) (m: mon A) (f: A -> mon B),
  steps m -> (forall x, steps (f x)) -> steps (bind m f).
Proof.
  unfold steps at 3; unfold bind; intros A B m f Hm Hf g a g' I E.
  destruct (m g) as [msg | a1 g1 I1] eqn:M; try discriminate.
  destruct (f a1 g1) as [msg | b g2 I2] eqn:F; try discriminate.
  inv E. apply gen_steps_trans with g1. exact (Hm _ _ _ _ M). exact (Hf _ _ _ _ _ F).
Qed.

Lemma bind2_steps: forall (A B C: Type) (m: mon (A * B)) (f: A -> B -> mon C),
  steps m -> (forall x y, steps (f x y)) -> steps (bind2 m f).
Proof.
  intros; unfold bind2; apply bind_steps; auto.
Qed.

Lemma is_bitfield_access_aux_steps: forall fn id fld, steps (is_bitfield_access_aux ce fn id fld).
Proof.
  unfold is_bitfield_access_aux; intros. destruct (ce!id).
  destruct (fn ce fld (co_members c)) as [[? ?] | ?]. apply ret_steps. apply error_steps.
  apply error_steps.
Qed.

Lemma is_bitfield_access_steps: forall l, steps (is_bitfield_access ce l).
Proof.
  unfold is_bitfield_access; intros. destruct l; try apply ret_steps.
  destruct (typeof l); try apply error_steps; apply is_bitfield_access_aux_steps.
Qed.

Lemma transl_valof_steps: forall ty l, steps (transl_valof ce ty l).
Proof.
  unfold transl_valof; intros. destruct (type_is_volatile ty).
  apply bind_steps. apply gensym_steps. intros; apply bind_steps. apply is_bitfield_access_steps. intros; apply ret_steps.
  apply ret_steps.
Qed.

Lemma temp_for_sd_steps: forall ty sd, steps (temp_for_sd ty sd).
Proof.
  unfold temp_for_sd; intros. destruct (type_eq ty (sd_head_type sd)). apply ret_steps. apply gensym_steps.
Qed.

Local Opaque bind bind2 ret error gensym is_bitfield_access transl_valof temp_for_sd makeseq makeif finish do_set.

Ltac steps_expr_step :=
  first [ apply bind_steps | apply bind2_steps | apply ret_steps | apply error_steps
        | apply gensym_steps | apply is_bitfield_access_steps | apply transl_valof_steps
        | apply temp_for_sd_steps | solve [auto] ].

Ltac steps_expr := repeat (simpl; steps_expr_step; intros).

Lemma transl_expr_steps:
  (forall r dst, steps (transl_expr ce dst r))
  /\ (forall rl, steps (transl_exprlist ce rl)).
Proof.
  apply expr_exprlist_ind; simpl; intros; try (destruct dst); try (destruct v); steps_expr.
Qed.

Lemma transl_expression_steps: forall r, steps (transl_expression ce r).
Proof.
  intros; unfold transl_expression. apply bind2_steps. apply (proj1 transl_expr_steps). intros; apply ret_steps.
Qed.

Lemma transl_expr_stmt_steps: forall r, steps (transl_expr_stmt ce r).
Proof.
  intros; unfold transl_expr_stmt. apply bind2_steps. apply (proj1 transl_expr_steps). intros; apply ret_steps.
Qed.

Lemma transl_if_steps: forall r s1 s2, steps (transl_if ce r s1 s2).
Proof.
  intros; unfold transl_if. apply bind2_steps. apply (proj1 transl_expr_steps). intros; apply ret_steps.
Qed.

Local Opaque transl_expression transl_expr_stmt transl_if.

Ltac steps_stmt_step :=
  first [ apply bind_steps | apply bind2_steps | apply ret_steps | apply error_steps
        | apply transl_expression_steps | apply transl_expr_stmt_steps | apply transl_if_steps
        | solve [auto]
        | match goal with |- steps (if ?b then _ else _) => destruct b end ].

Ltac steps_stmt := repeat (simpl; steps_stmt_step; intros).

Lemma transl_stmt_steps: forall s, steps (transl_stmt ce s)
with transl_lblstmt_steps: forall ls, steps (transl_lblstmt ce ls).
Proof.
  clear transl_stmt_steps.
  induction s; simpl; intros; try (destruct o); steps_stmt.
  clear transl_lblstmt_steps.
  induction ls; simpl; intros; steps_stmt.
Qed.

(** A translation of a statement from a generator without trail: the
  temporaries it declares are the identifiers of the interval between
  the two generators, and their number is the length of the interval. *)

Lemma transl_stmt_temps:
  forall s g ts g' I,
  transl_stmt ce s g = Res ts g' I ->
  gen_trail g = nil ->
  forall id, In id (var_names (gen_trail g')) <-> within id g g'.
Proof.
  intros s g ts g' I T NIL id.
  assert (ST: gen_steps g g') by (eapply transl_stmt_steps; eauto).
  split; intros IN.
- unfold var_names in IN. apply list_in_map_inv in IN. destruct IN as [[id' ty] [E IN]].
  simpl in E; subst id'.
  destruct (gen_steps_trail_within _ _ ST _ _ IN) as [A | A]; auto.
  rewrite NIL in A; contradiction.
- eapply gen_steps_within_trail; eauto.
Qed.

Lemma transl_stmt_temps_count:
  forall s g ts g' I,
  transl_stmt ce s g = Res ts g' I ->
  gen_trail g = nil ->
  Zpos (gen_next g') = Zpos (gen_next g) + Z.of_nat (length (gen_trail g')).
Proof.
  intros s g ts g' I T NIL.
  assert (ST: gen_steps g g') by (eapply transl_stmt_steps; eauto).
  apply gen_steps_count in ST. rewrite NIL in ST.
  change (Z.of_nat (length (@nil (ident * type)))) with 0 in ST. lia.
Qed.

End STEPS.

(** * The test *)

Lemma temps_fresh_charact:
  forall g g' l,
  temps_fresh g g' l = true <-> (forall id, In id (var_names l) -> ~ within id g g').
Proof.
  intros. unfold temps_fresh. rewrite forallb_forall. unfold var_names, within. split.
- intros H id IN [A B]. apply list_in_map_inv in IN. destruct IN as [v [E IN]]. subst id.
  apply H in IN. apply orb_true_iff in IN. destruct IN as [C | C].
  + apply Pos.ltb_lt in C. apply (Plt_strict (fst v)).
    apply Plt_Ple_trans with (gen_next g); auto.
  + apply Pos.leb_le in C. apply (Plt_strict (fst v)).
    apply Plt_Ple_trans with (gen_next g'); auto.
- intros H v IN. apply orb_true_iff.
  destruct (plt (fst v) (gen_next g)) as [C | C].
  + left. apply Pos.ltb_lt. exact C.
  + right. apply Pos.leb_le. destruct (plt (fst v) (gen_next g')) as [D | D].
    * elim (H (fst v)). apply in_map; auto. split; auto. apply Pos.le_nlt; exact C.
    * apply Pos.le_nlt; exact D.
Qed.

(** * The success of a translation does not depend on the generator *)

(** Two results are similar if both are errors with the same message,
  or both are successes whose values are related by [R]. *)

Definition res_sim {A: Type} (R: A -> A -> Prop) {g1 g2: generator}
                   (r1: result A g1) (r2: result A g2) : Prop :=
  match r1, r2 with
  | Err msg1, Err msg2 => msg1 = msg2
  | Res a1 _ _, Res a2 _ _ => R a1 a2
  | _, _ => False
  end.

(** Two computations are similar if their results are similar from any
  two generators. *)

Definition sim {A: Type} (R: A -> A -> Prop) (m1 m2: mon A) : Prop :=
  forall g1 g2, res_sim R (m1 g1) (m2 g2).

(** [erase a] replaces the name of every temporary of the expression
  [a] by one name.  The translations of an expression from two
  generators differ in the names of temporaries alone, and the tests
  of the translation do not read these names. *)

Fixpoint erase (a: expr) : expr :=
  match a with
  | Etempvar _ ty => Etempvar xH ty
  | Ederef a1 ty => Ederef (erase a1) ty
  | Eaddrof a1 ty => Eaddrof (erase a1) ty
  | Eunop op a1 ty => Eunop op (erase a1) ty
  | Ebinop op a1 a2 ty => Ebinop op (erase a1) (erase a2) ty
  | Ecast a1 ty => Ecast (erase a1) ty
  | Efield a1 f ty => Efield (erase a1) f ty
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _
  | Evar _ _ | Esizeof _ _ | Ealignof _ _ => a
  end.

Definition expr_sim (x y: list statement * expr) : Prop :=
  erase (snd x) = erase (snd y).

Definition dst_sim (dst1 dst2: destination) : Prop :=
  match dst1, dst2 with
  | For_val, For_val => True
  | For_effects, For_effects => True
  | For_set sd1, For_set sd2 => sd_head_type sd1 = sd_head_type sd2
  | _, _ => False
  end.

Lemma typeof_erase: forall a, typeof (erase a) = typeof a.
Proof.
  destruct a; reflexivity.
Qed.

Lemma erase_Ederef': forall a ty, erase (Ederef' a ty) = Ederef' (erase a) ty.
Proof.
  intros. unfold Ederef'. destruct a; try reflexivity.
  simpl. rewrite typeof_erase. destruct (type_eq ty (typeof a)); reflexivity.
Qed.

Lemma erase_Eaddrof': forall a ty, erase (Eaddrof' a ty) = Eaddrof' (erase a) ty.
Proof.
  intros. unfold Eaddrof'. destruct a; try reflexivity.
  simpl. rewrite typeof_erase. destruct (type_eq ty (typeof a)); reflexivity.
Qed.

Lemma erase_make_assign_value:
  forall bf a, erase (make_assign_value bf a) = make_assign_value bf (erase a).
Proof.
  intros. destruct bf; simpl. auto.
  unfold make_normalize. rewrite typeof_erase.
  destruct (intsize_eq sz IBool || signedness_eq sg Unsigned); reflexivity.
Qed.

Lemma snd_finish: forall dst sl a, snd (finish dst sl a) = a.
Proof.
  destruct dst; reflexivity.
Qed.

Section SIM.

Variable ce: composite_env.

Lemma ret_sim: forall (A: Type) (R: A -> A -> Prop) x1 x2,
  R x1 x2 -> sim R (ret x1) (ret x2).
Proof.
  unfold sim, res_sim, ret; intros. auto.
Qed.

Lemma error_sim: forall (A: Type) (R: A -> A -> Prop) msg,
  sim R (error msg) (error msg).
Proof.
  unfold sim, res_sim, error; intros. auto.
Qed.

Lemma gensym_sim: forall ty, sim (fun _ _ => True) (gensym ty) (gensym ty).
Proof.
  unfold sim, res_sim, gensym; intros. auto.
Qed.

Lemma bind_sim:
  forall (A B: Type) (R: A -> A -> Prop) (Q: B -> B -> Prop) (m1 m2: mon A) (f1 f2: A -> mon B),
  sim R m1 m2 ->
  (forall x1 x2, R x1 x2 -> sim Q (f1 x1) (f2 x2)) ->
  sim Q (bind m1 f1) (bind m2 f2).
Proof.
  intros until f2; intros Hm Hf g1 g2. unfold bind.
  generalize (Hm g1 g2). unfold res_sim.
  destruct (m1 g1) as [msg1 | a1 g1' I1]; destruct (m2 g2) as [msg2 | a2 g2' I2];
  try contradiction; auto.
  intros HR. generalize (Hf a1 a2 HR g1' g2'). unfold res_sim.
  destruct (f1 a1 g1') as [msg1 | b1 g1'' I1']; destruct (f2 a2 g2') as [msg2 | b2 g2'' I2'];
  try contradiction; auto.
Qed.

Lemma bind2_sim:
  forall (A B C: Type) (R: A * B -> A * B -> Prop) (Q: C -> C -> Prop)
         (m1 m2: mon (A * B)) (f1 f2: A -> B -> mon C),
  sim R m1 m2 ->
  (forall x1 y1 x2 y2, R (x1, y1) (x2, y2) -> sim Q (f1 x1 y1) (f2 x2 y2)) ->
  sim Q (bind2 m1 f1) (bind2 m2 f2).
Proof.
  intros. unfold bind2. eapply bind_sim; eauto.
  intros [x1 y1] [x2 y2] HR. simpl. auto.
Qed.

Lemma is_bitfield_access_erase:
  forall l, is_bitfield_access ce (erase l) = is_bitfield_access ce l.
Proof.
  destruct l; try reflexivity. simpl. rewrite typeof_erase. reflexivity.
Qed.

Lemma is_bitfield_access_sim: forall l1 l2,
  erase l1 = erase l2 ->
  sim eq (is_bitfield_access ce l1) (is_bitfield_access ce l2).
Proof.
  intros. rewrite <- (is_bitfield_access_erase l1), <- (is_bitfield_access_erase l2), H.
  generalize (erase l2); intros l g1 g2.
  unfold is_bitfield_access. destruct l; try (unfold res_sim, ret; auto; fail).
  assert (AUX: forall fn id,
            res_sim eq (is_bitfield_access_aux ce fn id i g1) (is_bitfield_access_aux ce fn id i g2)).
  { intros. unfold is_bitfield_access_aux. destruct (ce!id).
    destruct (fn ce i (co_members c)) as [[ofs bf] | ?]; unfold res_sim, ret, error; auto.
    unfold res_sim, error; auto. }
  destruct (typeof l); try (unfold res_sim, error; auto; fail); apply AUX.
Qed.

Lemma transl_valof_sim: forall ty a1 a2,
  erase a1 = erase a2 ->
  sim expr_sim (transl_valof ce ty a1) (transl_valof ce ty a2).
Proof.
  intros. unfold transl_valof. destruct (type_is_volatile ty).
- eapply bind_sim. apply gensym_sim. intros t1 t2 _.
  eapply bind_sim. apply is_bitfield_access_sim; auto. intros bf1 bf2 E.
  apply ret_sim. red; reflexivity.
- apply ret_sim. exact H.
Qed.

Lemma temp_for_sd_sim: forall ty sd1 sd2,
  sd_head_type sd1 = sd_head_type sd2 ->
  sim (fun _ _ => True) (temp_for_sd ty sd1) (temp_for_sd ty sd2).
Proof.
  intros. unfold temp_for_sd. rewrite H. destruct (type_eq ty (sd_head_type sd2)).
  apply ret_sim; auto. apply gensym_sim.
Qed.

Local Opaque bind bind2 ret error gensym is_bitfield_access transl_valof temp_for_sd
             makeseq makeif finish do_set Ederef' Eaddrof' make_assign_value
             make_assign make_set transl_incrdecr.

Ltac sim_hyps :=
  repeat match goal with
  | H: expr_sim (_, _) (_, _) |- _ => red in H; simpl in H
  | H: dst_sim _ _ |- _ => progress (simpl in H)
  | H: False |- _ => contradiction
  | H: ?x = ?y |- _ => is_var x; is_var y; subst x
  end.

Ltac sim_leaf :=
  apply ret_sim;
  first [ exact I
        | red; rewrite ?snd_finish; simpl;
          rewrite ?erase_Ederef', ?erase_Eaddrof', ?erase_make_assign_value; simpl;
          congruence ].

Ltac sim_prem :=
  first [ apply gensym_sim
        | apply is_bitfield_access_sim; assumption
        | apply transl_valof_sim; assumption
        | apply temp_for_sd_sim; assumption
        | match goal with
          | H: forall dst1 dst2, dst_sim dst1 dst2 -> sim _ (transl_expr _ dst1 ?r) (transl_expr _ dst2 ?r)
            |- sim _ (transl_expr _ _ ?r) (transl_expr _ _ ?r) =>
              apply H; simpl; auto
          end
        | eassumption ].

Ltac sim_step :=
  match goal with
  | |- sim _ (bind2 _ _) (bind2 _ _) => eapply bind2_sim; [ sim_prem | intros; sim_hyps ]
  | |- sim _ (bind _ _) (bind _ _) => eapply bind_sim; [ sim_prem | intros; sim_hyps ]
  | |- sim _ (ret _) (ret _) => sim_leaf
  | |- sim _ (error _) (error _) => apply error_sim
  | |- sim _ (transl_expr _ _ _) (transl_expr _ _ _) => sim_prem
  | |- sim _ (match ?d1 with For_val => _ | For_effects => _ | For_set _ => _ end)
             (match ?d2 with For_val => _ | For_effects => _ | For_set _ => _ end) =>
      destruct d1; destruct d2; sim_hyps
  end.

Lemma transl_expr_sim:
  (forall r dst1 dst2, dst_sim dst1 dst2 ->
     sim expr_sim (transl_expr ce dst1 r) (transl_expr ce dst2 r))
  /\ (forall rl, sim (fun _ _ => True) (transl_exprlist ce rl) (transl_exprlist ce rl)).
Proof.
  apply expr_exprlist_ind; simpl; intros;
  try (match goal with v: val |- _ => destruct v end);
  repeat sim_step.
Qed.

Lemma transl_expression_sim:
  forall r, sim (fun _ _ => True) (transl_expression ce r) (transl_expression ce r).
Proof.
  intros; unfold transl_expression. eapply bind2_sim.
  apply (proj1 transl_expr_sim); exact I. intros; apply ret_sim; exact I.
Qed.

Lemma transl_expr_stmt_sim:
  forall r, sim (fun _ _ => True) (transl_expr_stmt ce r) (transl_expr_stmt ce r).
Proof.
  intros; unfold transl_expr_stmt. eapply bind2_sim.
  apply (proj1 transl_expr_sim); exact I. intros; apply ret_sim; exact I.
Qed.

Lemma transl_if_sim:
  forall r s1 s2, sim (fun _ _ => True) (transl_if ce r s1 s2) (transl_if ce r s1 s2).
Proof.
  intros; unfold transl_if. eapply bind2_sim.
  apply (proj1 transl_expr_sim); exact I. intros; apply ret_sim; exact I.
Qed.

Local Opaque transl_expression transl_expr_stmt transl_if.

Ltac sim_stmt_step :=
  match goal with
  | |- sim _ (bind2 _ _) (bind2 _ _) =>
      eapply bind2_sim; [ first [ apply transl_expression_sim | eassumption ] | intros ]
  | |- sim _ (bind _ _) (bind _ _) =>
      eapply bind_sim; [ first [ apply transl_if_sim | eauto ] | intros ]
  | |- sim _ (ret _) (ret _) => apply ret_sim; exact I
  | |- sim _ (transl_expr_stmt _ _) (transl_expr_stmt _ _) => apply transl_expr_stmt_sim
  | |- sim _ (if ?b then _ else _) (if ?b then _ else _) => destruct b
  end.

Lemma transl_stmt_sim:
  forall s, sim (fun _ _ => True) (transl_stmt ce s) (transl_stmt ce s)
with transl_lblstmt_sim:
  forall ls, sim (fun _ _ => True) (transl_lblstmt ce ls) (transl_lblstmt ce ls).
Proof.
  clear transl_stmt_sim.
  induction s; simpl; intros; try (destruct o); repeat sim_stmt_step.
  clear transl_lblstmt_sim.
  induction ls; simpl; intros; repeat sim_stmt_step.
Qed.

(** From any two generators, the translation of a statement fails
  with the same message or succeeds on both sides. *)

Theorem transl_stmt_outcome:
  forall s g1 g2,
  match transl_stmt ce s g1, transl_stmt ce s g2 with
  | Err msg1, Err msg2 => msg1 = msg2
  | Res _ _ _, Res _ _ _ => True
  | _, _ => False
  end.
Proof.
  intros. exact (transl_stmt_sim s g1 g2).
Qed.

Corollary transl_stmt_error:
  forall s g1 g2 msg,
  transl_stmt ce s g1 = Err msg -> transl_stmt ce s g2 = Err msg.
Proof.
  intros. generalize (transl_stmt_outcome s g1 g2). rewrite H.
  destruct (transl_stmt ce s g2); intros; [congruence | contradiction].
Qed.

Corollary transl_stmt_success:
  forall s g1 g2 ts g1' I1,
  transl_stmt ce s g1 = Res ts g1' I1 ->
  exists ts' g2' I2, transl_stmt ce s g2 = Res ts' g2' I2.
Proof.
  intros. generalize (transl_stmt_outcome s g1 g2). rewrite H.
  destruct (transl_stmt ce s g2) as [msg | ts' g2' I2]; intros; [contradiction | eauto].
Qed.

End SIM.

Section TEMPS.

Variable ce: composite_env.

(** * The branches of [transl_function] *)

(** The function that [transl_function] builds from a translation
  [tbody] of the body with the final generator [g]. *)

Definition function_of (f: Csyntax.function) (tbody: statement) (g: generator) : function :=
  mkfunction
    f.(Csyntax.fn_return)
    f.(Csyntax.fn_callconv)
    f.(Csyntax.fn_params)
    f.(Csyntax.fn_vars)
    g.(gen_trail)
    tbody.

(** The three outcomes of [transl_function]: the translation from
  [initial_generator tt] fails; it succeeds and passes the test; it
  succeeds, fails the test, and the translation from [first_temp f]
  succeeds.  There is no fourth outcome: the second translation
  succeeds because the first one did ([transl_stmt_success]). *)

Inductive transl_function_cases (f: Csyntax.function) : res function -> Prop :=
  | transl_function_error: forall msg,
      transl_stmt ce (Csyntax.fn_body f) (initial_generator tt) = Err msg ->
      transl_function_cases f (Error msg)
  | transl_function_first: forall tbody g i,
      transl_stmt ce (Csyntax.fn_body f) (initial_generator tt) = Res tbody g i ->
      temps_fresh (initial_generator tt) g (Csyntax.fn_params f ++ Csyntax.fn_vars f) = true ->
      transl_function_cases f (OK (function_of f tbody g))
  | transl_function_second: forall tbody g i tbody' g' i',
      transl_stmt ce (Csyntax.fn_body f) (initial_generator tt) = Res tbody g i ->
      temps_fresh (initial_generator tt) g (Csyntax.fn_params f ++ Csyntax.fn_vars f) = false ->
      transl_stmt ce (Csyntax.fn_body f) (mkgenerator (first_temp f) nil) = Res tbody' g' i' ->
      transl_function_cases f (OK (function_of f tbody' g')).

Theorem transl_function_charact:
  forall f, transl_function_cases f (transl_function ce f).
Proof.
  intros. unfold transl_function. cbv zeta.
  destruct (transl_stmt ce (Csyntax.fn_body f) (initial_generator tt)) as [msg | tbody g i] eqn:T.
- apply transl_function_error; auto.
- destruct (temps_fresh (initial_generator tt) g (Csyntax.fn_params f ++ Csyntax.fn_vars f)) eqn:FR.
  + eapply transl_function_first; eauto.
  + destruct (transl_stmt_success ce _ _ (mkgenerator (first_temp f) nil) _ _ _ T)
      as (tbody' & g' & i' & T').
    rewrite T'. eapply transl_function_second; eauto.
Qed.

(** In both branches, the result is built from a translation of the
  body that starts from a generator without trail. *)

Lemma transl_function_inv:
  forall f tf,
  transl_function ce f = OK tf ->
  exists g tbody g' i,
     transl_stmt ce (Csyntax.fn_body f) g = Res tbody g' i
  /\ gen_trail g = nil
  /\ tf = function_of f tbody g'.
Proof.
  intros f tf TF. generalize (transl_function_charact f). rewrite TF. intros C; inv C.
- exists (initial_generator tt), tbody, g, i; auto.
- exists (mkgenerator (first_temp f) nil), tbody', g', i'; auto.
Qed.

(** The result has the return type, the calling convention, the
  parameters and the local variables of the function. *)

Lemma transl_function_fields:
  forall f tf,
  transl_function ce f = OK tf ->
     fn_return tf = Csyntax.fn_return f
  /\ fn_callconv tf = Csyntax.fn_callconv f
  /\ fn_params tf = Csyntax.fn_params f
  /\ fn_vars tf = Csyntax.fn_vars f.
Proof.
  intros f tf TF.
  destruct (transl_function_inv f tf TF) as (g & tbody & g' & i & T & NIL & E).
  subst tf; simpl; auto.
Qed.

(** The temporaries of the result are pairwise distinct. *)

Theorem transl_function_temps_norepet:
  forall f tf,
  transl_function ce f = OK tf -> list_norepet (var_names tf.(fn_temps)).
Proof.
  intros f tf TF.
  destruct (transl_function_inv f tf TF) as (g & tbody & g' & i & T & NIL & E).
  subst tf; simpl.
  eapply gen_steps_trail_wf. eapply transl_stmt_steps; eauto. apply trail_wf_nil; auto.
Qed.

(** * The temporaries are disjoint from the parameters and local variables *)

(** First branch: the test passed. *)

Lemma first_branch_temps_disjoint:
  forall f tbody g i,
  transl_stmt ce (Csyntax.fn_body f) (initial_generator tt) = Res tbody g i ->
  temps_fresh (initial_generator tt) g (Csyntax.fn_params f ++ Csyntax.fn_vars f) = true ->
  list_disjoint (var_names (Csyntax.fn_params f ++ Csyntax.fn_vars f)) (var_names (gen_trail g)).
Proof.
  intros f tbody g i T FR x y INL INT EQ. subst y.
  rewrite temps_fresh_charact in FR. apply (FR x INL).
  eapply transl_stmt_temps; eauto.
Qed.

(** Second branch: the temporaries are at or above [first_temp f]. *)

Lemma second_branch_temps_above:
  forall f tbody g i,
  transl_stmt ce (Csyntax.fn_body f) (mkgenerator (first_temp f) nil) = Res tbody g i ->
  forall id, In id (var_names (gen_trail g)) -> Ple (first_temp f) id.
Proof.
  intros f tbody g i T id IN.
  eapply transl_stmt_temps in IN; eauto. destruct IN as [A B]. exact A.
Qed.

Lemma second_branch_temps_disjoint:
  forall f tbody g i,
  transl_stmt ce (Csyntax.fn_body f) (mkgenerator (first_temp f) nil) = Res tbody g i ->
  list_disjoint (var_names (Csyntax.fn_params f ++ Csyntax.fn_vars f)) (var_names (gen_trail g)).
Proof.
  intros f tbody g i T x y INL INT EQ. subst y.
  pose proof (first_temp_above f x INL) as LT.
  pose proof (second_branch_temps_above f tbody g i T x INT) as LE.
  eapply Plt_strict. eapply Plt_Ple_trans; eauto.
Qed.

(** Both branches. *)

Theorem transl_function_temps_disjoint:
  forall f tf, transl_function ce f = OK tf ->
  list_disjoint (var_names (tf.(fn_params) ++ tf.(fn_vars))) (var_names tf.(fn_temps)).
Proof.
  intros f tf TF. generalize (transl_function_charact f). rewrite TF. intros C; inv C.
- eapply first_branch_temps_disjoint; eauto.
- eapply second_branch_temps_disjoint; eauto.
Qed.

(** The three clauses of [SimplLocalscomplete.wf_function] on the temporaries. *)

Theorem transl_function_wf_params_temps_disjoint:
  forall f tf, transl_function ce f = OK tf ->
  list_disjoint (var_names tf.(fn_params)) (var_names tf.(fn_temps)).
Proof.
  intros f tf TF. pose proof (transl_function_temps_disjoint f tf TF) as D.
  intros x y INP INT. apply D; auto.
  unfold var_names in *. rewrite map_app. apply in_or_app. left; auto.
Qed.

Theorem transl_function_wf_vars_temps_disjoint:
  forall f tf, transl_function ce f = OK tf ->
  list_disjoint (var_names tf.(fn_vars)) (var_names tf.(fn_temps)).
Proof.
  intros f tf TF. pose proof (transl_function_temps_disjoint f tf TF) as D.
  intros x y INV INT. apply D; auto.
  unfold var_names in *. rewrite map_app. apply in_or_app. right; auto.
Qed.

(** [written_temps_fresh] follows once the completeness proof shows that
  every temporary that the body sets is declared in [fn_temps]. *)

Theorem transl_function_wf_written_temps_fresh:
  forall f tf, transl_function ce f = OK tf ->
  (forall id, In id (written_temps tf.(fn_body)) -> In id (var_names tf.(fn_temps))) ->
  written_temps_fresh tf.
Proof.
  intros f tf TF DECL. pose proof (transl_function_temps_disjoint f tf TF) as D.
  intros id WT INL. exact (D id id INL (DECL id WT) eq_refl).
Qed.

(** * The success of [transl_function] *)

(** The translation of the body from any generator decides the
  outcome: this is the form that a proof of success of the pass uses. *)

Theorem transl_function_succeeds:
  forall f g tbody g' i,
  transl_stmt ce (Csyntax.fn_body f) g = Res tbody g' i ->
  exists tf, transl_function ce f = OK tf.
Proof.
  intros f g tbody g' i T.
  destruct (transl_stmt_success ce _ _ (initial_generator tt) _ _ _ T) as (tbody0 & g0 & i0 & T0).
  generalize (transl_function_charact f). intros C; inv C; eauto.
  congruence.
Qed.

End TEMPS.
