(** Completeness of the pass [Allocation]: the locations of the
  arguments of a call in the two calling conventions of the target. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Import Spillalloc Allocation Allocproof.
Require Import Allocationcomplete_validation.
Require Import Allocationcomplete_equations Allocationcomplete_slots.
Require Import Allocationcomplete_argmoves.

(** [Allocationcomplete_argmoves] follows a set of equations through
  the moves of the arguments of a call under hypotheses on the
  locations of the arguments.  This file proves these hypotheses for
  the locations [loc_arguments sg] of a signature, in the calling
  convention that [Archi.win64] selects: the locations satisfy
  [arg_locs_ok], there is one location for each argument, and the
  slot of an argument that is passed on the stack has the type of
  the argument.  It then states the lemma
  [Allocationcomplete_argmoves.e_slots_call_args] for the locations
  of a signature. *)

Local Opaque list_nth_z.

(** * Locations given in the order of the arguments *)

(** The two conventions give the locations of the arguments from the
  first one to the last one.  An argument takes the register of a
  list [ints] or of a list [floats] at a position that later
  arguments do not take again, or an outgoing slot of two words above
  the slots of the earlier arguments.  [gen_locs ir fr ofs tys locs]
  describes locations [locs] given in this way to arguments of types
  [tys], from the positions [ir] and [fr] and the offset [ofs]. *)

Section GEN_LOCS.

Variables ints floats: list mreg.

Inductive gen_locs: Z -> Z -> Z -> list typ -> list (rpair loc) -> Prop :=
  | gen_locs_nil: forall ir fr ofs,
      gen_locs ir fr ofs nil nil
  | gen_locs_int: forall ir fr ofs ty tys r locs ir' fr',
      list_nth_z ints ir = Some r -> ir < ir' -> fr <= fr' ->
      gen_locs ir' fr' ofs tys locs ->
      gen_locs ir fr ofs (ty :: tys) (One (R r) :: locs)
  | gen_locs_float: forall ir fr ofs ty tys r locs ir' fr',
      list_nth_z floats fr = Some r -> ir <= ir' -> fr < fr' ->
      gen_locs ir' fr' ofs tys locs ->
      gen_locs ir fr ofs (ty :: tys) (One (R r) :: locs)
  | gen_locs_stack: forall ir fr ofs ty tys locs,
      gen_locs ir fr (ofs + 2) tys locs ->
      gen_locs ir fr ofs (ty :: tys) (One (S Outgoing ofs ty) :: locs).

Hypothesis ints_norepet: list_norepet ints.
Hypothesis floats_norepet: list_norepet floats.
Hypothesis ints_floats_disjoint: list_disjoint ints floats.
Hypothesis regs_ok: forall r, In r ints \/ In r floats -> arg_loc_ok (R r).

Remark list_nth_z_inj:
  forall (A: Type) (l: list A) i j x,
  list_norepet l -> list_nth_z l i = Some x -> list_nth_z l j = Some x -> i = j.
Proof.
  Local Transparent list_nth_z.
  induction l as [ | a l IH]; simpl; intros i j x NOREP H1 H2.
  - discriminate.
  - inv NOREP. destruct (zeq i 0); destruct (zeq j 0).
    + congruence.
    + inv H1. elim H3. eapply list_nth_z_in; eauto.
    + inv H2. elim H3. eapply list_nth_z_in; eauto.
    + assert (Z.pred i = Z.pred j) by (eapply IH; eauto). lia.
  Local Opaque list_nth_z.
Qed.

(** A register of the locations is at a position from [ir] on in
  [ints] or from [fr] on in [floats]. *)

Lemma gen_locs_reg:
  forall ir fr ofs tys locs,
  gen_locs ir fr ofs tys locs ->
  forall r, In (One (R r)) locs ->
     (exists i, ir <= i /\ list_nth_z ints i = Some r)
  \/ (exists j, fr <= j /\ list_nth_z floats j = Some r).
Proof.
  induction 1; intros r0 IN.
  - elim IN.
  - destruct IN as [E | IN].
    + inv E. left; exists ir; split; [lia | assumption].
    + destruct (IHgen_locs r0 IN) as [(i & A & B) | (j & A & B)].
      * left; exists i; split; [lia | exact B].
      * right; exists j; split; [lia | exact B].
  - destruct IN as [E | IN].
    + inv E. right; exists fr; split; [lia | assumption].
    + destruct (IHgen_locs r0 IN) as [(i & A & B) | (j & A & B)].
      * left; exists i; split; [lia | exact B].
      * right; exists j; split; [lia | exact B].
  - destruct IN as [E | IN].
    + discriminate.
    + exact (IHgen_locs r0 IN).
Qed.

(** A slot of the locations is an outgoing slot at an offset from
  [ofs] on. *)

Lemma gen_locs_slot:
  forall ir fr ofs tys locs,
  gen_locs ir fr ofs tys locs ->
  forall sl o ty, In (One (S sl o ty)) locs -> sl = Outgoing /\ ofs <= o.
Proof.
  induction 1; intros sl0 o0 ty0 IN.
  - elim IN.
  - destruct IN as [E | IN]; [discriminate | exact (IHgen_locs _ _ _ IN)].
  - destruct IN as [E | IN]; [discriminate | exact (IHgen_locs _ _ _ IN)].
  - destruct IN as [E | IN].
    + inv E. split; [reflexivity | lia].
    + destruct (IHgen_locs _ _ _ IN) as [A B]. split; [exact A | lia].
Qed.

(** The locations satisfy [arg_locs_ok]. *)

Lemma gen_locs_ok:
  forall ir fr ofs tys locs,
  gen_locs ir fr ofs tys locs -> arg_locs_ok locs.
Proof.
  induction 1.
  - constructor.
  - constructor; [ | | assumption].
    + apply regs_ok. left. eapply list_nth_z_in; eauto.
    + intros l' IN. destruct l' as [r' | sl o ty']; [ | exact I].
      unfold Loc.diff. intro E; subst r'.
      destruct (gen_locs_reg _ _ _ _ _ H2 r IN) as [(i & A & B) | (j & A & B)].
      * assert (i = ir) by (exact (list_nth_z_inj _ ints i ir r ints_norepet B H)). lia.
      * elim (ints_floats_disjoint r r).
        eapply list_nth_z_in; eexact H. eapply list_nth_z_in; eexact B. reflexivity.
  - constructor; [ | | assumption].
    + apply regs_ok. right. eapply list_nth_z_in; eauto.
    + intros l' IN. destruct l' as [r' | sl o ty']; [ | exact I].
      unfold Loc.diff. intro E; subst r'.
      destruct (gen_locs_reg _ _ _ _ _ H2 r IN) as [(i & A & B) | (j & A & B)].
      * elim (ints_floats_disjoint r r).
        eapply list_nth_z_in; eexact B. eapply list_nth_z_in; eexact H. reflexivity.
      * assert (j = fr) by (exact (list_nth_z_inj _ floats j fr r floats_norepet B H)). lia.
  - constructor; [reflexivity | | assumption].
    intros l' IN. destruct l' as [r' | sl o ty']; [exact I | ].
    destruct (gen_locs_slot _ _ _ _ _ H _ _ _ IN) as [A B]. subst sl.
    assert (typesize ty <= 2) by (destruct ty; simpl; lia).
    unfold Loc.diff. right; right. lia.
Qed.

(** There is one location for each argument. *)

Lemma gen_locs_length:
  forall ir fr ofs tys locs,
  gen_locs ir fr ofs tys locs -> length locs = length tys.
Proof.
  induction 1; simpl; congruence.
Qed.

(** The slot of an argument has the type of the argument. *)

Lemma gen_locs_slot_type:
  forall ir fr ofs tys locs,
  gen_locs ir fr ofs tys locs ->
  forall (env: regenv) args a sl o ty,
  map env args = tys ->
  In (a, One (S sl o ty)) (combine args locs) -> env a = ty.
Proof.
  induction 1; intros env args a sl0 o0 ty0 MAP IN.
  - destruct args; elim IN.
  - destruct args as [ | a1 args]; [discriminate | ]. simpl in MAP. inv MAP.
    destruct IN as [E | IN]; [discriminate | eapply IHgen_locs; eauto].
  - destruct args as [ | a1 args]; [discriminate | ]. simpl in MAP. inv MAP.
    destruct IN as [E | IN]; [discriminate | eapply IHgen_locs; eauto].
  - destruct args as [ | a1 args]; [discriminate | ]. simpl in MAP. inv MAP.
    destruct IN as [E | IN].
    + inv E. reflexivity.
    + eapply IHgen_locs; eauto.
Qed.

End GEN_LOCS.

(** * The two calling conventions *)

Lemma loc_arguments_elf64_gen:
  forall tyl ir fr ofs,
  gen_locs int_param_regs_elf64 float_param_regs_elf64 ir fr ofs tyl
           (loc_arguments_elf64 tyl ir fr ofs).
Proof.
  induction tyl as [ | ty tyl IH]; intros.
  - constructor.
  - destruct ty; simpl;
    (destruct (list_nth_z int_param_regs_elf64 ir) as [r | ] eqn:N;
     [eapply gen_locs_int with (ir' := ir + 1) (fr' := fr); [exact N | lia | lia | apply IH]
     | apply gen_locs_stack; apply IH])
    || (destruct (list_nth_z float_param_regs_elf64 fr) as [r | ] eqn:N;
     [eapply gen_locs_float with (ir' := ir) (fr' := fr + 1); [exact N | lia | lia | apply IH]
     | apply gen_locs_stack; apply IH]).
Qed.

Lemma loc_arguments_win64_gen:
  forall tyl r ofs,
  gen_locs int_param_regs_win64 float_param_regs_win64 r r ofs tyl
           (loc_arguments_win64 tyl r ofs).
Proof.
  induction tyl as [ | ty tyl IH]; intros.
  - constructor.
  - destruct ty; simpl;
    (destruct (list_nth_z int_param_regs_win64 r) as [m | ] eqn:N;
     [eapply gen_locs_int with (ir' := r + 1) (fr' := r + 1); [exact N | lia | lia | apply IH]
     | apply gen_locs_stack; apply IH])
    || (destruct (list_nth_z float_param_regs_win64 r) as [m | ] eqn:N;
     [eapply gen_locs_float with (ir' := r + 1) (fr' := r + 1); [exact N | lia | lia | apply IH]
     | apply gen_locs_stack; apply IH]).
Qed.

Ltac regs_facts :=
  repeat match goal with
  | |- _ /\ _ => split
  | |- list_norepet _ => repeat (constructor; [simpl; intuition congruence | ]); constructor
  | |- list_disjoint _ _ => red; simpl; intros; intuition congruence
  | |- forall r, _ -> arg_loc_ok (R r) =>
      let r := fresh "r" in let A := fresh "A" in
      intros r [A | A]; simpl in A;
      repeat (destruct A as [A | A]; [subst r; red; repeat split; congruence | ]);
      elim A
  end.

Remark elf64_regs_facts:
     list_norepet int_param_regs_elf64
  /\ list_norepet float_param_regs_elf64
  /\ list_disjoint int_param_regs_elf64 float_param_regs_elf64
  /\ (forall r, In r int_param_regs_elf64 \/ In r float_param_regs_elf64 -> arg_loc_ok (R r)).
Proof.
  unfold int_param_regs_elf64, float_param_regs_elf64. regs_facts.
Qed.

Remark win64_regs_facts:
     list_norepet int_param_regs_win64
  /\ list_norepet float_param_regs_win64
  /\ list_disjoint int_param_regs_win64 float_param_regs_win64
  /\ (forall r, In r int_param_regs_win64 \/ In r float_param_regs_win64 -> arg_loc_ok (R r)).
Proof.
  unfold int_param_regs_win64, float_param_regs_win64. regs_facts.
Qed.

(** The locations of the arguments of a signature are given in the
  order of the arguments, in either convention. *)

Lemma loc_arguments_gen:
  forall sg,
  exists ints floats ir fr,
     list_norepet ints /\ list_norepet floats /\ list_disjoint ints floats
  /\ (forall r, In r ints \/ In r floats -> arg_loc_ok (R r))
  /\ gen_locs ints floats ir fr 0 (proj_sig_args sg) (loc_arguments sg).
Proof.
  intros sg. unfold loc_arguments. replace Archi.ptr64 with true by reflexivity.
  destruct Archi.win64.
  - destruct win64_regs_facts as (A & B & C & D).
    exists int_param_regs_win64, float_param_regs_win64, 0, 0.
    split; [exact A | split; [exact B | split; [exact C | split; [exact D | ]]]].
    apply loc_arguments_win64_gen.
  - destruct elf64_regs_facts as (A & B & C & D).
    exists int_param_regs_elf64, float_param_regs_elf64, 0, 0.
    split; [exact A | split; [exact B | split; [exact C | split; [exact D | ]]]].
    apply loc_arguments_elf64_gen.
Qed.

(** * The locations of the arguments of a signature *)

Theorem loc_arguments_locs_ok:
  forall sg, arg_locs_ok (loc_arguments sg).
Proof.
  intros sg. destruct (loc_arguments_gen sg) as (ints & floats & ir & fr & A & B & C & D & G).
  exact (gen_locs_ok ints floats A B C D _ _ _ _ _ G).
Qed.

Theorem loc_arguments_one_per_arg:
  forall sg, length (loc_arguments sg) = length (proj_sig_args sg).
Proof.
  intros sg. destruct (loc_arguments_gen sg) as (ints & floats & ir & fr & A & B & C & D & G).
  exact (gen_locs_length _ _ _ _ _ _ _ G).
Qed.

Theorem loc_arguments_stack_type:
  forall sg (env: regenv) args a sl ofs ty,
  map env args = proj_sig_args sg ->
  In (a, One (S sl ofs ty)) (combine args (loc_arguments sg)) ->
  subtype (env a) ty = true.
Proof.
  intros sg env args a sl ofs ty MAP IN.
  destruct (loc_arguments_gen sg) as (ints & floats & ir & fr & A & B & C & D & G).
  rewrite (gen_locs_slot_type _ _ _ _ _ _ _ G env args a sl ofs ty MAP IN).
  destruct ty; reflexivity.
Qed.

(** The Boolean test of a tail call holds for a signature whose
  arguments are all passed in registers. *)

Lemma tailcall_is_possible_complete:
  forall sg, tailcall_possible sg -> tailcall_is_possible sg = true.
Proof.
  intros sg H. unfold tailcall_is_possible. apply forallb_forall.
  intros l IN. generalize (H l IN). destruct l; intros X; [reflexivity | elim X].
Qed.

(** * The arguments of a call, from equations on slots to a subset of [e_slots] *)

(** [Allocationcomplete_argmoves.e_slots_call_args] for the arguments
  [args] of a call of signature [sg], whose types in [env] are those
  of the signature. *)

Theorem e_slots_call_args_sig:
  forall env f ros args sg (e: eqs),
  (forall q, EqSet.In q e -> slot_equation (number_regs (regs_of_function f)) q) ->
  (forall a, In a args -> numbered (number_regs (regs_of_function f)) a) ->
  match ros with
  | inl r => numbered (number_regs (regs_of_function f)) r
  | inr id => True
  end ->
  map env args = proj_sig_args sg ->
  exists e1 e2 e3,
     add_equation_ros ros (snd (callee_of (number_regs (regs_of_function f)) ros)) e = Some e1
  /\ add_equations_args args (proj_sig_args sg) (loc_arguments sg) e1 = Some e2
  /\ track_moves env (arg_move_list (number_regs (regs_of_function f)) args (loc_arguments sg)
                      ++ callee_moves (number_regs (regs_of_function f)) ros) e2 = Some e3
  /\ EqSet.Subset e3 (e_slots f).
Proof.
  intros env f ros args sg e SLOTS NARGS NROS MAP.
  assert (LEN: length args = length (proj_sig_args sg)).
  { rewrite <- MAP. rewrite map_length. reflexivity. }
  apply e_slots_call_args; auto.
  - rewrite loc_arguments_one_per_arg. exact LEN.
  - apply loc_arguments_locs_ok.
  - intros a sl ofs ty IN. eapply loc_arguments_stack_type; eauto.
Qed.
