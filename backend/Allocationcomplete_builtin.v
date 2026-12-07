(** Completeness of the pass [Allocation]: the block of a builtin is
  validated. *)

Require Import Coqlib Maps Errors AST Op Registers RTL RTLtyping.
Require Import Locations Conventions Machregs LTL.
Require Tailcallcomplete.
Require Import Spillalloc Allocation Allocproof.
Require Import Allocationcomplete_validation.
Require Import Allocationcomplete_equations Allocationcomplete_slots.
Require Import Allocationcomplete_scratchregs Allocationcomplete_builtinargs.

(** The block of a builtin [Ibuiltin ef args res s] reloads
  pseudo-registers of [args] from their slots into machine registers,
  executes the builtin on these registers and on the slots of the
  other pseudo-registers of [args], stores the register of the result
  into the slot of [res] if [res] is a pseudo-register, and branches
  to [s].  The validator pairs it with the shape [BSbuiltin].  The
  transfer function of this shape goes backwards from the equations
  [e_slots f].  The store turns the equation of [res] into the
  equation between [res] and the register of the result, and the
  builtin removes this equation.  The equations that are left are
  between other pseudo-registers and their slots: they pass the tests
  on [res], on the register of the result and on the registers that
  the builtin destroys.  The arguments add one equation for each of
  their pseudo-registers, with its register or with its slot, and the
  reloads turn the equations with a register into equations of
  [e_slots f].  A well-formed function has no builtin whose result is
  split in two pseudo-registers. *)

(** * The steps of the validator *)

(** The validator pairs a builtin with a block made of moves, of the
  builtin, of moves and of the branch to the successor. *)

Lemma pair_builtin_block:
  forall ef args res s mv1 args' res' mv2 b b2 b3,
  extract_moves nil b = (mv1, Lbuiltin ef args' res' :: b2) ->
  extract_moves nil b2 = (mv2, Lbranch s :: b3) ->
  pair_instr_block (Ibuiltin ef args res s) b
  = Some (BSbuiltin ef args res mv1 args' res' mv2 s).
Proof.
  intros until b3; intros E1 E2. unfold pair_instr_block. rewrite E1, E2.
  rewrite dec_eq_true. rewrite check_succ_branch. reflexivity.
Qed.

(** The transfer function of the shape [BSbuiltin], step by step. *)

Lemma transfer_builtin_intro:
  forall f env ef args res mv1 args' res' mv2 s (e e1 e2 e3 e4: eqs),
  track_moves env mv2 e = Some e1 ->
  remove_equations_builtin_res env res res' e1 = Some e2 ->
  forallb (fun r => reg_unconstrained r e2) (params_of_builtin_res res) = true ->
  forallb (fun mr => loc_unconstrained (R mr) e2) (params_of_builtin_res res') = true ->
  can_undef (destroyed_by_builtin ef) e2 = true ->
  match ef with
  | EF_debug _ _ _ => add_equations_debug_args env args args' e2
  | _ => add_equations_builtin_args env args args' e2
  end = Some e3 ->
  track_moves env mv1 e3 = Some e4 ->
  transfer_aux f env (BSbuiltin ef args res mv1 args' res' mv2 s) e = Some e4.
Proof.
  intros until e4; intros H1 H2 H3 H4 H5 H6 H7.
  unfold transfer_aux. rewrite H1, H2, H3, H4, H5, H6. exact H7.
Qed.

(** * The arguments *)

(** The arguments of a builtin and their reloads, from a set [e2] of
  equations between pseudo-registers and their slots: the validator
  adds the equations of the arguments that [subst_leaves_list]
  returns for a list [ml] of optional registers, and the reloads into
  the registers of [ml] give back a subset of [e_slots f].  The
  pseudo-registers of the arguments have numbers, and the registers
  of [ml] are pairwise different. *)

Lemma e_slots_builtin_args:
  forall env f ef args ml (e2: eqs),
  (forall r, In r (params_of_builtin_args args) ->
     numbered (number_regs (regs_of_function f)) r) ->
  list_norepet (somes ml) ->
  (forall q, EqSet.In q e2 -> slot_equation (number_regs (regs_of_function f)) q) ->
  exists e3 e4,
     match ef with
     | EF_debug _ _ _ =>
         add_equations_debug_args env args
           (subst_leaves_list (number_regs (regs_of_function f)) args ml) e2
     | _ =>
         add_equations_builtin_args env args
           (subst_leaves_list (number_regs (regs_of_function f)) args ml) e2
     end = Some e3
  /\ track_moves env (reload_moves (number_regs (regs_of_function f))
                                   (params_of_builtin_args args) ml) e3 = Some e4
  /\ EqSet.Subset e4 (e_slots f).
Proof.
  intros env f ef args ml e2 NUM NOREP SLOTS.
  set (nb := number_regs (regs_of_function f)) in *.
  destruct (add_equations_builtin_args_leaves nb env args ml e2) as (e3 & A3 & B3).
  destruct (track_reloads_leaves nb env (params_of_builtin_args args) ml (slot_equation nb) e3)
    as (e4 & A4 & B4).
  { intros q IN. apply B3 in IN. destruct IN as [C | C]; auto. }
  { exact NOREP. }
  { intros q m C. eapply slot_equation_not_reg; eauto. }
  exists e3, e4. split; [ | split; [exact A4 | ]].
  - destruct ef; try exact A3. rewrite add_equations_debug_args_leaves. exact A3.
  - apply subset_e_slots. fold nb. intros q IN.
    destruct (B4 q IN) as [C | (r & C & D)]; auto.
    subst q. apply slot_equation_intro; auto.
Qed.

(** * The block of a builtin *)

Theorem builtin_validated_holds:
  builtin_validated.
Proof.
  intros f env pc i WFF WT GET (ef & args & res & s & EQ). subst i.
  set (nb := number_regs (regs_of_function f)).
  generalize (Tailcallcomplete.wf_instrs f WFF pc _ GET); intros WFI.
  assert (NUM: forall r, In r (params_of_builtin_args args) -> numbered nb r).
  { intros r IN. eapply instr_uses_numbered; eauto. }
  change (transf_instr env nb (RTL.fn_sig f) (Ibuiltin ef args res s))
    with (transf_builtin env nb ef args res s).
  unfold transf_builtin.
  generalize (mregs_for_builtin_norepet ef).
  destruct (mregs_for_builtin ef) as [cargs cres]. cbn [fst]. intros NOREPC.
  set (excl := somes cargs ++ somes cres ++ destroyed_by_builtin ef).
  set (leaves := params_of_builtin_args args).
  set (ml := if keeps_slots ef then nil else scratch_regs (map env leaves) cargs excl).
  assert (NOREP: list_norepet (somes ml)).
  { unfold ml. destruct (keeps_slots ef).
    - constructor.
    - apply scratch_regs_norepet; auto. intros m IN. unfold excl. apply in_or_app; auto. }
  set (args' := subst_leaves_list nb args ml).
  destruct res as [r | | hi lo].
  - (* the result goes into a pseudo-register *)
    set (m := match cres with
              | Some m :: _ => m
              | _ => first_of_class (env r)
                       (remove_regs (somes ml ++ excl) int_scratch)
                       (remove_regs (somes ml ++ excl) float_scratch)
              end).
    assert (NR: numbered nb r).
    { eapply instr_defs_numbered; eauto. }
    (* The store into the slot of [r]. *)
    destruct (track_spill_slots env (regs_of_function f) m r (e_slots f)) as (e1 & T1 & IN1).
    { intros q IN. apply in_e_slots; auto. }
    { exact NR. }
    fold nb in T1.
    (* The equations without the equation between [r] and [m]. *)
    set (e2 := remove_equation (Eq Full r (R m)) e1).
    assert (IN2: forall q, EqSet.In q e2 -> slot_equation nb q /\ ereg q <> r).
    { intros q IN. apply in_remove_equation in IN. destruct IN as [IN NE].
      destruct (IN1 q IN) as [[A B] | A].
      - split; auto. apply in_e_slots; auto.
      - contradiction. }
    (* The arguments and their reloads. *)
    destruct (e_slots_builtin_args env f ef args ml e2) as (e3 & e4 & T3 & T4 & SUB); auto.
    { intros q IN. apply IN2; auto. }
    exists (BSbuiltin ef args (BR r) (reload_moves nb leaves ml) args' (BR m)
                      (MV (R m) (slot_of nb r) :: nil) s), e4.
    split; [ | split; [reflexivity | split; [ | exact SUB]]].
    + eapply pair_builtin_block.
      * apply extract_moves_reloads_stop. intros; reflexivity.
      * reflexivity.
    + eapply transfer_builtin_intro.
      * exact T1.
      * reflexivity.
      * simpl. rewrite andb_true_r. apply reg_unconstrained_charact.
        intros q IN. apply IN2; auto.
      * simpl. rewrite andb_true_r. apply loc_unconstrained_charact.
        intros q IN. apply diff_reg_charact. eapply slot_equation_not_reg. apply IN2; eauto.
      * apply can_undef_no_reg. intros q m0 IN. eapply slot_equation_not_reg. apply IN2; eauto.
      * exact T3.
      * exact T4.
  - (* no result *)
    destruct (e_slots_builtin_args env f ef args ml (e_slots f)) as (e3 & e4 & T3 & T4 & SUB); auto.
    { intros q IN. apply in_e_slots; auto. }
    exists (BSbuiltin ef args BR_none (reload_moves nb leaves ml) args' BR_none nil s), e4.
    split; [ | split; [reflexivity | split; [ | exact SUB]]].
    + eapply pair_builtin_block.
      * apply extract_moves_reloads_stop. intros; reflexivity.
      * reflexivity.
    + eapply transfer_builtin_intro.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * apply can_undef_e_slots.
      * exact T3.
      * exact T4.
  - (* a result that is split in two pseudo-registers *)
    elim WFI.
Qed.
