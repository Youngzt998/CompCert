(** Limits of the back end on RTL: soundness of the checker.

  This file proves [RTLlimitscomplete.check_limits_sound_statement]:
  each function of the checker of [RTLlimits] returns [true] only if
  the clause that it checks holds. *)

Require Import Coqlib Maps AST RTL.
Require Import RTLlimits RTLlimitscomplete.

(** * The clause on the size *)

Lemma wf_size_dec_correct:
  forall B f, wf_size_dec B f = true <-> wf_size B f.
Proof.
  intros; unfold wf_size_dec, wf_size.
  destruct (zle _ _); split; intros; auto; discriminate.
Qed.

(** * The clause on the signatures *)

Lemma sig_no_any32_dec_correct:
  forall sg, sig_no_any32_dec sg = true <-> sig_no_any32 sg.
Proof.
  intros; unfold sig_no_any32_dec, sig_no_any32.
  rewrite negb_true_iff. split.
- intros NONE IN.
  assert (E: existsb (fun t => match t with Xany32 => true | _ => false end)
                     (sig_args sg) = true).
  { rewrite existsb_exists. exists Xany32; auto. }
  congruence.
- intros NOTIN.
  destruct (existsb _ _) eqn:E; auto.
  rewrite existsb_exists in E. destruct E as (t & IN & EQ).
  destruct t; try discriminate. elim NOTIN; auto.
Qed.

(** A conjunction that [PTree.fold] computes over a code holds of
  every instruction of the code. *)

Lemma fold_andb_true:
  forall (A: Type) (g: A -> bool) (c: PTree.t A),
  PTree.fold (fun b pc i => b && g i) c true = true ->
  forall pc i, c!pc = Some i -> g i = true.
Proof.
  intros A g c FOLD pc i GET. rewrite PTree.fold_spec in FOLD.
  assert (REC: forall l b,
            fold_left (fun b (pi: positive * A) => b && g (snd pi)) l b = true ->
            b = true /\ forall pi, In pi l -> g (snd pi) = true).
  { induction l as [|a l IHl]; simpl; intros b F.
    - split; [auto | intros pi IN; contradiction].
    - destruct (IHl _ F) as (E & ALL). apply andb_prop in E. destruct E as (E1 & E2).
      split; auto. intros pi [EQ | IN]; subst; auto. }
  destruct (REC _ _ FOLD) as (_ & ALL).
  apply (ALL (pc, i)). apply PTree.elements_correct; auto.
Qed.

Lemma wf_sigs_dec_correct:
  forall f, wf_sigs_dec f = true -> wf_sigs f.
Proof.
  unfold wf_sigs_dec, wf_sigs; intros f DEC.
  apply andb_prop in DEC. destruct DEC as (SIG & CODE). split.
- apply sig_no_any32_dec_correct; auto.
- intros pc i GET.
  generalize (fold_andb_true _ _ _ CODE pc i GET); intro OK.
  destruct i; simpl in *; auto; apply sig_no_any32_dec_correct; auto.
Qed.

(** * The predicate *)

Theorem check_limits_sound: check_limits_sound_statement.
Proof.
  unfold check_limits_sound_statement, check_limits, wf_limits; intros B p CHECK id f IN.
  rewrite forallb_forall in CHECK. generalize (CHECK _ IN); simpl; intro C.
  unfold check_limits_function in C.
  apply andb_prop in C. destruct C as (SIZE & SIGS).
  constructor.
- apply wf_size_dec_correct; auto.
- apply wf_sigs_dec_correct; auto.
Qed.
