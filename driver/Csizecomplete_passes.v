(** The clause of CompCert C on the size of a function: the statements
  on the six passes from CompCert C to RTL, and the proof that they
  give the statement of [Csizecomplete].

  [Csizecomplete_measures] defines, for each language from CompCert C
  to CminorSel, the weight of a function, the list of its debug
  variables and the test of its signatures.  This file states of each
  of the six passes that it keeps these three measures.  The six
  statements have one form: when the pass succeeds on a well-formed
  program, for every internal function of the output there is an
  internal function of the input of the same name such that
  - the weight of the function of the output is at most the weight of
    the function of the input; for [RTLgen], the size of the RTL
    function ([RTLsize.function_size]) is at most the weight of the
    CminorSel function;
  - the debug variables of the function of the output are among the
    debug variables of the function of the input;
  - from [Cshmgen] on, no signature of the function of the output has
    an argument of type [Xany32]: [Cshmgen] writes no such signature,
    and each later pass writes none if its input has none.
  No statement has a hypothesis on a function that is declared without
  a definition: each is about every answer of the functions of this
  kind that the pass calls.

  The file then proves [csize_gives_limits_at_of_passes]: the six
  statements imply [Csizecomplete.csize_gives_limits_at].
  [Csizecompleteproof] applies this theorem to the proofs of the six
  statements.  The proof of the theorem follows a function of the RTL
  program back through the six passes to a function of the CompCert C
  program.  The predicates of well-formedness of the intermediate
  programs come from the completeness theorems of the first five
  passes ([SimplExprcompleteproof], [SimplLocalscompleteproof],
  [Cshmgencompleteproof], [Cminorgencompleteproof],
  [Selectioncompleteproof]).  [csize_gives_limits_of_at] proves that
  [Csizecomplete.csize_gives_limits_at] implies
  [Csizecomplete.csize_gives_limits]. *)

Require Import Coqlib Maps AST Errors.
Require Import Completeness.
Require Ctypes Csyntax Clight Csharpminor Cminor CminorSel RTL.
Require SimplExpr SimplLocals Cshmgen Cminorgen Selection RTLgen.
Require SimplExprcomplete SimplLocalscomplete Cshmgencomplete Cminorgencomplete.
Require Selectioncomplete RTLgencomplete.
Require SimplExprcompleteproof SimplLocalscompleteproof Cshmgencompleteproof.
Require Cminorgencompleteproof Selectioncompleteproof.
Require Import Completeness_transform.
Require Import RTLsize RTLlimits RTLlimitscomplete_support.
Require Compiler Compilercomplete.
Require Import Csizecomplete_measures Csizecomplete.

Local Open Scope Z_scope.

(** * The statements on the passes *)

(** [SimplExpr].  The weight of the Clight function is
  [cl_weight_locals], the weight of a function that [SimplLocals]
  reads, and its debug variables are [cl_debug_idents_locals]: both
  count the parameters and the local variables, as the weight and the
  debug variables of the CompCert C function do.  The statement is
  proved in [Csizecomplete_simplexpr]. *)

Definition simplexpr_keeps_csize : Prop :=
  forall p tp,
  SimplExprcomplete.wf_program p ->
  SimplExpr.transl_program p = OK tp ->
  forall id tf,
  In (id, Gfun (Ctypes.Internal tf)) tp.(Ctypes.prog_defs) ->
  exists f,
     In (id, Gfun (Ctypes.Internal f)) p.(Ctypes.prog_defs)
  /\ cl_weight_locals tf <= c_weight f
  /\ incl (cl_debug_idents_locals tp tf) (c_debug_idents p f).

(** [SimplLocals].  The weight and the debug variables of the input
  count the parameters and the local variables, for which the pass
  writes assignments and debug builtins; those of the output count
  the statements of the body alone.  The statement is proved in
  [Csizecomplete_simpllocals]. *)

Definition simpllocals_keeps_csize : Prop :=
  forall p tp,
  SimplLocalscomplete.wf_program p ->
  SimplLocals.transf_program p = OK tp ->
  forall id tf,
  In (id, Gfun (Ctypes.Internal tf)) tp.(Ctypes.prog_defs) ->
  exists f,
     In (id, Gfun (Ctypes.Internal f)) p.(Ctypes.prog_defs)
  /\ cl_weight tf <= cl_weight_locals f
  /\ incl (cl_debug_idents tp tf) (cl_debug_idents_locals p f).

(** [Cshmgen].  No signature of the Csharpminor function has an
  argument of type [Xany32], whatever the Clight function is.  The
  statement is proved in [Csizecomplete_cshmgen]. *)

Definition cshmgen_keeps_csize : Prop :=
  forall p tp,
  Cshmgencomplete.wf_program p ->
  Cshmgen.transl_program p = OK tp ->
  forall id tf,
  In (id, Gfun (AST.Internal tf)) tp.(AST.prog_defs) ->
  exists f,
     In (id, Gfun (Ctypes.Internal f)) p.(Ctypes.prog_defs)
  /\ csh_weight tf <= cl_weight f
  /\ incl (csh_debug_idents tp tf) (cl_debug_idents p f)
  /\ csh_sigs_ok tf = true.

(** [Cminorgen].  The pass keeps the signature of a function and of
  a call, so the signatures of the Cminor function have no argument
  of type [Xany32] if those of the Csharpminor function have none.
  The statement is proved in [Csizecomplete_cminorgen]. *)

Definition cminorgen_keeps_csize : Prop :=
  forall p tp,
  Cminorgencomplete.wf_program p ->
  Cminorgen.transl_program p = OK tp ->
  forall id tf,
  In (id, Gfun (AST.Internal tf)) tp.(AST.prog_defs) ->
  exists f,
     In (id, Gfun (AST.Internal f)) p.(AST.prog_defs)
  /\ cm_weight tf <= csh_weight f
  /\ incl (cm_debug_idents tp tf) (csh_debug_idents p f)
  /\ (csh_sigs_ok f = true -> cm_sigs_ok tf = true).

(** [Selection].  The weight of a Cminor switch of [n] cases is
  [cm_wswitch n] plus the weight of its argument, so the statement
  bounds the code that the pass builds from the decision tree of
  [Selection.sel_switch_tree] by a function of the number of cases
  alone.  The pass turns a call of an external function into a
  builtin of this function when [ef_inline] holds of it: the debug
  variables of the Cminor function therefore count the variables that
  the external functions of the program name.  The statement is
  proved in [Csizecomplete_selection], with the bounds of
  [Csizecomplete_selectop] and [Csizecomplete_selectlong] on the
  weight of the expressions that the pass builds for the operators. *)

Definition selection_keeps_csize : Prop :=
  forall p tp,
  Selectioncomplete.wf_program p ->
  Selection.sel_program p = OK tp ->
  forall id tf,
  In (id, Gfun (AST.Internal tf)) tp.(AST.prog_defs) ->
  exists f,
     In (id, Gfun (AST.Internal f)) p.(AST.prog_defs)
  /\ sel_weight tf <= cm_weight f
  /\ incl (sel_debug_idents tf) (cm_debug_idents p f)
  /\ (cm_sigs_ok f = true -> sel_sigs_ok tf = true).

(** [RTLgen]: the size of the RTL function is at most the weight of
  the CminorSel function, every variable that a builtin [EF_debug 2]
  of the RTL function names is a debug variable of the CminorSel
  function, and the RTL function satisfies the clause of
  [RTLlimits] on the signatures if the signatures of the CminorSel
  function have no argument of type [Xany32].  The statement is
  proved in [Csizecomplete_rtlgen]. *)

Definition rtlgen_keeps_csize : Prop :=
  forall p tp,
  RTLgencomplete.wf_program p ->
  RTLgen.transl_program p = OK tp ->
  forall id tf,
  In (id, Gfun (AST.Internal tf)) tp.(AST.prog_defs) ->
  exists f,
     In (id, Gfun (AST.Internal f)) p.(AST.prog_defs)
  /\ function_size tf <= sel_weight f
  /\ (forall pc i v, tf.(RTL.fn_code)!pc = Some i -> In v (debug_setvar_ident i) ->
      In v (sel_debug_idents f))
  /\ (sel_sigs_ok f = true -> wf_sigs tf).

(** * From the measures of an RTL function to the clause on the size *)

(** A list without repetition that is included in another list is at
  most as long. *)

Lemma norepet_incl_length:
  forall (l l': list ident), list_norepet l -> incl l l' ->
  list_length_z l <= list_length_z l'.
Proof.
  intros l l' NR INCL. rewrite !list_length_z_nat.
  apply inj_le. apply NoDup_incl_length; auto.
  apply list_norepet_nodup; auto.
Qed.

(** The number of debug variables of an RTL function whose debug
  builtins name variables of the list [l] is at most the length of
  [l]. *)

Lemma debug_var_count_le:
  forall (f: RTL.function) (l: list ident),
  (forall pc i v, f.(RTL.fn_code)!pc = Some i -> In v (debug_setvar_ident i) -> In v l) ->
  debug_var_count f <= list_length_z l.
Proof.
  intros f l IN. unfold debug_var_count.
  rewrite <- (list_length_z_map (@fst ident unit)).
  apply norepet_incl_length.
- apply PTree.elements_keys_norepet.
- intros v IN'. apply list_in_map_inv in IN'.
  destruct IN' as ((v' & u) & EQ & IN'); simpl in EQ; subst v'.
  apply PTree.elements_complete in IN'. destruct u.
  apply debug_vars_charact in IN'. destruct IN' as (pc & i & G & INV). eauto.
Qed.

Lemma function_size_nonneg:
  forall f, 0 <= function_size f.
Proof.
  intros. unfold function_size. rewrite code_weight_sumw.
  generalize (list_length_z_pos (RTL.fn_params f))
             (sumw_pos _ _ instr_weight_pos (PTree.elements (RTL.fn_code f))).
  lia.
Qed.

(** The clause on the size holds of an RTL function whose size is at
  most [w] and that has at most [d] debug variables, if the clause
  holds of [w] and [d]. *)

Lemma wf_size_of_bounds:
  forall B (rf: RTL.function) w d,
  function_size rf <= w -> debug_var_count rf <= d ->
  (w + 1) * (d + 1) + 2 <= B ->
  wf_size B rf.
Proof.
  unfold wf_size; intros B rf w d FS DV CL.
  generalize (function_size_nonneg rf); intros FS0.
  assert (DV0: 0 <= debug_var_count rf).
  { unfold debug_var_count.
    generalize (list_length_z_pos (PTree.elements (debug_vars (RTL.fn_code rf)))). lia. }
  assert (M: (function_size rf + 1) * (debug_var_count rf + 1) <= (w + 1) * (d + 1)).
  { apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

(** * The six statements give the statement on the clause *)

(** A pass that is complete returns a well-formed program when it
  succeeds on a well-formed program. *)

Lemma complete_output_wf:
  forall (A B: Type) (wfA: A -> Prop) (f: A -> res B) (wfB: B -> Prop) a b,
  complete wfA f wfB -> wfA a -> f a = OK b -> wfB b.
Proof.
  intros A B wfA f wfB a b C WF EQ. destruct (C a WF) as (b' & EQ' & WF').
  congruence.
Qed.

Theorem csize_gives_limits_at_of_passes:
     simplexpr_keeps_csize
  -> simpllocals_keeps_csize
  -> cshmgen_keeps_csize
  -> cminorgen_keeps_csize
  -> selection_keeps_csize
  -> rtlgen_keeps_csize
  -> csize_gives_limits_at.
Proof.
  intros S1 S2 S3 S4 S5 S6 B p rp WF CS TR.
  unfold Compilercomplete.transf_c_program_to_rtl in TR.
  unfold Compiler.apply_partial in TR.
  destruct (SimplExpr.transl_program p) as [p1|] eqn:E1; try discriminate.
  destruct (SimplLocals.transf_program p1) as [p2|] eqn:E2; try discriminate.
  destruct (Cshmgen.transl_program p2) as [p3|] eqn:E3; try discriminate.
  destruct (Cminorgen.transl_program p3) as [p4|] eqn:E4; try discriminate.
  destruct (Selection.sel_program p4) as [p5|] eqn:E5; try discriminate.
  assert (WF1 := complete_output_wf _ _ _ _ _ _ _
                   SimplExprcompleteproof.transf_program_complete_holds WF E1).
  assert (WF2 := complete_output_wf _ _ _ _ _ _ _
                   SimplLocalscompleteproof.transf_program_complete_holds WF1 E2).
  assert (WF3 := complete_output_wf _ _ _ _ _ _ _
                   Cshmgencompleteproof.transf_program_complete_holds WF2 E3).
  assert (WF4 := complete_output_wf _ _ _ _ _ _ _
                   Cminorgencompleteproof.transf_program_complete_holds WF3 E4).
  assert (WF5 := complete_output_wf _ _ _ _ _ _ _
                   Selectioncompleteproof.transf_program_complete_holds WF4 E5).
  intros id rf IN.
  destruct (S6 _ _ WF5 TR _ _ IN) as (f5 & IN5 & W6 & D6 & G6).
  destruct (S5 _ _ WF4 E5 _ _ IN5) as (f4 & IN4 & W5 & D5 & G5).
  destruct (S4 _ _ WF3 E4 _ _ IN4) as (f3 & IN3 & W4 & D4 & G4).
  destruct (S3 _ _ WF2 E3 _ _ IN3) as (f2 & IN2 & W3 & D3 & G3).
  destruct (S2 _ _ WF1 E2 _ _ IN2) as (f1 & IN1 & W2 & D2).
  destruct (S1 _ _ WF E1 _ _ IN1) as (f & IN0 & W1 & D1).
  constructor.
- apply wf_size_of_bounds
    with (w := c_weight f) (d := list_length_z (c_debug_idents p f)).
  + lia.
  + apply debug_var_count_le. intros pc i v G INV.
    apply D1. apply D2. apply D3. apply D4. apply D5. eapply D6; eauto.
  + exact (CS _ _ IN0).
- auto.
Qed.

(** * The budget of the back end *)

(** The statement for every budget gives the statement for the budget
  of the back end. *)

Lemma csize_gives_limits_of_at:
  csize_gives_limits_at -> csize_gives_limits.
Proof.
  intros H p rp WF CS TR. exact (H size_budget p rp WF CS TR).
Qed.
