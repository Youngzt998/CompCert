(** Completeness of the pass [RTLgen]: the statement, derived from
  five properties of the translation, each proved in its own file. *)

Require Import Coqlib Errors Maps Integers AST.
Require Import Op Registers CminorSel RTL RTLtyping.
Require RTLgen.
Require Import Completeness Asmgencomplete RTLgencomplete Tailcallcomplete.
Require Import RTLgencomplete_support.
Require RTLgencomplete_succeeds RTLgencomplete_successors RTLgencomplete_typing.
Require RTLgencomplete_instrs RTLgencomplete_program.

(** * The five properties *)

(** The translation of a function succeeds when the function is well
  typed, its body satisfies the clauses [expr_ok], [exit_ok] and
  [stmt_ok], and its labels are pairwise distinct. *)

Definition transl_function_succeeds : Prop :=
  forall f: CminorSel.function,
  RTLgencomplete.wt_function f ->
  all_stmt (expr_ok f) exit_ok (stmt_ok f) O f.(CminorSel.fn_body) ->
  list_norepet (labels_of f.(CminorSel.fn_body)) ->
  exists tf, RTLgen.transl_function f = OK tf.

(** In a translated function, every successor of every instruction
  and the entry point are nodes of the code. *)

Definition transl_function_successors : Prop :=
  forall (f: CminorSel.function) (tf: RTL.function),
  RTLgen.transl_function f = OK tf ->
  (forall pc i, tf.(RTL.fn_code)!pc = Some i ->
     forall s, In s (RTL.successors_instr i) -> RTLtyping.valid_successor tf s)
  /\ RTLtyping.valid_successor tf tf.(RTL.fn_entrypoint).

(** The translation of a well-typed function is well typed, given
  that the successors of its instructions and its entry point are
  nodes of its code. *)

Definition transl_function_wt : Prop :=
  forall (f: CminorSel.function) (tf: RTL.function),
  RTLgencomplete.wt_function f ->
  RTLgen.transl_function f = OK tf ->
  (forall pc i, tf.(RTL.fn_code)!pc = Some i ->
     forall s, In s (RTL.successors_instr i) -> RTLtyping.valid_successor tf s) ->
  RTLtyping.valid_successor tf tf.(RTL.fn_entrypoint) ->
  exists env, RTLtyping.wt_function tf env.

(** Every instruction of a translated function satisfies [P], when
  [P] holds of the instructions that the pass adds on its own and of
  every instruction built from an expression that satisfies [Q] or
  from a statement that satisfies [Qs]. *)

Definition transl_function_instrs : Prop :=
  forall (P: RTL.instruction -> Prop) (Q: expr -> Prop)
         (Qx: nat -> exitexpr -> Prop) (Qs: nat -> stmt -> Prop),
  (forall n, P (Inop n)) ->
  (forall r1 r n, P (Iop Omove (r1 :: nil) r n)) ->
  (forall op al rl rd n, Q (Eop op al) -> P (Iop op rl rd n)) ->
  (forall chunk addr al rl rd n,
     Q (Eload chunk addr al) -> P (Iload chunk addr rl rd n)) ->
  (forall ef al rl rd n,
     Q (Ebuiltin ef al) -> P (Ibuiltin ef (List.map (@BA reg) rl) (BR rd) n)) ->
  (forall id sg al rl rd n,
     Q (Eexternal id sg al) -> P (Icall sg (inr id) rl rd n)) ->
  (forall c rl n1 n2, P (Icond c rl n1 n2)) ->
  (forall r tbl, P (Ijumptable r tbl)) ->
  (forall orr, P (Ireturn orr)) ->
  (forall k chunk addr al b rl r n,
     Qs k (Sstore chunk addr al b) -> P (Istore chunk addr rl r n)) ->
  (forall k optid sg b cl rf rargs r n,
     Qs k (Scall optid sg (inl b) cl) -> P (Icall sg (inl rf) rargs r n)) ->
  (forall k optid sg id cl rargs r n,
     Qs k (Scall optid sg (inr id) cl) -> P (Icall sg (inr id) rargs r n)) ->
  (forall k sg b cl rf rargs,
     Qs k (Stailcall sg (inl b) cl) -> P (Itailcall sg (inl rf) rargs)) ->
  (forall k sg id cl rargs,
     Qs k (Stailcall sg (inr id) cl) -> P (Itailcall sg (inr id) rargs)) ->
  (forall k res ef args rargs res' n,
     Qs k (Sbuiltin res ef args) ->
     (res' = BR_none \/ exists r, res' = BR r) ->
     P (Ibuiltin ef (RTLgen.convert_builtin_args args rargs) res' n)) ->
  forall (f: CminorSel.function) (tf: RTL.function),
  all_stmt Q Qx Qs O f.(CminorSel.fn_body) ->
  RTLgen.transl_function f = OK tf ->
  forall pc i, tf.(RTL.fn_code)!pc = Some i -> P i.

(** The translation of a program succeeds when the translation of
  each of its internal functions succeeds.  Every internal function of
  the result is the translation of an internal function of the
  program, defined under the same identifier, and the clauses on the
  global definitions pass from the program to the result. *)

Definition transl_program_level : Prop :=
  forall p: CminorSel.program,
  (forall id f, In (id, Gfun (Internal f)) p.(prog_defs) ->
     exists tf, RTLgen.transl_function f = OK tf) ->
  exists tp, RTLgen.transl_program p = OK tp
  /\ (forall id tf, In (id, Gfun (Internal tf)) tp.(prog_defs) ->
        exists f, In (id, Gfun (Internal f)) p.(prog_defs)
               /\ RTLgen.transl_function f = OK tf)
  /\ (forall id, global_usable p id -> global_usable tp id)
  /\ (forall id sg, call_usable p id sg -> call_usable tp id sg)
  /\ (public_defined p -> public_defined tp)
  /\ (init_refs_ok p -> init_refs_ok tp)
  /\ (defs_count_bounded p -> defs_count_bounded tp).

(** * The derivation *)

Section DERIVE.

Hypothesis SUCCEEDS: transl_function_succeeds.
Hypothesis SUCCESSORS: transl_function_successors.
Hypothesis WT: transl_function_wt.
Hypothesis INSTRS: transl_function_instrs.
Hypothesis PROGRAM: transl_program_level.

(** The clause [wf_instrs] of the output. *)

Lemma derive_wf_instrs:
  forall f tf,
  all_stmt (expr_ok f) exit_ok (stmt_ok f) O f.(CminorSel.fn_body) ->
  RTLgen.transl_function f = OK tf ->
  forall pc i, tf.(RTL.fn_code)!pc = Some i -> wf_instr i.
Proof.
  intros f tf BODY TR.
  apply (INSTRS wf_instr (expr_ok f) exit_ok (stmt_ok f)) with f; auto;
  simpl; intros; try exact I.
  destruct H0 as [E | [r E]]; subst res'; exact I.
Qed.

(** The clause [references_usable] of the output, stated over the
  source program. *)

Lemma derive_references:
  forall p f tf,
  RTLgencomplete.references_usable p f ->
  RTLgen.transl_function f = OK tf ->
  forall pc i, tf.(RTL.fn_code)!pc = Some i ->
  (forall id, In id (instr_globals i) -> global_usable p id)
  /\ match i with
     | Icall sg (inr id) _ _ _ | Itailcall sg (inr id) _ => call_usable p id sg
     | _ => True
     end.
Proof.
  intros p f tf [RUG RUC] TR.
  apply (INSTRS (fun i =>
               (forall id, In id (instr_globals i) -> global_usable p id)
               /\ match i with
                  | Icall sg (inr id) _ _ _ | Itailcall sg (inr id) _ => call_usable p id sg
                  | _ => True
                  end)
            (fun a => (forall id, In id (globals_expr a) -> global_usable p id)
                      /\ expr_calls_usable p a)
            (fun k x => True /\ True)
            (fun k s => (forall id, In id (globals_stmt s) -> global_usable p id)
                        /\ stmt_calls_usable p k s)) with f; auto.
  - (* Inop *) simpl; intros; split; [tauto | exact I].
  - (* Iop Omove *) simpl; intros; split; [tauto | exact I].
  - (* Eop *) simpl; intros op al rl rd n [HG HC]; split; [| exact I].
    intros id IN; apply HG; apply in_or_app; auto.
  - (* Eload *) simpl; intros chunk addr al rl rd n [HG HC]; split; [| exact I].
    intros id IN; apply HG; apply in_or_app; auto.
  - (* Ebuiltin *) simpl; intros ef al rl rd n [HG HC]; split; [| exact I].
    rewrite globals_map_BA; simpl; tauto.
  - (* Eexternal *) simpl; intros id sg al rl rd n [HG HC]; split; [tauto | exact HC].
  - (* Icond *) simpl; intros; split; [tauto | exact I].
  - (* Ijumptable *) simpl; intros; split; [tauto | exact I].
  - (* Ireturn *) simpl; intros; split; [tauto | exact I].
  - (* Sstore *) simpl; intros k chunk addr al b rl r n [HG HC]; split; [| exact I].
    intros id IN; apply HG; apply in_or_app; auto.
  - (* Scall inl *) simpl; intros; split; [tauto | exact I].
  - (* Scall inr *) simpl; intros k optid sg id cl rargs r n [HG HC]; split; [tauto | exact HC].
  - (* Stailcall inl *) simpl; intros; split; [tauto | exact I].
  - (* Stailcall inr *) simpl; intros k sg id cl rargs [HG HC]; split; [tauto | exact HC].
  - (* Sbuiltin *) simpl; intros k res ef args rargs res' n [HG HC] _; split; [| exact I].
    intros id IN. rewrite globals_convert_builtin_args in IN.
    apply HG; apply in_or_app; auto.
  - (* the traversal *)
    apply all_stmt_conj.
    + apply all_stmt_globals. exact RUG.
    + exact RUC.
Qed.

Theorem derive_root: RTLgencomplete.transf_program_complete.
Proof.
  unfold RTLgencomplete.transf_program_complete, complete.
  intros p WF.
  destruct WF as (WFF & PUB & INIT & CNT).
  assert (SUCC: forall id f, In (id, Gfun (Internal f)) p.(prog_defs) ->
                exists tf, RTLgen.transl_function f = OK tf).
  { intros id f IN. destruct (WFF id f IN) as [[WTF BODY LBL STK] RU].
    apply SUCCEEDS; auto. }
  destruct (PROGRAM p SUCC) as (tp & TP & BACK & GU & CU & PUBT & INITT & CNTT).
  exists tp; split; auto.
  split; [| split; [| split]]; auto.
  intros id tf IN.
  destruct (BACK id tf IN) as (f & INF & TR).
  destruct (WFF id f INF) as [[WTF BODY LBL STK] RU].
  destruct (SUCCESSORS f tf TR) as [SUCCS ENTRY].
  split.
  - constructor.
    + apply WT with f; auto.
    + apply derive_wf_instrs with f; auto.
    + destruct (transl_function_shape f tf TR) as (nentry & rparams & s & i & _ & E).
      subst tf; simpl. exact STK.
  - red; intros pc i AT.
    destruct (derive_references p f tf RU TR pc i AT) as [PG PC].
    split.
    + intros id0 IN0. apply GU; auto.
    + unfold instr_calls_usable.
      destruct i; auto.
      * destruct s0; auto.
      * destruct s0; auto.
Qed.

End DERIVE.

(** * The statement *)

(** [RTLgen.transl_program] succeeds on every well-formed CminorSel
  program and produces a well-formed RTL program. *)

Theorem transf_program_complete_proved:
  RTLgencomplete.transf_program_complete.
Proof.
  exact (derive_root
           RTLgencomplete_succeeds.transl_function_succeeds_holds
           RTLgencomplete_successors.transl_function_successors_holds
           RTLgencomplete_typing.transl_function_wt_holds
           RTLgencomplete_instrs.transl_function_instrs_holds
           RTLgencomplete_program.transl_program_level_holds).
Qed.
