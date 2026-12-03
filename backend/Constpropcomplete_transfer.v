(** Completeness of the pass [Constprop]: the transfer function of the
  value analysis preserves the two invariants.

  [transfer_typed] and [transfer_ids] say that, at a node of a
  function, the abstract state that [ValueAnalysis.transfer] computes
  after the instruction satisfies the kind invariant and the
  identifier invariant of [Constpropcomplete_support] when the
  abstract state before the instruction does.  With [analyze_typed]
  and [analyze_ids], they give the two invariants for every abstract
  state of the solution of the analysis ([analysis_typed],
  [analysis_ids]). *)

Require Import Coqlib Maps Integers Floats Lattice Kildall.
Require Import AST Linking Values Builtins.
Require Compopts Machregs.
Require Import Op Registers RTL RTLtyping.
Require Import Liveness ValueDomain ValueAOp ValueAnalysis.
Require Import ConstpropOp Constprop.
Require Import Completeness Asmgencomplete Tailcallcomplete.
Require Import Constpropcomplete_support Constpropcomplete_ops Constpropcomplete_memory.

(** * Kinds *)

Lemma set_builtin_res_typed:
  forall env res av ae,
  aenv_typed env ae ->
  (forall r, res = BR r -> aval_has_type av (env r)) ->
  aenv_typed env (set_builtin_res res av ae).
Proof.
  intros env res av ae TE V. destruct res; simpl; auto.
  apply aenv_typed_set; auto.
Qed.

Lemma transfer_call_typed:
  forall env ae am args res,
  aenv_typed env ae -> amem_typed am ->
  va_typed env (transfer_call ae am args res).
Proof.
  intros env ae am args res TE TM. unfold transfer_call.
  destruct (analyze_call_typed am (aregs ae args) TM) as [A B].
  destruct (analyze_call am (aregs ae args)) as [av am']; simpl in *.
  split; auto. apply aenv_typed_set; auto. apply aval_has_type_inexact; auto.
Qed.

Lemma transfer_builtin_default_typed:
  forall env ae am rm args res,
  aenv_typed env ae -> amem_typed am ->
  va_typed env (transfer_builtin_default ae am rm args res).
Proof.
  intros env ae am rm args res TE TM. unfold transfer_builtin_default.
  destruct (analyze_call_typed am (map (abuiltin_arg ae am rm) args) TM) as [A B].
  destruct (analyze_call am (map (abuiltin_arg ae am rm) args)) as [av am']; simpl in *.
  split; auto. apply set_builtin_res_typed; auto.
  intros; apply aval_has_type_inexact; auto.
Qed.

(** The builtins.  The result of a volatile load is inexact.  A
  volatile store writes a value that has the type of the chunk, by the
  typing of its second argument.  A copy of bytes creates no content.
  An annotation of a value returns its argument, whose type is the
  result type.  A builtin function whose result is known returns a
  value of its result type. *)

Lemma transfer_builtin_typed:
  forall f env rm ef args res s ae am,
  wt_instr f env (Ibuiltin ef args res s) ->
  romem_typed rm -> aenv_typed env ae -> amem_typed am ->
  va_typed env (transfer_builtin ae am rm ef args res).
Proof.
  intros f env rm ef args res s ae am WT RT TE TM. inv WT.
  match goal with HR: type_of_builtin_res env res = _ |- _ => rename HR into RES end.
  match goal with HA: match ef with _ => _ end |- _ => rename HA into ARGS end.
  assert (DFL: va_typed env (transfer_builtin_default ae am rm args res)).
  { apply transfer_builtin_default_typed; auto. }
  assert (NTOP: va_typed env (VA.State (set_builtin_res res ntop ae) am)).
  { split; auto. apply set_builtin_res_typed; auto. intros; exact Logic.I. }
  unfold transfer_builtin. destruct ef; try exact DFL; try exact NTOP.
- (* EF_builtin *)
  destruct (lookup_builtin_function name sg) as [bf | ] eqn:LK; try exact DFL.
  destruct (eval_static_builtin_function ae am rm bf args) as [av | ] eqn:EV; try exact DFL.
  split; auto. apply set_builtin_res_typed; auto. intros r E; subst res.
  simpl in RES. rewrite RES. red.
  rewrite (eval_static_builtin_function_type _ _ _ _ _ _ _ _ LK EV). reflexivity.
- (* EF_vload *)
  destruct args as [ | addr [ | a2 args]]; try exact DFL.
  split; auto. apply set_builtin_res_typed; auto. intros r E.
  apply aval_has_type_inexact.
  destruct (Compopts.va_strict tt). apply vload_inexact_strict. apply vload_inexact_lax.
- (* EF_vstore *)
  destruct args as [ | addr [ | v [ | a3 args]]]; try exact DFL.
  split. apply set_builtin_res_typed; auto. intros; exact Logic.I.
  apply mlub_typed; auto. apply storev_typed; auto.
  rewrite vstore_arg_type in ARGS. simpl in ARGS.
  assert (E: type_of_builtin_arg env v = type_of_chunk chunk) by congruence.
  rewrite <- E. apply abuiltin_arg_typed; auto.
- (* EF_memcpy *)
  destruct args as [ | dst [ | src [ | a3 args]]]; try exact DFL.
  split. apply set_builtin_res_typed; auto. intros; exact Logic.I.
  apply storebytes_typed; auto.
- (* EF_annot_val *)
  destruct args as [ | v [ | a2 args]]; try exact DFL.
  split; auto. apply set_builtin_res_typed; auto. intros r E; subst res.
  unfold proj_sig_args, proj_sig_res in ARGS, RES. simpl in ARGS, RES.
  assert (E: type_of_builtin_arg env v = env r) by congruence.
  rewrite <- E. apply abuiltin_arg_typed; auto.
Qed.

(** The transfer function preserves the kind invariant: at a node that
  holds an instruction typed by [env] and well formed, if the
  registers and the memory of the abstract state before the
  instruction satisfy the invariant, so does the abstract state after
  it. *)

Theorem transfer_typed:
  forall rm f env pc i ae am,
  wt_instr f env i ->
  Tailcallcomplete.wf_instr i ->
  romem_typed rm ->
  (fn_code f)!pc = Some i ->
  aenv_typed env ae -> amem_typed am ->
  va_typed env (transfer f rm pc ae am).
Proof.
  intros rm f env pc i ae am WT WF RT CODE TE TM. unfold transfer. rewrite CODE.
  destruct i.
- (* Inop *)
  split; auto.
- (* Iop *)
  split; auto. apply aenv_typed_set; auto.
  apply eval_static_operation_areg_type with f n; auto.
- (* Iload *)
  split; auto. apply aenv_typed_set; auto. inv WT.
  match goal with H: env _ = type_of_chunk _ |- _ => rewrite H end.
  apply loadv_type. exact WF.
- (* Istore *)
  split; auto. apply storev_typed; auto. inv WT.
  match goal with H: env _ = type_of_chunk _ |- _ => rewrite <- H end.
  apply TE.
- (* Icall *)
  apply transfer_call_typed; auto.
- (* Itailcall *)
  exact Logic.I.
- (* Ibuiltin *)
  eapply transfer_builtin_typed; eauto.
- (* Icond *)
  split; auto.
- (* Ijumptable *)
  split; auto.
- (* Ireturn *)
  exact Logic.I.
Qed.

(** The kind invariant holds of every abstract state of the solution
  of the analysis of a well-typed function whose instructions are
  well formed. *)

Theorem analysis_typed:
  forall rm f env,
  wt_function f env ->
  (forall pc i, (fn_code f)!pc = Some i -> Tailcallcomplete.wf_instr i) ->
  romem_typed rm ->
  forall pc, va_typed env (analyze rm f)!!pc.
Proof.
  intros rm f env WT WFI RT. apply analyze_typed.
  intros pc i ae am CODE TE TM. apply transfer_typed with i; auto.
- exact (wt_instrs _ _ WT pc i CODE).
- exact (WFI pc i CODE).
Qed.

(** * Identifiers *)

Lemma set_builtin_res_ids:
  forall P res av ae,
  aenv_ids P ae -> aval_ids P av -> aenv_ids P (set_builtin_res res av ae).
Proof.
  intros P res av ae IE V. destruct res; simpl; auto.
  apply aenv_ids_set; auto.
Qed.

Lemma transfer_call_ids:
  forall P ae am args res,
  aenv_ids P ae -> amem_ids P am ->
  va_ids P (transfer_call ae am args res).
Proof.
  intros P ae am args res IE IM. unfold transfer_call.
  destruct (analyze_call_ids P am (aregs ae args) IM) as [A B].
  destruct (analyze_call am (aregs ae args)) as [av am']; simpl in *.
  split; auto. apply aenv_ids_set; auto.
Qed.

Lemma transfer_builtin_default_ids:
  forall P ae am rm args res,
  aenv_ids P ae -> amem_ids P am ->
  va_ids P (transfer_builtin_default ae am rm args res).
Proof.
  intros P ae am rm args res IE IM. unfold transfer_builtin_default.
  destruct (analyze_call_ids P am (map (abuiltin_arg ae am rm) args) IM) as [A B].
  destruct (analyze_call am (map (abuiltin_arg ae am rm) args)) as [av am']; simpl in *.
  split; auto. apply set_builtin_res_ids; auto.
Qed.

Lemma transfer_builtin_ids:
  forall (P: ident -> Prop) rm ef args res ae am,
  (forall id, In id (globals_of_builtin_args args) -> P id) ->
  romem_ids P rm -> aenv_ids P ae -> amem_ids P am ->
  va_ids P (transfer_builtin ae am rm ef args res).
Proof.
  intros P rm ef args res ae am HG RI IE IM.
  assert (ARG: forall a, In a args -> aval_ids P (abuiltin_arg ae am rm a)).
  { intros a IN. apply (abuiltin_args_ids P ae am rm args IE IM RI HG).
    apply in_map; auto. }
  assert (DFL: va_ids P (transfer_builtin_default ae am rm args res)).
  { apply transfer_builtin_default_ids; auto. }
  assert (NTOP: va_ids P (VA.State (set_builtin_res res ntop ae) am)).
  { split; auto. apply set_builtin_res_ids; auto. exact Logic.I. }
  unfold transfer_builtin. destruct ef; try exact DFL; try exact NTOP.
- (* EF_builtin *)
  destruct (lookup_builtin_function name sg) as [bf | ]; try exact DFL.
  destruct (eval_static_builtin_function ae am rm bf args) as [av | ] eqn:EV; try exact DFL.
  split; auto. apply set_builtin_res_ids; auto.
  eapply eval_static_builtin_function_ids; eauto.
- (* EF_vload *)
  destruct args as [ | addr [ | a2 args]]; try exact DFL.
  split; auto. apply set_builtin_res_ids; auto.
  destruct (Compopts.va_strict tt).
  + apply vlub_ids. apply loadv_ids; auto. apply vnormalize_ids. exact Logic.I.
  + apply vnormalize_ids. exact Logic.I.
- (* EF_vstore *)
  destruct args as [ | addr [ | v [ | a3 args]]]; try exact DFL.
  split. apply set_builtin_res_ids; auto. exact Logic.I.
  apply mlub_ids; auto. apply storev_ids; auto. apply ARG; simpl; auto.
- (* EF_memcpy *)
  destruct args as [ | dst [ | src [ | a3 args]]]; try exact DFL.
  split. apply set_builtin_res_ids; auto. exact Logic.I.
  apply storebytes_ids; auto. apply loadbytes_ids; auto.
- (* EF_annot_val *)
  destruct args as [ | v [ | a2 args]]; try exact DFL.
  split; auto. apply set_builtin_res_ids; auto. apply ARG; simpl; auto.
Qed.

(** The transfer function preserves the identifier invariant, for
  every predicate [P] that holds of the identifiers that the
  instruction names and of the identifiers of the read-only memory. *)

Theorem transfer_ids:
  forall (P: ident -> Prop) rm f pc i ae am,
  (forall id, In id (instr_globals i) -> P id) ->
  romem_ids P rm ->
  (fn_code f)!pc = Some i ->
  aenv_ids P ae -> amem_ids P am ->
  va_ids P (transfer f rm pc ae am).
Proof.
  intros P rm f pc i ae am HG RI CODE IE IM. unfold transfer. rewrite CODE.
  destruct i; simpl in HG.
- (* Inop *)
  split; auto.
- (* Iop *)
  split; auto. apply aenv_ids_set; auto.
  apply eval_static_operation_ids; auto. apply aregs_ids; auto.
- (* Iload *)
  split; auto. apply aenv_ids_set; auto. apply loadv_ids; auto.
- (* Istore *)
  split; auto. apply storev_ids; auto. apply IE.
- (* Icall *)
  apply transfer_call_ids; auto.
- (* Itailcall *)
  exact Logic.I.
- (* Ibuiltin *)
  apply transfer_builtin_ids; auto.
- (* Icond *)
  split; auto.
- (* Ijumptable *)
  split; auto.
- (* Ireturn *)
  exact Logic.I.
Qed.

(** The identifier invariant holds of every abstract state of the
  solution of the analysis of a function whose instructions name
  identifiers that satisfy [P]. *)

Theorem analysis_ids:
  forall (P: ident -> Prop) rm f,
  instr_globals_ok P f -> romem_ids P rm ->
  forall pc, va_ids P (analyze rm f)!!pc.
Proof.
  intros P rm f IG RI. apply analyze_ids.
  intros pc i ae am CODE IE IM. apply transfer_ids with i; auto.
  intros id IN. exact (IG pc i CODE id IN).
Qed.
