(** Completeness of the pass [Stacking]: the pass succeeds on every
  well-formed Linear program and produces a well-formed Mach program.

  The translation of a function has two tests, and the clauses
  [wf_typing] and [wf_frame_size] of the predicate of Linear say that
  the function passes them.  The code of the result is one save per
  callee-save register that the function uses, followed by the
  translation of every instruction of the function.  Each clause of
  the predicate of Mach holds of this code:
  - the condition of Mach on an instruction that the pass builds from
    a Linear instruction follows from the condition of Linear on that
    instruction, and a save or a restore moves an integer register or
    an XMM register to or from a slot of type [Tany64];
  - a Linear instruction gives at most one Mach instruction, preceded
    by one restore per saved register for a tail call and for a
    return; the bound of the predicate of Linear counts these
    instructions for [CleanupLabelscomplete.callee_save_count] saved
    registers, and a frame saves at most as many.

  [Completeness_transform] gives the success of the pass on a program
  from its success on every internal function, and gives the Linear
  function that an internal function of the result translates. *)

Require Import Coqlib Errors AST Integers.
Require Import Op Machregs Locations Conventions.
Require Import Linear Mach Bounds Stacklayout Lineartyping.
Require Import Stacking Stackingproof.
Require Import Completeness Completeness_transform.
Require Import Asmgencomplete CleanupLabelscomplete Stackingcomplete.
Require Import Stackingcomplete_support.

(** * Success of the translation of a function *)

Lemma transf_function_succeeds:
  forall f,
  Lineartyping.wt_function f = true ->
  fe_size (make_env (function_bounds f)) <= Ptrofs.max_unsigned ->
  exists tf, transf_function f = OK tf.
Proof.
  intros f WT SZ. unfold transf_function. rewrite WT.
  destruct (zlt Ptrofs.max_unsigned (fe_size (make_env (function_bounds f))))
    as [L | L].
- extlia.
- simpl. eauto.
Qed.

(** * The clause on the instructions *)

(** The pass shifts the offsets of the addressing modes that are
  relative to the stack pointer.  The shift keeps the conditions on an
  addressing mode and on an operation: they read the type of the
  addressing mode, which is unchanged. *)

Lemma wf_addressing_shift:
  forall delta addr args,
  wf_addressing addr args ->
  wf_addressing (shift_stack_addressing delta addr) args.
Proof.
  unfold wf_addressing; intros delta addr args WF.
  rewrite type_shift_stack_addressing. exact WF.
Qed.

Lemma wf_op_shift:
  forall delta op args res,
  wf_op op args res ->
  wf_op (shift_stack_operation delta op) args res.
Proof.
  intros delta op args res WF.
  destruct op; try exact WF;
  (destruct WF as [A B]; split; [apply wf_addressing_shift; exact A | exact B]).
Qed.

(** The pass renames the chunk of a load and the chunk of a store.  The
  condition of Mach on the new chunk is the condition of Linear on the
  chunk. *)

Lemma simplify_load_wf:
  forall chunk dst,
  wf_data_reg chunk dst -> wf_load_chunk (simplify_load chunk) dst.
Proof.
  intros chunk dst WF. destruct chunk; exact WF.
Qed.

Lemma simplify_store_wf:
  forall chunk src,
  wf_data_reg chunk src -> wf_store_chunk (simplify_store chunk) src.
Proof.
  intros chunk src WF. destruct chunk; exact WF.
Qed.

(** The saves and the restores of callee-save registers. *)

Lemma save_callee_save_rec_wf:
  forall l ofs k,
  (forall r, In r l -> is_callee_save r = true) ->
  Forall Asmgencomplete.wf_instr k ->
  Forall Asmgencomplete.wf_instr (save_callee_save_rec l ofs k).
Proof.
  induction l as [ | r l IH]; intros ofs k CS WFK;
  cbn [save_callee_save_rec].
- exact WFK.
- constructor.
  + exact (callee_save_slot_access r (CS r (in_eq r l))).
  + apply IH; auto. intros r' IN. apply CS. apply in_cons; exact IN.
Qed.

Lemma restore_callee_save_rec_wf:
  forall l ofs k,
  (forall r, In r l -> is_callee_save r = true) ->
  Forall Asmgencomplete.wf_instr k ->
  Forall Asmgencomplete.wf_instr (restore_callee_save_rec l ofs k).
Proof.
  induction l as [ | r l IH]; intros ofs k CS WFK;
  cbn [restore_callee_save_rec].
- exact WFK.
- constructor.
  + exact (callee_save_slot_access r (CS r (in_eq r l))).
  + apply IH; auto. intros r' IN. apply CS. apply in_cons; exact IN.
Qed.

(** The translation of an instruction, of the code and of the body of
  a function.  [fe] is any frame that saves callee-save registers. *)

Lemma transl_instr_wf:
  forall fe i k,
  (forall r, In r (fe_used_callee_save fe) -> is_callee_save r = true) ->
  CleanupLabelscomplete.wf_instr i ->
  Forall Asmgencomplete.wf_instr k ->
  Forall Asmgencomplete.wf_instr (transl_instr fe i k).
Proof.
  intros fe i k CS WFI WFK.
  destruct i as [sl ofs ty r | r sl ofs ty | op args res
                | chunk addr args dst | chunk addr args src
                | sig ros | sig ros | ef args res | lbl | lbl
                | cond args lbl | arg tbl | ];
  unfold transl_instr, restore_callee_save.
- (* Lgetstack *)
  destruct sl; (constructor; [exact WFI | exact WFK]).
- (* Lsetstack *)
  destruct sl; [ | exact WFK | ]; (constructor; [exact WFI | exact WFK]).
- (* Lop *)
  constructor; [apply wf_op_shift; exact WFI | exact WFK].
- (* Lload *)
  destruct WFI as [A B]. constructor; [split | exact WFK].
  + apply wf_addressing_shift; exact A.
  + apply simplify_load_wf; exact B.
- (* Lstore *)
  destruct WFI as [A B]. constructor; [split | exact WFK].
  + apply wf_addressing_shift; exact A.
  + apply simplify_store_wf; exact B.
- (* Lcall *)
  constructor; [exact WFI | exact WFK].
- (* Ltailcall *)
  apply restore_callee_save_rec_wf; [exact CS | ].
  constructor; [exact WFI | exact WFK].
- (* Lbuiltin *)
  constructor; [exact I | exact WFK].
- (* Llabel *)
  constructor; [exact I | exact WFK].
- (* Lgoto *)
  constructor; [exact I | exact WFK].
- (* Lcond *)
  constructor; [exact WFI | exact WFK].
- (* Ljumptable *)
  constructor; [exact WFI | exact WFK].
- (* Lreturn *)
  apply restore_callee_save_rec_wf; [exact CS | ].
  constructor; [exact I | exact WFK].
Qed.

Lemma transl_code_wf:
  forall fe c,
  (forall r, In r (fe_used_callee_save fe) -> is_callee_save r = true) ->
  Forall CleanupLabelscomplete.wf_instr c ->
  Forall Asmgencomplete.wf_instr (transl_code fe c).
Proof.
  intros fe c CS WF. induction WF as [ | i c WFI WFC IH].
- unfold transl_code. rewrite list_fold_right_eq. constructor.
- rewrite transl_code_eq. apply transl_instr_wf; auto.
Qed.

Lemma transl_body_wf_instrs:
  forall (f: Linear.function) fe,
  (forall r, In r (fe_used_callee_save fe) -> is_callee_save r = true) ->
  Forall CleanupLabelscomplete.wf_instr (Linear.fn_code f) ->
  Forall Asmgencomplete.wf_instr (transl_body f fe).
Proof.
  intros f fe CS WF. unfold transl_body, save_callee_save.
  apply save_callee_save_rec_wf; auto. apply transl_code_wf; auto.
Qed.

(** * The clause on the size of the code *)

(** The pass writes one instruction per saved or restored register. *)

Lemma save_callee_save_rec_length:
  forall l ofs k,
  list_length_z (save_callee_save_rec l ofs k)
  = list_length_z l + list_length_z k.
Proof.
  induction l as [ | r l IH]; intros ofs k; cbn [save_callee_save_rec].
- reflexivity.
- rewrite ! list_length_z_cons, IH. lia.
Qed.

Lemma restore_callee_save_rec_length:
  forall l ofs k,
  list_length_z (restore_callee_save_rec l ofs k)
  = list_length_z l + list_length_z k.
Proof.
  induction l as [ | r l IH]; intros ofs k; cbn [restore_callee_save_rec].
- reflexivity.
- rewrite ! list_length_z_cons, IH. lia.
Qed.

(** A Linear instruction gives at most one Mach instruction, preceded
  by the restores of the saved registers for a tail call and for a
  return. *)

Lemma transl_instr_length:
  forall fe i k,
  list_length_z (transl_instr fe i k)
  <= 1 + list_length_z (fe_used_callee_save fe) + list_length_z k.
Proof.
  intros fe i k.
  assert (POS := list_length_z_pos (fe_used_callee_save fe)).
  destruct i as [sl ofs ty r | r sl ofs ty | op args res
                | chunk addr args dst | chunk addr args src
                | sig ros | sig ros | ef args res | lbl | lbl
                | cond args lbl | arg tbl | ];
  unfold transl_instr, restore_callee_save;
  try destruct sl;
  rewrite ? restore_callee_save_rec_length, ? list_length_z_cons; lia.
Qed.

Lemma transl_code_length:
  forall fe c,
  list_length_z (transl_code fe c)
  <= (1 + list_length_z (fe_used_callee_save fe)) * list_length_z c.
Proof.
  intros fe. induction c as [ | i c IH].
- unfold transl_code. rewrite list_fold_right_eq. cbn. lia.
- assert (A := transl_instr_length fe i (transl_code fe c)).
  rewrite transl_code_eq, list_length_z_cons. lia.
Qed.

(** The bound of the predicate of Linear counts the instructions of the
  body for [callee_save_count] saved registers.  [fe] is any frame
  that saves at most as many registers. *)

Lemma transl_body_code_size:
  forall (f: Linear.function) fe,
  list_length_z (fe_used_callee_save fe) <= callee_save_count ->
  code_size_fits 1 (list_length_z (Linear.fn_code f)) ->
  4 * list_length_z (transl_body f fe) + 1 <= Ptrofs.max_unsigned.
Proof.
  intros f fe COUNT FITS. unfold code_size_fits in FITS.
  unfold transl_body, save_callee_save. rewrite save_callee_save_rec_length.
  assert (A := transl_code_length fe (Linear.fn_code f)).
  assert (B := list_length_z_pos (fe_used_callee_save fe)).
  assert (C := list_length_z_pos (Linear.fn_code f)).
  assert (D: (1 + list_length_z (fe_used_callee_save fe))
               * list_length_z (Linear.fn_code f)
             <= (1 + callee_save_count) * list_length_z (Linear.fn_code f)).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  lia.
Qed.

(** * The image of a well-formed function and of a well-formed program *)

Lemma transf_function_wf:
  forall f,
  wf_function_expanded f ->
  exists tf, transf_function f = OK tf /\ Asmgencomplete.wf_function tf.
Proof.
  intros f [WT SZ INSTRS CODE].
  destruct (transf_function_succeeds f WT SZ) as [tf TF].
  exists tf; split; auto.
  rewrite (unfold_transf_function f tf TF). constructor.
- apply (transl_body_wf_instrs f (make_env (function_bounds f))); auto.
  apply fe_used_callee_save_callee_save.
- apply (transl_body_code_size f (make_env (function_bounds f))); auto.
  apply fe_used_callee_save_count.
Qed.

(** The statement of [Stackingcomplete]. *)

Theorem transf_program_complete_proved:
  Stackingcomplete.transf_program_complete.
Proof.
  intros p WF.
  destruct (transform_partial_program_succeeds_pred
              wf_function_expanded transf_function p) as [tp TP].
  { intros f WFF. destruct (transf_function_wf f WFF) as (tf & TF & _).
    exists tf; exact TF. }
  { exact WF. }
  exists tp; split. exact TP.
  intros id tf IN.
  assert (REL := transform_partial_program_rel transf_function p tp TP).
  destruct (program_rel_internal_inv REL id tf IN) as (f & INF & TF).
  destruct (transf_function_wf f (WF id f INF)) as (tf' & TF' & WFT).
  cbv beta in TF. replace tf with tf' by congruence. exact WFT.
Qed.
