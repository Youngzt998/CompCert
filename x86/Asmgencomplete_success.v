(** Completeness of the pass [Asmgen]: proof.

  [Asmgen.transf_program] succeeds on every well-formed Mach program.
  The proof goes through the translation functions of [Asmgen], from
  the registers up to the program.  For each function, it shows that
  the function returns no error under the clause of [Asmgencomplete]
  that is stated for it.  It also bounds the number of instructions
  that the function adds in front of the code [k] that it receives:
  [transf_function] tests the size of the code that it returns. *)

Require Import Coqlib Errors.
Require Import AST Op Machregs Mach Asm.
Require Import Asmgen Asmgenproof0.
Require Import Completeness Completeness_transform Asmgencomplete.

(** * Registers *)

(** [ireg_of] and [freg_of] succeed on the registers of their class. *)

Lemma int_register_ireg_of:
  forall r, int_register r -> exists ir, ireg_of r = OK ir.
Proof.
  intros r [ir E]. exists ir. unfold ireg_of. rewrite E. reflexivity.
Qed.

Lemma xmm_register_freg_of:
  forall r, xmm_register r -> exists fr, freg_of r = OK fr.
Proof.
  intros r [fr E]. exists fr. unfold freg_of. rewrite E. reflexivity.
Qed.

(** * Tactics *)

(** [UseRegs] takes each hypothesis that puts a register in a class and
  replaces, in the goal, the calls of [ireg_of] or of [freg_of] on
  this register by their result. *)

Local Ltac UseRegs :=
  repeat match goal with
  | H: Forall _ (_ :: _) |- _ => inv H
  | H: Forall _ nil |- _ => clear H
  | H: int_register ?r |- _ =>
      let E := fresh "E" in
      destruct (int_register_ireg_of r H) as [? E]; clear H; try rewrite E; simpl
  | H: xmm_register ?r |- _ =>
      let E := fresh "E" in
      destruct (xmm_register_freg_of r H) as [? E]; clear H; try rewrite E; simpl
  end.

(** [SplitIfs] reasons by cases on the tests of the conditional
  expressions of the goal. *)

Local Ltac SplitIfs :=
  repeat match goal with
  | |- context [if ?b then _ else _] =>
      lazymatch b with
      | true => fail
      | false => fail
      | left _ => fail
      | right _ => fail
      | _ => destruct b; simpl
      end
  end.

(** [CodeOK] proves a goal [exists c, OK c' = OK c /\ B], where [c']
  is the code [k] with instructions added in front and [B] bounds the
  length of [c] by the length of [k] plus a constant. *)

Local Ltac CodeOK :=
  eexists; split; [reflexivity | repeat rewrite list_length_z_cons; lia].

(** * Addressing modes and conditions *)

Lemma transl_addressing_ok:
  forall addr args, wf_addressing addr args ->
  exists am, transl_addressing addr args = OK am.
Proof.
  intros addr args [LEN REGS].
  destruct addr; destruct args as [ | a1 [ | a2 [ | a3 args]]];
  simpl in LEN; try discriminate;
  simpl; UseRegs; eexists; reflexivity.
Qed.

(** [transl_cond] adds one instruction. *)

Lemma transl_cond_ok:
  forall cond args k, wf_condition cond args ->
  exists c, transl_cond cond args k = OK c
         /\ list_length_z c = list_length_z k + 1.
Proof.
  intros cond args k [LEN REGS].
  destruct cond; destruct args as [ | a1 [ | a2 [ | a3 args]]];
  simpl in LEN; try discriminate;
  simpl in REGS; simpl; UseRegs; SplitIfs; CodeOK.
Qed.

(** * Extended conditions *)

(** The specification of completeness is for x86-64: pointers have
  64 bits. *)

Remark ptr64_true: Archi.ptr64 = true.
Proof. reflexivity. Qed.

(** With 64-bit pointers, [mk_setcc] adds at most three instructions. *)

Lemma mk_setcc_length:
  forall xc rd k, list_length_z (mk_setcc xc rd k) <= list_length_z k + 3.
Proof.
  intros. unfold mk_setcc. rewrite ptr64_true. simpl. unfold mk_setcc_base.
  destruct xc; try destruct (ireg_eq rd RAX);
  repeat rewrite list_length_z_cons; lia.
Qed.

Lemma mk_jcc_length:
  forall xc lbl k, list_length_z (mk_jcc xc lbl k) <= list_length_z k + 2.
Proof.
  intros. unfold mk_jcc. destruct xc; repeat rewrite list_length_z_cons; lia.
Qed.

(** [mk_sel] has a sequence of conditional moves for every supported
  condition. *)

Lemma mk_sel_ok:
  forall cond rd r2 k, sel_condition_supported cond ->
  exists k1, mk_sel (testcond_for_condition cond) rd r2 k = OK k1
          /\ list_length_z k1 <= list_length_z k + 2.
Proof.
  intros cond rd r2 k SUP.
  destruct cond as [c | c | c n | c n | c | c | c n | c n | c | c | c | c | n | n];
  try destruct c; simpl in SUP; try contradiction; simpl; CodeOK.
Qed.

(** * Stack slots *)

(** [loadind] and [storeind] have one instruction for every type and
  register that satisfy [wf_slot_access]. *)

Lemma loadind_ok:
  forall base ofs ty dst k, wf_slot_access ty dst ->
  exists c, loadind base ofs ty dst k = OK c
         /\ list_length_z c = list_length_z k + 1.
Proof.
  intros base ofs ty dst k WF. unfold wf_slot_access in WF. unfold loadind.
  destruct ty; destruct (preg_of dst); simpl in WF; try contradiction;
  try rewrite WF; simpl; CodeOK.
Qed.

Lemma storeind_ok:
  forall src base ofs ty k, wf_slot_access ty src ->
  exists c, storeind src base ofs ty k = OK c
         /\ list_length_z c = list_length_z k + 1.
Proof.
  intros src base ofs ty k WF. unfold wf_slot_access in WF. unfold storeind.
  destruct ty; destruct (preg_of src); simpl in WF; try contradiction;
  try rewrite WF; simpl; CodeOK.
Qed.

(** The second load of [Mgetparam], of the type [Tptr] into [AX],
  succeeds whatever the size of the pointers. *)

Lemma loadind_Tptr_AX:
  forall base ofs k,
  exists c, loadind base ofs Tptr AX k = OK c
         /\ list_length_z c = list_length_z k + 1.
Proof.
  intros. unfold loadind, Tptr. destruct Archi.ptr64; simpl; CodeOK.
Qed.

(** * Operations *)

(** [transl_op] succeeds on every operation that satisfies [wf_op],
  and adds at most four instructions.  Five operations come first: the
  move, whose clause is a disjunction; the two address computations
  and the comparison, whose clauses leave the number of arguments to
  [wf_addressing] and to [wf_condition]; the select. *)

Lemma transl_op_Omove:
  forall args res k, wf_op Omove args res ->
  exists c, transl_op Omove args res k = OK c
         /\ list_length_z c <= list_length_z k + 4.
Proof.
  intros args res k WF.
  destruct args as [ | a1 [ | a2 args]]; simpl in WF; try contradiction.
  simpl. unfold mk_mov.
  destruct WF as [[[i1 P1] [i2 P2]] | [[f1 P1] [f2 P2]]]; rewrite P1, P2; CodeOK.
Qed.

Lemma transl_op_Olea:
  forall addr args res k, wf_op (Olea addr) args res ->
  exists c, transl_op (Olea addr) args res k = OK c
         /\ list_length_z c <= list_length_z k + 4.
Proof.
  intros addr args res k WF. simpl in WF. destruct WF as [WA R].
  destruct (transl_addressing_ok addr args WA) as [am E].
  destruct (int_register_ireg_of res R) as [r E1].
  simpl. rewrite E. simpl. rewrite E1. simpl. CodeOK.
Qed.

Lemma transl_op_Oleal:
  forall addr args res k, wf_op (Oleal addr) args res ->
  exists c, transl_op (Oleal addr) args res k = OK c
         /\ list_length_z c <= list_length_z k + 4.
Proof.
  intros addr args res k WF. simpl in WF. destruct WF as [WA R].
  destruct (transl_addressing_ok addr args WA) as [am E].
  destruct (int_register_ireg_of res R) as [r E1].
  simpl. rewrite E. simpl. rewrite E1. simpl.
  destruct (normalize_addrmode_64 am) as [am' [delta | ]]; CodeOK.
Qed.

Lemma transl_op_Ocmp:
  forall cond args res k, wf_op (Ocmp cond) args res ->
  exists c, transl_op (Ocmp cond) args res k = OK c
         /\ list_length_z c <= list_length_z k + 4.
Proof.
  intros cond args res k WF. simpl in WF. destruct WF as [R WC].
  destruct (int_register_ireg_of res R) as [r E].
  simpl. rewrite E. simpl.
  destruct (transl_cond_ok cond args (mk_setcc (testcond_for_condition cond) r k) WC)
    as [c [T L]].
  exists c; split. exact T.
  generalize (mk_setcc_length (testcond_for_condition cond) r k). lia.
Qed.

Lemma transl_op_Osel:
  forall cond ty args res k, wf_op (Osel cond ty) args res ->
  exists c, transl_op (Osel cond ty) args res k = OK c
         /\ list_length_z c <= list_length_z k + 4.
Proof.
  intros cond ty args res k WF.
  destruct args as [ | a1 [ | a2 args']]; simpl in WF; try contradiction.
  destruct WF as [EQ [R [R2 D]]]. subst a1.
  destruct (int_register_ireg_of res R) as [r E].
  destruct (int_register_ireg_of a2 R2) as [r2 E2].
  simpl. destruct (mreg_eq res res); [ | congruence].
  rewrite E. simpl. rewrite E2. simpl. unfold transl_sel.
  destruct (ireg_eq r r2) as [EQ | NEQ].
  - (* one register for the two arms: a move *)
    CodeOK.
  - (* two registers: the condition is supported *)
    destruct D as [D | [SUP WC]].
    + subst a2. congruence.
    + destruct (mk_sel_ok cond r r2 k SUP) as [k1 [M L1]]. rewrite M. simpl.
      destruct (transl_cond_ok cond args' k1 WC) as [c [T L]].
      exists c; split. exact T. lia.
Qed.

(** The other operations.  The clause of [wf_op] gives the number of
  arguments, the equalities between registers that [transl_op] asserts
  and the class of the registers that it passes to [ireg_of] and to
  [freg_of]. *)

Lemma transl_op_ok:
  forall op args res k, wf_op op args res ->
  exists c, transl_op op args res k = OK c
         /\ list_length_z c <= list_length_z k + 4.
Proof.
  intros op args res k WF.
  destruct op;
  try (apply transl_op_Omove; assumption);
  try (apply transl_op_Olea; assumption);
  try (apply transl_op_Oleal; assumption);
  try (apply transl_op_Ocmp; assumption);
  try (apply transl_op_Osel; assumption);
  destruct args as [ | a1 [ | a2 [ | a3 args]]]; simpl in WF; try contradiction;
  repeat match goal with H: _ /\ _ |- _ => destruct H end; subst;
  simpl;
  repeat match goal with
         | |- context [mreg_eq ?x ?y] => destruct (mreg_eq x y); [simpl | congruence]
         end;
  UseRegs;
  try unfold mk_shrximm; try unfold mk_shrxlimm; try unfold mk_intconv; simpl;
  SplitIfs; CodeOK.
Qed.

(** * Instructions *)

(** [transl_instr] succeeds on every instruction that satisfies
  [wf_instr], and adds at most four instructions. *)

Lemma transl_instr_ok:
  forall f i axp k, wf_instr i ->
  exists c, transl_instr f i axp k = OK c
         /\ list_length_z c <= list_length_z k + 4.
Proof.
  intros f i axp k WF.
  destruct i as [ofs ty dst | src ofs ty | ofs ty dst | op args res
                 | chunk addr args dst | chunk addr args src | sig ros | sig ros
                 | ef args res | lbl | lbl | cond args lbl | arg tbl | ];
  simpl in WF; simpl.
  - (* Mgetstack *)
    destruct (loadind_ok RSP ofs ty dst k WF) as [c [E L]].
    exists c; split. exact E. lia.
  - (* Msetstack *)
    destruct (storeind_ok src RSP ofs ty k WF) as [c [E L]].
    exists c; split. exact E. lia.
  - (* Mgetparam *)
    destruct (loadind_ok RAX ofs ty dst k WF) as [c1 [E1 L1]].
    destruct axp.
    + exists c1; split. exact E1. lia.
    + rewrite E1. simpl.
      destruct (loadind_Tptr_AX RSP (fn_link_ofs f) c1) as [c [E L]].
      exists c; split. exact E. lia.
  - (* Mop *)
    apply transl_op_ok; assumption.
  - (* Mload *)
    destruct WF as [WA WC]. destruct (transl_addressing_ok addr args WA) as [am E].
    unfold transl_load. rewrite E. simpl.
    destruct chunk; simpl in WC; try contradiction; simpl; UseRegs; CodeOK.
  - (* Mstore *)
    destruct WF as [WA WC]. destruct (transl_addressing_ok addr args WA) as [am E].
    unfold transl_store. rewrite E. simpl.
    destruct chunk; simpl in WC; try contradiction; simpl; UseRegs;
    try unfold mk_storebyte; SplitIfs; CodeOK.
  - (* Mcall *)
    destruct ros as [r | id]; simpl in WF; simpl; UseRegs; CodeOK.
  - (* Mtailcall *)
    destruct ros as [r | id]; simpl in WF; simpl; UseRegs; CodeOK.
  - (* Mbuiltin *)
    CodeOK.
  - (* Mlabel *)
    CodeOK.
  - (* Mgoto *)
    CodeOK.
  - (* Mcond *)
    destruct (transl_cond_ok cond args (mk_jcc (testcond_for_condition cond) lbl k) WF)
      as [c [E L]].
    exists c; split. exact E.
    generalize (mk_jcc_length (testcond_for_condition cond) lbl k). lia.
  - (* Mjumptable *)
    UseRegs; CodeOK.
  - (* Mreturn *)
    CodeOK.
Qed.

(** * Functions *)

(** [transl_code] succeeds on a code of well-formed instructions, and
  returns at most four instructions for each of them. *)

Lemma transl_code_ok:
  forall f il axp, Forall wf_instr il ->
  exists c, transl_code f il axp = OK c
         /\ list_length_z c <= 4 * list_length_z il.
Proof.
  induction il as [ | i il IH]; intros axp WF.
  - exists nil; split. reflexivity. unfold list_length_z; simpl; lia.
  - inversion WF as [ | i' il' WI WL]; subst.
    destruct (IH (it1_is_parent axp i) WL) as [c1 [E1 L1]].
    destruct (transl_instr_ok f i axp c1 WI) as [c [E L]].
    exists c; split.
    + cbn [transl_code]. rewrite E1. exact E.
    + rewrite list_length_z_cons. lia.
Qed.

(** The code of the translated function is this code after
  [Pallocframe], and [wf_code_size] makes it pass the size test. *)

Lemma transf_function_ok:
  forall f, wf_function f -> exists tf, transf_function f = OK tf.
Proof.
  intros f [WI WS].
  destruct (transl_code_ok f (Mach.fn_code f) true WI) as [c [E L]].
  unfold transf_function, transl_function.
  rewrite transl_code'_transl_code, E. cbn [bind Asm.fn_code].
  match goal with |- context [zlt ?a ?b] => destruct (zlt a b) as [LT | GE] end.
  - rewrite list_length_z_cons in LT. lia.
  - eexists; reflexivity.
Qed.

(** * Programs *)

Theorem transf_program_complete_proved: transf_program_complete.
Proof.
  unfold transf_program_complete, accepts. intros p WF.
  unfold Asmgen.transf_program, transf_fundef.
  apply transform_partial_program_succeeds_pred with (P := wf_function).
  - exact transf_function_ok.
  - exact WF.
Qed.
