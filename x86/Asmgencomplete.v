(** Completeness of the pass [Asmgen]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import AST Integers Op Machregs Mach Asm.
Require Asmgen.

(** * Well-formed Mach programs *)

(** Mach has no typing judgment.  The definitions below state, case by
  case, the conditions under which the translation functions of
  [Asmgen] return no error.

  [int_register], [xmm_register], [wf_slot_access], [wf_addressing],
  [wf_condition], [sel_condition_supported] and [wf_op] are also used
  by the predicate of Linear ([CleanupLabelscomplete]) and, through
  it, by the predicate of LTL ([Tunnelingcomplete]), for the Linear
  code from which [Stacking] produces the Mach instructions.
  [wf_chunk] is used by the predicates of Csharpminor, Cminor,
  CminorSel and RTL ([Cminorgencomplete], [Selectioncomplete],
  [RTLgencomplete], [Tailcallcomplete]), and [wf_operation] by those
  of CminorSel and RTL. *)

(** Needed by [Asmgen]: [ireg_of] succeeds on [r]. *)

Definition int_register (r: mreg) : Prop := exists ir, preg_of r = IR ir.

(** Needed by [Asmgen]: [freg_of] succeeds on [r]. *)

Definition xmm_register (r: mreg) : Prop := exists fr, preg_of r = FR fr.

(** Needed by [Asmgen]: [loadind] and [storeind] accept [ty] with [r],
  that is, have an instruction for this pair. *)

Definition wf_slot_access (ty: typ) (r: mreg) : Prop :=
  match ty, preg_of r with
  | Tint, IR _ | Tlong, IR _ => True
  | Tsingle, FR _ | Tsingle, ST0 | Tfloat, FR _ | Tfloat, ST0 => True
  | Tany32, IR _ => Archi.ptr64 = false
  | Tany64, IR _ => Archi.ptr64 = true
  | Tany64, FR _ => True
  | _, _ => False
  end.

(** Needed by [Asmgen]: [transl_addressing] succeeds on [addr] and [args]. *)

Definition wf_addressing (addr: addressing) (args: list mreg) : Prop :=
  length args = length (type_of_addressing addr) /\ Forall int_register args.

(** Needed by [Asmgen]: [transl_cond] succeeds on [c] and [args]. *)

Definition wf_condition (c: condition) (args: list mreg) : Prop :=
  length args = length (type_of_condition c)
  /\ match c with
     | Ccompf _ | Cnotcompf _ | Ccompfs _ | Cnotcompfs _ => Forall xmm_register args
     | _ => Forall int_register args
     end.

(** Needed by [Asmgen]: [mk_sel] has an instruction sequence, a
  conditional move, for the condition [c] of a select. *)

Definition sel_condition_supported (c: condition) : Prop :=
  match c with
  | Ccompf Cne | Ccompfs Cne | Cnotcompf Ceq | Cnotcompfs Ceq => False
  | _ => True
  end.

(** The two definitions below are the conditions on a memory chunk and
  on an operation that do not mention the registers.  They are for the
  languages that precede register allocation. *)

(** Needed by [Asmgen]: it has no instruction for a load or a store
  with the chunk [Many32] or [Many64].  The other chunks are those for
  which [Asmgen] has a load and a store instruction, up to the
  renaming of chunks done by [Stacking]. *)

Definition wf_chunk (chunk: memory_chunk) : Prop :=
  chunk <> Many32 /\ chunk <> Many64.

(** The clause on an operation.  [Asmgen] has no instruction for
  [Omakelong] and [Ohighlong], and translates a select between integer
  registers on a supported condition.  [Constprop] replaces a 32-bit
  address computation of a symbol or of the stack by the 64-bit one,
  [Oleal], whose result has the type [Tlong]. *)

Definition wf_operation (op: operation) : Prop :=
  match op with
  (* Needed by [Asmgen]: [transl_op] has no case for these operations. *)
  | Omakelong | Ohighlong => False
  (* Needed by [Constprop]: it replaces them by operations of type [Tlong]. *)
  | Olea (Aglobal _ _) | Olea (Ainstack _) => False
  (* Needed by [Asmgen]: a select is translated on integer registers alone. *)
  | Osel c ty => (ty = Tint \/ ty = Tlong) /\ sel_condition_supported c
  | _ => True
  end.

(** Needed by [Asmgen]: [transl_op] succeeds on [op], [args] and [res]. *)

Definition wf_op (op: operation) (args: list mreg) (res: mreg) : Prop :=
  match op, args with
  | Omove, a1 :: nil =>
      (int_register a1 /\ int_register res) \/ (xmm_register a1 /\ xmm_register res)
  | (Ointconst _ | Olongconst _ | Oindirectsymbol _), nil => int_register res
  | (Ofloatconst _ | Osingleconst _), nil => xmm_register res
  | (Ocast8signed | Ocast8unsigned | Ocast16signed | Ocast16unsigned
     | Ocast32signed | Ocast32unsigned), a1 :: nil =>
      int_register a1 /\ int_register res
  | (Oneg | Omulimm _ | Oandimm _ | Oorimm _ | Oxorimm _ | Onot
     | Oshlimm _ | Oshrimm _ | Oshruimm _ | Ororimm _
     | Olowlong | Onegl | Oaddlimm _ | Omullimm _ | Oandlimm _ | Oorlimm _ | Oxorlimm _
     | Onotl | Oshllimm _ | Oshrlimm _ | Oshrluimm _ | Ororlimm _), a1 :: nil =>
      a1 = res /\ int_register res
  | (Osub | Omul | Oand | Oor | Oxor | Oshldimm _
     | Osubl | Omull | Oandl | Oorl | Oxorl), a1 :: a2 :: nil =>
      a1 = res /\ int_register res /\ int_register a2
  | (Oshl | Oshr | Oshru | Oshll | Oshrl | Oshrlu), a1 :: a2 :: nil =>
      a1 = res /\ a2 = CX /\ int_register res
  | (Omulhs | Omulhu | Omullhs | Omullhu), a1 :: a2 :: nil =>
      a1 = AX /\ res = DX /\ int_register a2
  | (Odiv | Odivu | Odivl | Odivlu), a1 :: a2 :: nil =>
      a1 = AX /\ a2 = CX /\ res = AX
  | (Omod | Omodu | Omodl | Omodlu), a1 :: a2 :: nil =>
      a1 = AX /\ a2 = CX /\ res = DX
  | (Oshrximm _ | Oshrxlimm _), a1 :: nil =>
      a1 = AX /\ res = AX
  | (Olea addr | Oleal addr), _ =>
      wf_addressing addr args /\ int_register res
  | (Onegf | Oabsf | Onegfs | Oabsfs), a1 :: nil =>
      a1 = res /\ xmm_register res
  | (Oaddf | Osubf | Omulf | Odivf | Omaxf | Ominf
     | Oaddfs | Osubfs | Omulfs | Odivfs), a1 :: a2 :: nil =>
      a1 = res /\ xmm_register res /\ xmm_register a2
  | (Osingleoffloat | Ofloatofsingle), a1 :: nil =>
      xmm_register res /\ xmm_register a1
  | (Ointoffloat | Ointofsingle | Olongoffloat | Olongofsingle), a1 :: nil =>
      int_register res /\ xmm_register a1
  | (Ofloatofint | Osingleofint | Ofloatoflong | Osingleoflong), a1 :: nil =>
      xmm_register res /\ int_register a1
  | Ocmp c, _ =>
      int_register res /\ wf_condition c args
  | Osel c ty, a1 :: a2 :: args' =>
      a1 = res /\ int_register res /\ int_register a2
      /\ (a2 = res \/ (sel_condition_supported c /\ wf_condition c args'))
  | _, _ => False
  end.

(** Needed by [Asmgen]: [transl_load] accepts [chunk] with register [dst]. *)

Definition wf_load_chunk (chunk: memory_chunk) (dst: mreg) : Prop :=
  match chunk with
  | Mint8unsigned | Mint8signed | Mint16unsigned | Mint16signed | Mint32 | Mint64 =>
      int_register dst
  | Mfloat32 | Mfloat64 => xmm_register dst
  | Mbool | Many32 | Many64 => False
  end.

(** Needed by [Asmgen]: [transl_store] accepts [chunk] with register [src]. *)

Definition wf_store_chunk (chunk: memory_chunk) (src: mreg) : Prop :=
  match chunk with
  | Mint8unsigned | Mint16unsigned | Mint32 | Mint64 => int_register src
  | Mfloat32 | Mfloat64 => xmm_register src
  | Mbool | Mint8signed | Mint16signed | Many32 | Many64 => False
  end.

(** Needed by [Asmgen]: [transl_instr] succeeds on [i]. *)

Definition wf_instr (i: Mach.instruction) : Prop :=
  match i with
  | Mgetstack ofs ty dst => wf_slot_access ty dst
  | Msetstack src ofs ty => wf_slot_access ty src
  | Mgetparam ofs ty dst => wf_slot_access ty dst
  | Mop op args res => wf_op op args res
  | Mload chunk addr args dst => wf_addressing addr args /\ wf_load_chunk chunk dst
  | Mstore chunk addr args src => wf_addressing addr args /\ wf_store_chunk chunk src
  | Mcall sig (inl r) | Mtailcall sig (inl r) => int_register r
  | Mcond cond args lbl => wf_condition cond args
  | Mjumptable arg tbl => int_register arg
  | Mcall _ (inr _) | Mtailcall _ (inr _) | Mbuiltin _ _ _
  | Mlabel _ | Mgoto _ | Mreturn => True
  end.

Record wf_function (f: Mach.function) : Prop :=
  mk_wf_function {
    (** Needed by [Asmgen]: [transl_code] succeeds on the code of [f]. *)
    wf_instrs:
      Forall wf_instr f.(Mach.fn_code);
    (** Needed by [Asmgen]: the size test of [transf_function].  In 64-bit
      mode ([Archi.ptr64 = true]), an instruction gives at most four
      instructions of Asm, and [Pallocframe] comes first. *)
    wf_code_size:
      4 * list_length_z f.(Mach.fn_code) + 1 <= Ptrofs.max_unsigned
}.

Definition wf_program (p: Mach.program) : Prop :=
  forall id f, In (id, Gfun (Internal f)) p.(prog_defs) -> wf_function f.

(** * Completeness of the pass *)

(** The statement: [Asmgen.transf_program] succeeds on every well-formed
  Mach program.  [Asmgen] is the last pass of the compiler, so its output
  carries no requirement.  Every function that the pass calls has a
  definition, so the statement has no hypothesis. *)

Definition transf_program_complete : Prop :=
  accepts wf_program Asmgen.transf_program.
