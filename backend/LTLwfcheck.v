(** Executable check of the well-formedness of LTL functions. *)

Require Import Coqlib Maps Integers AST Iteration.
Require Import Op Machregs Locations Conventions Asm.
Require Import Bounds Stacklayout LTL.
Require Linear Lineartyping.
Require Import Asmgencomplete CleanupLabelscomplete Tunnelingcomplete.

(** The predicate [Tunnelingcomplete.wf_function] defines the
  well-formed functions of LTL.  This file defines the function
  [check_function], which takes an LTL function and returns [true]
  only if the function satisfies this predicate.
  [Allocation.transf_function] applies it, through
  [Allocationtarget.check_wf], to the LTL function that the external
  register allocator returns.  The file [LTLwfchecksoundproof] proves
  that the check is sound.

  On x86 in 64-bit mode, the code of the pass [Allocation] therefore
  reads, through [check_function], the definitions [ltl_as_linear],
  [ltl_size] and [ltl_labels] of [Tunnelingcomplete] and the
  definitions [debug_setvar_ident] and [callee_save_count] of
  [CleanupLabelscomplete]: a change of one of these definitions is a
  change of the pass.

  The functions [f_dec] below decide the conditions [f] of
  [Asmgencomplete] and [CleanupLabelscomplete] on the registers of an
  instruction. *)

(** * The registers of an instruction *)

Definition int_register_dec (r: mreg) : bool :=
  match preg_of r with IR _ => true | _ => false end.

Definition xmm_register_dec (r: mreg) : bool :=
  match preg_of r with FR _ => true | _ => false end.

Definition wf_slot_access_dec (ty: typ) (r: mreg) : bool :=
  match ty, preg_of r with
  | Tint, IR _ | Tlong, IR _ => true
  | Tsingle, FR _ | Tsingle, ST0 | Tfloat, FR _ | Tfloat, ST0 => true
  | Tany32, IR _ => negb Archi.ptr64
  | Tany64, IR _ => Archi.ptr64
  | Tany64, FR _ => true
  | _, _ => false
  end.

Definition wf_addressing_dec (addr: addressing) (args: list mreg) : bool :=
  Nat.eqb (length args) (length (type_of_addressing addr))
  && forallb int_register_dec args.

Definition wf_condition_dec (c: condition) (args: list mreg) : bool :=
  Nat.eqb (length args) (length (type_of_condition c))
  && match c with
     | Ccompf _ | Cnotcompf _ | Ccompfs _ | Cnotcompfs _ => forallb xmm_register_dec args
     | _ => forallb int_register_dec args
     end.

Definition sel_condition_supported_dec (c: condition) : bool :=
  match c with
  | Ccompf Cne | Ccompfs Cne | Cnotcompf Ceq | Cnotcompfs Ceq => false
  | _ => true
  end.

Definition mreg_eqb (a b: mreg) : bool := proj_sumbool (mreg_eq a b).

Definition wf_op_dec (op: operation) (args: list mreg) (res: mreg) : bool :=
  match op, args with
  | Omove, a1 :: nil =>
      (int_register_dec a1 && int_register_dec res)
      || (xmm_register_dec a1 && xmm_register_dec res)
  | (Ointconst _ | Olongconst _ | Oindirectsymbol _), nil => int_register_dec res
  | (Ofloatconst _ | Osingleconst _), nil => xmm_register_dec res
  | (Ocast8signed | Ocast8unsigned | Ocast16signed | Ocast16unsigned
     | Ocast32signed | Ocast32unsigned), a1 :: nil =>
      int_register_dec a1 && int_register_dec res
  | (Oneg | Omulimm _ | Oandimm _ | Oorimm _ | Oxorimm _ | Onot
     | Oshlimm _ | Oshrimm _ | Oshruimm _ | Ororimm _
     | Olowlong | Onegl | Oaddlimm _ | Omullimm _ | Oandlimm _ | Oorlimm _ | Oxorlimm _
     | Onotl | Oshllimm _ | Oshrlimm _ | Oshrluimm _ | Ororlimm _), a1 :: nil =>
      mreg_eqb a1 res && int_register_dec res
  | (Osub | Omul | Oand | Oor | Oxor | Oshldimm _
     | Osubl | Omull | Oandl | Oorl | Oxorl), a1 :: a2 :: nil =>
      mreg_eqb a1 res && int_register_dec res && int_register_dec a2
  | (Oshl | Oshr | Oshru | Oshll | Oshrl | Oshrlu), a1 :: a2 :: nil =>
      mreg_eqb a1 res && mreg_eqb a2 CX && int_register_dec res
  | (Omulhs | Omulhu | Omullhs | Omullhu), a1 :: a2 :: nil =>
      mreg_eqb a1 AX && mreg_eqb res DX && int_register_dec a2
  | (Odiv | Odivu | Odivl | Odivlu), a1 :: a2 :: nil =>
      mreg_eqb a1 AX && mreg_eqb a2 CX && mreg_eqb res AX
  | (Omod | Omodu | Omodl | Omodlu), a1 :: a2 :: nil =>
      mreg_eqb a1 AX && mreg_eqb a2 CX && mreg_eqb res DX
  | (Oshrximm _ | Oshrxlimm _), a1 :: nil =>
      mreg_eqb a1 AX && mreg_eqb res AX
  | (Olea addr | Oleal addr), _ =>
      wf_addressing_dec addr args && int_register_dec res
  | (Onegf | Oabsf | Onegfs | Oabsfs), a1 :: nil =>
      mreg_eqb a1 res && xmm_register_dec res
  | (Oaddf | Osubf | Omulf | Odivf | Omaxf | Ominf
     | Oaddfs | Osubfs | Omulfs | Odivfs), a1 :: a2 :: nil =>
      mreg_eqb a1 res && xmm_register_dec res && xmm_register_dec a2
  | (Osingleoffloat | Ofloatofsingle), a1 :: nil =>
      xmm_register_dec res && xmm_register_dec a1
  | (Ointoffloat | Ointofsingle | Olongoffloat | Olongofsingle), a1 :: nil =>
      int_register_dec res && xmm_register_dec a1
  | (Ofloatofint | Osingleofint | Ofloatoflong | Osingleoflong), a1 :: nil =>
      xmm_register_dec res && int_register_dec a1
  | Ocmp c, _ =>
      int_register_dec res && wf_condition_dec c args
  | Osel c ty, a1 :: a2 :: args' =>
      mreg_eqb a1 res && int_register_dec res && int_register_dec a2
      && (mreg_eqb a2 res || (sel_condition_supported_dec c && wf_condition_dec c args'))
  | _, _ => false
  end.

Definition wf_data_reg_dec (chunk: memory_chunk) (r: mreg) : bool :=
  match chunk with
  | Mbool | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned
  | Mint32 | Mint64 => int_register_dec r
  | Mfloat32 | Mfloat64 => xmm_register_dec r
  | Many32 | Many64 => false
  end.

(** The condition [CleanupLabelscomplete.wf_instr] on an instruction
  of Linear. *)

Definition wf_instr_dec (i: Linear.instruction) : bool :=
  match i with
  | Linear.Lgetstack sl ofs ty r => wf_slot_access_dec ty r
  | Linear.Lsetstack r sl ofs ty => wf_slot_access_dec ty r
  | Linear.Lop op args res => wf_op_dec op args res
  | Linear.Lload chunk addr args dst =>
      wf_addressing_dec addr args && wf_data_reg_dec chunk dst
  | Linear.Lstore chunk addr args src =>
      wf_addressing_dec addr args && wf_data_reg_dec chunk src
  | Linear.Lcall _ (inl r) | Linear.Ltailcall _ (inl r) => int_register_dec r
  | Linear.Lcond cond args _ => wf_condition_dec cond args
  | Linear.Ljumptable arg _ => int_register_dec arg
  | _ => true
  end.

(** * The number of labels and of debug variables *)

(** [count_distinct l] is the number of distinct elements of the list
  [l], that is, the length of [nodup peq l].  It is computed in time
  [n log n] through a set. *)

Definition count_distinct (l: list positive) : Z :=
  list_length_z
    (PTree.elements (fold_left (fun s x => PTree.set x tt s) l (PTree.empty unit))).

(** * The check of a function *)

(** The five clauses of [Tunnelingcomplete.wf_function], in the order
  of its definition.  The image of the function in Linear is computed
  once. *)

Definition check_function (f: LTL.function) : bool :=
  let lf := ltl_as_linear f in
  let vars := count_distinct (flat_map debug_setvar_ident lf.(Linear.fn_code)) in
  Lineartyping.wt_function lf
  && zle (fe_size (make_env (function_bounds lf))) Ptrofs.max_unsigned
  && forallb wf_instr_dec lf.(Linear.fn_code)
  && zle (4 * (callee_save_count
               + (1 + callee_save_count) * ((1 + 2 * vars) * ltl_size f)) + 1)
         Ptrofs.max_unsigned
  && zle (count_distinct (ltl_labels f) * (vars + 1) + 2)
         (Zpos PrimIter.num_iterations).
