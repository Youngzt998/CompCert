(** Completeness of the pass [CleanupLabels]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import Integers AST Iteration.
Require Import Op Machregs Locations Conventions Asm.
Require Import Bounds Stacklayout Lineartyping Linear.
Require Import Asmgencomplete.
Require CleanupLabels.

(** The conditions under which [Asmgen] translates the registers, the
    slots, the addressing modes, the conditions and the operations of an
    instruction ([int_register], [xmm_register], [wf_slot_access],
    [wf_addressing], [wf_condition], [wf_op]) are defined in
    [Asmgencomplete].  [wf_instr], [debug_var_count] and
    [code_size_fits], defined below, are also used by the predicate of
    LTL ([Tunnelingcomplete]), on the image in Linear of LTL code. *)

(** Needed by [Asmgen]: the data register of a load or a store has the class of the chunk. *)

Definition wf_data_reg (chunk: memory_chunk) (r: mreg) : Prop :=
  match chunk with
  | Mbool | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned
  | Mint32 | Mint64 => int_register r
  | Mfloat32 | Mfloat64 => xmm_register r
  | Many32 | Many64 => False
  end.

(** Needed by [Asmgen]: [transl_instr] succeeds on the Mach instructions that [Stacking]
    builds from [i]. *)

Definition wf_instr (i: instruction) : Prop :=
  match i with
  | Lgetstack sl ofs ty r => wf_slot_access ty r
  | Lsetstack r sl ofs ty => wf_slot_access ty r
  | Lop op args res => wf_op op args res
  | Lload chunk addr args dst => wf_addressing addr args /\ wf_data_reg chunk dst
  | Lstore chunk addr args src => wf_addressing addr args /\ wf_data_reg chunk src
  | Lcall _ (inl r) | Ltailcall _ (inl r) => int_register r
  | Lcond cond args _ => wf_condition cond args
  | Ljumptable arg _ => int_register arg
  | _ => True
  end.

(** Needed by [Debugvar]: the labels for which its analysis records a state. *)

Definition labels_of_instr (i: instruction) : list label :=
  match i with
  | Llabel l | Lgoto l | Lcond _ _ l => l :: nil
  | Ljumptable _ tbl => tbl
  | _ => nil
  end.

(** The number of these labels in a function. *)

Definition label_count (f: function) : Z :=
  list_length_z (nodup peq (flat_map labels_of_instr f.(fn_code))).

(** Needed by [Debugvar]: the variables that enter the states of its analysis are those of
    the builtins [EF_debug 2]. *)

Definition debug_setvar_ident (i: instruction) : list ident :=
  match i with
  | Lbuiltin (EF_debug 2%positive v _) _ _ => v :: nil
  | _ => nil
  end.

(** The number of these variables in a function. *)

Definition debug_var_count (f: function) : Z :=
  list_length_z (nodup peq (flat_map debug_setvar_ident f.(fn_code))).

(** Needed by [Asmgen]: the number of callee-save registers, a bound on the number of
    registers that [Stacking] saves and restores. *)

Definition callee_save_count : Z :=
  list_length_z (filter is_callee_save all_mregs).

(** Needed by [Asmgen]: [n] Linear instructions, each followed by at most [k - 1]
    instructions that [Debugvar] inserts, give Mach code within the bound of its size test.
    [Stacking] produces at most one Mach instruction per Linear instruction, the saves of
    the callee-save registers at the entry and their restores before every [Mtailcall] and
    [Mreturn].  [Asmgen] produces at most four instructions per Mach instruction, after one
    [Pallocframe]. *)

Definition code_size_fits (k n: Z) : Prop :=
  4 * (callee_save_count + (1 + callee_save_count) * (k * n)) + 1 <= Ptrofs.max_unsigned.

(** The clauses that [Stacking] and [Asmgen] need; [k] bounds the growth of the
    code before [Stacking]. *)

Record wf_function_gen (k: Z) (f: function) : Prop :=
  mk_wf_function_gen {

(** Needed by [Stacking]: the function passes the type check of Linear code. *)
  wf_typing:
    Lineartyping.wt_function f = true;

(** Needed by [Stacking]: the size of the activation record is within its bound. *)
  wf_frame_size:
    fe_size (make_env (function_bounds f)) <= Ptrofs.max_unsigned;

(** Needed by [Asmgen]: every instruction has a translation. *)
  wf_instrs:
    Forall wf_instr f.(fn_code);

(** Needed by [Asmgen]: the size of the assembly code is within its bound. *)
  wf_code_size:
    code_size_fits k (list_length_z f.(fn_code))
}.

(** Well-formed functions before [Debugvar], which inserts after each instruction
    at most two instructions per variable. *)

Record wf_function (f: function) : Prop :=
  mk_wf_function {

(** Needed by [Stacking] and [Asmgen]: the clauses above, with the growth of the
    code under [Debugvar]. *)
  wf_gen:
    wf_function_gen (1 + 2 * debug_var_count f) f;

(** Needed by [Debugvar]: the analysis ends within its bound on iterations. *)
  wf_debug_budget:
    label_count f * (debug_var_count f + 1) + 2 <= Zpos PrimIter.num_iterations
}.

(** Well-formed functions after [Debugvar]. *)

Definition wf_function_expanded (f: function) : Prop :=
  wf_function_gen 1 f.

(** Well-formed programs: the input of [CleanupLabels] and of [Debugvar]. *)

Definition wf_program (p: program) : Prop :=
  forall id f, In (id, Gfun (Internal f)) p.(prog_defs) -> wf_function f.

(** Well-formed programs after [Debugvar]: the input of [Stacking]. *)

Definition wf_program_expanded (p: program) : Prop :=
  forall id f, In (id, Gfun (Internal f)) p.(prog_defs) -> wf_function_expanded f.

(** Completeness of [CleanupLabels]: the pass, which cannot fail, maps a well-formed
    program to a well-formed program.  Every function that the pass calls has a
    definition, so the statement has no hypothesis. *)

Definition transf_program_complete : Prop :=
  preserves wf_program CleanupLabels.transf_program wf_program.
