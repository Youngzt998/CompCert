(** Completeness of the pass [Tailcall]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import Maps Iteration AST Integers Builtins Op RTL RTLtyping.
Require Import Asmgencomplete.

(** * Well-formed RTL programs *)

(** [wf_program] is the predicate of well-formedness of RTL.  It is a
  conjunction of clauses about the program alone.  Every clause is
  there because a later pass needs it in order to succeed or to produce
  a well-formed program; the comment of a clause names that pass. *)

(** ** Clauses on the global definitions *)

(** The clauses on the global definitions are defined in
  [Completeness]: [public_defined], [defs_count_bounded] and
  [init_refs_ok], with [global_usable] and [call_usable], the
  conditions on the identifiers that the instructions name. *)

(** ** Clauses on the instructions *)

(** [wf_chunk] and [wf_operation], the clauses on a memory chunk and
  on an operation, are defined in [Asmgencomplete]. *)

(** The instructions of a well-formed function.  The validator of
  [Allocation] refuses a builtin whose result is split in two registers. *)

Definition wf_instr (i: instruction) : Prop :=
  match i with
  | Iop op _ _ _ =>                    (**r needed by [Constprop] and [Asmgen] *)
      wf_operation op
  | Iload chunk _ _ _ _ | Istore chunk _ _ _ _ =>     (**r needed by [Asmgen] *)
      wf_chunk chunk
  | Ibuiltin _ _ (BR_splitlong _ _) _ =>          (**r needed by [Allocation] *)
      False
  | _ => True
  end.

(** The global identifiers that an instruction names in its operation,
  in its addressing mode or in the arguments of its builtin. *)

Definition instr_globals (i: instruction) : list ident :=
  match i with
  | Iop op _ _ _ => globals_operation op
  | Iload _ addr _ _ _ | Istore _ addr _ _ _ => globals_addressing addr
  | Ibuiltin _ args _ _ => globals_of_builtin_args args
  | _ => nil
  end.

(** The function that a call or a tail call names is usable with the
  signature of the instruction.  [Inlining] turns a tail call of a
  function that it copies into a call, so the clause covers both. *)

Definition instr_calls_usable (p: program) (i: instruction) : Prop :=
  match i with
  | Icall sg (inr id) _ _ _ | Itailcall sg (inr id) _ => call_usable p id sg
  | _ => True
  end.

(** ** Well-formed functions and programs *)

(** A function is well formed if it is well typed, its instructions
  are well formed and its stack block is of bounded size. *)

Record wf_function (f: function) : Prop :=
  mk_wf_function {
    wf_typing:                                    (**r needed by [Allocation] *)
      exists env, RTLtyping.wt_function f env;
    wf_instrs:             (**r needed by [Constprop], [Allocation] and [Asmgen] *)
      forall pc i, f.(fn_code)!pc = Some i -> wf_instr i;
    wf_stacksize:                     (**r needed by [Inlining] and [Stacking] *)
      f.(fn_stacksize) <= Ptrofs.max_signed
}.

(** The identifiers named by the instructions of [f] are usable.
  Needed by [Unusedglob] and [CSE]. *)

Definition references_usable (p: program) (f: function) : Prop :=
  forall pc i,
  f.(fn_code)!pc = Some i ->
  (forall id, In id (instr_globals i) -> global_usable p id)
  /\ instr_calls_usable p i.

(** A program is well formed if its internal functions are well formed
  and name usable identifiers, and its global definitions satisfy the
  clauses above. *)

Definition wf_program (p: program) : Prop :=
  (forall id f, In (id, Gfun (Internal f)) p.(prog_defs) ->
     wf_function f /\ references_usable p f)
  /\ public_defined p
  /\ init_refs_ok p
  /\ defs_count_bounded p.

(** * Completeness of the pass *)

Require Tailcall.

(** The pass cannot fail: [Tailcall.transf_program] has type
  [RTL.program -> RTL.program].  The statement is that it maps a
  well-formed RTL program to a well-formed RTL program.

  The compiler applies the pass under [total_if Compopts.optim_tailcalls]:
  when the flag is off, it leaves the program unchanged.

  The pass reads [Archi.win64], which is declared without a definition,
  through [Conventions.tailcall_is_possible].  A call becomes a tail
  call only if this test succeeds on its signature, which gives the
  premise [tailcall_possible] of the typing rule [RTLtyping.wt_Itailcall]
  for either value of [Archi.win64].  The statement therefore has no
  hypothesis. *)

Definition transf_program_complete : Prop :=
  preserves wf_program Tailcall.transf_program wf_program.
