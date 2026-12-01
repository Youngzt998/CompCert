(** Limits of the back end: a predicate on RTL programs. *)

Require Import Coqlib Maps Errors AST Iteration RTL.
Require Tailcallcomplete.

(** The passes that follow register allocation fail on a function that
  is too large: [Stacking] tests the size of the stack frame, [Asmgen]
  tests the size of the code, and the analysis of [Debugvar] ends
  within a fixed number of steps.  [Tunnelingcomplete.wf_function],
  the predicate of LTL, states these three bounds, and on a 64-bit
  target its clause on the instructions excludes an access to a stack
  slot of type [Tany32].  [Tailcallcomplete.wf_program], the predicate
  of well-formedness of RTL, has no clause on the number of
  instructions of a function nor on the types of the arguments of a
  signature.

  This file defines [wf_limits], a predicate on RTL programs that is
  stated beside [Tailcallcomplete.wf_program].  It is a conjunction of
  two clauses on every internal function.  The file also defines
  [check_limits], a function that checks the predicate, and
  [keeps_limits], the form of the statement that a pass over RTL keeps
  the predicate for every budget.  The statements are in
  [RTLlimitscomplete]. *)

(** * The size of a function *)

(** The weight of an instruction: one plus the larger of four and the
  number of registers that the instruction reads.  [CSE] replaces the
  arguments of an operation, of an addressing mode or of a condition
  by the arguments of the operation that computes one of them.  In a
  well-typed function the instruction that it builds reads at most
  four registers, so the floor of four keeps this replacement from
  increasing the weight. *)

Definition instr_weight (i: instruction) : Z :=
  1 + Z.max 4 (list_length_z (instr_uses i)).

(** The sum of the weights of the instructions of a code. *)

Definition code_weight (c: code) : Z :=
  PTree.fold (fun n pc i => n + instr_weight i) c 0.

(** The size of a function: the number of its parameters plus the
  weights of its instructions. *)

Definition function_size (f: function) : Z :=
  list_length_z f.(fn_params) + code_weight f.(fn_code).

(** The variable that a builtin [EF_debug 2] names.  The states of the
  analysis of [Debugvar] hold the variables of these builtins, as
  [CleanupLabelscomplete.debug_setvar_ident] says of Linear code. *)

Definition debug_setvar_ident (i: instruction) : list ident :=
  match i with
  | Ibuiltin (EF_debug 2%positive v _) _ _ _ => v :: nil
  | _ => nil
  end.

(** The set of these variables in a code, built in one traversal of
  the code. *)

Definition debug_vars (c: code) : PTree.t unit :=
  PTree.fold (fun s pc i =>
                fold_left (fun s v => PTree.set v tt s) (debug_setvar_ident i) s)
             c (PTree.empty unit).

(** The number of these variables in a function. *)

Definition debug_var_count (f: function) : Z :=
  list_length_z (PTree.elements (debug_vars f.(fn_code))).

(** The clause on the size, for a budget [B].  Needed by [Stacking],
  [Asmgen] and [Debugvar]: their tests are the bounds [frame_bounded],
  [code_size_bounded] and [debug_analysis_bounded] of
  [Tunnelingcomplete.wf_function].  The clause is a product, as two
  of these bounds are: [debug_analysis_bounded] bounds the number
  of labels times the number of debug variables plus one, and
  [code_size_bounded] counts with every instruction the two
  instructions per debug variable that [Debugvar] can insert after
  it.  [RTLlimitscomplete_bounds] proves the arithmetic that takes the
  clause at the budget [size_budget] to the three bounds, for LTL code
  whose size is within a constant factor of the size of [f]. *)

Definition wf_size (B: Z) (f: function) : Prop :=
  (function_size f + 1) * (debug_var_count f + 1) + 2 <= B.

(** * The signatures *)

(** No argument of the signature [sg] has the type [Xany32]. *)

Definition sig_no_any32 (sg: signature) : Prop :=
  ~ In Xany32 sg.(sig_args).

(** The condition on the signature of a call or of a tail call. *)

Definition instr_sig_ok (i: instruction) : Prop :=
  match i with
  | Icall sg _ _ _ _ | Itailcall sg _ _ => sig_no_any32 sg
  | _ => True
  end.

(** The clause on the signatures: the signature of the function and
  the signatures of its calls and tail calls have no argument of type
  [Xany32].  Needed by [Asmgen]: the calling conventions pass an
  argument for which no register is left in a stack slot of the type
  of this argument ([Conventions1.loc_arguments]), and on a 64-bit
  target [Asmgencomplete.wf_slot_access] has no access to a slot of
  type [Tany32]. *)

Definition wf_sigs (f: function) : Prop :=
  sig_no_any32 f.(fn_sig)
  /\ (forall pc i, f.(fn_code)!pc = Some i -> instr_sig_ok i).

(** * The predicate *)

(** A function is within the limits for the budget [B] if it satisfies
  the two clauses. *)

Record wf_limits_function (B: Z) (f: function) : Prop :=
  mk_wf_limits_function {
    wfl_size:           (**r needed by [Stacking], [Asmgen] and [Debugvar] *)
      wf_size B f;
    wfl_sigs:                                     (**r needed by [Asmgen] *)
      wf_sigs f
  }.

(** A program is within the limits for the budget [B] if its internal
  functions are. *)

Definition wf_limits (B: Z) (p: program) : Prop :=
  forall id f, In (id, Gfun (Internal f)) p.(prog_defs) -> wf_limits_function B f.

(** The budget of the back end: [PrimIter.num_iterations], the number
  of steps within which the analysis of [Debugvar] ends, which
  [Tunnelingcomplete.debug_analysis_bounded] compares with the number
  of labels times the number of debug variables plus one. *)

Definition size_budget : Z := Zpos PrimIter.num_iterations.

(** * Checker *)

(** The functions of this section check the clauses: each returns
  [true] only if its clause holds.  [RTLlimitscomplete_checker] proves
  it, and proves that [check_limits] is sound: if it returns [true],
  the predicate holds. *)

Definition wf_size_dec (B: Z) (f: function) : bool :=
  zle ((function_size f + 1) * (debug_var_count f + 1) + 2) B.

Definition sig_no_any32_dec (sg: signature) : bool :=
  negb (existsb (fun t => match t with Xany32 => true | _ => false end) sg.(sig_args)).

Definition instr_sig_ok_dec (i: instruction) : bool :=
  match i with
  | Icall sg _ _ _ _ | Itailcall sg _ _ => sig_no_any32_dec sg
  | _ => true
  end.

Definition wf_sigs_dec (f: function) : bool :=
  sig_no_any32_dec f.(fn_sig)
  && PTree.fold (fun b pc i => b && instr_sig_ok_dec i) f.(fn_code) true.

Definition check_limits_function (B: Z) (f: function) : bool :=
  wf_size_dec B f && wf_sigs_dec f.

(** [check_limits B p] returns [true] only if the program [p]
  satisfies [wf_limits B p]. *)

Definition check_limits (B: Z) (p: program) : bool :=
  forallb (fun idg => match idg with
                      | (_, Gfun (Internal f)) => check_limits_function B f
                      | _ => true
                      end) p.(prog_defs).

(** * Preservation by a pass *)

(** [keeps_limits transf]: for every budget [B], when the pass
  [transf] succeeds on a well-formed RTL program that is within the
  limits for [B], its output is within the limits for [B].  The
  success of the pass and the well-formedness of its output are the
  completeness statement of the pass; [RTLlimitscomplete_join] joins
  the two statements. *)

Definition keeps_limits (transf: program -> res program) : Prop :=
  forall B p p',
  Tailcallcomplete.wf_program p -> wf_limits B p ->
  transf p = OK p' -> wf_limits B p'.
