(** Limits of the back end: a predicate on RTL programs. *)

Require Import Coqlib Maps Errors AST RTL.
Require Tailcallcomplete.
Require Export RTLsize.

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

(** [RTLsize], which this file exports, defines the size of a function
  ([function_size]), the number of its debug variables
  ([debug_var_count]), the clause on the size for a budget [B]
  ([wf_size B]), the function that decides it ([wf_size_dec]) and the
  budget of the back end ([size_budget]).  These definitions are in
  a file of their own because [Inlining] tests the clause.

  The clause on the size is needed by [Stacking], [Asmgen] and
  [Debugvar]: their tests are the bounds [frame_bounded],
  [code_size_bounded] and [debug_analysis_bounded] of
  [Tunnelingcomplete.wf_function].  The clause is a product, as two
  of these bounds are: [debug_analysis_bounded] bounds the number
  of labels times the number of debug variables plus one, and
  [code_size_bounded] counts with every instruction the two
  instructions per debug variable that [Debugvar] can insert after
  it.  The debug variables are those of the builtins [EF_debug 2], as
  [CleanupLabelscomplete.debug_setvar_ident] says of Linear code.
  [RTLlimitscomplete_bounds] proves the arithmetic that takes the
  clause at the budget [size_budget] to the three bounds, for LTL code
  whose size is within a constant factor of the size of [f].

  The budget [size_budget] is [PrimIter.num_iterations], the number
  of steps within which the analysis of [Debugvar] ends, which
  [Tunnelingcomplete.debug_analysis_bounded] compares with the number
  of labels times the number of debug variables plus one. *)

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

(** * Checker *)

(** The functions of this section check the clause on the signatures,
  and with [wf_size_dec] the predicate: each returns [true] only if
  what it checks holds.  [RTLlimitscomplete_checker] proves it, and
  proves that [check_limits] is sound: if it returns [true], the
  predicate holds. *)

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
