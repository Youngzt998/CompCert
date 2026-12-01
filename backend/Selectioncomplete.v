(** Completeness of the pass [Selection]: specification. *)

Require Import Coqlib Errors Completeness.
From Coq Require String.
Require Import Maps Integers Iteration AST Builtins Conventions.
Require Import Cminor.
Require Cminortyping SplitLong.
Require Import Asmgencomplete.

(** * Well-formed Cminor programs *)

(** The predicate [wf_program] is a conjunction of clauses about a
  Cminor program alone.  Each clause is there because a pass of the
  compiler, [Selection] or a later one, fails on a program that lacks
  it; the comment of a clause names that pass.  The clauses are stated
  for the x86-64 target. *)

(** ** Global definitions *)

(** The clauses on the global definitions do not depend on the language
  of the function bodies.  They are defined in [Completeness]:
  [public_defined], [defs_count_bounded] and [init_refs_ok], with
  [global_usable], the condition on the global identifiers that a
  function body refers to. *)

(** ** Memory chunks *)

(** [wf_chunk], the clause on a memory chunk, is defined in
  [Asmgencomplete]. *)

(** ** Runtime helper functions *)

(** Before it translates a function, [Selection] looks up the helper
  functions for 64-bit integer arithmetic, functions of the run-time
  library, by name and signature.  [helper_signatures] lists their
  names and their signatures, which are those of [SplitLong].  The
  predicates of the languages from CompCert C to Cminor use this
  list. *)

Definition helper_signatures : list (String.string * signature) :=
  (  ("__compcert_i64_dtos", SplitLong.sig_f_l)
  :: ("__compcert_i64_dtou", SplitLong.sig_f_l)
  :: ("__compcert_i64_stod", SplitLong.sig_l_f)
  :: ("__compcert_i64_utod", SplitLong.sig_l_f)
  :: ("__compcert_i64_stof", SplitLong.sig_l_s)
  :: ("__compcert_i64_utof", SplitLong.sig_l_s)
  :: ("__compcert_i64_sdiv", SplitLong.sig_ll_l)
  :: ("__compcert_i64_udiv", SplitLong.sig_ll_l)
  :: ("__compcert_i64_smod", SplitLong.sig_ll_l)
  :: ("__compcert_i64_umod", SplitLong.sig_ll_l)
  :: ("__compcert_i64_shl", SplitLong.sig_li_l)
  :: ("__compcert_i64_shr", SplitLong.sig_li_l)
  :: ("__compcert_i64_sar", SplitLong.sig_li_l)
  :: ("__compcert_i64_umulh", SplitLong.sig_ll_l)
  :: ("__compcert_i64_smulh", SplitLong.sig_ll_l)
  :: nil)%string.

(** [Selection] fails unless each helper function is declared, under
  some identifier, as an external function of the run-time library
  with this name and this signature.  The clause is stated for the
  languages whose function definitions have the type [AST.fundef F]:
  it is a clause of the predicates of Csharpminor
  ([Cminorgencomplete]) and of Cminor. *)

Definition helpers_declared {F: Type} (p: AST.program (AST.fundef F) unit) : Prop :=
  forall name sg, In (name, sg) helper_signatures ->
  exists id, (prog_defmap p)!id = Some (Gfun (External (EF_runtime name sg))).

(** ** Typing *)

(** [Selection] runs the type inference [Cminortyping.type_function] on
  every function and fails if the inference fails.  The clause is the
  relational type system of [Cminortyping], for some assignment of
  types to the identifiers.  [Cminortyping.wt_function] is not reused
  as such: it contains [type_function f = OK env], the success of the
  inference itself. *)

Definition wt_function (f: function) : Prop :=
  exists env: Cminortyping.typenv,
    map env f.(fn_params) = proj_sig_args f.(fn_sig)
    /\ Cminortyping.wt_stmt env f.(fn_sig).(sig_res) f.(fn_body).

(** ** Traversals of a function body *)

(** [expr_nodes P a]: [P] holds of [a] and of every subexpression of [a]. *)

Fixpoint expr_nodes (P: expr -> Prop) (a: expr) {struct a} : Prop :=
  P a /\
  match a with
  | Evar _ | Econst _ => True
  | Eunop _ a1 | Eload _ a1 => expr_nodes P a1
  | Ebinop _ a1 a2 => expr_nodes P a1 /\ expr_nodes P a2
  end.

(** [stmt_exprs P s]: [P] holds of every expression carried by [s] or by
  a substatement of [s]. *)

Fixpoint stmt_exprs (P: expr -> Prop) (s: stmt) {struct s} : Prop :=
  match s with
  | Sskip | Sexit _ | Sreturn None | Sgoto _ => True
  | Sassign _ a | Sswitch _ a _ _ | Sreturn (Some a) => P a
  | Sstore _ a1 a2 => P a1 /\ P a2
  | Scall _ _ a al | Stailcall _ a al => P a /\ Forall P al
  | Sbuiltin _ _ al => Forall P al
  | Sseq s1 s2 => stmt_exprs P s1 /\ stmt_exprs P s2
  | Sifthenelse a s1 s2 => P a /\ stmt_exprs P s1 /\ stmt_exprs P s2
  | Sloop s1 | Sblock s1 | Slabel _ s1 => stmt_exprs P s1
  end.

(** [stmt_nodes Q s]: [Q] holds of [s] and of every substatement of [s]. *)

Fixpoint stmt_nodes (Q: stmt -> Prop) (s: stmt) {struct s} : Prop :=
  Q s /\
  match s with
  | Sseq s1 s2 | Sifthenelse _ s1 s2 => stmt_nodes Q s1 /\ stmt_nodes Q s2
  | Sloop s1 | Sblock s1 | Slabel _ s1 => stmt_nodes Q s1
  | _ => True
  end.

(** ** Clauses on a function *)

(** [RTLgen] gives a register to each parameter and to each local
  variable of the function, and fails on any other identifier that the
  body reads or assigns. *)

Definition var_declared (f: function) (a: expr) : Prop :=
  match a with
  | Evar id => In id (f.(fn_params) ++ f.(fn_vars))
  | _ => True
  end.

Definition dest_declared (f: function) (s: stmt) : Prop :=
  match s with
  | Sassign id _ | Scall (Some id) _ _ _ | Sbuiltin (Some id) _ _ =>
      In id (f.(fn_params) ++ f.(fn_vars))
  | _ => True
  end.

Definition vars_declared (f: function) : Prop :=
  stmt_exprs (expr_nodes (var_declared f)) f.(fn_body)
  /\ stmt_nodes (dest_declared f) f.(fn_body).

(** [RTLgen] fails on [Sexit n] unless more than [n] blocks enclose it.
  [d] is the number of blocks that enclose [s].  The default and the
  actions of a switch are the exits of the decision tree that
  [Selection] builds for it. *)

Fixpoint exits_bounded (d: nat) (s: stmt) {struct s} : Prop :=
  match s with
  | Sexit n => (n < d)%nat
  | Sswitch _ _ cases dfl =>
      (dfl < d)%nat /\ forall key act, In (key, act) cases -> (act < d)%nat
  | Sblock s1 => exits_bounded (S d) s1
  | Sseq s1 s2 | Sifthenelse _ s1 s2 => exits_bounded d s1 /\ exits_bounded d s2
  | Sloop s1 | Slabel _ s1 => exits_bounded d s1
  | _ => True
  end.

(** [RTLgen] fails on the return of a value in a function whose
  signature has no result.  The type system of [Cminortyping] accepts
  such a return. *)

Definition returns_nothing (s: stmt) : Prop :=
  match s with
  | Sreturn (Some _) => False
  | _ => True
  end.

Definition no_return_value (s: stmt) : Prop :=
  stmt_nodes returns_nothing s.

Definition returns_wf (f: function) : Prop :=
  f.(fn_sig).(sig_res) = Xvoid -> no_return_value f.(fn_body).

(** [RTLgen] fails on a label that is defined twice and on a [Sgoto] to
  a label that is not defined. *)

Fixpoint labels_of (s: stmt) {struct s} : list label :=
  match s with
  | Sseq s1 s2 | Sifthenelse _ s1 s2 => labels_of s1 ++ labels_of s2
  | Sloop s1 | Sblock s1 => labels_of s1
  | Slabel lbl s1 => lbl :: labels_of s1
  | _ => nil
  end.

Fixpoint gotos_of (s: stmt) {struct s} : list label :=
  match s with
  | Sseq s1 s2 | Sifthenelse _ s1 s2 => gotos_of s1 ++ gotos_of s2
  | Sloop s1 | Sblock s1 | Slabel _ s1 => gotos_of s1
  | Sgoto lbl => lbl :: nil
  | _ => nil
  end.

Definition labels_wf (f: function) : Prop :=
  list_norepet (labels_of f.(fn_body))
  /\ incl (gotos_of f.(fn_body)) (labels_of f.(fn_body)).

(** [Selection] fails on a switch unless [Switch.validate_switch]
  accepts the decision tree built for it.  The validator checks the
  tree against the table for the values of the selector, from 0 to the
  modulus of its type minus 1.  The clause asks that every key be one
  of these values. *)

Definition switch_keys_ok (s: stmt) : Prop :=
  match s with
  | Sswitch islong _ cases _ =>
      forall key act, In (key, act) cases ->
      0 <= key < (if islong then Int64.modulus else Int.modulus)
  | _ => True
  end.

Definition switch_keys_in_range (s: stmt) : Prop :=
  stmt_nodes switch_keys_ok s.

(** [Asmgen] fails on a load or a store with the chunk [Many32] or
  [Many64], and the passes in between leave these two chunks
  unchanged. *)

Definition load_chunk_ok (a: expr) : Prop :=
  match a with
  | Eload chunk _ => wf_chunk chunk
  | _ => True
  end.

Definition store_chunk_ok (s: stmt) : Prop :=
  match s with
  | Sstore chunk _ _ => wf_chunk chunk
  | _ => True
  end.

Definition chunks_wf (s: stmt) : Prop :=
  stmt_exprs (expr_nodes load_chunk_ok) s /\ stmt_nodes store_chunk_ok s.

(** The type inference that [Allocation] runs on RTL and the type check
  that [Stacking] runs on Linear fail on a tail call that passes an
  argument on the stack. *)

Definition tailcall_ok (s: stmt) : Prop :=
  match s with
  | Stailcall sg _ _ => tailcall_possible sg
  | _ => True
  end.

Definition tailcalls_possible (s: stmt) : Prop :=
  stmt_nodes tailcall_ok s.

(** A function body refers to a global identifier through the constant
  [Oaddrsymbol] alone. *)

Definition symbol_usable (p: program) (a: expr) : Prop :=
  match a with
  | Econst (Oaddrsymbol id _) => global_usable p id
  | _ => True
  end.

Definition globals_usable (p: program) (s: stmt) : Prop :=
  stmt_exprs (expr_nodes (symbol_usable p)) s.

(** [Selection] turns a call to the address of an external function
  that is inlined ([ef_inline]) into a builtin of this function.  The
  type system of [Cminortyping] types the call with the signature [sg]
  of the call, and the type inference that [Allocation] runs on RTL
  types the builtin with the signature of the function.  The clause
  asks that the two signatures be equal. *)

Definition inline_call_ok (p: program) (s: stmt) : Prop :=
  match s with
  | Scall _ sg (Econst (Oaddrsymbol id ofs)) _ =>
      ofs = Ptrofs.zero ->
      forall ef,
      (prog_defmap p)!id = Some (Gfun (External ef)) -> ef_inline ef = true ->
      sg = ef_sig ef
  | _ => True
  end.

Definition inline_external_calls (p: program) (s: stmt) : Prop :=
  stmt_nodes (inline_call_ok p) s.

(** ** The predicate *)

(** The clauses on an internal function [f] of the program [p]. *)

Record wf_function (p: program) (f: function) : Prop := mk_wf_function {
  wf_typing: wt_function f;
    (**r [Selection]: [Cminortyping.type_function] succeeds *)
  wf_variables: vars_declared f;
    (**r [RTLgen]: every variable has a register *)
  wf_exits: exits_bounded O f.(fn_body);
    (**r [RTLgen]: every exit has its block *)
  wf_returns: returns_wf f;
    (**r [RTLgen]: a returned value has a register *)
  wf_labels: labels_wf f;
    (**r [RTLgen]: every label has one node, every goto has its label *)
  wf_switch_keys: switch_keys_in_range f.(fn_body);
    (**r [Selection]: the range of keys that [validate_switch] checks *)
  wf_chunks: chunks_wf f.(fn_body);
    (**r [Asmgen]: every load and every store has an instruction *)
  wf_tailcalls: tailcalls_possible f.(fn_body);
    (**r [Allocation], [Stacking]: the typing of tail calls in RTL and Linear *)
  wf_stackspace: f.(fn_stackspace) <= Ptrofs.max_signed;
    (**r [Inlining], [Stacking]: the bounds on the stack block and the frame *)
  wf_globals: globals_usable p f.(fn_body);
    (**r [Unusedglob]: every reference is defined; [Allocation], after [CSE] *)
  wf_inline_calls: inline_external_calls p f.(fn_body)
    (**r [Allocation]: the typing of the builtins that [Selection] creates *)
}.

(** The clauses on the whole program. *)

Definition wf_program (p: program) : Prop :=
  (forall id f, In (id, Gfun (Internal f)) p.(prog_defs) -> wf_function p f)
  /\ helpers_declared p     (**r [Selection]: [get_helpers] succeeds *)
  /\ public_defined p       (**r [Unusedglob]: every reference is defined *)
  /\ init_refs_ok p         (**r [Unusedglob]; [Allocation], after [CSE] *)
  /\ defs_count_bounded p.  (**r [Unusedglob]: the traversal ends *)

(** * Completeness of the pass *)

Require Import Switch.
Require Selection RTLgencomplete.

(** ** The decision trees of switches *)

(** [Selection.compile_switch] builds the decision tree of a switch.
  It is declared without a definition.  For every [Sswitch],
  [Selection] calls it on the modulus of the type of the selector, the
  default exit and the table of cases, and fails unless
  [Switch.validate_switch] accepts the tree.  A jump table of the tree
  becomes a jump table of the same length in the CminorSel statement,
  then in the RTL code that [RTLgen] builds, and the type inference
  that [Allocation] runs on RTL fails on a jump table that is too
  long.  The validator does not bound the length of a jump table. *)

(** [jumptables_bounded t]: every jump table of the decision tree [t]
  has a length that the typing rule [RTLtyping.wt_Ijumptable] accepts. *)

Fixpoint jumptables_bounded (t: comptree) {struct t} : Prop :=
  match t with
  | CTaction _ => True
  | CTifeq _ _ t1 => jumptables_bounded t1
  | CTiflt _ t1 t2 => jumptables_bounded t1 /\ jumptables_bounded t2
  | CTjumptable _ _ tbl t1 =>
      list_length_z tbl * 4 <= Int.max_unsigned /\ jumptables_bounded t1
  end.

(** The hypothesis on [Selection.compile_switch].  [modulus] is one of
  the two moduli that [Selection] passes, and every key of the table is
  a value of the selector, as the clause [switch_keys_in_range] says of
  the switches of a well-formed program.  The decision tree then passes
  the validation of [Selection], and its jump tables have a length that
  [Allocation] accepts. *)

Definition compile_switch_spec : Prop :=
  forall (modulus: Z) (dfl: nat) (cases: table),
  modulus = Int.modulus \/ modulus = Int64.modulus ->
  (forall key act, In (key, act) cases -> 0 <= key < modulus) ->
  validate_switch modulus dfl cases
                  (Selection.compile_switch modulus dfl cases) = true
  /\ jumptables_bounded (Selection.compile_switch modulus dfl cases).

(** ** The statement *)

(** Under the hypothesis on [Selection.compile_switch],
  [Selection.sel_program] succeeds on every well-formed Cminor program
  and produces a well-formed CminorSel program.

  The pass calls three other functions that are declared without a
  definition, and uses their answers unchecked.  Its errors come from
  the lookup of the runtime helper functions, from the type inference
  and from the validation of the decision trees, which are independent
  of these answers.

  [Selection.if_conversion_heuristic] says whether a [Sifthenelse]
  whose branches reduce to the assignment of one variable becomes the
  assignment of a conditional move [Osel] to this variable.  The pass
  builds the conditional move, at the type of the variable, only if
  this type is [Tint] or [Tlong] and the variable is a parameter or a
  local variable of the function.  [SelectOp.select] gives the
  conditional move a condition for which [Asmgen] has an instruction
  sequence.

  [SelectOp.symbol_is_relocatable] chooses between two computations of
  the address of a global symbol: with [Oindirectsymbol], or with
  [Oleal] and the addressing mode [Aglobal].  Both have the type [Tptr]
  and name this symbol alone.

  [Compopts.optim_for_size] chooses, for a division or a modulus by a
  constant other than a power of two, between the operation itself and
  a multiplication by a pseudo-inverse of the constant.  Both have the
  type of the operation.

  The statement therefore has no hypothesis on these three functions. *)

Definition transf_program_complete : Prop :=
  compile_switch_spec ->
  complete wf_program Selection.sel_program RTLgencomplete.wf_program.
