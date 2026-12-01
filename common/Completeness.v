(** Completeness of compilation passes.

  A pass of the compiler is a function from programs of one language to
  programs of the next language, which may fail with an error.  The
  semantic preservation theorems say that the output of a pass that
  succeeded behaves like its input.  The definitions below say when a
  pass succeeds: on every well-formed input.  The predicate of
  well-formedness of each language is defined with the passes.  The
  clauses on the global definitions that these predicates share are
  defined at the end of this file. *)

Require Import Coqlib Errors.
Require Import Maps AST Builtins Iteration.

(** [complete wfA f wfB]: on every input that satisfies [wfA], the pass
  [f] succeeds and its output satisfies [wfB]. *)

Definition complete {A B: Type}
    (wfA: A -> Prop) (f: A -> res B) (wfB: B -> Prop) : Prop :=
  forall a, wfA a -> exists b, f a = OK b /\ wfB b.

(** [accepts wfA f]: on every input that satisfies [wfA], the pass [f]
  succeeds.  This is the statement for the last pass, whose output
  carries no requirement. *)

Definition accepts {A B: Type} (wfA: A -> Prop) (f: A -> res B) : Prop :=
  forall a, wfA a -> exists b, f a = OK b.

(** [preserves wfA f wfB]: the statement for a pass [f] that cannot fail. *)

Definition preserves {A B: Type}
    (wfA: A -> Prop) (f: A -> B) (wfB: B -> Prop) : Prop :=
  forall a, wfA a -> wfB (f a).

(** * Composition

  The statements of the composition theorems.  The predicate on the
  intermediate language appears in the hypotheses alone. *)

Definition complete_compose_statement : Prop :=
  forall (A B C: Type) (wfA: A -> Prop) (wfB: B -> Prop) (wfC: C -> Prop)
         (f: A -> res B) (g: B -> res C),
  complete wfA f wfB ->
  complete wfB g wfC ->
  complete wfA (fun a => bind (f a) g) wfC.

Definition accepts_compose_statement : Prop :=
  forall (A B C: Type) (wfA: A -> Prop) (wfB: B -> Prop)
         (f: A -> res B) (g: B -> res C),
  complete wfA f wfB ->
  accepts wfB g ->
  accepts wfA (fun a => bind (f a) g).

Definition complete_weaken_statement : Prop :=
  forall (A B: Type) (wfA wfA': A -> Prop) (wfB wfB': B -> Prop) (f: A -> res B),
  (forall a, wfA' a -> wfA a) ->
  complete wfA f wfB ->
  (forall b, wfB b -> wfB' b) ->
  complete wfA' f wfB'.

Definition preserves_complete_statement : Prop :=
  forall (A B: Type) (wfA: A -> Prop) (wfB: B -> Prop) (f: A -> B),
  preserves wfA f wfB ->
  complete wfA (fun a => OK (f a)) wfB.

(** * Clauses on the global definitions

  The predicates of well-formedness of several languages ask the
  clauses below of the global definitions of a program.  Each clause
  is defined here once, for the programs of all these languages. *)

(** ** Programs of any language *)

(** The clauses of this section do not depend on the language of the
  function bodies.  [G] is the type of the function definitions of the
  language and [V] the type of the information attached to its
  variables.  The predicates of CompCert C and of Clight apply these
  clauses through the coercion [Ctypes.program_of_program]. *)

Section PROGRAM_CLAUSES.

Variables G V: Type.
Variable p: AST.program G V.

(** An identifier is defined if it names a definition of the program
  or is its entry point [prog_main p].  Needed by [Unusedglob], which
  collects the identifiers reachable from [prog_main p] and from the
  public identifiers through the references of the definitions, and
  fails on a reference to an identifier that is not defined. *)

Definition global_defined (id: ident) : Prop :=
  In id (prog_defs_names p) \/ id = p.(prog_main).

(** Every public identifier is defined.  Needed by [Unusedglob]: the
  public identifiers are references, and its traversal starts from
  them. *)

Definition public_defined : Prop :=
  forall id, In id p.(prog_public) -> global_defined id.

(** The number of definitions, plus 3, is at most the number of
  iterations that [PrimIter.iterate] performs.  Needed by
  [Unusedglob]: its traversal takes one step per identifier that it
  reaches, and fails if it has not ended after
  [PrimIter.num_iterations] steps.  When every reference is defined,
  it reaches at most one identifier per definition, and
  [prog_main p]. *)

Definition defs_count_bounded : Prop :=
  list_length_z p.(prog_defs) + 3 <= Zpos PrimIter.num_iterations.

End PROGRAM_CLAUSES.

Arguments global_defined {G V} p id.
Arguments public_defined {G V} p.
Arguments defs_count_bounded {G V} p.

(** ** Programs whose function definitions have the type [AST.fundef F] *)

(** The clauses of this section are stated for the languages whose
  function definitions have the type [AST.fundef F]. *)

Section FUNDEF_CLAUSES.

Variable F: Type.
Variable p: AST.program (AST.fundef F) unit.

(** A known runtime function is an external function of the run-time
  library that has the name and the signature of a builtin function
  with known semantics: [lookup_builtin_function] recognizes it, as
  [RTL.is_known_runtime_function] does.  [CSE] replaces a call to such
  a function by a move from a register that holds the result of the
  same function on the same arguments, whatever the signature of the
  call.  The signature of a call need not be that of the function it
  calls; the two registers of the move can then have different types,
  and the type inference that [Allocation] runs on RTL rejects the
  move. *)

Definition known_runtime (id: ident) : Prop :=
  exists name sg bf,
    (prog_defmap p)!id = Some (Gfun (External (EF_runtime name sg)))
    /\ lookup_builtin_function name sg = Some bf.

(** A global identifier that a function body or an initializer may
  refer to; in CminorSel and in RTL, an identifier that an operation,
  an addressing mode, an argument of a builtin or an initializer may
  name.  [Unusedglob] needs the first conjunct.  The second one is
  needed by [CSE] after [Constprop], which turns a call through a
  register that holds the address of a function into a call that
  names this function, and keeps the signature of the call;
  [Allocation] needs it for the typing of the moves of [CSE]. *)

Definition global_usable (id: ident) : Prop :=
  global_defined p id /\ ~ known_runtime id.

(** An identifier that a call of signature [sg] may name: in
  CminorSel, the function of a [Scall] or of a [Stailcall], or the
  function of an [Eexternal]; in RTL, the function of a call or of a
  tail call.  [Unusedglob] needs the first conjunct.  [CSE] needs the
  second one: it replaces a call to a known runtime function by a move
  from a register that holds the result of the same function, and the
  move is well typed if every such call has the result type of the
  signature of the function.  On x86-64, [Selection] calls three known
  runtime functions, each under the signature of its declaration, for
  the conversions between floating-point numbers and unsigned 64-bit
  integers. *)

Definition call_usable (id: ident) (sg: signature) : Prop :=
  global_defined p id
  /\ (forall name sg' bf,
      (prog_defmap p)!id = Some (Gfun (External (EF_runtime name sg'))) ->
      lookup_builtin_function name sg' = Some bf ->
      proj_sig_res sg = proj_sig_res sg').

(** The identifiers that the initializers of the variables name are
  usable.  Needed by [Unusedglob], which follows these references; by
  [CSE] after [Constprop], which turns a call through a register into
  a call to the function whose address the initializer of a read-only
  variable holds; and by [Allocation], for the typing of the moves of
  [CSE]. *)

Definition init_refs_ok : Prop :=
  forall id v id' ofs,
  In (id, Gvar v) p.(prog_defs) -> In (Init_addrof id' ofs) v.(gvar_init) ->
  global_usable id'.

End FUNDEF_CLAUSES.

Arguments known_runtime {F} p id.
Arguments global_usable {F} p id.
Arguments init_refs_ok {F} p.
Arguments call_usable {F} p id sg.
