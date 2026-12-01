(** Completeness of the pass [SimplExpr]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import Maps Integers AST Values Builtins Iteration.
Require Import Ctypes Cop Csyntax.
Require Ctyping.
Require Import Cshmgencomplete Selectioncomplete.

(** This file defines the well-formed programs of CompCert C, the input
  language of [SimplExpr].  A program is well formed if it satisfies the
  clauses below.  Each clause is needed by [SimplExpr] or by a later pass
  in order to succeed on the translation of the program; the comment of
  the clause names that pass. *)

(** * Traversals of expressions and statements *)

(** [expr_nodes P a] holds if [P] holds of [a] and of every subexpression
  of [a]. *)

Fixpoint expr_nodes (P: expr -> Prop) (a: expr) {struct a} : Prop :=
  P a /\
  match a with
  | Eval _ _ | Evar _ _ | Esizeof _ _ | Ealignof _ _ | Eloc _ _ _ _ => True
  | Efield r _ _ | Evalof r _ | Ederef r _ | Eaddrof r _ | Eunop _ r _
  | Ecast r _ | Epostincr _ r _ | Eparen r _ _ =>
      expr_nodes P r
  | Ebinop _ r1 r2 _ | Eseqand r1 r2 _ | Eseqor r1 r2 _ | Eassign r1 r2 _
  | Eassignop _ r1 r2 _ _ | Ecomma r1 r2 _ =>
      expr_nodes P r1 /\ expr_nodes P r2
  | Econdition r1 r2 r3 _ =>
      expr_nodes P r1 /\ expr_nodes P r2 /\ expr_nodes P r3
  | Ecall r1 rl _ => expr_nodes P r1 /\ exprlist_nodes P rl
  | Ebuiltin _ _ rl _ => exprlist_nodes P rl
  end

with exprlist_nodes (P: expr -> Prop) (rl: exprlist) {struct rl} : Prop :=
  match rl with
  | Enil => True
  | Econs r1 rl' => expr_nodes P r1 /\ exprlist_nodes P rl'
  end.

(** [exprlist_all P rl] holds if [P] holds of every element of [rl], and
  [exprlist_length rl] is the number of elements of [rl]. *)

Fixpoint exprlist_all (P: expr -> Prop) (rl: exprlist) : Prop :=
  match rl with
  | Enil => True
  | Econs r1 rl' => P r1 /\ exprlist_all P rl'
  end.

Fixpoint exprlist_length (rl: exprlist) : nat :=
  match rl with
  | Enil => O
  | Econs _ rl' => S (exprlist_length rl')
  end.

(** [stmt_exprs P s] holds if [P] holds of every expression carried by [s]
  or by a substatement of [s], the cases of a [Sswitch] included. *)

Fixpoint stmt_exprs (P: expr -> Prop) (s: statement) {struct s} : Prop :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn None | Sgoto _ => True
  | Sdo r | Sreturn (Some r) => P r
  | Ssequence s1 s2 => stmt_exprs P s1 /\ stmt_exprs P s2
  | Sifthenelse r s1 s2 => P r /\ stmt_exprs P s1 /\ stmt_exprs P s2
  | Swhile r s1 | Sdowhile r s1 => P r /\ stmt_exprs P s1
  | Sfor s1 r s2 s3 =>
      stmt_exprs P s1 /\ P r /\ stmt_exprs P s2 /\ stmt_exprs P s3
  | Sswitch r ls => P r /\ lblstmts_exprs P ls
  | Slabel _ s1 => stmt_exprs P s1
  end

with lblstmts_exprs (P: expr -> Prop) (ls: labeled_statements)
                    {struct ls} : Prop :=
  match ls with
  | LSnil => True
  | LScons _ s ls' => stmt_exprs P s /\ lblstmts_exprs P ls'
  end.

(** [body_nodes P f] holds if [P] holds of every node of every expression
  of the body of [f]. *)

Definition body_nodes (P: expr -> Prop) (f: function) : Prop :=
  stmt_exprs (expr_nodes P) f.(fn_body).

(** [labels_of s] lists the labels of the [Slabel] statements of [s], and
  [gotos_of s] the targets of the [Sgoto] statements of [s].  For
  [Sfor s1 a s2 s3], whose body is [s3], the order is [s1], [s3], [s2]. *)

Fixpoint labels_of (s: statement) {struct s} : list label :=
  match s with
  | Slabel lbl s1 => lbl :: labels_of s1
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => labels_of s1 ++ labels_of s2
  | Swhile _ s1 | Sdowhile _ s1 => labels_of s1
  | Sfor s1 _ s2 s3 => labels_of s1 ++ labels_of s3 ++ labels_of s2
  | Sswitch _ ls => labels_of_ls ls
  | Sskip | Sdo _ | Sbreak | Scontinue | Sreturn _ | Sgoto _ => nil
  end

with labels_of_ls (ls: labeled_statements) {struct ls} : list label :=
  match ls with
  | LSnil => nil
  | LScons _ s ls' => labels_of s ++ labels_of_ls ls'
  end.

Fixpoint gotos_of (s: statement) {struct s} : list label :=
  match s with
  | Sgoto lbl => lbl :: nil
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => gotos_of s1 ++ gotos_of s2
  | Swhile _ s1 | Sdowhile _ s1 | Slabel _ s1 => gotos_of s1
  | Sfor s1 _ s2 s3 => gotos_of s1 ++ gotos_of s3 ++ gotos_of s2
  | Sswitch _ ls => gotos_of_ls ls
  | Sskip | Sdo _ | Sbreak | Scontinue | Sreturn _ => nil
  end

with gotos_of_ls (ls: labeled_statements) {struct ls} : list label :=
  match ls with
  | LSnil => nil
  | LScons _ s ls' => gotos_of s ++ gotos_of_ls ls'
  end.

(** [no_return_value s] holds if no substatement of [s] is a [Sreturn]
  with a value. *)

Fixpoint no_return_value (s: statement) {struct s} : Prop :=
  match s with
  | Sreturn (Some _) => False
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 =>
      no_return_value s1 /\ no_return_value s2
  | Swhile _ s1 | Sdowhile _ s1 | Slabel _ s1 => no_return_value s1
  | Sfor s1 _ s2 s3 =>
      no_return_value s1 /\ no_return_value s2 /\ no_return_value s3
  | Sswitch _ ls => no_return_value_ls ls
  | Sskip | Sdo _ | Sbreak | Scontinue | Sreturn None | Sgoto _ => True
  end

with no_return_value_ls (ls: labeled_statements) {struct ls} : Prop :=
  match ls with
  | LSnil => True
  | LScons _ s ls' => no_return_value s /\ no_return_value_ls ls'
  end.

(** * Members of composites and pointer arithmetic *)

(** [field_designator ce ty i], the byte offset and the bit-field
  designator of the member [i] of the struct or union type [ty], and
  [pointee_complete ce op ty1 ty2], which holds if, when [op] at the
  types [ty1] and [ty2] is an addition or a subtraction on a pointer,
  the type pointed to is complete, are defined in [Cshmgencomplete]. *)

(** * Clauses on the nodes of an expression *)

(** The clauses of this section are predicates on one expression.  The
  predicate of well-formedness asks them of every node of every
  expression of a function body. *)

(** The forms that appear during reduction only are no source forms:
  [Eloc], [Eparen], and [Eval] of a pointer or of [Vundef]. *)

Definition source_form (a: expr) : Prop :=
  match a with
  | Eval (Vundef | Vptr _ _) _ | Eloc _ _ _ _ | Eparen _ _ _ => False
  | _ => True
  end.

(** A member that is accessed has an offset and a bit-field designator. *)

Definition field_resolves (ce: composite_env) (a: expr) : Prop :=
  match a with
  | Efield r f _ =>
      exists ofs bf, field_designator ce (typeof r) f = OK (ofs, bf)
  | _ => True
  end.

(** A member whose address is taken is no bit-field. *)

Definition addrof_full (ce: composite_env) (a: expr) : Prop :=
  match a with
  | Eaddrof (Efield r f _) _ =>
      forall ofs bf,
      field_designator ce (typeof r) f = OK (ofs, bf) -> bf = Full
  | _ => True
  end.

(** The left-hand side of an assignment has a complete type. *)

Definition assign_complete (ce: composite_env) (a: expr) : Prop :=
  match a with Eassign l _ _ => complete_type ce (typeof l) = true | _ => True end.

(** Pointer arithmetic is on pointers to complete types. *)

Definition pointer_arith_complete (ce: composite_env) (a: expr) : Prop :=
  match a with
  | Ebinop op r1 r2 _ => pointee_complete ce op (typeof r1) (typeof r2)
  | Eassignop op l r _ _ => pointee_complete ce op (typeof l) (typeof r)
  | Epostincr id l _ =>
      pointee_complete ce (match id with Incr => Oadd | Decr => Osub end)
                       (typeof l) (Tint I32 Signed noattr)
  | _ => True
  end.

(** The operand of [Esizeof] and of [Ealignof] is a complete type. *)

Definition sizeof_complete (ce: composite_env) (a: expr) : Prop :=
  match a with Esizeof ty _ | Ealignof ty _ => complete_type ce ty = true | _ => True end.

(** No argument and no parameter of a call is of type [void].  The type
  of the result of a call has the same machine type as the type of a
  value, by [typ_of_type], and as the result of a signature, by
  [rettype_of_type]. *)

Definition call_ok (a: expr) : Prop :=
  match a with
  | Ecall r1 rargs tyres =>
      exprlist_all (fun r => typeof r <> Tvoid) rargs
      /\ (forall targs tres cc,
            classify_fun (typeof r1) = fun_case_f targs tres cc ->
            ~ In Tvoid targs)
      /\ proj_xtype (rettype_of_type tyres) = typ_of_type tyres
  | _ => True
  end.

(** A builtin has as many arguments as it has argument types, none of
  which is [void], and these types are those of its signature. *)

Definition builtin_ok (a: expr) : Prop :=
  match a with
  | Ebuiltin ef tyargs rargs _ =>
      exprlist_length rargs = length tyargs
      /\ ~ In Tvoid tyargs
      /\ proj_sig_args (ef_sig ef) = map typ_of_type tyargs
  | _ => True
  end.

(** * Clauses on a function *)

(** A parameter has a complete type that is neither an array type nor a
  function type. *)

Definition params_storable (ce: composite_env) (f: function) : Prop :=
  forall id ty, In (id, ty) f.(fn_params) ->
  complete_type ce ty = true /\ access_mode ty <> By_reference.

(** A local variable has a complete type. *)

Definition vars_complete (ce: composite_env) (f: function) : Prop :=
  forall id ty, In (id, ty) f.(fn_vars) -> complete_type ce ty = true.

(** [locals f] lists the names of the parameters and of the local
  variables of [f].  No name occurs twice. *)

Definition locals (f: function) : list ident :=
  map fst (f.(fn_params) ++ f.(fn_vars)).

Definition names_norepet (f: function) : Prop :=
  list_norepet (locals f).

(** The sizes of the parameters and of the local variables, with 7 bytes
  of padding for each, add up to at most [Ptrofs.max_signed]. *)

Definition stack_bounded (ce: composite_env) (f: function) : Prop :=
  fold_right (fun (v: ident * type) (n: Z) => sizeof ce (snd v) + 7 + n) 0
             (f.(fn_params) ++ f.(fn_vars))
  <= Ptrofs.max_signed.

(** A function without a result returns no value. *)

Definition returns_wf (f: function) : Prop :=
  rettype_of_type f.(fn_return) = Xvoid -> no_return_value f.(fn_body).

(** The labels of a function are pairwise distinct, and every [Sgoto]
  names one of them. *)

Definition labels_wf (f: function) : Prop :=
  list_norepet (labels_of f.(fn_body))
  /\ incl (gotos_of f.(fn_body)) (labels_of f.(fn_body)).

(** [jumps_enclosed brk cnt s] holds if every [Sbreak] of [s] stands where
  a [Sbreak] is allowed and every [Scontinue] of [s] where a [Scontinue]
  is allowed.  [brk] and [cnt] say whether they are allowed at the
  position of [s]. *)

Fixpoint jumps_enclosed (brk cnt: bool) (s: statement) {struct s} : Prop :=
  match s with
  | Sbreak => brk = true
  | Scontinue => cnt = true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 =>
      jumps_enclosed brk cnt s1 /\ jumps_enclosed brk cnt s2
  | Swhile _ s1 | Sdowhile _ s1 => jumps_enclosed true true s1
  | Sfor s1 _ s2 s3 =>
      jumps_enclosed brk cnt s1
      /\ jumps_enclosed true cnt s2
      /\ jumps_enclosed true true s3
  | Sswitch _ ls => jumps_enclosed_ls true cnt ls
  | Slabel _ s1 => jumps_enclosed brk cnt s1
  | _ => True
  end

with jumps_enclosed_ls (brk cnt: bool) (ls: labeled_statements)
                       {struct ls} : Prop :=
  match ls with
  | LSnil => True
  | LScons _ s ls' => jumps_enclosed brk cnt s /\ jumps_enclosed_ls brk cnt ls'
  end.

(** [switch_keys_in_range s] holds if every key [n] of a case of a
  [Sswitch r ls] of [s] satisfies [0 <= n < switch_modulus (typeof r)].
  [switch_modulus] is defined in [Cshmgencomplete]. *)

Fixpoint case_keys_in_range (modulus: Z) (ls: labeled_statements) : Prop :=
  match ls with
  | LSnil => True
  | LScons None _ ls' => case_keys_in_range modulus ls'
  | LScons (Some n) _ ls' =>
      0 <= n < modulus /\ case_keys_in_range modulus ls'
  end.

Fixpoint switch_keys_in_range (s: statement) {struct s} : Prop :=
  match s with
  | Sswitch r ls =>
      case_keys_in_range (switch_modulus (typeof r)) ls
      /\ switch_keys_in_range_ls ls
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 =>
      switch_keys_in_range s1 /\ switch_keys_in_range s2
  | Swhile _ s1 | Sdowhile _ s1 | Slabel _ s1 => switch_keys_in_range s1
  | Sfor s1 _ s2 s3 =>
      switch_keys_in_range s1
      /\ switch_keys_in_range s2
      /\ switch_keys_in_range s3
  | Sskip | Sdo _ | Sbreak | Scontinue | Sreturn _ | Sgoto _ => True
  end

with switch_keys_in_range_ls (ls: labeled_statements) {struct ls} : Prop :=
  match ls with
  | LSnil => True
  | LScons _ s ls' => switch_keys_in_range s /\ switch_keys_in_range_ls ls'
  end.

(** * Clauses on the global definitions of a program *)

(** An external function is declared with the signature of its type. *)

Definition externals_well_declared (p: program) : Prop :=
  forall id ef targs tres cc,
  In (id, Gfun (External ef targs tres cc)) p.(prog_defs) ->
  ef_sig ef = signature_of_type targs tres cc.

(** The functions of the run-time library for 64-bit integer arithmetic
  that [Selection] looks up in the program are listed, with their
  signatures, in [Selectioncomplete.helper_signatures].  Each of them
  is declared in the program. *)

Definition helpers_declared (p: program) : Prop :=
  forall name sg, In (name, sg) helper_signatures ->
  exists id targs tres cc,
    (prog_defmap p)!id
    = Some (Gfun (External (EF_runtime name sg) targs tres cc)).

(** [known_runtime p id] holds if [id] is bound to a function of the
  run-time library to which [lookup_builtin_function] gives a meaning. *)

Definition known_runtime (p: program) (id: ident) : Prop :=
  exists name sg targs tres cc bf,
    (prog_defmap p)!id
    = Some (Gfun (External (EF_runtime name sg) targs tres cc))
    /\ lookup_builtin_function name sg = Some bf.

(** [inline_external p id ty n] holds if [id] is bound to an external
  function that the compiler inlines, of type [ty] and with [n]
  parameters.  [is_inline_external p id] holds if [id] is bound to an
  external function that the compiler inlines. *)

Definition inline_external (p: program) (id: ident) (ty: type) (n: nat)
                           : Prop :=
  exists ef targs tres cc,
    (prog_defmap p)!id = Some (Gfun (External ef targs tres cc))
    /\ ef_inline ef = true /\ ty = Tfunction targs tres cc /\ n = length targs.

Definition is_inline_external (p: program) (id: ident) : Prop :=
  exists ef targs tres cc,
    (prog_defmap p)!id = Some (Gfun (External ef targs tres cc))
    /\ ef_inline ef = true.

(** An identifier is defined if it names a definition of the program or
  is [prog_main], and the public identifiers are defined:
  [global_defined] and [public_defined] are the definitions of
  [Completeness] for the programs of any language, which apply to a
  CompCert C program through the coercion [program_of_program]. *)

(** The initializer of a variable takes the address of defined
  identifiers only, and of no known function of the run-time library. *)

Definition init_refs_ok (p: program) : Prop :=
  forall id v id' ofs,
  In (id, Gvar v) p.(prog_defs) -> In (Init_addrof id' ofs) v.(gvar_init) ->
  global_defined p id' /\ ~ known_runtime p id'.

(** The number of global definitions, plus 3, is at most the number of
  iterations that [PrimIter.iterate] performs: [defs_count_bounded] is
  defined in [Completeness] as well. *)

(** * Clauses on the global identifiers that a function refers to *)

(** An occurrence [Evar x _] in the body of [f] refers to a global
  identifier if [x] is not in [locals f]. *)

(** No function body refers to a known function of the run-time library. *)

Definition evar_not_runtime (p: program) (f: function) (a: expr) : Prop :=
  match a with
  | Evar x _ => In x (locals f) \/ ~ known_runtime p x
  | _ => True
  end.

Definition runtime_unreferenced (p: program) (f: function) : Prop :=
  body_nodes (evar_not_runtime p f) f.

(** A function body refers to an external function that the compiler
  inlines only as the function of a call, at the type of the external
  function and with as many arguments as this type has parameters.  In
  [Ecall (Evalof (Evar x tyx) _) rargs _], the occurrence of [x] is the
  function of the call. *)

Section INLINE_EXTERNAL_CALLS.

Variable p: program.
Variable f: function.

Fixpoint inline_calls_expr (a: expr) {struct a} : Prop :=
  match a with
  | Evar x _ =>
      ~ In x (locals f) -> ~ is_inline_external p x
  | Ecall (Evalof (Evar x tyx) _) rargs _ =>
      (~ In x (locals f) -> is_inline_external p x ->
       inline_external p x tyx (exprlist_length rargs))
      /\ inline_calls_exprlist rargs
  | Ecall r1 rargs _ =>
      inline_calls_expr r1 /\ inline_calls_exprlist rargs
  | Eval _ _ | Esizeof _ _ | Ealignof _ _ | Eloc _ _ _ _ => True
  | Efield r _ _ | Evalof r _ | Ederef r _ | Eaddrof r _ | Eunop _ r _
  | Ecast r _ | Epostincr _ r _ | Eparen r _ _ =>
      inline_calls_expr r
  | Ebinop _ r1 r2 _ | Eseqand r1 r2 _ | Eseqor r1 r2 _ | Eassign r1 r2 _
  | Eassignop _ r1 r2 _ _ | Ecomma r1 r2 _ =>
      inline_calls_expr r1 /\ inline_calls_expr r2
  | Econdition r1 r2 r3 _ =>
      inline_calls_expr r1 /\ inline_calls_expr r2 /\ inline_calls_expr r3
  | Ebuiltin _ _ rl _ => inline_calls_exprlist rl
  end

with inline_calls_exprlist (rl: exprlist) {struct rl} : Prop :=
  match rl with
  | Enil => True
  | Econs r1 rl' => inline_calls_expr r1 /\ inline_calls_exprlist rl'
  end.

Definition inline_external_calls : Prop :=
  stmt_exprs inline_calls_expr f.(fn_body).

End INLINE_EXTERNAL_CALLS.

(** * Well-formed programs *)

(** [wf_function p f] collects the clauses on a function [f] of the
  program [p]. *)

Record wf_function (p: program) (f: function) : Prop :=
  mk_wf_function {

(** Needed by [SimplExpr]. *)
  wf_source_form:
    body_nodes source_form f;

(** Needed by [SimplExpr] and [Cshmgen], for the access to a member. *)
  wf_field_resolves:
    body_nodes (field_resolves p.(prog_comp_env)) f;

(** Needed by [Cshmgen], for the address of a member. *)
  wf_addrof_full:
    body_nodes (addrof_full p.(prog_comp_env)) f;

(** Needed by [Cshmgen], for a store. *)
  wf_assign_complete:
    body_nodes (assign_complete p.(prog_comp_env)) f;

(** Needed by [Cshmgen], for the size of the type pointed to. *)
  wf_pointer_arith_complete:
    body_nodes (pointer_arith_complete p.(prog_comp_env)) f;

(** Needed by [Cshmgen], for the size and the alignment of a type. *)
  wf_sizeof_complete:
    body_nodes (sizeof_complete p.(prog_comp_env)) f;

(** Needed by [Cshmgen], for the load of an argument; by [Selection], for the type of a call. *)
  wf_call_ok:
    body_nodes call_ok f;

(** Needed by [Selection], for the type of a builtin. *)
  wf_builtin_ok:
    body_nodes builtin_ok f;

(** Needed by [Cshmgen], for the store of a parameter. *)
  wf_params_storable:
    params_storable p.(prog_comp_env) f;

(** Needed by [Cshmgen], for the size of a variable. *)
  wf_vars_complete:
    vars_complete p.(prog_comp_env) f;

(** Needed by [Selection], for the type of a variable. *)
  wf_names_norepet:
    names_norepet f;

(** Needed by [Cminorgen], [Inlining] and [Stacking], for the size of the stack data. *)
  wf_stack_bounded:
    stack_bounded p.(prog_comp_env) f;

(** Needed by [RTLgen], for the return of a value. *)
  wf_returns:
    returns_wf f;

(** Needed by [RTLgen], for the labels. *)
  wf_labels:
    labels_wf f;

(** Needed by [RTLgen], for the exits. *)
  wf_jumps_enclosed:
    jumps_enclosed false false f.(fn_body);

(** Needed by [Selection], for the validation of a switch. *)
  wf_switch_keys_in_range:
    switch_keys_in_range f.(fn_body);

(** Needed by [Allocation], for the type of a call that [CSE] replaces by a move. *)
  wf_runtime_unreferenced:
    runtime_unreferenced p f;

(** Needed by [Allocation], for the type of a call that [Selection] turns into a builtin. *)
  wf_inline_external_calls:
    inline_external_calls p f
}.

(** [wf_program p] holds if [p] is well typed, every internal function
  of [p] satisfies the clauses above, and the global definitions of [p]
  satisfy the clauses on programs.  The comment of a clause names the
  passes that need it. *)

Definition wf_program (p: program) : Prop :=
     Ctyping.wt_program p   (**r [SimplExpr], [Cshmgen], [Selection], [Unusedglob] *)
  /\ (forall id f, In (id, Gfun (Internal f)) p.(prog_defs) -> wf_function p f)
  /\ externals_well_declared p   (**r [Cshmgen] *)
  /\ helpers_declared p          (**r [Selection] *)
  /\ public_defined p            (**r [Unusedglob] *)
  /\ init_refs_ok p              (**r [Unusedglob], [Allocation] *)
  /\ defs_count_bounded p.       (**r [Unusedglob] *)

(** * Completeness of the pass *)

Require SimplExpr SimplLocalscomplete.

(** ** The generator of temporaries *)

(** [SimplExpr.first_unused_ident] is the one function declared without
  a definition that the pass calls.  [SimplExpr.transl_function] starts
  the generator of temporaries at [SimplExpr.first_unused_ident tt]:
  the temporaries of a translated function are consecutive identifiers,
  the first of which is this one.  Whether the pass succeeds is
  independent of this identifier; whether its output is well formed
  depends on it.  [SimplLocalscomplete.wf_program] asks that the
  temporaries of a function be distinct from its parameters and from
  its local variables, for the assertion of
  [SimplLocals.transf_function], for [SimplLocals.check_temp], and for
  the type inference of [Selection] on the variables that [SimplLocals]
  turns into temporaries. *)

(** The hypothesis on [SimplExpr.first_unused_ident]: the name of every
  parameter and of every local variable of every internal function of
  the program [p] is less than [SimplExpr.first_unused_ident tt].  This
  identifier is the same for all programs, and a program may use any
  identifier as the name of a variable.  The hypothesis is therefore a
  predicate on the program. *)

Definition first_unused_ident_spec (p: program) : Prop :=
  forall id f x,
  In (id, Gfun (Internal f)) p.(prog_defs) ->
  In x (locals f) ->
  Plt x (SimplExpr.first_unused_ident tt).

(** ** The statement *)

(** [SimplExpr.transl_program] succeeds on every well-formed CompCert C
  program that satisfies the hypothesis on
  [SimplExpr.first_unused_ident], and produces a Clight program that
  satisfies [SimplLocalscomplete.wf_program]. *)

Definition transf_program_complete : Prop :=
  complete (fun p => wf_program p /\ first_unused_ident_spec p)
           SimplExpr.transl_program SimplLocalscomplete.wf_program.
