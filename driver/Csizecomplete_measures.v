(** The clause of CompCert C on the size of a function: the weight of
  a function in each language from CompCert C to CminorSel, and the
  clause.

  This file defines, for CompCert C, Clight, Csharpminor, Cminor and
  CminorSel:
  - the weight of a function, a sum over its syntax of one constant
    per construct.  The constants are chosen from RTL upwards.  The
    constant of a CminorSel construct is an upper bound on the size,
    as [RTLsize.function_size] counts it, of the RTL instructions
    that [RTLgen] generates for the construct.  The constant of a
    construct of a language before CminorSel is an upper bound on the weight
    of the code that the next pass generates for the construct,
    whatever the functions without a definition that the pass calls
    answer;
  - the list of the debug variables of a function: the variables that
    the builtins [EF_debug 2] of its body name, and for the languages
    before CminorSel the variables that the external functions of the
    program name, and before [SimplLocals] the parameters and the
    local variables;
  - for Csharpminor, Cminor and CminorSel, the test that no signature
    of a function has an argument of type [Xany32].

  The file then defines the clause of CompCert C on the size,
  [csize_program B] for a budget [B] and [csize_within] for the
  budget of the back end, with the functions that decide it, and it
  proves that these functions decide the clause
  ([csize_within_dec_correct]).  [Csizecomplete] states that the
  clause gives the limits of the back end. *)

Require Import Coqlib Maps AST Integers Floats Errors.
Require Import Ctypes Cop.
Require Csyntax Clight Csharpminor Cminor CminorSel.
Require Import RTLsize.

Local Open Scope Z_scope.

(** The weight of an RTL instruction that reads [n] registers
  ([RTLsize.instr_weight]). *)

Definition uses_weight (n: Z) : Z := 1 + Z.max 4 n.

(** The debug variable that an external function names: the variable
  of a builtin [EF_debug 2] ([RTLsize.debug_setvar_ident]). *)

Definition ef_debug_ident (ef: external_function) : list ident :=
  match ef with
  | EF_debug 2%positive v _ => v :: nil
  | _ => nil
  end.

(** No argument of the signature has the type [Xany32]
  ([RTLlimits.sig_no_any32], as a boolean). *)

Definition sig_ok (sg: signature) : bool :=
  negb (existsb (fun t => match t with Xany32 => true | _ => false end) sg.(sig_args)).

(** * CminorSel *)

(** [RTLgen] generates at most one instruction per node of an
  expression, of a condition or of an exit expression.  A variable is
  at most one move.  A loop is two [Inop], a label is one. *)

Fixpoint sel_len (al: CminorSel.exprlist) : Z :=
  match al with
  | CminorSel.Enil => 0
  | CminorSel.Econs _ bl => 1 + sel_len bl
  end.

Fixpoint sel_wexpr (a: CminorSel.expr) : Z :=
  match a with
  | CminorSel.Evar _ => 5
  | CminorSel.Eop _ al => uses_weight (sel_len al) + sel_wexprlist al
  | CminorSel.Eload _ _ al => uses_weight (sel_len al) + sel_wexprlist al
  | CminorSel.Econdition c b d => 5 + sel_wcond c + sel_wexpr b + sel_wexpr d
  | CminorSel.Elet b c => sel_wexpr b + sel_wexpr c
  | CminorSel.Eletvar _ => 5
  | CminorSel.Ebuiltin _ al => uses_weight (sel_len al) + sel_wexprlist al
  | CminorSel.Eexternal _ _ al => uses_weight (sel_len al) + sel_wexprlist al
  end

with sel_wexprlist (al: CminorSel.exprlist) : Z :=
  match al with
  | CminorSel.Enil => 0
  | CminorSel.Econs a bl => sel_wexpr a + sel_wexprlist bl
  end

with sel_wcond (c: CminorSel.condexpr) : Z :=
  match c with
  | CminorSel.CEcond _ al => uses_weight (sel_len al) + sel_wexprlist al
  | CminorSel.CEcondition a b d => sel_wcond a + sel_wcond b + sel_wcond d
  | CminorSel.CElet a b => sel_wexpr a + sel_wcond b
  end.

Fixpoint sel_wexit (x: CminorSel.exitexpr) : Z :=
  match x with
  | CminorSel.XEexit _ => 0
  | CminorSel.XEjumptable a _ => 5 + sel_wexpr a
  | CminorSel.XEcondition c x1 x2 => sel_wcond c + sel_wexit x1 + sel_wexit x2
  | CminorSel.XElet a x1 => sel_wexpr a + sel_wexit x1
  end.

(** An argument of a builtin: one for each register that the builtin
  reads, plus the weight of the expression that computes it. *)

Fixpoint sel_wbarg (a: builtin_arg CminorSel.expr) : Z :=
  match a with
  | BA e => 1 + sel_wexpr e
  | BA_splitlong a1 a2 => sel_wbarg a1 + sel_wbarg a2
  | BA_addptr a1 a2 => sel_wbarg a1 + sel_wbarg a2
  | _ => 0
  end.

Definition sel_wbargs (al: list (builtin_arg CminorSel.expr)) : Z :=
  fold_right (fun a n => sel_wbarg a + n) 0 al.

Fixpoint sel_wstmt (s: CminorSel.stmt) : Z :=
  match s with
  | CminorSel.Sskip => 0
  | CminorSel.Sassign _ a => sel_wexpr a
  | CminorSel.Sstore _ _ al a => uses_weight (sel_len al + 1) + sel_wexprlist al + sel_wexpr a
  | CminorSel.Scall _ _ (inl a) al => uses_weight (sel_len al + 1) + sel_wexpr a + sel_wexprlist al
  | CminorSel.Scall _ _ (inr _) al => uses_weight (sel_len al) + sel_wexprlist al
  | CminorSel.Stailcall _ (inl a) al => uses_weight (sel_len al + 1) + sel_wexpr a + sel_wexprlist al
  | CminorSel.Stailcall _ (inr _) al => uses_weight (sel_len al) + sel_wexprlist al
  | CminorSel.Sbuiltin _ _ args => 5 + sel_wbargs args
  | CminorSel.Sseq s1 s2 => sel_wstmt s1 + sel_wstmt s2
  | CminorSel.Sifthenelse c s1 s2 => sel_wcond c + sel_wstmt s1 + sel_wstmt s2
  | CminorSel.Sloop s1 => 10 + sel_wstmt s1
  | CminorSel.Sblock s1 => sel_wstmt s1
  | CminorSel.Sexit _ => 0
  | CminorSel.Sswitch x => sel_wexit x
  | CminorSel.Sreturn None => 0
  | CminorSel.Sreturn (Some a) => sel_wexpr a
  | CminorSel.Slabel _ s1 => 5 + sel_wstmt s1
  | CminorSel.Sgoto _ => 0
  end.

(** The parameters, the [Ireturn] that [RTLgen] adds, and the body. *)

Definition sel_weight (f: CminorSel.function) : Z :=
  list_length_z f.(CminorSel.fn_params) + 5 + sel_wstmt f.(CminorSel.fn_body).

(** The debug variables: [RTLgen] turns a builtin statement and a
  builtin expression into an [Ibuiltin] of the same external
  function. *)

Fixpoint sel_dexpr (a: CminorSel.expr) : list ident :=
  match a with
  | CminorSel.Evar _ | CminorSel.Eletvar _ => nil
  | CminorSel.Eop _ al | CminorSel.Eload _ _ al | CminorSel.Eexternal _ _ al => sel_dexprlist al
  | CminorSel.Econdition c b d => sel_dcond c ++ sel_dexpr b ++ sel_dexpr d
  | CminorSel.Elet b c => sel_dexpr b ++ sel_dexpr c
  | CminorSel.Ebuiltin ef al => ef_debug_ident ef ++ sel_dexprlist al
  end

with sel_dexprlist (al: CminorSel.exprlist) : list ident :=
  match al with
  | CminorSel.Enil => nil
  | CminorSel.Econs a bl => sel_dexpr a ++ sel_dexprlist bl
  end

with sel_dcond (c: CminorSel.condexpr) : list ident :=
  match c with
  | CminorSel.CEcond _ al => sel_dexprlist al
  | CminorSel.CEcondition a b d => sel_dcond a ++ sel_dcond b ++ sel_dcond d
  | CminorSel.CElet a b => sel_dexpr a ++ sel_dcond b
  end.

Fixpoint sel_dexit (x: CminorSel.exitexpr) : list ident :=
  match x with
  | CminorSel.XEexit _ => nil
  | CminorSel.XEjumptable a _ => sel_dexpr a
  | CminorSel.XEcondition c x1 x2 => sel_dcond c ++ sel_dexit x1 ++ sel_dexit x2
  | CminorSel.XElet a x1 => sel_dexpr a ++ sel_dexit x1
  end.

Fixpoint sel_dbarg (a: builtin_arg CminorSel.expr) : list ident :=
  match a with
  | BA e => sel_dexpr e
  | BA_splitlong a1 a2 => sel_dbarg a1 ++ sel_dbarg a2
  | BA_addptr a1 a2 => sel_dbarg a1 ++ sel_dbarg a2
  | _ => nil
  end.

Fixpoint sel_dstmt (s: CminorSel.stmt) : list ident :=
  match s with
  | CminorSel.Sskip | CminorSel.Sexit _ | CminorSel.Sgoto _ | CminorSel.Sreturn None => nil
  | CminorSel.Sassign _ a => sel_dexpr a
  | CminorSel.Sstore _ _ al a => sel_dexprlist al ++ sel_dexpr a
  | CminorSel.Scall _ _ (inl a) al => sel_dexpr a ++ sel_dexprlist al
  | CminorSel.Scall _ _ (inr _) al => sel_dexprlist al
  | CminorSel.Stailcall _ (inl a) al => sel_dexpr a ++ sel_dexprlist al
  | CminorSel.Stailcall _ (inr _) al => sel_dexprlist al
  | CminorSel.Sbuiltin _ ef args => ef_debug_ident ef ++ flat_map sel_dbarg args
  | CminorSel.Sseq s1 s2 => sel_dstmt s1 ++ sel_dstmt s2
  | CminorSel.Sifthenelse c s1 s2 => sel_dcond c ++ sel_dstmt s1 ++ sel_dstmt s2
  | CminorSel.Sloop s1 | CminorSel.Sblock s1 | CminorSel.Slabel _ s1 => sel_dstmt s1
  | CminorSel.Sswitch x => sel_dexit x
  | CminorSel.Sreturn (Some a) => sel_dexpr a
  end.

Definition sel_debug_idents (f: CminorSel.function) : list ident :=
  sel_dstmt f.(CminorSel.fn_body).

(** The signatures: of the function, of its calls and tail calls, and
  of the calls of the run-time library in its expressions. *)

Fixpoint sel_sexpr (a: CminorSel.expr) : bool :=
  match a with
  | CminorSel.Evar _ | CminorSel.Eletvar _ => true
  | CminorSel.Eop _ al | CminorSel.Eload _ _ al | CminorSel.Ebuiltin _ al => sel_sexprlist al
  | CminorSel.Econdition c b d => sel_scond c && sel_sexpr b && sel_sexpr d
  | CminorSel.Elet b c => sel_sexpr b && sel_sexpr c
  | CminorSel.Eexternal _ sg al => sig_ok sg && sel_sexprlist al
  end

with sel_sexprlist (al: CminorSel.exprlist) : bool :=
  match al with
  | CminorSel.Enil => true
  | CminorSel.Econs a bl => sel_sexpr a && sel_sexprlist bl
  end

with sel_scond (c: CminorSel.condexpr) : bool :=
  match c with
  | CminorSel.CEcond _ al => sel_sexprlist al
  | CminorSel.CEcondition a b d => sel_scond a && sel_scond b && sel_scond d
  | CminorSel.CElet a b => sel_sexpr a && sel_scond b
  end.

Fixpoint sel_sexit (x: CminorSel.exitexpr) : bool :=
  match x with
  | CminorSel.XEexit _ => true
  | CminorSel.XEjumptable a _ => sel_sexpr a
  | CminorSel.XEcondition c x1 x2 => sel_scond c && sel_sexit x1 && sel_sexit x2
  | CminorSel.XElet a x1 => sel_sexpr a && sel_sexit x1
  end.

Fixpoint sel_sbarg (a: builtin_arg CminorSel.expr) : bool :=
  match a with
  | BA e => sel_sexpr e
  | BA_splitlong a1 a2 => sel_sbarg a1 && sel_sbarg a2
  | BA_addptr a1 a2 => sel_sbarg a1 && sel_sbarg a2
  | _ => true
  end.

Fixpoint sel_sstmt (s: CminorSel.stmt) : bool :=
  match s with
  | CminorSel.Sskip | CminorSel.Sexit _ | CminorSel.Sgoto _ | CminorSel.Sreturn None => true
  | CminorSel.Sassign _ a => sel_sexpr a
  | CminorSel.Sstore _ _ al a => sel_sexprlist al && sel_sexpr a
  | CminorSel.Scall _ sg (inl a) al => sig_ok sg && sel_sexpr a && sel_sexprlist al
  | CminorSel.Scall _ sg (inr _) al => sig_ok sg && sel_sexprlist al
  | CminorSel.Stailcall sg (inl a) al => sig_ok sg && sel_sexpr a && sel_sexprlist al
  | CminorSel.Stailcall sg (inr _) al => sig_ok sg && sel_sexprlist al
  | CminorSel.Sbuiltin _ _ args => forallb sel_sbarg args
  | CminorSel.Sseq s1 s2 => sel_sstmt s1 && sel_sstmt s2
  | CminorSel.Sifthenelse c s1 s2 => sel_scond c && sel_sstmt s1 && sel_sstmt s2
  | CminorSel.Sloop s1 | CminorSel.Sblock s1 | CminorSel.Slabel _ s1 => sel_sstmt s1
  | CminorSel.Sswitch x => sel_sexit x
  | CminorSel.Sreturn (Some a) => sel_sexpr a
  end.

Definition sel_sigs_ok (f: CminorSel.function) : bool :=
  sig_ok f.(CminorSel.fn_sig) && sel_sstmt f.(CminorSel.fn_body).

(** * Cminor *)

(** The weight of a constant, of an operator, of a load.  [Selection]
  builds for such a construct a CminorSel expression that weighs at
  most this weight plus the weights of the arguments of the construct.
  The cases that weigh more than one node: the address of a symbol
  that is reached through an indirection, with an offset; the
  conversions between unsigned integers and floating-point numbers; a
  multiplication, a division or a modulus by a constant. *)

Definition cm_wconst (c: Cminor.constant) : Z :=
  match c with
  | Cminor.Oaddrsymbol _ _ => 10
  | _ => 5
  end.

Definition cm_wunop (op: Cminor.unary_operation) : Z :=
  match op with
  | Cminor.Ointuoffloat | Cminor.Ofloatofintu | Cminor.Olonguofsingle => 10
  | Cminor.Ointuofsingle | Cminor.Osingleofintu => 15
  | _ => 5
  end.

Definition cm_wbinop (op: Cminor.binary_operation) : Z :=
  match op with
  | Cminor.Omul | Cminor.Omull => 30
  | Cminor.Odiv | Cminor.Odivl => 50
  | Cminor.Odivu | Cminor.Odivlu => 20
  | Cminor.Omod | Cminor.Omodl => 95
  | Cminor.Omodu | Cminor.Omodlu => 65
  | _ => 5
  end.

Fixpoint cm_wexpr (a: Cminor.expr) : Z :=
  match a with
  | Cminor.Evar _ => 5
  | Cminor.Econst c => cm_wconst c
  | Cminor.Eunop op a1 => cm_wunop op + cm_wexpr a1
  | Cminor.Ebinop op a1 a2 => cm_wbinop op + cm_wexpr a1 + cm_wexpr a2
  | Cminor.Eload _ a1 => 5 + cm_wexpr a1
  end.

Definition cm_wexprlist (al: list Cminor.expr) : Z :=
  fold_right (fun a n => cm_wexpr a + n) 0 al.

(** A call or a builtin of [n] arguments: [Selection] turns it into a
  call, into a builtin that reads at most one register per argument,
  or into the expression of a known builtin function.  A conditional
  statement: a condition, or a selection between two expressions of
  which one can be a variable. *)

Definition cm_wcall (n: Z) : Z := 10 + n.

(** A switch of [n] cases, without its argument.  [Selection] builds
  the exit expression of the switch from the decision tree of
  [Selection.sel_switch_tree]: a comparison of the tree gives code of
  weight 20 at most, and a jump table gives code of weight 50 at
  most.  [cm_wswitch n] bounds the code of a tree that has at most
  [2 n] comparisons and at most one jump table. *)

Definition cm_wswitch (ncases: Z) : Z := 40 * ncases + 50.

Fixpoint cm_wstmt (s: Cminor.stmt) : Z :=
  match s with
  | Cminor.Sskip => 0
  | Cminor.Sassign _ a => cm_wexpr a
  | Cminor.Sstore _ a b => 5 + cm_wexpr a + cm_wexpr b
  | Cminor.Scall _ _ a al => cm_wcall (list_length_z al) + cm_wexpr a + cm_wexprlist al
  | Cminor.Stailcall _ a al => cm_wcall (list_length_z al) + cm_wexpr a + cm_wexprlist al
  | Cminor.Sbuiltin _ _ al => cm_wcall (list_length_z al) + cm_wexprlist al
  | Cminor.Sseq s1 s2 => cm_wstmt s1 + cm_wstmt s2
  | Cminor.Sifthenelse a s1 s2 => 10 + cm_wexpr a + cm_wstmt s1 + cm_wstmt s2
  | Cminor.Sloop s1 => 10 + cm_wstmt s1
  | Cminor.Sblock s1 => cm_wstmt s1
  | Cminor.Sexit _ => 0
  | Cminor.Sswitch _ a cases _ => cm_wexpr a + cm_wswitch (list_length_z cases)
  | Cminor.Sreturn None => 0
  | Cminor.Sreturn (Some a) => cm_wexpr a
  | Cminor.Slabel _ s1 => 5 + cm_wstmt s1
  | Cminor.Sgoto _ => 0
  end.

Definition cm_weight (f: Cminor.function) : Z :=
  list_length_z f.(Cminor.fn_params) + 5 + cm_wstmt f.(Cminor.fn_body).

(** The debug variables of a function body: those of its builtin
  statements. *)

Fixpoint cm_dstmt (s: Cminor.stmt) : list ident :=
  match s with
  | Cminor.Sbuiltin _ ef _ => ef_debug_ident ef
  | Cminor.Sseq s1 s2 | Cminor.Sifthenelse _ s1 s2 => cm_dstmt s1 ++ cm_dstmt s2
  | Cminor.Sloop s1 | Cminor.Sblock s1 | Cminor.Slabel _ s1 => cm_dstmt s1
  | _ => nil
  end.

(** The debug variables that the external functions of a program
  name.  [Selection] turns a call of an external function that the
  compiler inlines into a builtin of this external function. *)

Definition debug_externals {F V: Type} (defs: list (ident * globdef (AST.fundef F) V)) : list ident :=
  flat_map (fun idg => match idg with
                       | (_, Gfun (AST.External ef)) => ef_debug_ident ef
                       | _ => nil
                       end) defs.

Definition cm_debug_idents (p: Cminor.program) (f: Cminor.function) : list ident :=
  cm_dstmt f.(Cminor.fn_body) ++ debug_externals p.(AST.prog_defs).

Fixpoint cm_sstmt (s: Cminor.stmt) : bool :=
  match s with
  | Cminor.Scall _ sg _ _ | Cminor.Stailcall sg _ _ => sig_ok sg
  | Cminor.Sseq s1 s2 | Cminor.Sifthenelse _ s1 s2 => cm_sstmt s1 && cm_sstmt s2
  | Cminor.Sloop s1 | Cminor.Sblock s1 | Cminor.Slabel _ s1 => cm_sstmt s1
  | _ => true
  end.

Definition cm_sigs_ok (f: Cminor.function) : bool :=
  sig_ok f.(Cminor.fn_sig) && cm_sstmt f.(Cminor.fn_body).

(** * Csharpminor *)

(** [Cminorgen] keeps the operators.  The address of a variable is a
  constant.  A case of a switch is a case of the Cminor switch and the
  statement of the case. *)

Fixpoint csh_wexpr (a: Csharpminor.expr) : Z :=
  match a with
  | Csharpminor.Evar _ => 5
  | Csharpminor.Eaddrof _ => 10
  | Csharpminor.Econst _ => 5
  | Csharpminor.Eunop op a1 => cm_wunop op + csh_wexpr a1
  | Csharpminor.Ebinop op a1 a2 => cm_wbinop op + csh_wexpr a1 + csh_wexpr a2
  | Csharpminor.Eload _ a1 => 5 + csh_wexpr a1
  end.

Definition csh_wexprlist (al: list Csharpminor.expr) : Z :=
  fold_right (fun a n => csh_wexpr a + n) 0 al.

Fixpoint csh_wstmt (s: Csharpminor.stmt) : Z :=
  match s with
  | Csharpminor.Sskip => 0
  | Csharpminor.Sset _ a => csh_wexpr a
  | Csharpminor.Sstore _ a b => 5 + csh_wexpr a + csh_wexpr b
  | Csharpminor.Scall _ _ a al => cm_wcall (list_length_z al) + csh_wexpr a + csh_wexprlist al
  | Csharpminor.Sbuiltin _ _ al => cm_wcall (list_length_z al) + csh_wexprlist al
  | Csharpminor.Sseq s1 s2 => csh_wstmt s1 + csh_wstmt s2
  | Csharpminor.Sifthenelse a s1 s2 => 10 + csh_wexpr a + csh_wstmt s1 + csh_wstmt s2
  | Csharpminor.Sloop s1 => 10 + csh_wstmt s1
  | Csharpminor.Sblock s1 => csh_wstmt s1
  | Csharpminor.Sexit _ => 0
  | Csharpminor.Sswitch _ a ls => csh_wexpr a + 50 + csh_wls ls
  | Csharpminor.Sreturn None => 0
  | Csharpminor.Sreturn (Some a) => csh_wexpr a
  | Csharpminor.Slabel _ s1 => 5 + csh_wstmt s1
  | Csharpminor.Sgoto _ => 0
  end

with csh_wls (ls: Csharpminor.lbl_stmt) : Z :=
  match ls with
  | Csharpminor.LSnil => 0
  | Csharpminor.LScons _ s ls' => 40 + csh_wstmt s + csh_wls ls'
  end.

Definition csh_weight (f: Csharpminor.function) : Z :=
  list_length_z f.(Csharpminor.fn_params) + 5 + csh_wstmt f.(Csharpminor.fn_body).

Fixpoint csh_dstmt (s: Csharpminor.stmt) : list ident :=
  match s with
  | Csharpminor.Sbuiltin _ ef _ => ef_debug_ident ef
  | Csharpminor.Sseq s1 s2 | Csharpminor.Sifthenelse _ s1 s2 => csh_dstmt s1 ++ csh_dstmt s2
  | Csharpminor.Sloop s1 | Csharpminor.Sblock s1 | Csharpminor.Slabel _ s1 => csh_dstmt s1
  | Csharpminor.Sswitch _ _ ls => csh_dls ls
  | _ => nil
  end

with csh_dls (ls: Csharpminor.lbl_stmt) : list ident :=
  match ls with
  | Csharpminor.LSnil => nil
  | Csharpminor.LScons _ s ls' => csh_dstmt s ++ csh_dls ls'
  end.

Definition csh_debug_idents (p: Csharpminor.program) (f: Csharpminor.function) : list ident :=
  csh_dstmt f.(Csharpminor.fn_body) ++ debug_externals p.(AST.prog_defs).

Fixpoint csh_sstmt (s: Csharpminor.stmt) : bool :=
  match s with
  | Csharpminor.Scall _ sg _ _ => sig_ok sg
  | Csharpminor.Sseq s1 s2 | Csharpminor.Sifthenelse _ s1 s2 => csh_sstmt s1 && csh_sstmt s2
  | Csharpminor.Sloop s1 | Csharpminor.Sblock s1 | Csharpminor.Slabel _ s1 => csh_sstmt s1
  | Csharpminor.Sswitch _ _ ls => csh_sls ls
  | _ => true
  end

with csh_sls (ls: Csharpminor.lbl_stmt) : bool :=
  match ls with
  | Csharpminor.LSnil => true
  | Csharpminor.LScons _ s ls' => csh_sstmt s && csh_sls ls'
  end.

Definition csh_sigs_ok (f: Csharpminor.function) : bool :=
  sig_ok f.(Csharpminor.fn_sig) && csh_sstmt f.(Csharpminor.fn_body).

(** * Clight *)

(** The weights of the constructs of Clight.  [Cshmgen] builds for a
  construct Csharpminor code that weighs at most the weight of the
  construct plus the weights of its arguments. *)

(** A cast: at most two operators and a constant. *)

Definition cl_wcast : Z := 25.

Definition cl_wunop (op: Cop.unary_operation) : Z :=
  match op with
  | Cop.Onotbool => 10
  | Cop.Onotint => 5
  | Cop.Oneg => 5
  | Cop.Oabsfloat => 15
  end.

(** A binary operator: the conversions of the two arguments and the
  operator; for an addition or a subtraction of a pointer, the
  multiplication or the division by the size of the type pointed to. *)

Definition cl_wbinop (op: Cop.binary_operation) : Z :=
  match op with
  | Cop.Oadd => 55
  | Cop.Osub => 60
  | Cop.Omul => 80
  | Cop.Odiv => 100
  | Cop.Omod => 145
  | Cop.Oand | Cop.Oor | Cop.Oxor => 55
  | Cop.Oshl | Cop.Oshr => 10
  | Cop.Oeq | Cop.One | Cop.Olt | Cop.Ogt | Cop.Ole | Cop.Oge => 55
  end.

Fixpoint cl_wexpr (a: Clight.expr) : Z :=
  match a with
  | Clight.Econst_int _ _ | Clight.Econst_float _ _
  | Clight.Econst_single _ _ | Clight.Econst_long _ _ => 5
  | Clight.Evar _ _ => 15
  | Clight.Etempvar _ _ => 5
  | Clight.Ederef a1 _ => 5 + cl_wexpr a1
  | Clight.Eaddrof a1 _ => cl_wexpr a1
  | Clight.Eunop op a1 _ => cl_wunop op + cl_wexpr a1
  | Clight.Ebinop op a1 a2 _ => cl_wbinop op + cl_wexpr a1 + cl_wexpr a2
  | Clight.Ecast a1 _ => cl_wcast + cl_wexpr a1
  | Clight.Efield a1 _ _ => 35 + cl_wexpr a1
  | Clight.Esizeof _ _ | Clight.Ealignof _ _ => 5
  end.

Definition cl_wexprlist (al: list Clight.expr) : Z :=
  fold_right (fun a n => cl_wexpr a + n) 0 al.

(** An assignment: the left-hand side, the store and the cast of the
  value.  When the left-hand side is a member, it can be a bit-field:
  [Cshmgen] then writes its address twice, with a load, two masks and
  a shift. *)

Definition cl_wassign (a: Clight.expr) : Z :=
  match a with
  | Clight.Efield _ _ _ => 70 + 2 * cl_wexpr a
  | _ => 55 + cl_wexpr a
  end.

Fixpoint cl_wstmt (s: Clight.statement) : Z :=
  match s with
  | Clight.Sskip => 0
  | Clight.Sassign a1 a2 => cl_wassign a1 + cl_wexpr a2
  | Clight.Sset _ a => cl_wexpr a
  | Clight.Scall _ a al => 20 + 26 * list_length_z al + cl_wexpr a + cl_wexprlist al
  | Clight.Sbuiltin _ _ _ al => 10 + 26 * list_length_z al + cl_wexprlist al
  | Clight.Ssequence s1 s2 => cl_wstmt s1 + cl_wstmt s2
  | Clight.Sifthenelse a s1 s2 => 20 + cl_wexpr a + cl_wstmt s1 + cl_wstmt s2
  | Clight.Sloop s1 s2 => 10 + cl_wstmt s1 + cl_wstmt s2
  | Clight.Sbreak => 0
  | Clight.Scontinue => 0
  | Clight.Sreturn None => 0
  | Clight.Sreturn (Some a) => cl_wcast + cl_wexpr a
  | Clight.Sswitch a ls => cl_wexpr a + 50 + cl_wls ls
  | Clight.Slabel _ s1 => 5 + cl_wstmt s1
  | Clight.Sgoto _ => 0
  end

with cl_wls (ls: Clight.labeled_statements) : Z :=
  match ls with
  | Clight.LSnil => 0
  | Clight.LScons _ s ls' => 40 + cl_wstmt s + cl_wls ls'
  end.

(** The weight of a function that [Cshmgen] translates. *)

Definition cl_weight (f: Clight.function) : Z :=
  list_length_z f.(Clight.fn_params) + 5 + cl_wstmt f.(Clight.fn_body).

(** The weight of a function that [SimplLocals] translates.  The pass
  writes, for a parameter, a debug builtin and an assignment or a
  store, and for a variable that stays in memory, a debug builtin. *)

Definition cl_weight_locals (f: Clight.function) : Z :=
  5 + 168 * list_length_z f.(Clight.fn_params) + 51 * list_length_z f.(Clight.fn_vars)
  + cl_wstmt f.(Clight.fn_body).

Fixpoint cl_dstmt (s: Clight.statement) : list ident :=
  match s with
  | Clight.Sbuiltin _ ef _ _ => ef_debug_ident ef
  | Clight.Ssequence s1 s2 | Clight.Sloop s1 s2 | Clight.Sifthenelse _ s1 s2 =>
      cl_dstmt s1 ++ cl_dstmt s2
  | Clight.Sswitch _ ls => cl_dls ls
  | Clight.Slabel _ s1 => cl_dstmt s1
  | _ => nil
  end

with cl_dls (ls: Clight.labeled_statements) : list ident :=
  match ls with
  | Clight.LSnil => nil
  | Clight.LScons _ s ls' => cl_dstmt s ++ cl_dls ls'
  end.

(** The debug variables that the external functions of a CompCert C
  or Clight program name. *)

Definition debug_externals_c {F: Type} (defs: list (ident * globdef (Ctypes.fundef F) type)) : list ident :=
  flat_map (fun idg => match idg with
                       | (_, Gfun (Ctypes.External ef _ _ _)) => ef_debug_ident ef
                       | _ => nil
                       end) defs.

(** The debug variables of a function that [Cshmgen] translates. *)

Definition cl_debug_idents (p: Clight.program) (f: Clight.function) : list ident :=
  cl_dstmt f.(Clight.fn_body) ++ debug_externals_c p.(Ctypes.prog_defs).

(** The debug variables of a function that [SimplLocals] translates:
  the pass can write a debug builtin for each parameter and for each local
  variable. *)

Definition cl_debug_idents_locals (p: Clight.program) (f: Clight.function) : list ident :=
  map fst f.(Clight.fn_params) ++ map fst f.(Clight.fn_vars)
  ++ cl_dstmt f.(Clight.fn_body) ++ debug_externals_c p.(Ctypes.prog_defs).

(** * CompCert C *)

(** The weight of an expression depends on the destination under
  which [SimplExpr] translates it: [k] is the length of the chain of
  temporaries that receive its value (0 when the expression is
  translated for its value or for its effects).  Each element of the
  chain is one assignment with a cast.  The arms of a conditional
  expression and the second operand of a sequential operator are
  translated under a chain that is one element longer. *)

Definition c_wset : Z := 30.

(** The left-hand side of an assignment is translated into a variable
  when it is a variable.  Any other left-hand side can become a member
  in Clight, even when it is not a member in the source: [SimplExpr]
  simplifies [*&e] into [e].  Such a left-hand side is weighed as a
  bit-field: [Cshmgen] writes its address twice. *)

Definition c_is_var (a: Csyntax.expr) : bool :=
  match a with Csyntax.Evar _ _ => true | _ => false end.

Fixpoint c_wexpr (k: Z) (a: Csyntax.expr) {struct a} : Z :=
  match a with
  | Csyntax.Eval _ _ => 5 + c_wset * k
  | Csyntax.Evar _ _ => 15 + c_wset * k
  | Csyntax.Efield r _ _ => 35 + c_wexpr 0 r + c_wset * k
  | Csyntax.Evalof l _ =>
      (if type_is_volatile (Csyntax.typeof l) then 41 else 0) + c_wexpr 0 l + c_wset * k
  | Csyntax.Ederef r _ => 5 + c_wexpr 0 r + c_wset * k
  | Csyntax.Eaddrof l _ => c_wexpr 0 l + c_wset * k
  | Csyntax.Eunop op r _ => cl_wunop op + c_wexpr 0 r + c_wset * k
  | Csyntax.Ebinop op r1 r2 _ => cl_wbinop op + c_wexpr 0 r1 + c_wexpr 0 r2 + c_wset * k
  | Csyntax.Ecast r _ => cl_wcast + c_wexpr 0 r + c_wset * k
  | Csyntax.Eseqand r1 r2 _ => 30 + c_wexpr 0 r1 + c_wexpr (k + 1) r2 + c_wset * k
  | Csyntax.Eseqor r1 r2 _ => 30 + c_wexpr 0 r1 + c_wexpr (k + 1) r2 + c_wset * k
  | Csyntax.Econdition r1 r2 r3 _ =>
      25 + c_wexpr 0 r1 + c_wexpr (k + 1) r2 + c_wexpr (k + 1) r3
  | Csyntax.Esizeof _ _ => 5 + c_wset * k
  | Csyntax.Ealignof _ _ => 5 + c_wset * k
  | Csyntax.Eassign l r _ =>
      (if c_is_var l then 97 + c_wexpr 0 l else 165 + 2 * c_wexpr 0 l)
      + c_wexpr 0 r + c_wset * k
  | Csyntax.Eassignop op l r _ _ =>
      (if type_is_volatile (Csyntax.typeof l) then 41 else 0) + cl_wbinop op
      + (if c_is_var l then 97 + 2 * c_wexpr 0 l else 165 + 3 * c_wexpr 0 l)
      + c_wexpr 0 r + c_wset * k
  | Csyntax.Epostincr _ l _ =>
      (if c_is_var l
       then (if type_is_volatile (Csyntax.typeof l) then 41 else 0) + 137 + 2 * c_wexpr 0 l
       else 186 + 3 * c_wexpr 0 l)
      + c_wset * k
  | Csyntax.Ecomma r1 r2 _ => c_wexpr 0 r1 + c_wexpr k r2
  | Csyntax.Ecall r1 rl _ => 25 + c_wexpr 0 r1 + c_wexprlist rl + c_wset * k
  | Csyntax.Ebuiltin _ _ rl _ => 15 + c_wexprlist rl + c_wset * k
  | Csyntax.Eloc _ _ _ _ => 0
  | Csyntax.Eparen _ _ _ => 0
  end

with c_wexprlist (rl: Csyntax.exprlist) {struct rl} : Z :=
  match rl with
  | Csyntax.Enil => 0
  | Csyntax.Econs r rl' => 26 + c_wexpr 0 r + c_wexprlist rl'
  end.

Fixpoint c_wstmt (s: Csyntax.statement) : Z :=
  match s with
  | Csyntax.Sskip => 0
  | Csyntax.Sdo a => c_wexpr 0 a
  | Csyntax.Ssequence s1 s2 => c_wstmt s1 + c_wstmt s2
  | Csyntax.Sifthenelse a s1 s2 => 20 + c_wexpr 0 a + c_wstmt s1 + c_wstmt s2
  | Csyntax.Swhile a s1 => 30 + c_wexpr 0 a + c_wstmt s1
  | Csyntax.Sdowhile a s1 => 30 + c_wexpr 0 a + c_wstmt s1
  | Csyntax.Sfor s1 a s2 s3 => 30 + c_wstmt s1 + c_wexpr 0 a + c_wstmt s2 + c_wstmt s3
  | Csyntax.Sbreak => 0
  | Csyntax.Scontinue => 0
  | Csyntax.Sreturn None => 0
  | Csyntax.Sreturn (Some a) => cl_wcast + c_wexpr 0 a
  | Csyntax.Sswitch a ls => c_wexpr 0 a + 50 + c_wls ls
  | Csyntax.Slabel _ s1 => 5 + c_wstmt s1
  | Csyntax.Sgoto _ => 0
  end

with c_wls (ls: Csyntax.labeled_statements) : Z :=
  match ls with
  | Csyntax.LSnil => 0
  | Csyntax.LScons _ s ls' => 40 + c_wstmt s + c_wls ls'
  end.

Definition c_weight (f: Csyntax.function) : Z :=
  5 + 168 * list_length_z f.(Csyntax.fn_params) + 51 * list_length_z f.(Csyntax.fn_vars)
  + c_wstmt f.(Csyntax.fn_body).

(** The debug variables that the builtins of the body name. *)

Fixpoint c_dexpr (a: Csyntax.expr) : list ident :=
  match a with
  | Csyntax.Eval _ _ | Csyntax.Evar _ _ | Csyntax.Esizeof _ _ | Csyntax.Ealignof _ _
  | Csyntax.Eloc _ _ _ _ => nil
  | Csyntax.Efield r _ _ | Csyntax.Evalof r _ | Csyntax.Ederef r _ | Csyntax.Eaddrof r _
  | Csyntax.Eunop _ r _ | Csyntax.Ecast r _ | Csyntax.Epostincr _ r _ | Csyntax.Eparen r _ _ =>
      c_dexpr r
  | Csyntax.Ebinop _ r1 r2 _ | Csyntax.Eseqand r1 r2 _ | Csyntax.Eseqor r1 r2 _
  | Csyntax.Eassign r1 r2 _ | Csyntax.Eassignop _ r1 r2 _ _ | Csyntax.Ecomma r1 r2 _ =>
      c_dexpr r1 ++ c_dexpr r2
  | Csyntax.Econdition r1 r2 r3 _ => c_dexpr r1 ++ c_dexpr r2 ++ c_dexpr r3
  | Csyntax.Ecall r1 rl _ => c_dexpr r1 ++ c_dexprlist rl
  | Csyntax.Ebuiltin ef _ rl _ => ef_debug_ident ef ++ c_dexprlist rl
  end

with c_dexprlist (rl: Csyntax.exprlist) : list ident :=
  match rl with
  | Csyntax.Enil => nil
  | Csyntax.Econs r rl' => c_dexpr r ++ c_dexprlist rl'
  end.

Fixpoint c_dstmt (s: Csyntax.statement) : list ident :=
  match s with
  | Csyntax.Sskip | Csyntax.Sbreak | Csyntax.Scontinue | Csyntax.Sgoto _
  | Csyntax.Sreturn None => nil
  | Csyntax.Sdo a | Csyntax.Sreturn (Some a) => c_dexpr a
  | Csyntax.Ssequence s1 s2 => c_dstmt s1 ++ c_dstmt s2
  | Csyntax.Sifthenelse a s1 s2 => c_dexpr a ++ c_dstmt s1 ++ c_dstmt s2
  | Csyntax.Swhile a s1 | Csyntax.Sdowhile a s1 => c_dexpr a ++ c_dstmt s1
  | Csyntax.Sfor s1 a s2 s3 => c_dstmt s1 ++ c_dexpr a ++ c_dstmt s2 ++ c_dstmt s3
  | Csyntax.Sswitch a ls => c_dexpr a ++ c_dls ls
  | Csyntax.Slabel _ s1 => c_dstmt s1
  end

with c_dls (ls: Csyntax.labeled_statements) : list ident :=
  match ls with
  | Csyntax.LSnil => nil
  | Csyntax.LScons _ s ls' => c_dstmt s ++ c_dls ls'
  end.

(** The debug variables of a function of a program: its parameters,
  its local variables, the variables that the builtins of its body
  name, and the variables that the external functions of the program
  name.  The parameters and the local variables are counted whatever
  [Compopts.debug] answers. *)

Definition c_debug_idents (p: Csyntax.program) (f: Csyntax.function) : list ident :=
  map fst f.(Csyntax.fn_params) ++ map fst f.(Csyntax.fn_vars)
  ++ c_dstmt f.(Csyntax.fn_body) ++ debug_externals_c p.(Ctypes.prog_defs).

(** * The clause of CompCert C *)

(** The clause on a function, for the budget [B]: the weight plus
  one, times the number of debug variables plus one, plus two, is at
  most [B].  It is [RTLsize.wf_size B] with the weight in the place of
  the size and the count of [c_debug_idents] in the place of the
  number of debug variables. *)

Definition csize_function (B: Z) (p: Csyntax.program) (f: Csyntax.function) : Prop :=
  (c_weight f + 1) * (list_length_z (c_debug_idents p f) + 1) + 2 <= B.

Definition csize_program (B: Z) (p: Csyntax.program) : Prop :=
  forall id f, In (id, Gfun (Ctypes.Internal f)) p.(Ctypes.prog_defs) -> csize_function B p f.

(** The clause at the budget of the back end. *)

Definition csize_within (p: Csyntax.program) : Prop :=
  csize_program size_budget p.

(** The functions that decide the clause. *)

Definition csize_function_dec (B: Z) (p: Csyntax.program) (f: Csyntax.function) : bool :=
  zle ((c_weight f + 1) * (list_length_z (c_debug_idents p f) + 1) + 2) B.

Definition csize_program_dec (B: Z) (p: Csyntax.program) : bool :=
  forallb (fun idg => match idg with
                      | (_, Gfun (Ctypes.Internal f)) => csize_function_dec B p f
                      | _ => true
                      end) p.(Ctypes.prog_defs).

Definition csize_within_dec (p: Csyntax.program) : bool :=
  csize_program_dec size_budget p.

Lemma csize_function_dec_correct:
  forall B p f, csize_function_dec B p f = true <-> csize_function B p f.
Proof.
  intros; unfold csize_function_dec, csize_function.
  destruct (zle _ _); split; intros; auto; discriminate.
Qed.

Lemma csize_program_dec_correct:
  forall B p, csize_program_dec B p = true <-> csize_program B p.
Proof.
  intros; unfold csize_program_dec, csize_program. rewrite forallb_forall. split.
- intros H id f IN. apply csize_function_dec_correct. exact (H _ IN).
- intros H [id g] IN. destruct g as [[f|ef targs tres cc]|v]; auto.
  apply csize_function_dec_correct. exact (H _ _ IN).
Qed.

Theorem csize_within_dec_correct:
  forall p, csize_within_dec p = true <-> csize_within p.
Proof.
  intros. apply csize_program_dec_correct.
Qed.
