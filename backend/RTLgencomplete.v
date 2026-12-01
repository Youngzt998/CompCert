(** Completeness of the pass [RTLgen]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import Maps Iteration AST Integers Builtins Op Conventions.
Require Import CminorSel.
Require Import Asmgencomplete.

(** * Well-formed CminorSel programs *)

(** [wf_program] is the predicate of well-formedness of CminorSel, the
  language that [RTLgen] translates.  It is a conjunction of clauses
  about the program alone.  Every clause is there because [RTLgen] or a
  later pass needs it in order to succeed or to produce a well-formed
  program; the comment of a clause names that pass. *)

(** ** Clauses on the global definitions *)

(** The clauses on the global definitions are defined in
  [Completeness]: [public_defined], [defs_count_bounded] and
  [init_refs_ok], with [global_usable] and [call_usable], the
  conditions on the identifiers that a function body names. *)

(** ** Memory chunks and operations *)

(** [wf_chunk] and [wf_operation], the clauses on a memory chunk and
  on an operation, are defined in [Asmgencomplete]. *)

(** ** Typing *)

(** CminorSel has no typing judgment of its own.  The judgment below is
  built from the typing functions of RTL ([type_of_operation],
  [type_of_addressing], [type_of_condition], [type_of_chunk],
  [proj_sig_args], [proj_sig_res], [tailcall_possible]), rule for rule
  against [RTLtyping.wt_instr], so that the RTL code that [RTLgen]
  builds for a well-typed function is well typed.  [env] gives the type
  of every variable and [tret] is the result type of the function.  The
  list [le] gives the types of the enclosing let-bound values, innermost
  first.  By the rule [wt_Eletvar], every let variable of a well-typed
  function is bound, which [RTLgen] needs. *)

Section WT.

Variable env: ident -> typ.
Variable tret: xtype.

Inductive wt_expr: list typ -> expr -> typ -> Prop :=
  | wt_Evar: forall le id,
      wt_expr le (Evar id) (env id)
  | wt_Eop_move: forall le a t,
      wt_expr le a t ->
      wt_expr le (Eop Omove (Econs a Enil)) t
  | wt_Eop: forall le op al,
      op <> Omove ->
      wt_exprlist le al (fst (type_of_operation op)) ->
      wt_expr le (Eop op al) (snd (type_of_operation op))
  | wt_Eload: forall le chunk addr al,
      wt_exprlist le al (type_of_addressing addr) ->
      wt_expr le (Eload chunk addr al) (type_of_chunk chunk)
  | wt_Econdition: forall le c b1 b2 t,
      wt_condexpr le c -> wt_expr le b1 t -> wt_expr le b2 t ->
      wt_expr le (Econdition c b1 b2) t
  | wt_Elet: forall le b c t1 t2,
      wt_expr le b t1 -> wt_expr (t1 :: le) c t2 ->
      wt_expr le (Elet b c) t2
  | wt_Eletvar: forall le n t,
      nth_error le n = Some t ->
      wt_expr le (Eletvar n) t
  | wt_Ebuiltin: forall le ef al tl,
      wt_exprlist le al tl ->
      match ef with
      | EF_annot _ _ _ | EF_debug _ _ _ => True
      | _ => tl = proj_sig_args (ef_sig ef)
      end ->
      wt_expr le (Ebuiltin ef al) (proj_sig_res (ef_sig ef))
  | wt_Eexternal: forall le id sg al,
      wt_exprlist le al (proj_sig_args sg) ->
      wt_expr le (Eexternal id sg al) (proj_sig_res sg)

with wt_exprlist: list typ -> exprlist -> list typ -> Prop :=
  | wt_Enil: forall le,
      wt_exprlist le Enil nil
  | wt_Econs: forall le a al t tl,
      wt_expr le a t -> wt_exprlist le al tl ->
      wt_exprlist le (Econs a al) (t :: tl)

with wt_condexpr: list typ -> condexpr -> Prop :=
  | wt_CEcond: forall le c al,
      wt_exprlist le al (type_of_condition c) ->
      wt_condexpr le (CEcond c al)
  | wt_CEcondition: forall le c1 c2 c3,
      wt_condexpr le c1 -> wt_condexpr le c2 -> wt_condexpr le c3 ->
      wt_condexpr le (CEcondition c1 c2 c3)
  | wt_CElet: forall le a c t,
      wt_expr le a t -> wt_condexpr (t :: le) c ->
      wt_condexpr le (CElet a c).

Inductive wt_exitexpr: list typ -> exitexpr -> Prop :=
  | wt_XEexit: forall le n,
      wt_exitexpr le (XEexit n)
  | wt_XEjumptable: forall le a tbl,
      wt_expr le a Tint ->
      list_length_z tbl * 4 <= Int.max_unsigned ->
      wt_exitexpr le (XEjumptable a tbl)
  | wt_XEcondition: forall le c x1 x2,
      wt_condexpr le c -> wt_exitexpr le x1 -> wt_exitexpr le x2 ->
      wt_exitexpr le (XEcondition c x1 x2)
  | wt_XElet: forall le a x t,
      wt_expr le a t -> wt_exitexpr (t :: le) x ->
      wt_exitexpr le (XElet a x).

(** The argument [a] of a builtin has the type [t].  The leaves [BA e]
  are the expressions that [RTLgen] computes into registers.  A leaf
  below [BA_splitlong] or [BA_addptr] has a type of its own. *)

Definition wt_builtin_arg (a: builtin_arg expr) (t: typ) : Prop :=
  Forall (fun e => exists t', wt_expr nil e t') (params_of_builtin_arg a)
  /\ match a with
     | BA e => wt_expr nil e t
     | BA_int _ => t = Tint
     | BA_long _ => t = Tlong
     | BA_float _ => t = Tfloat
     | BA_single _ => t = Tsingle
     | BA_loadstack chunk _ | BA_loadglobal chunk _ _ => t = type_of_chunk chunk
     | BA_addrstack _ | BA_addrglobal _ _ | BA_addptr _ _ => t = Tptr
     | BA_splitlong _ _ => t = Tlong
     end.

Inductive wt_stmt: stmt -> Prop :=
  | wt_Sskip:
      wt_stmt Sskip
  | wt_Sassign: forall id a,
      wt_expr nil a (env id) ->
      wt_stmt (Sassign id a)
  | wt_Sstore: forall chunk addr al b,
      wt_exprlist nil al (type_of_addressing addr) ->
      wt_expr nil b (type_of_chunk chunk) ->
      wt_stmt (Sstore chunk addr al b)
  | wt_Scall: forall optid sg fn cl,
      match fn with inl b => wt_expr nil b Tptr | inr _ => True end ->
      wt_exprlist nil cl (proj_sig_args sg) ->
      match optid with Some id => env id = proj_sig_res sg | None => True end ->
      wt_stmt (Scall optid sg fn cl)
  | wt_Stailcall: forall sg fn cl,
      match fn with inl b => wt_expr nil b Tptr | inr _ => True end ->
      wt_exprlist nil cl (proj_sig_args sg) ->
      sg.(sig_res) = tret ->
      tailcall_possible sg ->
      wt_stmt (Stailcall sg fn cl)
  | wt_Sbuiltin: forall res ef args,
      match ef with
      | EF_annot _ _ _ | EF_debug _ _ _ =>
          Forall (fun e => exists t, wt_expr nil e t)
                 (params_of_builtin_args args)
      | _ => list_forall2 wt_builtin_arg args (proj_sig_args (ef_sig ef))
      end ->
      match res with
      | BR id => env id = proj_sig_res (ef_sig ef)
      | _ => True
      end ->
      wt_stmt (Sbuiltin res ef args)
  | wt_Sseq: forall s1 s2,
      wt_stmt s1 -> wt_stmt s2 ->
      wt_stmt (Sseq s1 s2)
  | wt_Sifthenelse: forall c s1 s2,
      wt_condexpr nil c -> wt_stmt s1 -> wt_stmt s2 ->
      wt_stmt (Sifthenelse c s1 s2)
  | wt_Sloop: forall s,
      wt_stmt s ->
      wt_stmt (Sloop s)
  | wt_Sblock: forall s,
      wt_stmt s ->
      wt_stmt (Sblock s)
  | wt_Sexit: forall n,
      wt_stmt (Sexit n)
  | wt_Sswitch: forall x,
      wt_exitexpr nil x ->
      wt_stmt (Sswitch x)
  | wt_Sreturn_none:
      wt_stmt (Sreturn None)
  | wt_Sreturn_some: forall a,
      wt_expr nil a (proj_xtype tret) ->
      wt_stmt (Sreturn (Some a))
  | wt_Slabel: forall lbl s,
      wt_stmt s ->
      wt_stmt (Slabel lbl s)
  | wt_Sgoto: forall lbl,
      wt_stmt (Sgoto lbl).

End WT.

(** A function is well typed if some assignment of types to its
  variables agrees with its signature on the parameters and types its
  body. *)

Definition wt_function (f: CminorSel.function) : Prop :=
  exists env: ident -> typ,
    map env f.(CminorSel.fn_params) = proj_sig_args f.(CminorSel.fn_sig)
    /\ wt_stmt env f.(CminorSel.fn_sig).(sig_res) f.(CminorSel.fn_body).

(** ** Traversals of a function body *)

(** [all_expr Q a]: [Q] holds of [a] and of every subexpression of [a],
  through expression lists and conditional expressions.

  [all_exitexpr Q Qx k x]: [Qx k] holds of [x] and of every exit
  expression inside [x], and [all_expr Q] of every expression inside
  [x].

  [all_stmt Q Qx Qs k s]: [Qs k'] holds of [s] and of every statement
  inside [s], [all_exitexpr Q Qx k'] of the exit expression of every
  [Sswitch], and [all_expr Q] of every expression of these statements.
  Here [k'] is [k] plus the number of [Sblock] that enclose the
  statement inside [s].  The expressions of a [Sbuiltin] are the leaves
  [BA] of its arguments. *)

Section ALL.

Variable Q: expr -> Prop.
Variable Qx: nat -> exitexpr -> Prop.
Variable Qs: nat -> stmt -> Prop.

Fixpoint all_expr (a: expr) : Prop :=
  Q a /\
  match a with
  | Evar _ | Eletvar _ => True
  | Eop _ al | Eload _ _ al | Ebuiltin _ al | Eexternal _ _ al =>
      all_exprlist al
  | Econdition c b1 b2 => all_condexpr c /\ all_expr b1 /\ all_expr b2
  | Elet b c => all_expr b /\ all_expr c
  end

with all_exprlist (al: exprlist) : Prop :=
  match al with
  | Enil => True
  | Econs a al' => all_expr a /\ all_exprlist al'
  end

with all_condexpr (c: condexpr) : Prop :=
  match c with
  | CEcond _ al => all_exprlist al
  | CEcondition c1 c2 c3 =>
      all_condexpr c1 /\ all_condexpr c2 /\ all_condexpr c3
  | CElet a c' => all_expr a /\ all_condexpr c'
  end.

Fixpoint all_exitexpr (k: nat) (x: exitexpr) : Prop :=
  Qx k x /\
  match x with
  | XEexit _ => True
  | XEjumptable a _ => all_expr a
  | XEcondition c x1 x2 =>
      all_condexpr c /\ all_exitexpr k x1 /\ all_exitexpr k x2
  | XElet a x' => all_expr a /\ all_exitexpr k x'
  end.

Fixpoint all_stmt (k: nat) (s: stmt) : Prop :=
  Qs k s /\
  match s with
  | Sskip | Sexit _ | Sgoto _ | Sreturn None => True
  | Sassign _ a | Sreturn (Some a) => all_expr a
  | Sstore _ _ al b => all_exprlist al /\ all_expr b
  | Scall _ _ (inl b) cl | Stailcall _ (inl b) cl =>
      all_expr b /\ all_exprlist cl
  | Scall _ _ (inr _) cl | Stailcall _ (inr _) cl => all_exprlist cl
  | Sbuiltin _ _ args => Forall all_expr (params_of_builtin_args args)
  | Sseq s1 s2 => all_stmt k s1 /\ all_stmt k s2
  | Sifthenelse c s1 s2 => all_condexpr c /\ all_stmt k s1 /\ all_stmt k s2
  | Sloop s1 | Slabel _ s1 => all_stmt k s1
  | Sblock s1 => all_stmt (S k) s1
  | Sswitch x => all_exitexpr k x
  end.

End ALL.

(** The labels that a statement defines. *)

Fixpoint labels_of (s: stmt) : list Cminor.label :=
  match s with
  | Sseq s1 s2 | Sifthenelse _ s1 s2 => labels_of s1 ++ labels_of s2
  | Sloop s1 | Sblock s1 => labels_of s1
  | Slabel lbl s1 => lbl :: labels_of s1
  | _ => nil
  end.

(** The global identifiers that an expression or a statement names in
  its operations, in its addressing modes and in the arguments of its
  builtins. *)

Fixpoint globals_expr (a: expr) : list ident :=
  match a with
  | Evar _ | Eletvar _ => nil
  | Eop op al => globals_operation op ++ globals_exprlist al
  | Eload _ addr al => globals_addressing addr ++ globals_exprlist al
  | Econdition c b1 b2 =>
      globals_condexpr c ++ globals_expr b1 ++ globals_expr b2
  | Elet b c => globals_expr b ++ globals_expr c
  | Ebuiltin _ al => globals_exprlist al
  | Eexternal _ _ al => globals_exprlist al
  end

with globals_exprlist (al: exprlist) : list ident :=
  match al with
  | Enil => nil
  | Econs a al' => globals_expr a ++ globals_exprlist al'
  end

with globals_condexpr (c: condexpr) : list ident :=
  match c with
  | CEcond _ al => globals_exprlist al
  | CEcondition c1 c2 c3 =>
      globals_condexpr c1 ++ globals_condexpr c2 ++ globals_condexpr c3
  | CElet a c' => globals_expr a ++ globals_condexpr c'
  end.

Fixpoint globals_exitexpr (x: exitexpr) : list ident :=
  match x with
  | XEexit _ => nil
  | XEjumptable a _ => globals_expr a
  | XEcondition c x1 x2 =>
      globals_condexpr c ++ globals_exitexpr x1 ++ globals_exitexpr x2
  | XElet a x' => globals_expr a ++ globals_exitexpr x'
  end.

Fixpoint globals_stmt (s: stmt) : list ident :=
  match s with
  | Sskip | Sexit _ | Sgoto _ | Sreturn None => nil
  | Sassign _ a | Sreturn (Some a) => globals_expr a
  | Sstore _ addr al b =>
      globals_addressing addr ++ globals_exprlist al ++ globals_expr b
  | Scall _ _ (inl b) cl | Stailcall _ (inl b) cl =>
      globals_expr b ++ globals_exprlist cl
  | Scall _ _ (inr _) cl | Stailcall _ (inr _) cl => globals_exprlist cl
  | Sbuiltin _ _ args =>
      globals_of_builtin_args args
      ++ flat_map globals_expr (params_of_builtin_args args)
  | Sseq s1 s2 => globals_stmt s1 ++ globals_stmt s2
  | Sifthenelse c s1 s2 =>
      globals_condexpr c ++ globals_stmt s1 ++ globals_stmt s2
  | Sloop s1 | Sblock s1 | Slabel _ s1 => globals_stmt s1
  | Sswitch x => globals_exitexpr x
  end.

(** ** Clauses on the body of a function *)

(** The identifier [id] is a parameter or a variable of [f]. *)

Definition bound_var (f: CminorSel.function) (id: ident) : Prop :=
  In id f.(CminorSel.fn_params) \/ In id f.(CminorSel.fn_vars).

(** The clause on an expression of the body of [f]. *)

Definition expr_ok (f: CminorSel.function) (a: expr) : Prop :=
  match a with
  | Evar id => bound_var f id
      (**r [RTLgen]: the variable has a register *)
  | Eop op _ => wf_operation op
      (**r [Constprop], [Asmgen]: the clauses of [wf_operation] *)
  | Eload chunk _ _ => wf_chunk chunk
      (**r [Asmgen]: the chunk has a load instruction *)
  | _ => True
  end.

(** The clause on an exit expression that [k] blocks enclose. *)

Definition exit_ok (k: nat) (x: exitexpr) : Prop :=
  match x with
  | XEexit n => (n < k)%nat
      (**r [RTLgen]: the exit has its block *)
  | XEjumptable _ tbl => Forall (fun n => (n < k)%nat) tbl
      (**r [RTLgen]: every entry of the table has its block *)
  | _ => True
  end.

(** The clause on a statement of the body of [f] that [k] blocks
  enclose. *)

Definition stmt_ok (f: CminorSel.function) (k: nat) (s: stmt) : Prop :=
  match s with
  | Sassign id _ | Scall (Some id) _ _ _ | Sbuiltin (BR id) _ _ =>
      bound_var f id
      (**r [RTLgen]: the destination has a register *)
  | Sbuiltin (BR_splitlong _ _) _ _ => False
      (**r [RTLgen], [Allocation]: the result is [BR] or [BR_none] *)
  | Sstore chunk _ _ _ => wf_chunk chunk
      (**r [Asmgen]: the chunk has a store instruction *)
  | Sexit n => (n < k)%nat
      (**r [RTLgen]: the exit has its block *)
  | Sreturn (Some _) => f.(CminorSel.fn_sig).(sig_res) <> Xvoid
      (**r [RTLgen]: the function has a result *)
  | Sgoto lbl => In lbl (labels_of f.(CminorSel.fn_body))
      (**r [RTLgen]: the label is defined *)
  | _ => True
  end.

(** ** Well-formed functions and programs *)

Record wf_function (f: CminorSel.function) : Prop :=
  mk_wf_function {
    wf_typing: wt_function f;
      (**r [RTLgen]: bound let variables; [Allocation]: well-typed RTL *)
    wf_body: all_stmt (expr_ok f) exit_ok (stmt_ok f) O f.(CminorSel.fn_body);
      (**r the clauses [expr_ok], [exit_ok] and [stmt_ok] *)
    wf_labels: list_norepet (labels_of f.(CminorSel.fn_body));
      (**r [RTLgen]: no label is defined twice *)
    wf_stackspace: f.(CminorSel.fn_stackspace) <= Ptrofs.max_signed
      (**r [Inlining], [Stacking]: the bound on the stack block *)
}.

(** The function that an [Eexternal], a [Scall] or a [Stailcall] names
  is usable with the signature of the call. *)

Definition expr_calls_usable (p: CminorSel.program) (a: expr) : Prop :=
  match a with
  | Eexternal id sg _ => call_usable p id sg
  | _ => True
  end.

Definition stmt_calls_usable
    (p: CminorSel.program) (k: nat) (s: stmt) : Prop :=
  match s with
  | Scall _ sg (inr id) _ | Stailcall sg (inr id) _ => call_usable p id sg
  | _ => True
  end.

(** The identifiers that the body of [f] names are usable.  Needed by
  [Unusedglob], and by [CSE] as [global_usable] and [call_usable]
  say. *)

Definition references_usable
    (p: CminorSel.program) (f: CminorSel.function) : Prop :=
  (forall id,
   In id (globals_stmt f.(CminorSel.fn_body)) -> global_usable p id)
  /\ all_stmt (expr_calls_usable p) (fun _ _ => True) (stmt_calls_usable p)
              O f.(CminorSel.fn_body).

Definition wf_program (p: CminorSel.program) : Prop :=
  (forall id f, In (id, Gfun (Internal f)) p.(prog_defs) ->
     wf_function f /\ references_usable p f)
  /\ public_defined p       (**r [Unusedglob]: every reference is defined *)
  /\ init_refs_ok p         (**r [Unusedglob]; [CSE], after [Constprop] *)
  /\ defs_count_bounded p.  (**r [Unusedglob]: the traversal ends *)

(** * Completeness of the pass *)

Require RTLgen Tailcallcomplete.

(** The statement: [RTLgen.transl_program] succeeds on every well-formed
  CminorSel program and produces a well-formed RTL program.

  The pass calls [RTLgen.more_likely], which is declared without a
  definition, to choose which branch of a [Sifthenelse] it translates
  first.  Its answer is not checked.  For either answer the pass
  translates the two branches with the same arguments, then the
  condition, so whether it succeeds and whether its output is well
  formed are independent of the answer.  The statement therefore has
  no hypothesis. *)

Definition transf_program_complete : Prop :=
  complete wf_program RTLgen.transl_program Tailcallcomplete.wf_program.
