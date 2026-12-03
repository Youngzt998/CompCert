(** Completeness of the pass [Cminorgen]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import Maps Integers Iteration AST Builtins.
Require Import Csharpminor.
Require Cminortyping.
Require Import Selectioncomplete Asmgencomplete.

(** * Well-formed Csharpminor programs *)

(** The predicate [wf_program] is a conjunction of clauses about a
  Csharpminor program alone.  Each clause is there because a pass of
  the compiler, [Cminorgen] or a later one, needs it in order to
  succeed on the translation of the program; the comment of a clause
  names that pass. *)

(** ** Typing *)

(** Csharpminor has no typing judgment of its own.  The rules below are
  those of [Cminortyping.wt_expr] and [Cminortyping.wt_stmt], stated over
  the syntax of Csharpminor.  [Cminorgen] translates every construct to
  Cminor constructs that carry the same typing constraints: the address
  of a variable becomes a constant of type [Tptr], and the case bodies of
  a [Sswitch] become statements of the function body. *)

Definition type_constant (c: constant) : typ :=
  match c with
  | Ointconst _ => Tint
  | Ofloatconst _ => Tfloat
  | Osingleconst _ => Tsingle
  | Olongconst _ => Tlong
  end.

Section WT.

(** [env] gives the type of each temporary; [tret] is the result type
  of the function. *)

Variable env: ident -> typ.
Variable tret: xtype.

Inductive wt_expr: expr -> typ -> Prop :=
  | wt_Evar: forall id,
      wt_expr (Evar id) (env id)
  | wt_Eaddrof: forall id,
      wt_expr (Eaddrof id) Tptr
  | wt_Econst: forall c,
      wt_expr (Econst c) (type_constant c)
  | wt_Eunop: forall op a1 targ1 tres,
      Cminortyping.type_unop op = (targ1, tres) ->
      wt_expr a1 targ1 ->
      wt_expr (Eunop op a1) tres
  | wt_Ebinop: forall op a1 a2 targ1 targ2 tres,
      Cminortyping.type_binop op = (targ1, targ2, tres) ->
      wt_expr a1 targ1 -> wt_expr a2 targ2 ->
      wt_expr (Ebinop op a1 a2) tres
  | wt_Eload: forall chunk a1,
      wt_expr a1 Tptr ->
      wt_expr (Eload chunk a1) (type_of_chunk chunk).

Definition wt_opt_assign (optid: option ident) (ty: xtype) : Prop :=
  match optid with
  | Some id => proj_xtype ty = env id
  | None => True
  end.

Inductive wt_stmt: stmt -> Prop :=
  | wt_Sskip:
      wt_stmt Sskip
  | wt_Sset: forall id a,
      wt_expr a (env id) ->
      wt_stmt (Sset id a)
  | wt_Sstore: forall chunk a1 a2,
      wt_expr a1 Tptr -> wt_expr a2 (type_of_chunk chunk) ->
      wt_stmt (Sstore chunk a1 a2)
  | wt_Scall: forall optid sg a1 al,
      wt_expr a1 Tptr -> list_forall2 wt_expr al (proj_sig_args sg) ->
      wt_opt_assign optid sg.(sig_res) ->
      wt_stmt (Scall optid sg a1 al)
  | wt_Sbuiltin: forall optid ef al,
      list_forall2 wt_expr al (proj_sig_args (ef_sig ef)) ->
      wt_opt_assign optid (ef_sig ef).(sig_res) ->
      wt_stmt (Sbuiltin optid ef al)
  | wt_Sseq: forall s1 s2,
      wt_stmt s1 -> wt_stmt s2 ->
      wt_stmt (Sseq s1 s2)
  | wt_Sifthenelse: forall a s1 s2,
      wt_expr a Tint -> wt_stmt s1 -> wt_stmt s2 ->
      wt_stmt (Sifthenelse a s1 s2)
  | wt_Sloop: forall s1,
      wt_stmt s1 ->
      wt_stmt (Sloop s1)
  | wt_Sblock: forall s1,
      wt_stmt s1 ->
      wt_stmt (Sblock s1)
  | wt_Sexit: forall n,
      wt_stmt (Sexit n)
  | wt_Sswitch: forall (long: bool) a ls,
      wt_expr a (if long then Tlong else Tint) ->
      wt_lbl_stmt ls ->
      wt_stmt (Sswitch long a ls)
  | wt_Sreturn_none:
      wt_stmt (Sreturn None)
  | wt_Sreturn_some: forall a,
      wt_expr a (proj_xtype tret) ->
      wt_stmt (Sreturn (Some a))
  | wt_Slabel: forall lbl s1,
      wt_stmt s1 ->
      wt_stmt (Slabel lbl s1)
  | wt_Sgoto: forall lbl,
      wt_stmt (Sgoto lbl)

with wt_lbl_stmt: lbl_stmt -> Prop :=
  | wt_LSnil:
      wt_lbl_stmt LSnil
  | wt_LScons: forall c s ls,
      wt_stmt s -> wt_lbl_stmt ls ->
      wt_lbl_stmt (LScons c s ls).

End WT.

(** A function is well typed if some assignment of types to its
  temporaries gives the parameters the types of the signature and types
  the body.  [Selection] runs the type inference
  [Cminortyping.type_function] on the Cminor function and fails if the
  inference fails. *)

Definition wt_function (f: function) : Prop :=
  exists env: ident -> typ,
    map env f.(fn_params) = proj_sig_args f.(fn_sig)
    /\ wt_stmt env f.(fn_sig).(sig_res) f.(fn_body).

(** ** Traversals of a function body *)

(** [expr_nodes P a]: [P] holds of [a] and of every subexpression of [a]. *)

Fixpoint expr_nodes (P: expr -> Prop) (a: expr) {struct a} : Prop :=
  P a /\
  match a with
  | Evar _ | Eaddrof _ | Econst _ => True
  | Eunop _ a1 | Eload _ a1 => expr_nodes P a1
  | Ebinop _ a1 a2 => expr_nodes P a1 /\ expr_nodes P a2
  end.

(** [stmt_exprs P s]: [P] holds of every expression carried by [s] or by
  a substatement of [s], the case bodies of a [Sswitch] included. *)

Fixpoint stmt_exprs (P: expr -> Prop) (s: stmt) {struct s} : Prop :=
  match s with
  | Sskip | Sexit _ | Sreturn None | Sgoto _ => True
  | Sset _ a | Sreturn (Some a) => P a
  | Sstore _ a1 a2 => P a1 /\ P a2
  | Scall _ _ a al => P a /\ Forall P al
  | Sbuiltin _ _ al => Forall P al
  | Sseq s1 s2 => stmt_exprs P s1 /\ stmt_exprs P s2
  | Sifthenelse a s1 s2 => P a /\ stmt_exprs P s1 /\ stmt_exprs P s2
  | Sloop s1 | Sblock s1 | Slabel _ s1 => stmt_exprs P s1
  | Sswitch _ a ls => P a /\ lbl_stmt_exprs P ls
  end

with lbl_stmt_exprs (P: expr -> Prop) (ls: lbl_stmt) {struct ls} : Prop :=
  match ls with
  | LSnil => True
  | LScons _ s ls' => stmt_exprs P s /\ lbl_stmt_exprs P ls'
  end.

(** [stmt_nodes Q s]: [Q] holds of [s] and of every substatement of [s],
  the case bodies of a [Sswitch] included. *)

Fixpoint stmt_nodes (Q: stmt -> Prop) (s: stmt) {struct s} : Prop :=
  Q s /\
  match s with
  | Sskip | Sset _ _ | Sstore _ _ _ | Scall _ _ _ _ | Sbuiltin _ _ _
  | Sexit _ | Sreturn _ | Sgoto _ => True
  | Sseq s1 s2 | Sifthenelse _ s1 s2 => stmt_nodes Q s1 /\ stmt_nodes Q s2
  | Sloop s1 | Sblock s1 | Slabel _ s1 => stmt_nodes Q s1
  | Sswitch _ _ ls => lbl_stmt_nodes Q ls
  end

with lbl_stmt_nodes (Q: stmt -> Prop) (ls: lbl_stmt) {struct ls} : Prop :=
  match ls with
  | LSnil => True
  | LScons _ s ls' => stmt_nodes Q s /\ lbl_stmt_nodes Q ls'
  end.

(** ** Global definitions *)

(** The clauses on the global definitions do not depend on the language
  of the function bodies.  [public_defined], [defs_count_bounded] and
  [init_refs_ok], with [global_usable], the condition on the global
  identifiers that a function body refers to, are defined in
  [Completeness].  [helpers_declared], the clause on the helper
  functions for 64-bit integer arithmetic, is defined in
  [Selectioncomplete]. *)

(** ** Memory chunks *)

(** [wf_chunk], the clause on a memory chunk, is defined in
  [Asmgencomplete]. *)

(** ** Clauses on a function *)

(** Every temporary that the body reads or assigns is a parameter or a
  declared temporary of the function.  These become the parameters and
  the variables of the Cminor function, and [RTLgen] fails on a variable
  that is not among them. *)

Definition temp_declared (f: function) (id: ident) : Prop :=
  In id (f.(fn_params) ++ f.(fn_temps)).

Definition temp_read_declared (f: function) (a: expr) : Prop :=
  match a with
  | Evar id => temp_declared f id
  | _ => True
  end.

Definition temp_assigned_declared (f: function) (s: stmt) : Prop :=
  match s with
  | Sset id _ | Scall (Some id) _ _ _ | Sbuiltin (Some id) _ _ => temp_declared f id
  | _ => True
  end.

Definition temps_declared (f: function) : Prop :=
  stmt_exprs (expr_nodes (temp_read_declared f)) f.(fn_body)
  /\ stmt_nodes (temp_assigned_declared f) f.(fn_body).

(** [exits_below k s]: every [Sexit n] of [s] designates one of the
  [Sblock] of [s] that enclose it or one of [k] blocks around [s].  A
  [Sswitch] encloses no block: its case bodies execute in the context of
  the switch.  [RTLgen] fails on an exit that designates no block. *)

Fixpoint exits_below (k: nat) (s: stmt) {struct s} : Prop :=
  match s with
  | Sexit n => (n < k)%nat
  | Sblock s1 => exits_below (S k) s1
  | Sseq s1 s2 | Sifthenelse _ s1 s2 => exits_below k s1 /\ exits_below k s2
  | Sloop s1 | Slabel _ s1 => exits_below k s1
  | Sswitch _ _ ls => exits_below_ls k ls
  | Sskip | Sset _ _ | Sstore _ _ _ | Scall _ _ _ _ | Sbuiltin _ _ _
  | Sreturn _ | Sgoto _ => True
  end

with exits_below_ls (k: nat) (ls: lbl_stmt) {struct ls} : Prop :=
  match ls with
  | LSnil => True
  | LScons _ s ls' => exits_below k s /\ exits_below_ls k ls'
  end.

(** [RTLgen] fails on the return of a value in a function whose
  signature has no result. *)

Definition returns_nothing (s: stmt) : Prop :=
  match s with
  | Sreturn (Some _) => False
  | _ => True
  end.

Definition no_return_value (s: stmt) : Prop :=
  stmt_nodes returns_nothing s.

Definition returns_wf (f: function) : Prop :=
  f.(fn_sig).(sig_res) = Xvoid -> no_return_value f.(fn_body).

(** The labels of the [Slabel] statements of a body and the targets of
  its [Sgoto] statements, in the order of the program text.  [RTLgen]
  fails on a label that is defined twice and on a [Sgoto] to a label
  that is not defined. *)

Fixpoint labels_of (s: stmt) {struct s} : list label :=
  match s with
  | Sseq s1 s2 | Sifthenelse _ s1 s2 => labels_of s1 ++ labels_of s2
  | Sloop s1 | Sblock s1 => labels_of s1
  | Sswitch _ _ ls => labels_of_ls ls
  | Slabel lbl s1 => lbl :: labels_of s1
  | Sskip | Sset _ _ | Sstore _ _ _ | Scall _ _ _ _ | Sbuiltin _ _ _
  | Sexit _ | Sreturn _ | Sgoto _ => nil
  end

with labels_of_ls (ls: lbl_stmt) {struct ls} : list label :=
  match ls with
  | LSnil => nil
  | LScons _ s ls' => labels_of s ++ labels_of_ls ls'
  end.

Fixpoint gotos_of (s: stmt) {struct s} : list label :=
  match s with
  | Sseq s1 s2 | Sifthenelse _ s1 s2 => gotos_of s1 ++ gotos_of s2
  | Sloop s1 | Sblock s1 | Slabel _ s1 => gotos_of s1
  | Sswitch _ _ ls => gotos_of_ls ls
  | Sgoto lbl => lbl :: nil
  | Sskip | Sset _ _ | Sstore _ _ _ | Scall _ _ _ _ | Sbuiltin _ _ _
  | Sexit _ | Sreturn _ => nil
  end

with gotos_of_ls (ls: lbl_stmt) {struct ls} : list label :=
  match ls with
  | LSnil => nil
  | LScons _ s ls' => gotos_of s ++ gotos_of_ls ls'
  end.

Definition labels_wf (f: function) : Prop :=
  list_norepet (labels_of f.(fn_body))
  /\ incl (gotos_of f.(fn_body)) (labels_of f.(fn_body)).

(** [Cminorgen] lays out the variables of a function in one stack block
  and inserts at most 7 bytes of padding before each variable, so the
  sum below is an upper bound for the size of the block.  [Cminorgen]
  accepts a block of up to [Ptrofs.max_unsigned] bytes.  The bound taken
  here is [Ptrofs.max_signed]: [Inlining] adds the blocks of the inlined
  functions to the block of their caller, and [Stacking] places the
  block in a frame that holds other data as well. *)

Definition stack_bounded (f: function) : Prop :=
  fold_right (fun (v: ident * Z) (n: Z) => Z.max 0 (snd v) + 7 + n) 0 f.(fn_vars)
  <= Ptrofs.max_signed.

(** The keys of a [Sswitch] are values that its argument can take, as
  unsigned integers.  [Selection] validates the decision tree that it
  builds for a switch, and the validation refuses a tree that tests a
  key outside this range. *)

Fixpoint keys_in_range (modulus: Z) (ls: lbl_stmt) {struct ls} : Prop :=
  match ls with
  | LSnil => True
  | LScons None _ ls' => keys_in_range modulus ls'
  | LScons (Some n) _ ls' => 0 <= n < modulus /\ keys_in_range modulus ls'
  end.

Definition switch_keys_ok (s: stmt) : Prop :=
  match s with
  | Sswitch long _ ls =>
      keys_in_range (if long then Int64.modulus else Int.modulus) ls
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

(** [Eaddrof id] denotes a global symbol if [id] is not a variable of the
  function.  [Cminorgen] then translates it to the address of the symbol
  [id], and a function body refers to a global identifier in this way
  alone. *)

Definition addrof_usable (p: program) (f: function) (a: expr) : Prop :=
  match a with
  | Eaddrof id => ~ In id (map fst f.(fn_vars)) -> global_usable p id
  | _ => True
  end.

Definition globals_usable (p: program) (f: function) : Prop :=
  stmt_exprs (expr_nodes (addrof_usable p f)) f.(fn_body).

(** [Selection] turns a call to the address of an external function
  that is inlined ([ef_inline]) into a builtin of this function.  The
  typing above types the call with the signature [sg] of the call, and
  the type inference that [Allocation] runs on RTL types the builtin
  with the signature of the function.  The clause asks that the two
  signatures be equal. *)

Definition inline_call_ok (p: program) (f: function) (s: stmt) : Prop :=
  match s with
  | Scall _ sg (Eaddrof id) _ =>
      ~ In id (map fst f.(fn_vars)) ->
      forall ef,
      (prog_defmap p)!id = Some (Gfun (External ef)) -> ef_inline ef = true ->
      sg = ef_sig ef
  | _ => True
  end.

Definition inline_external_calls (p: program) (f: function) : Prop :=
  stmt_nodes (inline_call_ok p f) f.(fn_body).

(** ** The predicate *)

(** The clauses on an internal function [f] of the program [p]. *)

Record wf_function (p: program) (f: function) : Prop := mk_wf_function {
  wf_typing: wt_function f;
    (**r [Selection]: the type inference of the Cminor function succeeds *)
  wf_temps: temps_declared f;
    (**r [RTLgen]: every variable that the function uses has a register *)
  wf_exits: exits_below O f.(fn_body);
    (**r [RTLgen]: every exit has its block *)
  wf_returns: returns_wf f;
    (**r [RTLgen]: a returned value has a register *)
  wf_labels: labels_wf f;
    (**r [RTLgen]: every label has one node, every goto has its label *)
  wf_stack: stack_bounded f;
    (**r [Cminorgen], [Inlining], [Stacking]: the bounds on the stack block and the frame *)
  wf_switch_keys: switch_keys_in_range f.(fn_body);
    (**r [Selection]: the decision trees of the switches pass validation *)
  wf_chunks: chunks_wf f.(fn_body);
    (**r [Asmgen]: every load and every store has an instruction *)
  wf_globals: globals_usable p f;
    (**r [Unusedglob]: every reference is defined; [Allocation]: the typing of the moves of [CSE] *)
  wf_inline_calls: inline_external_calls p f
    (**r [Allocation]: the typing of the builtins that [Selection] creates *)
}.

(** The clauses on the whole program. *)

Definition wf_program (p: program) : Prop :=
  (forall id f, In (id, Gfun (Internal f)) p.(prog_defs) -> wf_function p f)
  /\ helpers_declared p     (**r [Selection]: the lookup of the helper functions *)
  /\ public_defined p       (**r [Unusedglob]: every reference is defined *)
  /\ init_refs_ok p         (**r [Unusedglob]; [Allocation]: the typing of the moves of [CSE] *)
  /\ defs_count_bounded p.  (**r [Unusedglob]: the collection ends *)

(** * Completeness of the pass *)

Require Cminorgen Selectioncomplete.

(** The statement: [Cminorgen.transl_program] succeeds on every
  well-formed Csharpminor program and produces a well-formed Cminor
  program.  Every function that the pass calls has a definition, so the
  statement has no hypothesis. *)

Definition transf_program_complete : Prop :=
  complete wf_program Cminorgen.transl_program Selectioncomplete.wf_program.
