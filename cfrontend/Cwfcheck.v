(** Executable check of the well-formedness of CompCert C programs. *)

From Coq Require Import String.
Require Import Coqlib Errors Maps Integers AST Values Builtins Iteration.
Require Import Ctypes Cop Csyntax.
Require Import Completeness.
Require Cshmgencomplete Selectioncomplete.
Require Import Ctyping SimplExprcomplete.

Local Open Scope error_monad_scope.

(** The predicate [SimplExprcomplete.wf_program] defines the well-formed
  programs of CompCert C.  This file defines the function
  [check_program], which takes a CompCert C program and returns [OK tt]
  only if the program satisfies this predicate.  When it returns an
  error, the message names a clause of the predicate that the program
  violates.

  [check_program] is the sequence of one check per clause of the
  predicate.  Its error is the error of the first check that fails,
  preceded by the name of the function for a clause on a function.
  The comment and the error message of the check of a clause name the
  clause.  The files [Cwfchecksound_*] prove that each check is sound:
  if it returns [OK tt], the clause holds.

  [Cwfcheckcomplete_function], [Cwfcheckcomplete_support],
  [Cwfcheckcomplete_program] and [Cwfcheckcomplete_typing] prove
  that the check of each clause other than [wt_program] returns
  [OK tt] if the clause holds, and that the check of [wt_program],
  [check_wt_program], returns [OK tt] if [wt_program] holds and every
  internal function satisfies the clauses [wf_names_norepet] and
  [wf_source_form].  [check_program] runs [check_functions], which
  checks these two clauses, before [check_wt_program].  The check
  whose error [check_program] returns is therefore the check of a
  clause that the program violates.
  [Cwfcheckcomplete_message] proves it, and proves that the message
  names a clause that the program violates; when the error is the
  error of [check_functions], the message also names an internal
  function of the program that violates this clause. *)

(** [gdef] is the type of the global definitions of a CompCert C
  program, written as the predicate writes it. *)

Local Notation gdef := (globdef (Ctypes.fundef function) type).

(** * Results of checks *)

(** A check returns [OK tt] or an error.  [check_all chk l] runs the
  check [chk] on the elements of the list [l], in the order of the
  list, and returns the first error. *)

Fixpoint check_all {A: Type} (chk: A -> res unit) (l: list A) {struct l} : res unit :=
  match l with
  | nil => OK tt
  | a :: l' => do _ <- chk a; check_all chk l'
  end.

(** [in_function id r] is the result [r] where the error message, if
  any, starts with the name of the function [id].  [in_clause c r] is
  the result [r] where the error message starts with the name [c] of
  a clause. *)

Definition in_function {A: Type} (id: ident) (r: res A) : res A :=
  match r with
  | OK x => OK x
  | Error msg => Error (MSG "In function " :: CTX id :: MSG ": " :: msg)
  end.

Definition in_clause {A: Type} (c: string) (r: res A) : res A :=
  match r with
  | OK x => OK x
  | Error msg => Error (MSG c :: MSG ": " :: msg)
  end.

(** * Traversals of expressions and statements *)

(** [check_expr_nodes chk a] runs the check [chk] on the expression [a]
  and on every subexpression of [a]: it is the executable form of
  [SimplExprcomplete.expr_nodes]. *)

Section EXPR_NODES.

Variable chk: expr -> res unit.

Fixpoint check_expr_nodes (a: expr) {struct a} : res unit :=
  do _ <- chk a;
  match a with
  | Eval _ _ | Evar _ _ | Esizeof _ _ | Ealignof _ _ | Eloc _ _ _ _ => OK tt
  | Efield r _ _ | Evalof r _ | Ederef r _ | Eaddrof r _ | Eunop _ r _
  | Ecast r _ | Epostincr _ r _ | Eparen r _ _ =>
      check_expr_nodes r
  | Ebinop _ r1 r2 _ | Eseqand r1 r2 _ | Eseqor r1 r2 _ | Eassign r1 r2 _
  | Eassignop _ r1 r2 _ _ | Ecomma r1 r2 _ =>
      do _ <- check_expr_nodes r1; check_expr_nodes r2
  | Econdition r1 r2 r3 _ =>
      do _ <- check_expr_nodes r1;
      do _ <- check_expr_nodes r2;
      check_expr_nodes r3
  | Ecall r1 rl _ =>
      do _ <- check_expr_nodes r1; check_exprlist_nodes rl
  | Ebuiltin _ _ rl _ => check_exprlist_nodes rl
  end

with check_exprlist_nodes (rl: exprlist) {struct rl} : res unit :=
  match rl with
  | Enil => OK tt
  | Econs r1 rl' => do _ <- check_expr_nodes r1; check_exprlist_nodes rl'
  end.

End EXPR_NODES.

(** [check_stmt_exprs chk s] runs the check [chk] on every expression
  carried by the statement [s] or by a substatement of [s], the cases
  of a [Sswitch] included: it is the executable form of
  [SimplExprcomplete.stmt_exprs]. *)

Section STMT_EXPRS.

Variable chk: expr -> res unit.

Fixpoint check_stmt_exprs (s: statement) {struct s} : res unit :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn None | Sgoto _ => OK tt
  | Sdo r | Sreturn (Some r) => chk r
  | Ssequence s1 s2 =>
      do _ <- check_stmt_exprs s1; check_stmt_exprs s2
  | Sifthenelse r s1 s2 =>
      do _ <- chk r; do _ <- check_stmt_exprs s1; check_stmt_exprs s2
  | Swhile r s1 | Sdowhile r s1 =>
      do _ <- chk r; check_stmt_exprs s1
  | Sfor s1 r s2 s3 =>
      do _ <- check_stmt_exprs s1;
      do _ <- chk r;
      do _ <- check_stmt_exprs s2;
      check_stmt_exprs s3
  | Sswitch r ls =>
      do _ <- chk r; check_lblstmts_exprs ls
  | Slabel _ s1 => check_stmt_exprs s1
  end

with check_lblstmts_exprs (ls: labeled_statements) {struct ls} : res unit :=
  match ls with
  | LSnil => OK tt
  | LScons _ s ls' =>
      do _ <- check_stmt_exprs s; check_lblstmts_exprs ls'
  end.

End STMT_EXPRS.

(** [exprlist_forallb b rl] is [true] if [b] is [true] of every element
  of the list of expressions [rl]. *)

Fixpoint exprlist_forallb (b: expr -> bool) (rl: exprlist) {struct rl} : bool :=
  match rl with
  | Enil => true
  | Econs r1 rl' => b r1 && exprlist_forallb b rl'
  end.

(** * Sets of identifiers *)

(** [add_norepet seen l] adds the identifiers of the list [l] to the set
  [seen], and fails on the first identifier that is in the set
  already.  The result of [add_norepet (PTree.empty unit) l] is the
  set of the identifiers of [l], and exists only if no identifier
  occurs twice in [l]. *)

Fixpoint add_norepet (seen: PTree.t unit) (l: list ident) {struct l}
                     : res (PTree.t unit) :=
  match l with
  | nil => OK seen
  | x :: l' =>
      match seen!x with
      | Some _ => Error (MSG "the identifier " :: CTX x :: MSG " occurs twice" :: nil)
      | None => add_norepet (PTree.set x tt seen) l'
      end
  end.

(** [local_set f] maps the names of the parameters and of the local
  variables of the function [f] to their types.  An identifier is
  bound in [local_set f] if and only if it is in
  [SimplExprcomplete.locals f]. *)

Definition local_set (f: function) : PTree.t type :=
  PTree_Properties.of_list (f.(fn_params) ++ f.(fn_vars)).

(** * Typing *)

(** The first clause of the predicate is [SimplExprcomplete.wt_program].
  The functions of this section check the typing judgments of
  [SimplExprcomplete].  Each function has one case per typing rule, and
  the case tests the premises of the rule.  The form [Eparen], which
  occurs during reduction only and which the clause [wf_source_form]
  excludes, is refused. *)

(** [wt_int_b n sz sg] is the Boolean form of [Ctyping.wt_int n sz sg],
  and [wt_val_b v ty] is the Boolean form of [Ctyping.wt_val v ty], with
  one case per rule. *)

Definition wt_int_b (n: int) (sz: intsize) (sg: signedness) : bool :=
  match sz, sg with
  | IBool, _ => Int.eq n Int.zero || Int.eq n Int.one
  | I8, Unsigned => Int.eq (Int.zero_ext 8 n) n
  | I8, Signed => Int.eq (Int.sign_ext 8 n) n
  | I16, Unsigned => Int.eq (Int.zero_ext 16 n) n
  | I16, Signed => Int.eq (Int.sign_ext 16 n) n
  | I32, _ => true
  end.

Definition wt_val_b (v: val) (ty: type) : bool :=
  match v, ty with
  | _, Tvoid => true
  | Vundef, _ => true
  | Vint n, Tint sz sg _ => wt_int_b n sz sg
  | Vint n, Tpointer _ _ => negb Archi.ptr64
  | Vlong n, Tlong _ _ => true
  | Vlong n, Tpointer _ _ => Archi.ptr64
  | Vfloat f, Tfloat F64 _ => true
  | Vsingle f, Tfloat F32 _ => true
  | Vptr b ofs, Tint I32 _ _ => negb Archi.ptr64
  | Vptr b ofs, Tlong _ _ => Archi.ptr64
  | Vptr b ofs, (Tpointer _ _ | Tarray _ _ _ | Tfunction _ _ _
                 | Tstruct _ _ | Tunion _ _) => true
  | _, _ => false
  end.

(** [check_annot rule ty ty'] succeeds if the type annotation [ty] of an
  expression is the type [ty'] that the typing rule named [rule]
  prescribes. *)

Definition check_annot (rule: string) (ty ty': type) : res unit :=
  if type_eq ty ty' then OK tt
  else Error (MSG rule :: MSG ": wrong type annotation" :: nil).

(** [wt_builtin_b ef tyargs ty] is the Boolean form of
  [SimplExprcomplete.builtin_result_ok ef tyargs ty], the last premise
  of the rule [wt_Ebuiltin]: the result of the signature of the builtin
  function [ef] is that of the type annotation [ty] and has the machine
  type of a value of type [ty], or [ef] is the selection
  [__builtin_sel] at the type [ty]. *)

Definition wt_builtin_b (ef: external_function) (tyargs: list type) (ty: type) : bool :=
     (xtype_eq (sig_res (ef_sig ef)) (rettype_of_type ty)
      && typ_eq (proj_xtype (rettype_of_type ty)) (typ_of_type ty))
  || (typelist_eq tyargs (type_bool :: ty :: ty :: nil)
      && external_function_eq ef
           (EF_builtin "__builtin_sel"
                       (let x := inj_type (typ_of_type ty) in
                        mksignature (Xint :: x :: x :: nil) x cc_default))).

Section CHECK_WT.

Variable ce: composite_env.

Section CHECK_WT_EXPR.

Variable ge: typenv.         (**r the types of the global identifiers *)
Variable ls: PTree.t type.   (**r the parameters and local variables *)

(** [check_wt_rvalue a] checks [SimplExprcomplete.wt_rvalue ce ge lv a],
  [check_wt_lvalue a] checks [SimplExprcomplete.wt_lvalue ce ge lv a],
  and [check_wt_exprlist rl] checks
  [SimplExprcomplete.wt_exprlist ce ge lv rl], when [ls] is the map
  [PTree_Properties.of_list lv] of the parameters and of the local
  variables [lv] of the function. *)

Fixpoint check_wt_rvalue (a: expr) {struct a} : res unit :=
  match a with
  | Eval v ty =>
      if wt_val_b v ty then OK tt
      else Error (msg "wt_Eval: the value is not of the type of the constant")
  | Evalof l ty =>
      do _ <- check_wt_lvalue l;
      check_annot "wt_Evalof" ty (typeof l)
  | Eaddrof l ty =>
      do _ <- check_wt_lvalue l;
      check_annot "wt_Eaddrof" ty (Tpointer (typeof l) noattr)
  | Eunop op r ty =>
      do _ <- check_wt_rvalue r;
      do ty' <- type_unop op (typeof r);
      check_annot "wt_Eunop" ty ty'
  | Ebinop op r1 r2 ty =>
      do _ <- check_wt_rvalue r1;
      do _ <- check_wt_rvalue r2;
      do ty' <- type_binop op (typeof r1) (typeof r2);
      check_annot "wt_Ebinop" ty ty'
  | Ecast r ty =>
      do _ <- check_wt_rvalue r;
      check_cast (typeof r) ty
  | Eseqand r1 r2 ty =>
      do _ <- check_wt_rvalue r1;
      do _ <- check_wt_rvalue r2;
      do _ <- check_bool (typeof r1);
      do _ <- check_bool (typeof r2);
      check_annot "wt_Eseqand" ty (Tint I32 Signed noattr)
  | Eseqor r1 r2 ty =>
      do _ <- check_wt_rvalue r1;
      do _ <- check_wt_rvalue r2;
      do _ <- check_bool (typeof r1);
      do _ <- check_bool (typeof r2);
      check_annot "wt_Eseqor" ty (Tint I32 Signed noattr)
  | Econdition r1 r2 r3 ty =>
      do _ <- check_wt_rvalue r1;
      do _ <- check_wt_rvalue r2;
      do _ <- check_wt_rvalue r3;
      do _ <- check_bool (typeof r1);
      do _ <- check_cast (typeof r2) ty;
      check_cast (typeof r3) ty
  | Esizeof ty' ty =>
      check_annot "wt_Esizeof" ty size_t
  | Ealignof ty' ty =>
      check_annot "wt_Ealignof" ty size_t
  | Eassign l r ty =>
      do _ <- check_wt_lvalue l;
      do _ <- check_wt_rvalue r;
      do _ <- check_cast (typeof r) (typeof l);
      check_annot "wt_Eassign" ty (typeof l)
  | Eassignop op l r tyres ty =>
      do _ <- check_wt_lvalue l;
      do _ <- check_wt_rvalue r;
      do ty' <- type_binop op (typeof l) (typeof r);
      do _ <- check_annot "wt_Eassignop" tyres ty';
      do _ <- check_cast tyres (typeof l);
      check_annot "wt_Eassignop" ty (typeof l)
  | Epostincr id l ty =>
      do _ <- check_wt_lvalue l;
      do ty' <- type_binop (match id with Incr => Oadd | Decr => Osub end)
                           (typeof l) (Tint I32 Signed noattr);
      do _ <- check_cast (incrdecr_type (typeof l)) (typeof l);
      check_annot "wt_Epostincr" ty (typeof l)
  | Ecomma r1 r2 ty =>
      do _ <- check_wt_rvalue r1;
      do _ <- check_wt_rvalue r2;
      check_annot "wt_Ecomma" ty (typeof r2)
  | Ecall r1 rargs ty =>
      do _ <- check_wt_rvalue r1;
      do _ <- check_wt_exprlist rargs;
      match classify_fun (typeof r1) with
      | fun_case_f tyargs tyres cconv =>
          do _ <- check_arguments rargs tyargs;
          check_annot "wt_Ecall" ty tyres
      | fun_default =>
          Error (msg "wt_Ecall: the function of a call is of no function type")
      end
  | Ebuiltin ef tyargs rargs ty =>
      do _ <- check_wt_exprlist rargs;
      do _ <- check_arguments rargs tyargs;
      if wt_builtin_b ef tyargs ty then OK tt
      else Error (msg "wt_Ebuiltin: the result of a builtin function is not that of its signature, or is of array, function, struct or union type")
  | Eparen _ _ _ =>
      Error (msg "wt_Eparen: Eparen in a source program")
  | Evar _ _ | Ederef _ _ | Efield _ _ _ | Eloc _ _ _ _ =>
      Error (msg "wt_rvalue: an l-value stands where an r-value is expected")
  end

with check_wt_lvalue (a: expr) {struct a} : res unit :=
  match a with
  | Eloc b ofs bf ty => OK tt
  | Evar x ty =>
      match ls!x with
      | Some ty' =>
          if type_eq ty ty' then OK tt
          else Error (MSG "wt_Evar: the parameter or local variable " :: CTX x
                      :: MSG " is used at a type other than the type of its declaration" :: nil)
      | None =>
          match ge!x with
          | Some _ => OK tt
          | None =>
              Error (MSG "wt_Evar: the identifier " :: CTX x :: MSG " is not declared" :: nil)
          end
      end
  | Ederef r ty =>
      do _ <- check_wt_rvalue r;
      do ty' <- type_deref (typeof r);
      check_annot "wt_Ederef" ty ty'
  | Efield r f ty =>
      do _ <- check_wt_rvalue r;
      match typeof r with
      | Tstruct id a | Tunion id a =>
          match ce!id with
          | Some co =>
              do ty' <- type_of_member a f (co_members co);
              check_annot "wt_Efield" ty ty'
          | None =>
              Error (MSG "wt_Efield: the composite " :: CTX id :: MSG " is not defined" :: nil)
          end
      | _ =>
          Error (MSG "wt_Efield: the member " :: CTX f
                 :: MSG " is accessed in a value that is no struct and no union" :: nil)
      end
  | _ =>
      Error (msg "wt_lvalue: an r-value stands where an l-value is expected")
  end

with check_wt_exprlist (rl: exprlist) {struct rl} : res unit :=
  match rl with
  | Enil => OK tt
  | Econs r1 rl' => do _ <- check_wt_rvalue r1; check_wt_exprlist rl'
  end.

(** [check_wt_stmt s] checks [SimplExprcomplete.wt_stmt ce ge lv rt s],
  and [check_wt_lblstmts sl] checks
  [SimplExprcomplete.wt_lblstmts ce ge lv rt sl].  [rt] is the return
  type of the function. *)

Variable rt: type.

Fixpoint check_wt_stmt (s: statement) {struct s} : res unit :=
  match s with
  | Sskip => OK tt
  | Sdo r => check_wt_rvalue r
  | Ssequence s1 s2 =>
      do _ <- check_wt_stmt s1; check_wt_stmt s2
  | Sifthenelse r s1 s2 =>
      do _ <- check_wt_rvalue r;
      do _ <- check_bool (typeof r);
      do _ <- check_wt_stmt s1;
      check_wt_stmt s2
  | Swhile r s1 =>
      do _ <- check_wt_rvalue r;
      do _ <- check_bool (typeof r);
      check_wt_stmt s1
  | Sdowhile r s1 =>
      do _ <- check_wt_rvalue r;
      do _ <- check_bool (typeof r);
      check_wt_stmt s1
  | Sfor s1 r s2 s3 =>
      do _ <- check_wt_rvalue r;
      do _ <- check_bool (typeof r);
      do _ <- check_wt_stmt s1;
      do _ <- check_wt_stmt s2;
      check_wt_stmt s3
  | Sbreak => OK tt
  | Scontinue => OK tt
  | Sreturn None => OK tt
  | Sreturn (Some r) =>
      do _ <- check_wt_rvalue r;
      check_cast (typeof r) rt
  | Sswitch r sl =>
      do _ <- check_wt_rvalue r;
      match typeof r with
      | Tint _ _ _ | Tlong _ _ => check_wt_lblstmts sl
      | _ => Error (msg "wt_Sswitch: the argument of a switch is of no integer type")
      end
  | Slabel lbl s1 => check_wt_stmt s1
  | Sgoto lbl => OK tt
  end

with check_wt_lblstmts (sl: labeled_statements) {struct sl} : res unit :=
  match sl with
  | LSnil => OK tt
  | LScons _ s sl' => do _ <- check_wt_stmt s; check_wt_lblstmts sl'
  end.

End CHECK_WT_EXPR.

(** [check_wt_function ge f] checks
  [SimplExprcomplete.wt_function ce ge f], and
  [check_wt_fundef ge id fd] checks
  [SimplExprcomplete.wt_fundef ce ge fd] for the function definition
  [fd] of name [id].  [ge] gives the types of the global identifiers. *)

Definition check_wt_function (ge: typenv) (f: function) : res unit :=
  check_wt_stmt ge (local_set f) f.(fn_return) f.(fn_body).

Definition check_wt_fundef (ge: typenv) (id: ident) (fd: fundef) : res unit :=
  match fd with
  | Internal f =>
      in_function id (in_clause "wt_program" (check_wt_function ge f))
  | External ef targs tres cc =>
      if xtype_eq (sig_res (ef_sig ef)) (rettype_of_type tres) then OK tt
      else Error (MSG "wt_program: wt_fundef_external: the result of the signature of "
                  :: CTX id :: MSG " is not that of its type" :: nil)
  end.

End CHECK_WT.

(** [check_wt_program p] checks [SimplExprcomplete.wt_program p].  The
  types of the global identifiers are computed once. *)

Definition check_wt_program (p: program) : res unit :=
  let ge := bind_globdef (PTree.empty type) p.(prog_defs) in
  check_all
    (fun (idg: ident * gdef) =>
       match idg with
       | (id, Gfun fd) => check_wt_fundef p.(prog_comp_env) ge id fd
       | (id, Gvar v) => OK tt
       end)
    p.(prog_defs).

(** * Clauses on the nodes of an expression *)

(** The functions of this section check one node of an expression.
  [check_node] runs them in sequence, and [check_function] below runs
  [check_node] on every node of every expression of a function
  body. *)

(** [pointee_complete_b ce op ty1 ty2] is the Boolean form of
  [Cshmgencomplete.pointee_complete ce op ty1 ty2]. *)

Definition pointee_complete_b (ce: composite_env) (op: binary_operation)
                              (ty1 ty2: type) : bool :=
  match op with
  | Oadd =>
      match classify_add ty1 ty2 with
      | add_case_pi ty _ | add_case_pl ty | add_case_ip _ ty | add_case_lp ty =>
          complete_type ce ty
      | add_default => true
      end
  | Osub =>
      match classify_sub ty1 ty2 with
      | sub_case_pi ty _ | sub_case_pp ty | sub_case_pl ty => complete_type ce ty
      | sub_default => true
      end
  | _ => true
  end.

(** [known_runtime_b dm x] decides [SimplExprcomplete.known_runtime p x]
  when [dm] is [prog_defmap p]. *)

Definition known_runtime_b (dm: PTree.t gdef) (x: ident) : bool :=
  match dm!x with
  | Some (Gfun (External (EF_runtime name sg) _ _ _)) =>
      match lookup_builtin_function name sg with
      | Some _ => true
      | None => false
      end
  | _ => false
  end.

Section CHECK_NODE.

Variable ce: composite_env.   (**r the composites of the program *)
Variable dm: PTree.t gdef.    (**r the definitions of the program *)
Variable ls: PTree.t type.    (**r the parameters and local variables *)

(** Clause [wf_source_form]. *)

Definition check_source_form (a: expr) : res unit :=
  match a with
  | Eval (Vundef | Vptr _ _) _ =>
      Error (msg "wf_source_form: Eval of an undefined value or of a pointer")
  | Eloc _ _ _ _ =>
      Error (msg "wf_source_form: Eloc in a source program")
  | Eparen _ _ _ =>
      Error (msg "wf_source_form: Eparen in a source program")
  | _ => OK tt
  end.

(** Clause [wf_field_resolves]. *)

Definition check_field_resolves (a: expr) : res unit :=
  match a with
  | Efield r f _ =>
      match Cshmgencomplete.field_designator ce (typeof r) f with
      | OK _ => OK tt
      | Error _ =>
          Error (MSG "wf_field_resolves: the member " :: CTX f
                 :: MSG " has no offset in the type of the value that is accessed" :: nil)
      end
  | _ => OK tt
  end.

(** Clause [wf_addrof_full]. *)

Definition check_addrof_full (a: expr) : res unit :=
  match a with
  | Eaddrof (Efield r f _) _ =>
      match Cshmgencomplete.field_designator ce (typeof r) f with
      | OK (_, Bits _ _ _ _) =>
          Error (MSG "wf_addrof_full: the address of the bit-field " :: CTX f
                 :: MSG " is taken" :: nil)
      | _ => OK tt
      end
  | _ => OK tt
  end.

(** Clause [wf_assign_complete]. *)

Definition check_assign_complete (a: expr) : res unit :=
  match a with
  | Eassign l _ _ =>
      if complete_type ce (typeof l) then OK tt
      else Error (msg "wf_assign_complete: assignment to an l-value of incomplete type")
  | _ => OK tt
  end.

(** Clause [wf_pointer_arith_complete]. *)

Definition check_pointer_arith_complete (a: expr) : res unit :=
  match a with
  | Ebinop op r1 r2 _ =>
      if pointee_complete_b ce op (typeof r1) (typeof r2) then OK tt
      else Error (msg "wf_pointer_arith_complete: arithmetic on a pointer to an incomplete type")
  | Eassignop op l r _ _ =>
      if pointee_complete_b ce op (typeof l) (typeof r) then OK tt
      else Error (msg "wf_pointer_arith_complete: arithmetic on a pointer to an incomplete type")
  | Epostincr id l _ =>
      if pointee_complete_b ce (match id with Incr => Oadd | Decr => Osub end)
                            (typeof l) (Tint I32 Signed noattr)
      then OK tt
      else Error (msg "wf_pointer_arith_complete: arithmetic on a pointer to an incomplete type")
  | _ => OK tt
  end.

(** Clause [wf_sizeof_complete]. *)

Definition check_sizeof_complete (a: expr) : res unit :=
  match a with
  | Esizeof ty _ | Ealignof ty _ =>
      if complete_type ce ty then OK tt
      else Error (msg "wf_sizeof_complete: size or alignment of an incomplete type")
  | _ => OK tt
  end.

(** Clause [wf_call_ok]. *)

Definition check_call_ok (a: expr) : res unit :=
  match a with
  | Ecall r1 rargs tyres =>
      if exprlist_forallb (fun r => negb (is_void (typeof r))) rargs then
        if match classify_fun (typeof r1) with
           | fun_case_f targs _ _ => forallb (fun t => negb (is_void t)) targs
           | fun_default => true
           end
        then
          if typ_eq (proj_xtype (rettype_of_type tyres)) (typ_of_type tyres)
          then OK tt
          else Error (msg "wf_call_ok: the result of a call is of array, function, struct or union type")
        else Error (msg "wf_call_ok: a parameter of the function of a call is of type void")
      else Error (msg "wf_call_ok: an argument of a call is of type void")
  | _ => OK tt
  end.

(** Clause [wf_builtin_ok]. *)

Definition check_builtin_ok (a: expr) : res unit :=
  match a with
  | Ebuiltin ef tyargs rargs _ =>
      if Nat.eqb (exprlist_length rargs) (length tyargs) then
        if forallb (fun t => negb (is_void t)) tyargs then
          if list_typ_eq (proj_sig_args (ef_sig ef)) (map typ_of_type tyargs)
          then OK tt
          else Error (msg "wf_builtin_ok: the argument types differ from the signature of the builtin")
        else Error (msg "wf_builtin_ok: an argument type of a builtin function is void")
      else Error (msg "wf_builtin_ok: wrong number of arguments of a builtin function")
  | _ => OK tt
  end.

(** Clause [wf_runtime_unreferenced]: the node satisfies
  [SimplExprcomplete.evar_not_runtime]. *)

Definition check_evar_not_runtime (a: expr) : res unit :=
  match a with
  | Evar x _ =>
      match ls!x with
      | Some _ => OK tt
      | None =>
          if known_runtime_b dm x
          then Error (MSG "wf_runtime_unreferenced: reference to the function "
                      :: CTX x :: MSG " of the run-time library" :: nil)
          else OK tt
      end
  | _ => OK tt
  end.

(** The nine clauses on one node. *)

Definition check_node (a: expr) : res unit :=
  do _ <- check_source_form a;
  do _ <- check_field_resolves a;
  do _ <- check_addrof_full a;
  do _ <- check_assign_complete a;
  do _ <- check_pointer_arith_complete a;
  do _ <- check_sizeof_complete a;
  do _ <- check_call_ok a;
  do _ <- check_builtin_ok a;
  check_evar_not_runtime a.

End CHECK_NODE.

(** * Calls to the external functions that the compiler inlines *)

(** [is_inline_external_b dm x] is the Boolean form of
  [SimplExprcomplete.is_inline_external p x] when [dm] is
  [prog_defmap p].  [inline_call_ok dm x ty n] is [true] if [x] is
  bound in [dm] to no external function that the compiler inlines, or
  to such a function of type [ty] and with [n] parameters. *)

Definition is_inline_external_b (dm: PTree.t gdef) (x: ident) : bool :=
  match dm!x with
  | Some (Gfun (External ef _ _ _)) => ef_inline ef
  | _ => false
  end.

Definition inline_call_ok (dm: PTree.t gdef) (x: ident)
                          (ty: type) (n: nat) : bool :=
  match dm!x with
  | Some (Gfun (External ef targs tres cc)) =>
      if ef_inline ef
      then type_eq ty (Tfunction targs tres cc) && Nat.eqb n (length targs)
      else true
  | _ => true
  end.

(** Clause [wf_inline_external_calls]: [check_inline_calls_expr a]
  checks [SimplExprcomplete.inline_calls_expr p f a], with the same
  recursion. *)

Section CHECK_INLINE_CALLS.

Variable dm: PTree.t gdef.   (**r the definitions of the program *)
Variable ls: PTree.t type.   (**r the parameters and local variables *)

Fixpoint check_inline_calls_expr (a: expr) {struct a} : res unit :=
  match a with
  | Evar x _ =>
      match ls!x with
      | Some _ => OK tt
      | None =>
          if is_inline_external_b dm x
          then Error (MSG "wf_inline_external_calls: the builtin function " :: CTX x
                      :: MSG " is referred to elsewhere than as the function of a call" :: nil)
          else OK tt
      end
  | Ecall (Evalof (Evar x tyx) _) rargs _ =>
      do _ <-
        match ls!x with
        | Some _ => OK tt
        | None =>
            if inline_call_ok dm x tyx (exprlist_length rargs) then OK tt
            else Error (MSG "wf_inline_external_calls: the builtin function " :: CTX x
                        :: MSG " is called at another type or with another number of arguments"
                        :: nil)
        end;
      check_inline_calls_exprlist rargs
  | Ecall r1 rargs _ =>
      do _ <- check_inline_calls_expr r1; check_inline_calls_exprlist rargs
  | Eval _ _ | Esizeof _ _ | Ealignof _ _ | Eloc _ _ _ _ => OK tt
  | Efield r _ _ | Evalof r _ | Ederef r _ | Eaddrof r _ | Eunop _ r _
  | Ecast r _ | Epostincr _ r _ | Eparen r _ _ =>
      check_inline_calls_expr r
  | Ebinop _ r1 r2 _ | Eseqand r1 r2 _ | Eseqor r1 r2 _ | Eassign r1 r2 _
  | Eassignop _ r1 r2 _ _ | Ecomma r1 r2 _ =>
      do _ <- check_inline_calls_expr r1; check_inline_calls_expr r2
  | Econdition r1 r2 r3 _ =>
      do _ <- check_inline_calls_expr r1;
      do _ <- check_inline_calls_expr r2;
      check_inline_calls_expr r3
  | Ebuiltin _ _ rl _ => check_inline_calls_exprlist rl
  end

with check_inline_calls_exprlist (rl: exprlist) {struct rl} : res unit :=
  match rl with
  | Enil => OK tt
  | Econs r1 rl' =>
      do _ <- check_inline_calls_expr r1; check_inline_calls_exprlist rl'
  end.

End CHECK_INLINE_CALLS.

(** * Clauses on the parameters and the local variables of a function *)

(** Clause [wf_params_storable]. *)

Definition check_params_storable (ce: composite_env) (f: function) : res unit :=
  check_all
    (fun (v: ident * type) =>
       if complete_type ce (snd v)
          && match access_mode (snd v) with By_reference => false | _ => true end
       then OK tt
       else Error (MSG "wf_params_storable: the parameter " :: CTX (fst v)
                   :: MSG " is of incomplete type, of array type or of function type" :: nil))
    f.(fn_params).

(** Clause [wf_vars_complete]. *)

Definition check_vars_complete (ce: composite_env) (f: function) : res unit :=
  check_all
    (fun (v: ident * type) =>
       if complete_type ce (snd v) then OK tt
       else Error (MSG "wf_vars_complete: the local variable " :: CTX (fst v)
                   :: MSG " is of incomplete type" :: nil))
    f.(fn_vars).

(** Clause [wf_names_norepet]. *)

Definition check_names_norepet (f: function) : res unit :=
  do _ <- in_clause "wf_names_norepet" (add_norepet (PTree.empty unit) (locals f));
  OK tt.

(** Clause [wf_stack_bounded]. *)

Definition check_stack_bounded (ce: composite_env) (f: function) : res unit :=
  if zle (fold_right (fun (v: ident * type) (n: Z) => sizeof ce (snd v) + 7 + n) 0
                     (f.(fn_params) ++ f.(fn_vars)))
         Ptrofs.max_signed
  then OK tt
  else Error (msg "wf_stack_bounded: the parameters and the local variables are too large").

(** * Clauses on the body of a function as a statement *)

(** [no_return_value_b s] is the Boolean form of
  [SimplExprcomplete.no_return_value s]. *)

Fixpoint no_return_value_b (s: statement) {struct s} : bool :=
  match s with
  | Sreturn (Some _) => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 =>
      no_return_value_b s1 && no_return_value_b s2
  | Swhile _ s1 | Sdowhile _ s1 | Slabel _ s1 => no_return_value_b s1
  | Sfor s1 _ s2 s3 =>
      no_return_value_b s1 && no_return_value_b s2 && no_return_value_b s3
  | Sswitch _ ls => no_return_value_ls_b ls
  | Sskip | Sdo _ | Sbreak | Scontinue | Sreturn None | Sgoto _ => true
  end

with no_return_value_ls_b (ls: labeled_statements) {struct ls} : bool :=
  match ls with
  | LSnil => true
  | LScons _ s ls' => no_return_value_b s && no_return_value_ls_b ls'
  end.

(** Clause [wf_returns]. *)

Definition check_returns_wf (f: function) : res unit :=
  if xtype_eq (rettype_of_type f.(fn_return)) Xvoid then
    if no_return_value_b f.(fn_body) then OK tt
    else Error (msg "wf_returns: return of a value in a function without result")
  else OK tt.

(** Clause [wf_labels]: no label is defined twice, and every [Sgoto]
  names a label of the function. *)

Definition check_labels_wf (f: function) : res unit :=
  do lbls <- in_clause "wf_labels"
               (add_norepet (PTree.empty unit) (labels_of f.(fn_body)));
  check_all
    (fun (lbl: label) =>
       match lbls!lbl with
       | Some _ => OK tt
       | None =>
           Error (MSG "wf_labels: goto to the label " :: CTX lbl
                  :: MSG " that the function does not define" :: nil)
       end)
    (gotos_of f.(fn_body)).

(** [jumps_enclosed_b brk cnt s] is the Boolean form of
  [SimplExprcomplete.jumps_enclosed brk cnt s]. *)

Fixpoint jumps_enclosed_b (brk cnt: bool) (s: statement) {struct s} : bool :=
  match s with
  | Sbreak => brk
  | Scontinue => cnt
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 =>
      jumps_enclosed_b brk cnt s1 && jumps_enclosed_b brk cnt s2
  | Swhile _ s1 | Sdowhile _ s1 => jumps_enclosed_b true true s1
  | Sfor s1 _ s2 s3 =>
      jumps_enclosed_b brk cnt s1
      && jumps_enclosed_b true cnt s2
      && jumps_enclosed_b true true s3
  | Sswitch _ ls => jumps_enclosed_ls_b true cnt ls
  | Slabel _ s1 => jumps_enclosed_b brk cnt s1
  | _ => true
  end

with jumps_enclosed_ls_b (brk cnt: bool) (ls: labeled_statements)
                         {struct ls} : bool :=
  match ls with
  | LSnil => true
  | LScons _ s ls' => jumps_enclosed_b brk cnt s && jumps_enclosed_ls_b brk cnt ls'
  end.

(** Clause [wf_jumps_enclosed]. *)

Definition check_jumps_enclosed (f: function) : res unit :=
  if jumps_enclosed_b false false f.(fn_body) then OK tt
  else Error (msg "wf_jumps_enclosed: break or continue outside of a loop or of a switch").

(** [case_keys_in_range_b m ls] is the Boolean form of
  [SimplExprcomplete.case_keys_in_range m ls], and
  [switch_keys_in_range_b s] is the Boolean form of
  [SimplExprcomplete.switch_keys_in_range s]. *)

Fixpoint case_keys_in_range_b (modulus: Z) (ls: labeled_statements) {struct ls} : bool :=
  match ls with
  | LSnil => true
  | LScons None _ ls' => case_keys_in_range_b modulus ls'
  | LScons (Some n) _ ls' =>
      zle 0 n && zlt n modulus && case_keys_in_range_b modulus ls'
  end.

Fixpoint switch_keys_in_range_b (s: statement) {struct s} : bool :=
  match s with
  | Sswitch r ls =>
      case_keys_in_range_b (Cshmgencomplete.switch_modulus (typeof r)) ls
      && switch_keys_in_range_ls_b ls
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 =>
      switch_keys_in_range_b s1 && switch_keys_in_range_b s2
  | Swhile _ s1 | Sdowhile _ s1 | Slabel _ s1 => switch_keys_in_range_b s1
  | Sfor s1 _ s2 s3 =>
      switch_keys_in_range_b s1
      && switch_keys_in_range_b s2
      && switch_keys_in_range_b s3
  | Sskip | Sdo _ | Sbreak | Scontinue | Sreturn _ | Sgoto _ => true
  end

with switch_keys_in_range_ls_b (ls: labeled_statements) {struct ls} : bool :=
  match ls with
  | LSnil => true
  | LScons _ s ls' => switch_keys_in_range_b s && switch_keys_in_range_ls_b ls'
  end.

(** Clause [wf_switch_keys_in_range]. *)

Definition check_switch_keys_in_range (f: function) : res unit :=
  if switch_keys_in_range_b f.(fn_body) then OK tt
  else Error (msg "wf_switch_keys_in_range: a case is no value of the type of the argument of a switch").

(** * Well-formed functions *)

(** [check_function ce dm f] succeeds only if the function [f] satisfies
  [SimplExprcomplete.wf_function p f], when [ce] is [prog_comp_env p]
  and [dm] is [prog_defmap p].  The set of the names of the parameters
  and of the local variables is computed once. *)

Definition check_function (ce: composite_env) (dm: PTree.t gdef)
                          (f: function) : res unit :=
  let ls := local_set f in
  do _ <- check_params_storable ce f;
  do _ <- check_vars_complete ce f;
  do _ <- check_names_norepet f;
  do _ <- check_stack_bounded ce f;
  do _ <- check_stmt_exprs (check_expr_nodes (check_node ce dm ls)) f.(fn_body);
  do _ <- check_stmt_exprs (check_inline_calls_expr dm ls) f.(fn_body);
  do _ <- check_returns_wf f;
  do _ <- check_labels_wf f;
  do _ <- check_jumps_enclosed f;
  check_switch_keys_in_range f.

(** [check_functions p dm] runs [check_function] on every internal
  function of the program [p]. *)

Definition check_functions (p: program) (dm: PTree.t gdef) : res unit :=
  check_all
    (fun (idg: ident * gdef) =>
       match idg with
       | (id, Gfun (Internal f)) =>
           in_function id (check_function p.(prog_comp_env) dm f)
       | _ => OK tt
       end)
    p.(prog_defs).

(** * Clauses on the global definitions of a program *)

(** Clause [externals_well_declared]. *)

Definition check_externals_well_declared (p: program) : res unit :=
  check_all
    (fun (idg: ident * gdef) =>
       match idg with
       | (id, Gfun (External ef targs tres cc)) =>
           if signature_eq (ef_sig ef) (signature_of_type targs tres cc) then OK tt
           else Error (MSG "externals_well_declared: the signature of the external function "
                       :: CTX id :: MSG " is not that of its type" :: nil)
       | _ => OK tt
       end)
    p.(prog_defs).

(** Clause [helpers_declared].  [runtime_declared name sg idg] is [true]
  if the definition [idg] declares the function of the run-time
  library of name [name] and of signature [sg]. *)

Definition runtime_declared (name: string) (sg: signature)
                            (idg: ident * gdef) : bool :=
  match snd idg with
  | Gfun (External (EF_runtime name' sg') _ _ _) =>
      string_dec name name' && signature_eq sg sg'
  | _ => false
  end.

Definition check_helpers_declared (dm: PTree.t gdef) : res unit :=
  let defs := PTree.elements dm in
  check_all
    (fun (h: string * signature) =>
       if existsb (runtime_declared (fst h) (snd h)) defs then OK tt
       else Error (MSG "helpers_declared: the function " :: MSG (fst h)
                   :: MSG " of the run-time library is not declared" :: nil))
    Selectioncomplete.helper_signatures.

(** [defined_b dm main x] is [true] if the identifier [x] is bound in
  [dm] or is [main]: it is the Boolean form of
  [Completeness.global_defined p x] when [dm] is [prog_defmap p] and
  [main] is [prog_main p]. *)

Definition defined_b (dm: PTree.t gdef) (main: ident) (x: ident) : bool :=
  match dm!x with
  | Some _ => true
  | None => ident_eq x main
  end.

(** Clause [public_defined]. *)

Definition check_public_defined (p: program) (dm: PTree.t gdef) : res unit :=
  check_all
    (fun (x: ident) =>
       if defined_b dm p.(prog_main) x then OK tt
       else Error (MSG "public_defined: the public identifier " :: CTX x
                   :: MSG " is not defined" :: nil))
    p.(prog_public).

(** Clause [init_refs_ok]. *)

Definition check_init_refs_ok (p: program) (dm: PTree.t gdef) : res unit :=
  check_all
    (fun (idg: ident * gdef) =>
       match idg with
       | (id, Gvar v) =>
           check_all
             (fun (i: init_data) =>
                match i with
                | Init_addrof x _ =>
                    if defined_b dm p.(prog_main) x && negb (known_runtime_b dm x)
                    then OK tt
                    else Error (MSG "init_refs_ok: the initializer of " :: CTX id
                                :: MSG " takes the address of " :: CTX x
                                :: MSG ": not defined, or a function of the run-time library"
                                :: nil)
                | _ => OK tt
                end)
             v.(gvar_init)
       | _ => OK tt
       end)
    p.(prog_defs).

(** Clause [defs_count_bounded]. *)

Definition check_defs_count_bounded (p: program) : res unit :=
  if zle (list_length_z p.(prog_defs) + 3) (Zpos PrimIter.num_iterations) then OK tt
  else Error (msg "defs_count_bounded: the program has too many global definitions").

(** * Well-formed programs *)

(** [check_program p] succeeds only if the program [p] satisfies
  [SimplExprcomplete.wf_program p].  The map of the definitions of
  [p] is computed once. *)

Definition check_program (p: program) : res unit :=
  let dm := prog_defmap p in
  do _ <- check_functions p dm;
  do _ <- check_wt_program p;
  do _ <- check_externals_well_declared p;
  do _ <- check_helpers_declared dm;
  do _ <- check_public_defined p dm;
  do _ <- check_init_refs_ok p dm;
  check_defs_count_bounded p.

(** The statement of the soundness of [check_program].  It is proved in
  [Cwfchecksoundproof]. *)

Definition check_program_sound_statement : Prop :=
  forall p, check_program p = OK tt -> SimplExprcomplete.wf_program p.
