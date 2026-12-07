(** Completeness of the pass [Cshmgen]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import Maps Integers AST Builtins Iteration.
Require Import Ctypes Cop Clight.
Require Ctyping.
Require Import Selectioncomplete.

(** * Well-formed Clight programs *)

(** The pass [Cshmgen] takes Clight programs in the form that
  [SimplLocals] produces: the scalar local variables whose address is
  never taken have become temporaries.  The predicate [wf_program]
  below is the conjunction of the properties of such a program that
  [Cshmgen] and the passes after it need in order to succeed.  Every
  property is stated over the program alone.

  The definitions of this file, from [field_designator] to
  [globals_ok], are also used by the predicate of the Clight programs
  that [SimplExpr] produces ([SimplLocalscomplete]).
  [field_designator], [pointee_complete] and [switch_modulus] are also
  used by the predicate of CompCert C ([SimplExprcomplete]). *)

(** ** Members of composites and pointer arithmetic *)

(** [field_designator ce ty i] is the byte offset and the bit-field
  designator of the member [i] of the struct or union type [ty]. *)

Definition field_designator (ce: composite_env) (ty: type) (i: ident) : res (Z * bitfield) :=
  match ty with
  | Tstruct id _ =>
      match ce!id with
      | Some co => field_offset ce i (co_members co)
      | None => Error nil
      end
  | Tunion id _ =>
      match ce!id with
      | Some co => union_field_offset ce i (co_members co)
      | None => Error nil
      end
  | _ => Error nil
  end.

(** [pointee_complete ce op ty1 ty2]: when the operator [op], applied to
  arguments of types [ty1] and [ty2], adds an integer to a pointer,
  subtracts an integer from a pointer or subtracts two pointers, the
  type pointed to is complete.  The size of that type scales the
  operation.  Needed by [Cshmgen], for the size of the type pointed
  to. *)

Definition pointee_complete (ce: composite_env) (op: binary_operation) (ty1 ty2: type) : Prop :=
  match op with
  | Oadd =>
      match classify_add ty1 ty2 with
      | add_case_pi ty _ | add_case_pl ty | add_case_ip _ ty | add_case_lp ty =>
          complete_type ce ty = true
      | add_default => True
      end
  | Osub =>
      match classify_sub ty1 ty2 with
      | sub_case_pi ty _ | sub_case_pp ty | sub_case_pl ty => complete_type ce ty = true
      | sub_default => True
      end
  | _ => True
  end.

(** ** Typing *)

(** Every Clight expression carries a type annotation.  The judgments
  below say that the annotations of a function body are among those
  that [Cshmgen] translates, and that they agree with the Cminor types
  of the Csharpminor code that [Cshmgen] builds from them.  [te] gives
  the Cminor type of every temporary and [rt] is the return type of
  the function.

  The rules of [wt_rvalue a] are chosen so that [Cshmgen] translates [a],
  in the position of a value, to a Csharpminor expression of type
  [typ_of_type (typeof a)].  The rules of [wt_lvalue a bf] are chosen so
  that [Cshmgen] translates [a], in the position of an l-value, to a
  Csharpminor expression that computes an address, with the bit-field
  designator [bf].  The result types of the operators are those of
  [Ctyping.type_unop] and [Ctyping.type_binop].

  [Cshmgen] translates a conversion to [void] to its argument.  Where a
  rule constrains the Cminor type of a converted value, it therefore
  constrains the type of the argument when the target type is [void]. *)

Section WT.

Variable ce: composite_env.
Variable te: ident -> AST.typ.

Inductive wt_rvalue: expr -> Prop :=
  | wt_Econst_int: forall n ty,
      typ_of_type ty = AST.Tint -> wt_rvalue (Econst_int n ty)
  | wt_Econst_float: forall n ty,
      typ_of_type ty = AST.Tfloat -> wt_rvalue (Econst_float n ty)
  | wt_Econst_single: forall n ty,
      typ_of_type ty = AST.Tsingle -> wt_rvalue (Econst_single n ty)
  | wt_Econst_long: forall n ty,
      typ_of_type ty = AST.Tlong -> wt_rvalue (Econst_long n ty)
  | wt_Evar: forall id ty,
      ty <> Tvoid -> wt_rvalue (Evar id ty)
  | wt_Etempvar: forall id ty,
      te id = typ_of_type ty -> wt_rvalue (Etempvar id ty)
  | wt_Ederef: forall a ty,
      wt_rvalue a -> typ_of_type (typeof a) = AST.Tptr -> ty <> Tvoid ->
      wt_rvalue (Ederef a ty)
  | wt_Eaddrof: forall a ty,
      wt_lvalue a Full -> typ_of_type ty = AST.Tptr ->
      wt_rvalue (Eaddrof a ty)
  | wt_Eunop: forall op a ty ty',
      wt_rvalue a ->
      Ctyping.type_unop op (typeof a) = OK ty' -> typ_of_type ty' = typ_of_type ty ->
      wt_rvalue (Eunop op a ty)
  | wt_Ebinop: forall op a1 a2 ty ty',
      wt_rvalue a1 -> wt_rvalue a2 ->
      Ctyping.type_binop op (typeof a1) (typeof a2) = OK ty' ->
      typ_of_type ty' = typ_of_type ty ->
      pointee_complete ce op (typeof a1) (typeof a2) ->
      wt_rvalue (Ebinop op a1 a2 ty)
  | wt_Ecast: forall a ty,
      wt_rvalue a -> Ctyping.wt_cast (typeof a) ty ->
      (ty = Tvoid -> typ_of_type (typeof a) = AST.Tint) ->
      wt_rvalue (Ecast a ty)
  | wt_Efield: forall a i ty bf,
      wt_lvalue (Efield a i ty) bf ->
      match bf with
      | Full => ty <> Tvoid
      | Bits _ _ _ _ => typ_of_type ty = AST.Tint
      end ->
      wt_rvalue (Efield a i ty)
  | wt_Esizeof: forall ty' ty,
      complete_type ce ty' = true -> typ_of_type ty = AST.Tptr ->
      wt_rvalue (Esizeof ty' ty)
  | wt_Ealignof: forall ty' ty,
      complete_type ce ty' = true -> typ_of_type ty = AST.Tptr ->
      wt_rvalue (Ealignof ty' ty)

with wt_lvalue: expr -> bitfield -> Prop :=
  | wt_lv_var: forall id ty,
      wt_lvalue (Evar id ty) Full
  | wt_lv_deref: forall a ty,
      wt_rvalue a -> typ_of_type (typeof a) = AST.Tptr ->
      wt_lvalue (Ederef a ty) Full
  | wt_lv_field: forall a i ty ofs bf,
      wt_rvalue a -> field_designator ce (typeof a) i = OK (ofs, bf) ->
      wt_lvalue (Efield a i ty) bf.

(** [wt_args al tyl]: the arguments [al] of a call against the parameter
  types [tyl].  The arguments beyond [tyl] are those of a call to a
  function without a prototype or with a variable number of arguments. *)

Fixpoint wt_args (al: list expr) (tyl: list type) : Prop :=
  match al, tyl with
  | _, nil => Forall wt_rvalue al
  | nil, _ :: _ => False
  | a :: al', ty :: tyl' =>
      wt_rvalue a /\ Ctyping.wt_cast (typeof a) ty
      /\ (ty = Tvoid -> typ_of_type (typeof a) = AST.Tint)
      /\ wt_args al' tyl'
  end.

Variable rt: type.

(** [wt_stmt s]: the statement [s] is well typed.  The value that an
  assignment stores in a bit-field is of Cminor type [Tint] after its
  conversion to the type of the l-value. *)

Inductive wt_stmt: statement -> Prop :=
  | wt_Sskip: wt_stmt Sskip
  | wt_Sassign: forall a1 a2 bf,
      wt_lvalue a1 bf -> wt_rvalue a2 -> Ctyping.wt_cast (typeof a2) (typeof a1) ->
      match bf with
      | Full =>
          match access_mode (typeof a1) with
          | By_value _ => True
          | By_copy => complete_type ce (typeof a1) = true
          | By_reference | By_nothing => False
          end
      | Bits _ _ _ _ =>
          typ_of_type (typeof a1) = AST.Tint
          /\ (typeof a1 = Tvoid -> typ_of_type (typeof a2) = AST.Tint)
      end ->
      wt_stmt (Sassign a1 a2)
  | wt_Sset: forall id a,
      wt_rvalue a -> te id = typ_of_type (typeof a) ->
      wt_stmt (Sset id a)
  | wt_Scall: forall optid a al targs tres cc,
      wt_rvalue a -> classify_fun (typeof a) = fun_case_f targs tres cc ->
      wt_args al targs ->
      (forall id, optid = Some id -> te id = proj_xtype (rettype_of_type tres)) ->
      wt_stmt (Scall optid a al)
  | wt_Sbuiltin: forall optid ef tyargs al,
      wt_args al tyargs -> length al = length tyargs ->
      proj_sig_args (ef_sig ef) = map typ_of_type tyargs ->
      (forall id, optid = Some id -> te id = proj_sig_res (ef_sig ef)) ->
      wt_stmt (Sbuiltin optid ef tyargs al)
  | wt_Ssequence: forall s1 s2,
      wt_stmt s1 -> wt_stmt s2 -> wt_stmt (Ssequence s1 s2)
  | wt_Sifthenelse: forall a s1 s2,
      wt_rvalue a -> Ctyping.wt_bool (typeof a) -> wt_stmt s1 -> wt_stmt s2 ->
      wt_stmt (Sifthenelse a s1 s2)
  | wt_Sloop: forall s1 s2,
      wt_stmt s1 -> wt_stmt s2 -> wt_stmt (Sloop s1 s2)
  | wt_Sbreak: wt_stmt Sbreak
  | wt_Scontinue: wt_stmt Scontinue
  | wt_Sreturn_none: wt_stmt (Sreturn None)
  | wt_Sreturn_some: forall a,
      wt_rvalue a -> Ctyping.wt_cast (typeof a) rt -> rettype_of_type rt <> Xvoid ->
      wt_stmt (Sreturn (Some a))
  | wt_Sswitch: forall a ls,
      wt_rvalue a -> classify_switch (typeof a) <> switch_default -> wt_lblstmts ls ->
      wt_stmt (Sswitch a ls)
  | wt_Slabel: forall lbl s, wt_stmt s -> wt_stmt (Slabel lbl s)
  | wt_Sgoto: forall lbl, wt_stmt (Sgoto lbl)

with wt_lblstmts: labeled_statements -> Prop :=
  | wt_LSnil: wt_lblstmts LSnil
  | wt_LScons: forall c s ls,
      wt_stmt s -> wt_lblstmts ls -> wt_lblstmts (LScons c s ls).

End WT.

(** A function is well typed if one assignment of Cminor types to its
  temporaries agrees with the declared types of its parameters and
  types its body.  Needed by [Cshmgen]: every construct has a
  translation; and by [Selection], for its type inference. *)

Definition wt_function (ce: composite_env) (f: function) : Prop :=
  exists te: ident -> AST.typ,
    (forall id ty, In (id, ty) f.(fn_params) -> te id = typ_of_type ty)
    /\ wt_stmt ce te f.(fn_return) f.(fn_body).

(** ** Temporaries *)

(** [temps_of s] lists the temporaries that the statement [s] reads or
  sets: the identifier of every [Etempvar] and the destination of every
  [Sset], [Scall] and [Sbuiltin]. *)

Fixpoint temps_of_expr (a: expr) : list ident :=
  match a with
  | Etempvar id _ => id :: nil
  | Ederef a1 _ | Eaddrof a1 _ | Eunop _ a1 _ | Ecast a1 _ | Efield a1 _ _ =>
      temps_of_expr a1
  | Ebinop _ a1 a2 _ => temps_of_expr a1 ++ temps_of_expr a2
  | _ => nil
  end.

Definition temps_of_exprlist (al: list expr) : list ident :=
  flat_map temps_of_expr al.

Definition temps_of_dest (optid: option ident) : list ident :=
  match optid with Some id => id :: nil | None => nil end.

Fixpoint temps_of (s: statement) : list ident :=
  match s with
  | Sassign a1 a2 => temps_of_expr a1 ++ temps_of_expr a2
  | Sset id a => id :: temps_of_expr a
  | Scall optid a al => temps_of_dest optid ++ temps_of_expr a ++ temps_of_exprlist al
  | Sbuiltin optid _ _ al => temps_of_dest optid ++ temps_of_exprlist al
  | Ssequence s1 s2 | Sloop s1 s2 => temps_of s1 ++ temps_of s2
  | Sifthenelse a s1 s2 => temps_of_expr a ++ temps_of s1 ++ temps_of s2
  | Sreturn (Some a) => temps_of_expr a
  | Sswitch a ls => temps_of_expr a ++ temps_of_ls ls
  | Slabel _ s1 => temps_of s1
  | _ => nil
  end

with temps_of_ls (ls: labeled_statements) : list ident :=
  match ls with
  | LSnil => nil
  | LScons _ s ls' => temps_of s ++ temps_of_ls ls'
  end.

(** Every temporary of the body is a parameter or a declared temporary.
  Needed by [RTLgen]: every variable has a register.  In the programs
  that [SimplLocals] takes, needed by [Selection] as well, for its
  type inference on the variables that [SimplLocals] lifts. *)

Definition temps_declared (f: function) : Prop :=
  forall id, In id (temps_of f.(fn_body)) ->
  In id (var_names (f.(fn_params) ++ f.(fn_temps))).

(** ** Variables kept in memory *)

(** Every variable has a complete type, hence a size.  Needed by
  [Cshmgen], for the size of every variable. *)

Definition vars_complete (ce: composite_env) (f: function) : Prop :=
  forall id ty, In (id, ty) f.(fn_vars) -> complete_type ce ty = true.

(** [stack_bounded ce vars]: the sizes of the variables [vars], each one
  counted with 7 bytes of padding before it, add up to at most
  [Ptrofs.max_signed].  Needed by [Cminorgen], [Inlining] and
  [Stacking], for the size of the stack block and of the frame. *)

Definition stack_bounded (ce: composite_env) (vars: list (ident * type)) : Prop :=
  fold_right (fun (v: ident * type) (n: Z) => sizeof ce (snd v) + 7 + n) 0 vars
  <= Ptrofs.max_signed.

(** ** Control flow *)

(** [exits_ok brk cnt s]: every [Sbreak] and every [Scontinue] of the
  statement [s] has a target.  [brk] and [cnt] say whether a [Sbreak]
  and a [Scontinue] at the place of [s] have one.  A [Scontinue] in the
  second statement of a loop or in a switch is a [Scontinue] at the
  place of that loop or switch.  Needed by [RTLgen]: every exit has a
  target. *)

Fixpoint exits_ok (brk cnt: bool) (s: statement) : Prop :=
  match s with
  | Sbreak => brk = true
  | Scontinue => cnt = true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => exits_ok brk cnt s1 /\ exits_ok brk cnt s2
  | Sloop s1 s2 => exits_ok true true s1 /\ exits_ok true cnt s2
  | Sswitch _ ls => exits_ok_ls true cnt ls
  | Slabel _ s1 => exits_ok brk cnt s1
  | _ => True
  end

with exits_ok_ls (brk cnt: bool) (ls: labeled_statements) : Prop :=
  match ls with
  | LSnil => True
  | LScons _ s ls' => exits_ok brk cnt s /\ exits_ok_ls brk cnt ls'
  end.

(** [labels_of s] lists the labels that the statement [s] defines, and
  [gotos_of s] the labels that the [Sgoto] statements of [s] name. *)

Fixpoint labels_of (s: statement) : list label :=
  match s with
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => labels_of s1 ++ labels_of s2
  | Sswitch _ ls => labels_of_ls ls
  | Slabel lbl s1 => lbl :: labels_of s1
  | _ => nil
  end

with labels_of_ls (ls: labeled_statements) : list label :=
  match ls with
  | LSnil => nil
  | LScons _ s ls' => labels_of s ++ labels_of_ls ls'
  end.

Fixpoint gotos_of (s: statement) : list label :=
  match s with
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => gotos_of s1 ++ gotos_of s2
  | Sswitch _ ls => gotos_of_ls ls
  | Slabel _ s1 => gotos_of s1
  | Sgoto lbl => lbl :: nil
  | _ => nil
  end

with gotos_of_ls (ls: labeled_statements) : list label :=
  match ls with
  | LSnil => nil
  | LScons _ s ls' => gotos_of s ++ gotos_of_ls ls'
  end.

(** No label is defined twice, and every [Sgoto] names a label of the
  function.  Needed by [RTLgen]: every label has one node and every
  [Sgoto] a target. *)

Definition labels_wf (f: function) : Prop :=
  list_norepet (labels_of f.(fn_body))
  /\ incl (gotos_of f.(fn_body)) (labels_of f.(fn_body)).

(** [switch_modulus ty] is the number of values of the argument of a
  [switch] whose type is [ty]. *)

Definition switch_modulus (ty: type) : Z :=
  match classify_switch ty with switch_case_l => Int64.modulus | _ => Int.modulus end.

(** [keys_in_range m ls]: every case of [ls] other than the default
  case has a key between 0 included and [m] excluded. *)

Fixpoint keys_in_range (m: Z) (ls: labeled_statements) : Prop :=
  match ls with
  | LSnil => True
  | LScons None _ ls' => keys_in_range m ls'
  | LScons (Some n) _ ls' => 0 <= n < m /\ keys_in_range m ls'
  end.

(** [switch_keys_in_range s]: the keys of every [Sswitch] of the
  statement [s] are in the range of the type of its argument.  Needed
  by [Selection], for the validation of the decision trees of
  switches. *)

Fixpoint switch_keys_in_range (s: statement) : Prop :=
  match s with
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      switch_keys_in_range s1 /\ switch_keys_in_range s2
  | Sswitch a ls =>
      keys_in_range (switch_modulus (typeof a)) ls /\ switch_keys_in_range_ls ls
  | Slabel _ s1 => switch_keys_in_range s1
  | _ => True
  end

with switch_keys_in_range_ls (ls: labeled_statements) : Prop :=
  match ls with
  | LSnil => True
  | LScons _ s ls' => switch_keys_in_range s /\ switch_keys_in_range_ls ls'
  end.

(** ** Global definitions *)

(** [global_defined], [public_defined] and [defs_count_bounded] are
  the definitions of [Completeness] for the programs of any language,
  which apply to a Clight program through the coercion
  [program_of_program]. *)

(** Every external function has the signature of its type.  Needed by
  [Cshmgen]. *)

Definition externals_well_declared (p: program) : Prop :=
  forall id ef targs tres cc,
  In (id, Gfun (External ef targs tres cc)) p.(prog_defs) ->
  ef_sig ef = signature_of_type targs tres cc.

(** Every function of the runtime library that [Selection] looks up is
  declared.  [Selectioncomplete.helper_signatures] lists the names and
  the signatures of these functions.  Needed by [Selection]. *)

Definition helpers_declared (p: program) : Prop :=
  forall name sg, In (name, sg) helper_signatures ->
  exists id targs tres cc,
    (prog_defmap p)!id = Some (Gfun (External (EF_runtime name sg) targs tres cc)).

(** [known_runtime p id]: [id] is bound to a function of the runtime
  library that is also known as a builtin function. *)

Definition known_runtime (p: program) (id: ident) : Prop :=
  exists name sg targs tres cc bf,
    (prog_defmap p)!id = Some (Gfun (External (EF_runtime name sg) targs tres cc))
    /\ lookup_builtin_function name sg = Some bf.

(** Every identifier [id'] whose address initializes a variable is
  defined, and [known_runtime p id'] does not hold.  Needed by
  [Unusedglob], for the defined globals, and by [Allocation], for the
  typing of the code of [CSE]. *)

Definition init_refs_ok (p: program) : Prop :=
  forall id v id' ofs,
  In (id, Gvar v) p.(prog_defs) -> In (Init_addrof id' ofs) v.(gvar_init) ->
  global_defined p id' /\ ~ known_runtime p id'.

(** An occurrence [Evar x ty] in a function body refers to a global
  definition when [x] is outside the list [locals] of the variables of
  the function.  [globals_ok p locals f] asks three things of every such
  occurrence in the body of [f]: [x] is defined; [known_runtime p x]
  does not hold; and if [x] is bound to an external function [ef] with
  [ef_inline ef = true], the occurrence is the function expression of a
  call, and its type annotation [ty] gives the signature [ef_sig ef] and
  as many parameters as the call has arguments.  Needed by
  [Unusedglob], for the defined globals, and by [Allocation], for the
  typing of the code of [Selection] and [CSE]. *)

Section GLOBALS.

Variable p: program.
Variable locals: list ident.

Definition global_usable (x: ident) : Prop :=
  global_defined p x /\ ~ known_runtime p x.

(** A reference in the position of a value. *)

Definition evar_value_ok (x: ident) : Prop :=
  ~ In x locals ->
  global_usable x
  /\ forall ef targs tres cc,
     (prog_defmap p)!x = Some (Gfun (External ef targs tres cc)) ->
     ef_inline ef = false.

(** A reference as the function expression of a call with arguments [al]. *)

Definition evar_callee_ok (x: ident) (ty: type) (al: list expr) : Prop :=
  ~ In x locals ->
  global_usable x
  /\ forall ef targs tres cc,
     (prog_defmap p)!x = Some (Gfun (External ef targs tres cc)) ->
     ef_inline ef = true ->
     exists targs' tres' cc',
       classify_fun ty = fun_case_f targs' tres' cc'
       /\ length al = length targs'
       /\ signature_of_type targs' tres' cc' = ef_sig ef.

Fixpoint globals_expr (a: expr) : Prop :=
  match a with
  | Evar x _ => evar_value_ok x
  | Ederef a1 _ | Eaddrof a1 _ | Eunop _ a1 _ | Ecast a1 _ | Efield a1 _ _ =>
      globals_expr a1
  | Ebinop _ a1 a2 _ => globals_expr a1 /\ globals_expr a2
  | _ => True
  end.

Definition globals_callee (a: expr) (al: list expr) : Prop :=
  match a with
  | Evar x ty => evar_callee_ok x ty al
  | _ => globals_expr a
  end.

Fixpoint globals_stmt (s: statement) : Prop :=
  match s with
  | Sassign a1 a2 => globals_expr a1 /\ globals_expr a2
  | Sset _ a => globals_expr a
  | Scall _ a al => globals_callee a al /\ Forall globals_expr al
  | Sbuiltin _ _ _ al => Forall globals_expr al
  | Ssequence s1 s2 | Sloop s1 s2 => globals_stmt s1 /\ globals_stmt s2
  | Sifthenelse a s1 s2 => globals_expr a /\ globals_stmt s1 /\ globals_stmt s2
  | Sreturn (Some a) => globals_expr a
  | Sswitch a ls => globals_expr a /\ globals_stmt_ls ls
  | Slabel _ s1 => globals_stmt s1
  | _ => True
  end

with globals_stmt_ls (ls: labeled_statements) : Prop :=
  match ls with
  | LSnil => True
  | LScons _ s ls' => globals_stmt s /\ globals_stmt_ls ls'
  end.

End GLOBALS.

Definition globals_ok (p: program) (locals: list ident) (f: function) : Prop :=
  globals_stmt p locals f.(fn_body).

(** ** The predicate *)

(** The properties of one function [f] of the program [p].  The comment
  of each property names the passes that need it. *)

Record wf_function (p: program) (f: function) : Prop := {
  wf_typed: wt_function p.(prog_comp_env) f;
    (**r [Cshmgen]: every construct has a translation; [Selection]: type inference *)
  wf_vars_complete: vars_complete p.(prog_comp_env) f;
    (**r [Cshmgen]: size of every variable *)
  wf_temps_declared: temps_declared f;
    (**r [RTLgen]: every variable has a register *)
  wf_stack_bounded: stack_bounded p.(prog_comp_env) f.(fn_vars);
    (**r [Cminorgen], [Inlining], [Stacking]: size of the stack block and of the frame *)
  wf_exits_ok: exits_ok false false f.(fn_body);
    (**r [RTLgen]: every exit has a target *)
  wf_labels_wf: labels_wf f;
    (**r [RTLgen]: every label has one node and every [Sgoto] a target *)
  wf_switch_keys: switch_keys_in_range f.(fn_body);
    (**r [Selection]: validation of the decision trees of switches *)
  wf_globals_ok: globals_ok p (var_names f.(fn_vars)) f
    (**r [Unusedglob]: defined globals; [Allocation]: typing of the code of [Selection] and [CSE] *)
}.

(** A program is well formed if every function that it defines is, and
  if its global definitions satisfy the five properties below. *)

Definition wf_program (p: program) : Prop :=
     (forall id f, In (id, Gfun (Internal f)) p.(prog_defs) -> wf_function p f)
  /\ externals_well_declared p
       (**r [Cshmgen]: signature of every external function *)
  /\ helpers_declared p
       (**r [Selection]: lookup of the helper functions *)
  /\ public_defined p
       (**r [Unusedglob]: defined globals *)
  /\ init_refs_ok p
       (**r [Unusedglob]: defined globals; [Allocation]: typing of the code of [CSE] *)
  /\ defs_count_bounded p.
       (**r [Unusedglob]: number of iterations of its traversal *)

(** * Completeness of the pass *)

Require Cshmgen Cminorgencomplete.

(** The statement: [Cshmgen.transl_program] succeeds on every
  well-formed Clight program and produces a well-formed Csharpminor
  program.  Every function that the pass calls has a definition, so
  the statement has no hypothesis. *)

Definition transf_program_complete : Prop :=
  complete wf_program Cshmgen.transl_program Cminorgencomplete.wf_program.
