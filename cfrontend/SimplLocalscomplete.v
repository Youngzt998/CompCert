(** Completeness of the pass [SimplLocals]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import Maps Integers AST Builtins Iteration.
Require Import Ctypes Cop Clight.
Require Import Cshmgencomplete.

(** * Well-formed Clight programs *)

(** The pass [SimplLocals] takes Clight programs in the form that
  [SimplExpr] produces: every parameter and every local variable
  resides in memory, and the temporaries are those that [SimplExpr]
  introduced.  The predicate [wf_program], at the end of this file, is
  the conjunction of the properties of such a program that
  [SimplLocals] and the passes after it need in order to succeed.
  Every property is stated over the program alone. *)

(** ** Properties shared with the output of [SimplLocals] *)

(** The properties that this predicate shares with the predicate of
  the Clight programs that [SimplLocals] produces are defined in
  [Cshmgencomplete]: the typing of a function ([wt_function]), its
  temporaries ([temps_declared]), its variables ([vars_complete],
  [stack_bounded]), its control flow ([exits_ok], [labels_wf],
  [switch_keys_in_range]) and its references to global definitions
  ([globals_ok]), with the properties of the global definitions
  ([externals_well_declared], [helpers_declared], [init_refs_ok]).
  [public_defined] and [defs_count_bounded] are defined in
  [Completeness]. *)

(** ** Variables that become temporaries *)

(** [SimplLocals] lifts to temporaries the parameters and the local
  variables of scalar type whose address is not taken.  The properties
  below relate the variables of a function to its temporaries and to
  the types of their occurrences. *)

(** [evar_occurs s id ty]: [Evar id ty] is a subexpression of an
  expression of the statement [s]. *)

Fixpoint evar_occurs_expr (a: expr) (id: ident) (ty: type) : Prop :=
  match a with
  | Evar id' ty' => id' = id /\ ty' = ty
  | Ederef a1 _ | Eaddrof a1 _ | Eunop _ a1 _ | Ecast a1 _ | Efield a1 _ _ =>
      evar_occurs_expr a1 id ty
  | Ebinop _ a1 a2 _ => evar_occurs_expr a1 id ty \/ evar_occurs_expr a2 id ty
  | _ => False
  end.

Definition evar_occurs_exprlist (al: list expr) (id: ident) (ty: type) : Prop :=
  Exists (fun a => evar_occurs_expr a id ty) al.

Fixpoint evar_occurs (s: statement) (id: ident) (ty: type) : Prop :=
  match s with
  | Sassign a1 a2 => evar_occurs_expr a1 id ty \/ evar_occurs_expr a2 id ty
  | Sset _ a => evar_occurs_expr a id ty
  | Scall _ a al => evar_occurs_expr a id ty \/ evar_occurs_exprlist al id ty
  | Sbuiltin _ _ _ al => evar_occurs_exprlist al id ty
  | Ssequence s1 s2 | Sloop s1 s2 => evar_occurs s1 id ty \/ evar_occurs s2 id ty
  | Sifthenelse a s1 s2 =>
      evar_occurs_expr a id ty \/ evar_occurs s1 id ty \/ evar_occurs s2 id ty
  | Sreturn (Some a) => evar_occurs_expr a id ty
  | Sswitch a ls => evar_occurs_expr a id ty \/ evar_occurs_ls ls id ty
  | Slabel _ s1 => evar_occurs s1 id ty
  | _ => False
  end

with evar_occurs_ls (ls: labeled_statements) (id: ident) (ty: type) : Prop :=
  match ls with
  | LSnil => False
  | LScons _ s ls' => evar_occurs s id ty \/ evar_occurs_ls ls' id ty
  end.

(** Every occurrence of a parameter or of a local variable has the
  Cminor type of the declaration. *)

Definition evar_types_agree (f: function) : Prop :=
  forall id ty ty',
  evar_occurs f.(fn_body) id ty ->
  In (id, ty') (f.(fn_params) ++ f.(fn_vars)) ->
  typ_of_type ty = typ_of_type ty'.

(** [written_temps s] lists the temporaries that the statement [s]
  sets: the destination of every [Sset], [Scall] and [Sbuiltin]. *)

Fixpoint written_temps (s: statement) : list ident :=
  match s with
  | Sset id _ => id :: nil
  | Scall optid _ _ | Sbuiltin optid _ _ _ => temps_of_dest optid
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      written_temps s1 ++ written_temps s2
  | Sswitch _ ls => written_temps_ls ls
  | Slabel _ s1 => written_temps s1
  | _ => nil
  end

with written_temps_ls (ls: labeled_statements) : list ident :=
  match ls with
  | LSnil => nil
  | LScons _ s ls' => written_temps s ++ written_temps_ls ls'
  end.

(** No temporary that a statement sets has the name of a parameter or
  of a local variable. *)

Definition written_temps_fresh (f: function) : Prop :=
  forall id, In id (written_temps f.(fn_body)) ->
  ~ In id (var_names (f.(fn_params) ++ f.(fn_vars))).

(** [store_ok ce ty]: an assignment to an l-value of type [ty] stores a
  scalar value or copies a struct or union of complete type. *)

Definition store_ok (ce: composite_env) (ty: type) : Prop :=
  match access_mode ty with
  | By_value _ => True
  | By_copy => complete_type ce ty = true
  | By_reference | By_nothing => False
  end.

(** Every parameter can be assigned to.  At function entry,
  [SimplLocals] stores the parameters that remain in memory. *)

Definition params_storable (ce: composite_env) (f: function) : Prop :=
  forall id ty, In (id, ty) f.(fn_params) -> store_ok ce ty.

(** ** The predicate *)

(** The properties of one function [f] of the program [p].  The comment
  of each property names the passes that need it. *)

Record wf_function (p: program) (f: function) : Prop := {
  wf_typed: wt_function p.(prog_comp_env) f;
    (**r [Cshmgen]: every construct has a translation; [Selection]: type inference *)
  wf_evar_types_agree: evar_types_agree f;
    (**r [Selection]: type inference, for the variables that [SimplLocals] lifts *)
  wf_params_temps_disjoint:
    list_disjoint (var_names f.(fn_params)) (var_names f.(fn_temps));
    (**r [SimplLocals]: assertion of [transf_function] *)
  wf_written_temps_fresh: written_temps_fresh f;
    (**r [SimplLocals]: [check_temp] *)
  wf_locals_norepet: list_norepet (var_names (f.(fn_params) ++ f.(fn_vars)));
    (**r [Selection]: type inference, one type for a lifted variable *)
  wf_vars_temps_disjoint:
    list_disjoint (var_names f.(fn_vars)) (var_names f.(fn_temps));
    (**r [Selection]: type inference, one type for a lifted variable *)
  wf_params_storable: params_storable p.(prog_comp_env) f;
    (**r [Cshmgen]: store and size of the parameters that remain in memory *)
  wf_vars_complete: vars_complete p.(prog_comp_env) f;
    (**r [Cshmgen]: size of every variable *)
  wf_temps_declared: temps_declared f;
    (**r [RTLgen]: every variable has a register; [Selection]: type inference, for lifted variables *)
  wf_stack_bounded: stack_bounded p.(prog_comp_env) (f.(fn_params) ++ f.(fn_vars));
    (**r [Cminorgen], [Inlining], [Stacking]: size of the stack block and of the frame *)
  wf_exits_ok: exits_ok false false f.(fn_body);
    (**r [RTLgen]: every exit has a target *)
  wf_labels_wf: labels_wf f;
    (**r [RTLgen]: every label has one node and every [Sgoto] a target *)
  wf_switch_keys: switch_keys_in_range f.(fn_body);
    (**r [Selection]: validation of the decision trees of switches *)
  wf_globals_ok: globals_ok p (var_names (f.(fn_params) ++ f.(fn_vars))) f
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

Require SimplLocals Cshmgencomplete.

(** The statement: [SimplLocals.transf_program] succeeds on every
  well-formed Clight program and produces a Clight program that
  satisfies [Cshmgencomplete.wf_program].

  The two checks of the pass, the assertion of
  [SimplLocals.transf_function] and [SimplLocals.check_temp], concern
  the identifiers of the temporaries, which [SimplExpr] generated
  upward from [SimplExpr.first_unused_ident tt] or, when one of these
  is a parameter or a local variable of the function [f], upward from
  [SimplExpr.first_temp f].  [wf_program] states what the checks need
  as two properties of every function, [wf_params_temps_disjoint] and
  [wf_written_temps_fresh].  The pass does not call
  [SimplExpr.first_unused_ident].

  The pass calls [Compopts.debug], which is declared without a
  definition, to decide whether it adds debug annotations.  Its answer
  is not checked.  An annotation is a [Sbuiltin] statement without a
  destination; its argument is the temporary of a parameter or of a
  lifted variable, or the address of a variable that remains in
  memory.  Each annotation is well typed by
  [Cshmgencomplete.wt_Sbuiltin] and names declared temporaries and
  variables alone, so the output is well formed for either answer.
  The statement therefore has no hypothesis. *)

Definition transf_program_complete : Prop :=
  complete wf_program SimplLocals.transf_program Cshmgencomplete.wf_program.
