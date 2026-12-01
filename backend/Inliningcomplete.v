(** Completeness of the pass [Inlining]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import Maps AST Integers RTL.
Require Inlining Tailcallcomplete.

(** * The hypothesis on the inlining heuristic *)

(** [Inlining.inlining_analysis] and [Inlining.should_inline] are the
  two functions that the pass calls and that are declared without a
  definition.  The pass applies the first one to the program, and the
  second one to this result and to each internal function of the
  program, with its name.  The answers decide which functions the
  pass inlines, and the pass uses them unchecked.

  The size of the stack block of a function that the pass builds
  depends on the answers, and the pass fails when this size is too
  large.  The typing of such a function depends on the answers as
  well.  [Tailcallcomplete.wf_program] gives neither property for
  every answer: it bounds the stack block of each function taken
  alone, and the typing rules of RTL do not compare the signature of
  a call with the signature of the function that the call names.  The
  hypothesis [should_inline_spec] below states what the two properties
  need of the answers. *)

(** ** The functions that are inlined *)

(** [selected p id h]: the pass, applied to the program [p], inlines
  the calls to [id] and copies the body of [h] in their place.  This
  is the case when [p] binds [id] to the internal function [h] and the
  heuristic answers [true] on them: [Inlining.funenv_program p] maps
  [id] to [h] in this case and in no other. *)

Definition selected (p: program) (id: ident) (h: function) : Prop :=
  (prog_defmap p)!id = Some (Gfun (Internal h))
  /\ Inlining.should_inline (Inlining.inlining_analysis p) id h = true.

(** ** The stack block of a function after inlining *)

(** [Inlining.transf_function] builds a function from an internal
  function [g] of the program.  It copies the body of [g].  In every
  copy that it makes, it expands each call and each tail call that
  names a selected function: it puts a copy of the body of this
  function in the place of the call.  Inside a copy made in place of
  a call or of a tail call that names [id], the calls and the tail
  calls that name [id] are not expanded.

  The function built has one stack block, and every copy uses a part
  of this block as the stack block of the function copied.
  [nest p g f l d m] says that the function built from [g] contains a
  copy of the body of [f] whose part has the size [m] and starts at
  the offset [d].  The list [l] names the selected functions whose
  copies contain this copy, itself included, the innermost first; it
  is empty for the copy of the body of [g].
- [nest_root]: the copy of the body of [g] starts at the offset 0
  ([Inlining.initcontext]).
- [nest_call]: a copy made in place of a call starts at the end of
  the part of the copy that contains the call
  ([Inlining.callcontext]).
- [nest_tailcall]: a copy made in place of a tail call starts at the
  start of the part of the copy that contains the tail call
  ([Inlining.tailcontext]).

  In the last two cases the offset is rounded up to a multiple of
  [Memdata.min_safe_alignment], taken at the size of the stack block of
  the function copied. *)

Inductive nest (p: program) (g: function) :
                    function -> list ident -> Z -> Z -> Prop :=
  | nest_root:
      nest p g g nil 0 (Z.max g.(fn_stacksize) 0)
  | nest_call: forall f l d m pc sg id args res s h,
      nest p g f l d m ->
      f.(fn_code)!pc = Some (Icall sg (inr id) args res s) ->
      selected p id h -> ~ In id l ->
      nest p g h (id :: l)
           (align (d + m) (Memdata.min_safe_alignment h.(fn_stacksize)))
           (Z.max h.(fn_stacksize) 0)
  | nest_tailcall: forall f l d m pc sg id args h,
      nest p g f l d m ->
      f.(fn_code)!pc = Some (Itailcall sg (inr id) args) ->
      selected p id h -> ~ In id l ->
      nest p g h (id :: l)
           (align d (Memdata.min_safe_alignment h.(fn_stacksize)))
           (Z.max h.(fn_stacksize) 0).

(** ** The signatures of the calls that are expanded *)

(** [args_agree sg1 sg2]: the signatures [sg1] and [sg2] give the same
  type to every argument position that both of them have. *)

Definition args_agree (sg1 sg2: signature) : Prop :=
  forall n t1 t2,
  nth_error (proj_sig_args sg1) n = Some t1 ->
  nth_error (proj_sig_args sg2) n = Some t2 ->
  t1 = t2.

(** [call_agrees p i]: the condition on an instruction [i] that is a
  call or a tail call to a selected function [h].  The signature of
  [i] and the signature of [h] agree on their arguments.  They have
  results of the same type if [i] is a call, and the same result if
  [i] is a tail call.

  The pass moves the arguments of [i] into the parameters of the copy
  of [h], pairing them in order for as long as both lists last
  ([Inlining.add_moves]).  The typing of RTL gives the arguments the
  types of the signature of [i], and the parameters those of the
  signature of [h].

  If [i] is a call, a return of the copy becomes a move of the
  register returned into the result register of [i]
  ([Inlining.inline_return]), and a tail call that the copy keeps
  becomes a call with this result register.  The typing gives the
  result register the type of the result of the signature of [i].  It
  gives the register returned the type of the result of the signature
  of [h], and the tail call the result of this signature.

  If [i] is a tail call, the copy returns in place of the body that
  contains [i], whose function has the result of the signature of [i]
  ([RTLtyping.wt_Itailcall]).  The typing rules of [Ireturn] and of
  [Itailcall] compare the results themselves, the fields [sig_res] of
  the signatures, where the rule of [Icall] compares their types. *)

Definition call_agrees (p: program) (i: instruction) : Prop :=
  match i with
  | Icall sg (inr id) _ _ _ =>
      forall h, selected p id h ->
      args_agree sg h.(fn_sig)
      /\ proj_sig_res sg = proj_sig_res h.(fn_sig)
  | Itailcall sg (inr id) _ =>
      forall h, selected p id h ->
      args_agree sg h.(fn_sig)
      /\ sg.(sig_res) = h.(fn_sig).(sig_res)
  | _ => True
  end.

(** ** The hypothesis *)

(** The hypothesis on [Inlining.inlining_analysis] and
  [Inlining.should_inline].  For every internal function [g] of a
  well-formed program:
- the part of every copy that the function built from [g] contains
  ends at an offset of at most [Ptrofs.max_signed];
- every instruction of [g] satisfies [call_agrees].

  The size of the stack block of the function built from [g] is the
  greatest [d + m] over its copies.  [Inlining.transf_function] fails
  unless this size is less than [Ptrofs.max_unsigned], and the stack
  clause of [Tailcallcomplete.wf_function] asks that it be at most
  [Ptrofs.max_signed]: the first part is needed for both.  The second
  part is needed for the typing clause of
  [Tailcallcomplete.wf_function] on the functions built.  When the
  heuristic selects no function, the hypothesis follows from the stack
  clause of the input. *)

Definition should_inline_spec : Prop :=
  forall p id g,
  Tailcallcomplete.wf_program p ->
  In (id, Gfun (Internal g)) p.(prog_defs) ->
  (forall f l d m, nest p g f l d m -> d + m <= Ptrofs.max_signed)
  /\ (forall pc i, g.(fn_code)!pc = Some i -> call_agrees p i).

(** * Completeness of the pass *)

(** The statement: under the hypothesis on the inlining heuristic,
  [Inlining.transf_program] succeeds on every well-formed RTL program
  and produces a well-formed RTL program.

  The compiler applies the pass unconditionally: no flag of
  [Compopts] guards it in [Compiler.transf_rtl_program]. *)

Definition transf_program_complete : Prop :=
  should_inline_spec ->
  complete Tailcallcomplete.wf_program
           Inlining.transf_program
           Tailcallcomplete.wf_program.
