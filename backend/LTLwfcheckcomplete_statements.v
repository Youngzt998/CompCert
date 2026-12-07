(** Completeness of the check of the well-formedness of LTL functions:
  the statements.  The file [LTLwfcheckcompleteproof] proves them. *)

Require Import Coqlib Errors.
Require Import RTL RTLtyping LTL.
Require Tunnelingcomplete LTLwfcheck Allocation.

(** [LTLwfcheck.check_function] returns [true] on every LTL function
  that satisfies [Tunnelingcomplete.wf_function].  This is the
  converse of [LTLwfchecksoundproof.check_function_sound]. *)

Definition check_function_complete : Prop :=
  forall f,
  Tunnelingcomplete.wf_function f -> LTLwfcheck.check_function f = true.

(** [Allocation.transf_function] returns the answer of the external
  register allocator whenever the validator accepts this answer and
  the answer satisfies [Tunnelingcomplete.wf_function].  The statement
  is for x86 in 64-bit mode, where [Allocationtarget.check_wf] is
  [LTLwfcheck.check_function]. *)

Definition allocator_answer_kept : Prop :=
  forall f env tf u,
  RTLtyping.type_function f = OK env ->
  Allocation.regalloc f = OK tf ->
  Allocation.check_function f tf env = OK u ->
  Tunnelingcomplete.wf_function tf ->
  Allocation.transf_function f = OK tf.
