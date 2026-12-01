(** The parts of the pass [Allocation] that depend on the target, for
  x86 in 64-bit mode.

  [check_wf] is the check that [Allocation.transf_function] applies to
  an LTL function that the external register allocator returned and
  that the validator accepted.  [regalloc_fallback], if the target has
  one, computes the LTL function that the pass uses when it cannot use
  the answer of the external allocator, together with a list of pairs
  of a pseudo-register and a location: the equations between
  pseudo-registers and locations that hold at the entry of every
  block of this LTL function.  [Allocation.transf_function] validates
  the LTL function against these equations, so the preservation proof
  assumes nothing of the two definitions of this file.

  For this target, [check_wf] is the check of the predicate of
  well-formedness of LTL, [LTLwfcheck.check_function], and
  [regalloc_fallback] is [Spillalloc.transf_function], which keeps
  every pseudo-register in a stack slot. *)

Require Import Coqlib Registers RTL RTLtyping Locations LTL.
Require LTLwfcheck Spillalloc.

Definition check_wf (tf: LTL.function) : bool :=
  LTLwfcheck.check_function tf.

Definition regalloc_fallback
    : option (RTL.function -> regenv -> LTL.function * list (reg * loc)) :=
  Some Spillalloc.transf_function.
