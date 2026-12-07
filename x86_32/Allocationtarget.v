(** The parts of the pass [Allocation] that depend on the target, for
  x86 in 32-bit mode.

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

  This target has no check and no such function: the predicate of
  well-formedness of LTL is defined for x86 in 64-bit mode only.  The
  pass returns the answer of the external allocator when the validator
  accepts it, and an error otherwise. *)

Require Import Coqlib Registers RTL RTLtyping Locations LTL.

Definition check_wf (tf: LTL.function) : bool := true.

Definition regalloc_fallback
    : option (RTL.function -> regenv -> LTL.function * list (reg * loc)) :=
  None.
