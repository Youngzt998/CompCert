(** Completeness of the pass [Unusedglob]: specification. *)

Require Import Coqlib Errors Completeness.
Require Unusedglob Tailcallcomplete.

(** The statement: [Unusedglob.transform_program] succeeds on every
  well-formed RTL program and produces a well-formed RTL program.

  The pass fails in two cases: the traversal [Unusedglob.used_globals]
  of the identifiers that the program uses does not end in fewer than
  [PrimIter.num_iterations] steps, the budget of [PrimIter.iterate],
  or it reaches an identifier that names no definition and differs
  from the main function.  The traversal takes one step per identifier
  that it reaches and one more to return its result.  In a well-formed
  program every identifier that it reaches names a definition or is
  the main function.  This excludes the second case, and the clause
  [Completeness.defs_count_bounded] then keeps the number of steps
  within the budget.  [PrimIter.iterate] and every other function that
  the pass calls have a definition, so the statement has no
  hypothesis. *)

Definition transf_program_complete : Prop :=
  complete Tailcallcomplete.wf_program Unusedglob.transform_program
           Tailcallcomplete.wf_program.
