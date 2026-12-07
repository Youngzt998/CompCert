(** Completeness of the pass [Linearize]: specification. *)

Require Import Coqlib Errors Completeness.
Require Linearize.
Require Tunnelingcomplete CleanupLabelscomplete.

(** * Completeness of the pass *)

(** ** The enumeration of the nodes *)

(** [Linearize.enumerate_aux] returns the order in which the pass lays
  out the nodes of an LTL function.  It is declared without a
  definition.  [Linearize.enumerate] calls it on a function [f] and on
  the map [Linearize.reachable f], and checks its answer in two steps.
  [Linearize.nodeset_of_list] fails if a node occurs twice in the
  enumeration.  [Linearize.check_reachable] then tests that the
  enumeration contains every node that has a block in [f] and that the
  map marks.  The map marks the nodes that the reachability analysis
  of [f] finds, and every node if the analysis reaches its maximal
  number of iterations.

  When the answer fails a check, [Linearize.enumerate] uses instead
  [Linearize.enumerate_fallback], the nodes that have a block in [f]
  and that the map marks, in decreasing order of their number.
  [Linearize.enumerate] thus returns an enumeration on every function,
  whatever the answer of [Linearize.enumerate_aux].  This enumeration
  has no repetition, and it contains every node that has a block in
  [f] and that the map marks ([Linearizeproof.enumerate_norepet] and
  [Linearizeproof.enumerate_complete]).

  The enumeration may list a node that is not reachable, and the pass
  then emits the instructions of its block up to the first terminator.
  For this reason the clauses of [Tunnelingcomplete.wf_function] on
  the instructions range over the blocks of all nodes. *)

(** ** The statement *)

(** [Linearize.transf_program] succeeds on every well-formed LTL program
  and produces a Linear program that satisfies
  [CleanupLabelscomplete.wf_program].  [Linearize.enumerate_aux] is
  the only function declared without a definition that the pass
  calls.  The pass uses its answer only when the answer passes the
  two checks, so the statement has no hypothesis. *)

Definition transf_program_complete : Prop :=
  complete Tunnelingcomplete.wf_program Linearize.transf_program
           CleanupLabelscomplete.wf_program.
