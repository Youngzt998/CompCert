(** Completeness of the pass [Linearize]: specification. *)

Require Import Coqlib Errors Completeness.
Require Import Maps.
Require LTL Linearize.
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
  map marks, and the pass fails otherwise.  The map marks the nodes
  that the reachability analysis of [f] finds, and every node if the
  analysis reaches its maximal number of iterations.

  Whatever the function [f], an enumeration that repeats a node fails
  the first check.  The success of the pass therefore rests on a
  hypothesis about [Linearize.enumerate_aux]. *)

(** The hypothesis on [Linearize.enumerate_aux]: on every well-formed
  LTL function [f] and on the map [Linearize.reachable f], its answer
  passes the two checks.  The enumeration has no repetition, and it
  contains every node that has a block in [f] and that the map marks.

  The clauses [reachable_nodes_have_blocks] and
  [reachable_blocks_terminated] of [Tunnelingcomplete.wf_function] are
  there for the Caml function that implements
  [Linearize.enumerate_aux]: it follows the control-flow graph from
  the entry point and reads the block of every node it reaches up to a
  terminator.

  The Caml function does not read the map: it lists the nodes that
  the entry point reaches.  Its answer passes the second check when
  the map marks no other node that has a block, which is the case when
  the reachability analysis ends within its maximal number of
  iterations.  On a function that satisfies the clause
  [debug_analysis_bounded] of [Tunnelingcomplete.wf_function], the
  analysis ends within this number: it takes one iteration for each
  node that the entry point reaches and one more, and these nodes are
  among the labels that the clause counts.

  The hypothesis lets the enumeration list other nodes, and the pass
  then emits their blocks up to the first terminator.  For this reason
  the clauses of [Tunnelingcomplete.wf_function] on the instructions
  range over the blocks of all nodes. *)

Definition enumerate_aux_spec : Prop :=
  forall f: LTL.function,
  Tunnelingcomplete.wf_function f ->
  list_norepet (Linearize.enumerate_aux f (Linearize.reachable f))
  /\ (forall pc b,
        f.(LTL.fn_code)!pc = Some b ->
        (Linearize.reachable f)!!pc = true ->
        In pc (Linearize.enumerate_aux f (Linearize.reachable f))).

(** ** The statement *)

(** Under the hypothesis on [Linearize.enumerate_aux],
  [Linearize.transf_program] succeeds on every well-formed LTL program
  and produces a Linear program that satisfies
  [CleanupLabelscomplete.wf_program].  [Linearize.enumerate_aux] is
  the only function declared without a definition that the pass
  calls. *)

Definition transf_program_complete : Prop :=
  enumerate_aux_spec ->
  complete Tunnelingcomplete.wf_program Linearize.transf_program
           CleanupLabelscomplete.wf_program.
