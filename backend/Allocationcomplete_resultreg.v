(** Completeness of the pass [Allocation]: the machine register of
  the result of a function. *)

Require Import Coqlib AST Locations Conventions Machregs.
Require Import Spillalloc.

(** The validator takes the location of the result of a function from
  [loc_result].  The register allocation computed in Coq moves a
  result through the register [Spillalloc.result_reg].  The calling
  convention returns a result in one machine register, which is this
  register. *)

Lemma loc_result_one:
  forall sg, loc_result sg = One (result_reg sg).
Proof.
  intros sg. unfold result_reg, loc_result. change Archi.ptr64 with true. cbv iota.
  unfold loc_result_64. destruct (proj_sig_res sg); reflexivity.
Qed.
