(** Proofs of the composition theorems of [Completeness]. *)

Require Import Coqlib Errors.
Require Import Completeness Completeness_statements.

Theorem complete_compose: complete_compose_statement.
Proof.
  intros A B C wfA wfB wfC f g CF CG a WA.
  destruct (CF a WA) as (b & FB & WB).
  destruct (CG b WB) as (c & GC & WC).
  exists c; split; auto. rewrite FB; exact GC.
Qed.

Theorem accepts_compose: accepts_compose_statement.
Proof.
  intros A B C wfA wfB f g CF AG a WA.
  destruct (CF a WA) as (b & FB & WB).
  destruct (AG b WB) as (c & GC).
  exists c. rewrite FB; exact GC.
Qed.

Theorem complete_weaken: complete_weaken_statement.
Proof.
  intros A B wfA wfA' wfB wfB' f IA CF IB a WA.
  destruct (CF a (IA a WA)) as (b & FB & WB).
  exists b; auto.
Qed.

Theorem preserves_complete: preserves_complete_statement.
Proof.
  intros A B wfA wfB f PF a WA. exists (f a); split; auto.
Qed.

Theorem composition_statements_hold: composition_statements.
Proof.
  repeat split.
  exact complete_compose. exact accepts_compose. exact complete_weaken. exact preserves_complete.
Qed.
