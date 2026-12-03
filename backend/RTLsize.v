(** The size of an RTL function. *)

Require Import Coqlib Maps AST Iteration RTL.

(** This file defines the size of an RTL function, the clause that
  bounds this size by a budget, the function that decides the clause,
  and the budget of the back end.  [Inlining] tests the clause on each
  function that it builds.  [RTLlimits] states the clause as a part of
  its predicate on RTL programs. *)

(** * The size of a function *)

(** The weight of an instruction: one plus the larger of four and the
  number of registers that the instruction reads.  [CSE] replaces the
  arguments of an operation, of an addressing mode or of a condition
  by the arguments of the operation that computes one of them.  In a
  well-typed function the instruction that it builds reads at most
  four registers, so the floor of four keeps this replacement from
  increasing the weight. *)

Definition instr_weight (i: instruction) : Z :=
  1 + Z.max 4 (list_length_z (instr_uses i)).

(** The sum of the weights of the instructions of a code. *)

Definition code_weight (c: code) : Z :=
  PTree.fold (fun n pc i => n + instr_weight i) c 0.

(** The size of a function: the number of its parameters plus the
  weights of its instructions. *)

Definition function_size (f: function) : Z :=
  list_length_z f.(fn_params) + code_weight f.(fn_code).

(** The variable that a builtin [EF_debug 2] names.  The states of the
  analysis of [Debugvar] hold the variables of these builtins. *)

Definition debug_setvar_ident (i: instruction) : list ident :=
  match i with
  | Ibuiltin (EF_debug 2%positive v _) _ _ _ => v :: nil
  | _ => nil
  end.

(** The set of these variables in a code, built in one traversal of
  the code. *)

Definition debug_vars (c: code) : PTree.t unit :=
  PTree.fold (fun s pc i =>
                fold_left (fun s v => PTree.set v tt s) (debug_setvar_ident i) s)
             c (PTree.empty unit).

(** The number of these variables in a function. *)

Definition debug_var_count (f: function) : Z :=
  list_length_z (PTree.elements (debug_vars f.(fn_code))).

(** * The clause on the size *)

(** The clause on the size, for a budget [B].  It is a product: the
  passes that follow register allocation bound the number of labels
  of a function times the number of its debug variables plus one, and
  count with every instruction the two instructions per debug variable
  that [Debugvar] can insert after it. *)

Definition wf_size (B: Z) (f: function) : Prop :=
  (function_size f + 1) * (debug_var_count f + 1) + 2 <= B.

(** [wf_size_dec B f] decides the clause. *)

Definition wf_size_dec (B: Z) (f: function) : bool :=
  zle ((function_size f + 1) * (debug_var_count f + 1) + 2) B.

Lemma wf_size_dec_correct:
  forall B f, wf_size_dec B f = true <-> wf_size B f.
Proof.
  intros; unfold wf_size_dec, wf_size.
  destruct (zle _ _); split; intros; auto; discriminate.
Qed.

(** * The budget of the back end *)

(** The budget of the back end: [PrimIter.num_iterations], the number
  of steps within which the analysis of [Debugvar] ends. *)

Definition size_budget : Z := Zpos PrimIter.num_iterations.
