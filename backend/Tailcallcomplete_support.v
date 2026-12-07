(** Completeness of the pass [Tailcall]: shared definitions and lemmas.

  This file holds what the proofs of the clauses of
  [Tailcallcomplete.transf_program_complete] share:
  - the relation between an instruction and its image by
    [transf_instr], with the two tests of the pass that the typing of
    a tail call needs;
  - the fields and the code of the image of a function by
    [transf_function];
  - the relation between the global definitions of a program and those
    of its image by [transf_program], and the conditions on
    identifiers that carry over to the image. *)

Require Import Coqlib Maps AST Linking.
Require Import RTL Conventions.
Require Import Completeness.
Require Import Tailcall Tailcallproof.

(** * The image of an instruction *)

(** [transf_instr_rel f i i']: the instruction [i'] is a possible image
  of the instruction [i] of the function [f].  Either [i] is a call
  that the pass turns into the tail call [i'], or [i'] is [i].  In the
  first case the relation records two of the three tests of
  [transf_instr]: the calling conventions allow a tail call with the
  signature of the call, and this signature has the result type of
  the signature of [f].  The typing rule of a tail call asks both.
  Of the three tests, the relation [Tailcallproof.transf_instr_spec]
  records [is_return] alone. *)

Inductive transf_instr_rel (f: function) : instruction -> instruction -> Prop :=
  | transf_instr_rel_tailcall: forall sig ros args res s,
      tailcall_is_possible sig = true ->
      sig.(sig_res) = f.(fn_sig).(sig_res) ->
      transf_instr_rel f (Icall sig ros args res s) (Itailcall sig ros args)
  | transf_instr_rel_same: forall i,
      transf_instr_rel f i i.

Lemma transf_instr_rel_charact:
  forall f pc i, transf_instr_rel f i (transf_instr f pc i).
Proof.
  intros. unfold transf_instr.
  destruct i as [s | op args res s | chunk addr args dst s | chunk addr args src s
                | sig ros args res s | sig ros args | ef args res s
                | cond args s1 s2 | arg tbl | optarg];
  try (apply transf_instr_rel_same).
  destruct (is_return niter f s res && tailcall_is_possible sig &&
            xtype_eq (sig_res sig) (sig_res (fn_sig f))) eqn:B.
- InvBooleans. apply transf_instr_rel_tailcall; auto.
- apply transf_instr_rel_same.
Qed.

(** * The image of a function *)

(** The pass leaves a function unchanged or applies [transf_instr] to
  every instruction of its code. *)

Lemma transf_function_shape:
  forall f,
  transf_function f = f
  \/ transf_function f = RTL.transf_function (transf_instr f) f.
Proof.
  intros. unfold transf_function.
  destruct (zeq (fn_stacksize f) 0 && option_eq zeq (cc_vararg (sig_cc (fn_sig f))) None);
  auto.
Qed.

(** The image of a function has its signature, its parameters and its
  entry point.  [Tailcallproof.stacksize_preserved] is the same fact
  for the size of the stack block. *)

Lemma transf_function_sig:
  forall f, fn_sig (transf_function f) = fn_sig f.
Proof.
  intros. destruct (transf_function_shape f) as [E | E]; rewrite E; auto.
Qed.

Lemma transf_function_params:
  forall f, fn_params (transf_function f) = fn_params f.
Proof.
  intros. destruct (transf_function_shape f) as [E | E]; rewrite E; auto.
Qed.

Lemma transf_function_entrypoint:
  forall f, fn_entrypoint (transf_function f) = fn_entrypoint f.
Proof.
  intros. destruct (transf_function_shape f) as [E | E]; rewrite E; auto.
Qed.

(** An instruction of the image of a function is the image of the
  instruction of the function at the same node.  The converse
  direction is [Tailcallproof.transf_instr_lookup]. *)

Lemma transf_function_code:
  forall f pc i',
  (fn_code (transf_function f))!pc = Some i' ->
  exists i, (fn_code f)!pc = Some i /\ transf_instr_rel f i i'.
Proof.
  intros f pc i' H. destruct (transf_function_shape f) as [E | E]; rewrite E in H.
- exists i'; split; auto. apply transf_instr_rel_same.
- simpl in H. rewrite PTree.gmap in H.
  destruct ((fn_code f)!pc) as [i | ]; simpl in H; inv H.
  exists i; split; auto. apply transf_instr_rel_charact.
Qed.

(** * The image of a program *)

(** The image of a program has its public identifiers and its entry
  point, by computation.  Its definitions have the names of the
  definitions of the program, in the same order. *)

Lemma transf_program_names:
  forall p, prog_defs_names (transf_program p) = prog_defs_names p.
Proof.
  intros. unfold prog_defs_names, transf_program, transform_program; simpl.
  rewrite map_map. apply map_ext. intros [id [fd | v]]; auto.
Qed.

(** A definition of the image comes from a definition of the program:
  an internal function is the image of an internal function, and a
  variable is a variable of the program. *)

Lemma transf_program_internal_inv:
  forall p id tf,
  In (id, Gfun (Internal tf)) (prog_defs (transf_program p)) ->
  exists f, In (id, Gfun (Internal f)) (prog_defs p) /\ tf = transf_function f.
Proof.
  intros p id tf IN. unfold transf_program, transform_program in IN; simpl in IN.
  apply list_in_map_inv in IN. destruct IN as ([id1 g] & EQ & IN).
  destruct g as [[f | ef] | v]; simpl in EQ; inv EQ.
  exists f; auto.
Qed.

Lemma transf_program_var_inv:
  forall p id v,
  In (id, Gvar v) (prog_defs (transf_program p)) -> In (id, Gvar v) (prog_defs p).
Proof.
  intros p id v IN. unfold transf_program, transform_program in IN; simpl in IN.
  apply list_in_map_inv in IN. destruct IN as ([id1 g] & EQ & IN).
  destruct g as [fd | v1]; simpl in EQ; inv EQ.
  exact IN.
Qed.

(** An identifier bound to an external function in the image is bound
  to the same external function in the program. *)

Lemma transf_program_defmap_external_inv:
  forall p id ef,
  (prog_defmap (transf_program p))!id = Some (Gfun (External ef)) ->
  (prog_defmap p)!id = Some (Gfun (External ef)).
Proof.
  intros p id ef E.
  generalize (match_program_defmap _ _ _ _ _ (transf_program_match p) id). intros R.
  rewrite E in R. inv R.
  match goal with HM: match_globdef _ _ _ _ _ |- _ => inv HM end.
  match goal with
  | HT: External ef = transf_fundef ?fd |- _ => destruct fd; simpl in HT; inv HT
  end.
  auto.
Qed.

(** The conditions on identifiers carry over from a program to its
  image. *)

Lemma transf_program_global_defined:
  forall p id, global_defined p id -> global_defined (transf_program p) id.
Proof.
  unfold global_defined; intros p id D.
  rewrite transf_program_names. exact D.
Qed.

Lemma transf_program_known_runtime_inv:
  forall p id, known_runtime (transf_program p) id -> known_runtime p id.
Proof.
  unfold known_runtime; intros p id (name & sg & bf & A & B).
  exists name, sg, bf; split; auto.
  apply transf_program_defmap_external_inv; auto.
Qed.

Lemma transf_program_global_usable:
  forall p id, global_usable p id -> global_usable (transf_program p) id.
Proof.
  unfold global_usable; intros p id [A B]. split.
- apply transf_program_global_defined; auto.
- intro K. elim B. apply transf_program_known_runtime_inv; auto.
Qed.

Lemma transf_program_call_usable:
  forall p id sg, call_usable p id sg -> call_usable (transf_program p) id sg.
Proof.
  unfold call_usable; intros p id sg [A B]. split.
- apply transf_program_global_defined; auto.
- intros name sg' bf E L. apply B with name bf; auto.
  apply transf_program_defmap_external_inv; auto.
Qed.
