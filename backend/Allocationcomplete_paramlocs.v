(** Completeness of the pass [Allocation]: the locations of the
  arguments of a call and of the parameters of a function in the
  calling conventions of the target. *)

Require Import Coqlib AST Locations Conventions Machregs.

(** [Conventions1.loc_arguments] gives the locations of the arguments
  of a call and [Conventions.loc_parameters] those of the parameters
  of a function.  The target has two calling conventions in 64-bit
  mode, and [Archi.win64], which has no value, selects one of them.
  This file proves three facts on these locations for the two
  conventions: there is one location for each argument, no argument
  is split in two locations, and the location is a machine register
  of the list [arg_regs] or a stack slot, an outgoing slot for an
  argument and an incoming slot for a parameter. *)

(** * The locations of the arguments *)

(** The machine registers that pass an argument in one of the two
  calling conventions. *)

Definition arg_regs : list mreg :=
  DI :: SI :: DX :: CX :: R8 :: R9
  :: X0 :: X1 :: X2 :: X3 :: X4 :: X5 :: X6 :: X7 :: nil.

(** [arg_loc l]: the location [l] is a register of [arg_regs] or an
  outgoing slot. *)

Definition arg_loc (l: loc) : Prop :=
  match l with
  | R m => In m arg_regs
  | S Outgoing _ _ => True
  | S _ _ _ => False
  end.

Local Opaque list_nth_z.

Remark int_param_regs_elf64_arg_regs:
  forall n m, list_nth_z int_param_regs_elf64 n = Some m -> In m arg_regs.
Proof.
  intros n m H. apply list_nth_z_in in H.
  unfold int_param_regs_elf64 in H. unfold arg_regs. simpl in *. tauto.
Qed.

Remark float_param_regs_elf64_arg_regs:
  forall n m, list_nth_z float_param_regs_elf64 n = Some m -> In m arg_regs.
Proof.
  intros n m H. apply list_nth_z_in in H.
  unfold float_param_regs_elf64 in H. unfold arg_regs. simpl in *. tauto.
Qed.

Remark int_param_regs_win64_arg_regs:
  forall n m, list_nth_z int_param_regs_win64 n = Some m -> In m arg_regs.
Proof.
  intros n m H. apply list_nth_z_in in H.
  unfold int_param_regs_win64 in H. unfold arg_regs. simpl in *. tauto.
Qed.

Remark float_param_regs_win64_arg_regs:
  forall n m, list_nth_z float_param_regs_win64 n = Some m -> In m arg_regs.
Proof.
  intros n m H. apply list_nth_z_in in H.
  unfold float_param_regs_win64 in H. unfold arg_regs. simpl in *. tauto.
Qed.

Remark loc_arguments_elf64_locs:
  forall tyl ir fr ofs,
  length (loc_arguments_elf64 tyl ir fr ofs) = length tyl
  /\ forall p, In p (loc_arguments_elf64 tyl ir fr ofs) -> exists l, p = One l /\ arg_loc l.
Proof.
  induction tyl as [ | t tyl IH]; intros ir fr ofs.
- split. reflexivity. intros p IN. elim IN.
- cbn [loc_arguments_elf64].
  destruct t;
  match goal with
  | [ |- context [list_nth_z ?l ?n] ] => destruct (list_nth_z l n) as [m | ] eqn:NTH
  end;
  match goal with
  | [ |- context [loc_arguments_elf64 tyl ?a ?b ?c] ] =>
      destruct (IH a b c) as [LEN LOCS]
  end;
  (split;
   [ simpl; congruence
   | intros p [E | IN];
     [ subst p; eexists; split;
       [ reflexivity
       | first [ exact I
               | exact (int_param_regs_elf64_arg_regs _ _ NTH)
               | exact (float_param_regs_elf64_arg_regs _ _ NTH) ] ]
     | auto ] ]).
Qed.

Remark loc_arguments_win64_locs:
  forall tyl r ofs,
  length (loc_arguments_win64 tyl r ofs) = length tyl
  /\ forall p, In p (loc_arguments_win64 tyl r ofs) -> exists l, p = One l /\ arg_loc l.
Proof.
  induction tyl as [ | t tyl IH]; intros r ofs.
- split. reflexivity. intros p IN. elim IN.
- cbn [loc_arguments_win64].
  destruct t;
  match goal with
  | [ |- context [list_nth_z ?l ?n] ] => destruct (list_nth_z l n) as [m | ] eqn:NTH
  end;
  match goal with
  | [ |- context [loc_arguments_win64 tyl ?a ?b] ] =>
      destruct (IH a b) as [LEN LOCS]
  end;
  (split;
   [ simpl; congruence
   | intros p [E | IN];
     [ subst p; eexists; split;
       [ reflexivity
       | first [ exact I
               | exact (int_param_regs_win64_arg_regs _ _ NTH)
               | exact (float_param_regs_win64_arg_regs _ _ NTH) ] ]
     | auto ] ]).
Qed.

(** There is one location for each argument of the signature. *)

Lemma loc_arguments_length:
  forall sg, length (loc_arguments sg) = length (proj_sig_args sg).
Proof.
  intros sg. unfold loc_arguments. change Archi.ptr64 with true. cbv iota.
  destruct Archi.win64.
- apply loc_arguments_win64_locs.
- apply loc_arguments_elf64_locs.
Qed.

(** No argument is split in two locations, and the location of an
  argument is a register of [arg_regs] or an outgoing slot. *)

Lemma loc_arguments_charact:
  forall sg p, In p (loc_arguments sg) -> exists l, p = One l /\ arg_loc l.
Proof.
  intros sg p. unfold loc_arguments. change Archi.ptr64 with true. cbv iota.
  destruct Archi.win64.
- apply loc_arguments_win64_locs.
- apply loc_arguments_elf64_locs.
Qed.

(** * The locations of the parameters *)

(** [param_loc l]: the location [l] is a register of [arg_regs] or an
  incoming slot. *)

Definition param_loc (l: loc) : Prop :=
  match l with
  | R m => In m arg_regs
  | S Incoming _ _ => True
  | S _ _ _ => False
  end.

Remark arg_loc_parameter:
  forall l, arg_loc l -> param_loc (parameter_of_argument l).
Proof.
  intros l. destruct l as [m | sl ofs ty]; simpl; auto.
  destruct sl; simpl; auto.
Qed.

(** There is one location for each parameter of the signature. *)

Lemma loc_parameters_length:
  forall sg, length (loc_parameters sg) = length (proj_sig_args sg).
Proof.
  intros sg. unfold loc_parameters. rewrite map_length. apply loc_arguments_length.
Qed.

(** No parameter is split in two locations, and the location of a
  parameter is a register of [arg_regs] or an incoming slot. *)

Lemma loc_parameters_charact:
  forall sg p, In p (loc_parameters sg) -> exists l, p = One l /\ param_loc l.
Proof.
  unfold loc_parameters; intros sg p IN. apply list_in_map_inv in IN.
  destruct IN as (p' & E & IN).
  destruct (loc_arguments_charact sg p' IN) as (l & A & B). subst p' p.
  exists (parameter_of_argument l); split. reflexivity. apply arg_loc_parameter; auto.
Qed.
