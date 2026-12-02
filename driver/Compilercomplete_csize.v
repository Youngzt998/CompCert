(** Completeness of the compiler on the predicate of CompCert C joined
  with the clause on the size of a function: the theorem, the checker
  of this predicate and its soundness.

  [Csizecomplete_measures] defines the clause of CompCert C on the
  size of a function, [csize_within], on the syntax of the program.
  This file defines the predicate [wf_program_csize], the predicate of
  CompCert C joined with this clause, and it proves that
  [Compiler.transf_c_program] succeeds on every program that satisfies
  it ([transf_c_program_csize_complete]).  The premise of this theorem
  is a property of the syntax of the program.

  The file then defines the function [check_program_csize], which
  takes a CompCert C program and returns [OK tt] only if the program
  satisfies [wf_program_csize], and it proves that the function is
  sound ([check_program_csize_sound]).  The function reads the syntax
  of the program alone. *)

Require Import Coqlib Errors AST.
Require Ctypes Csyntax Compiler.
Require SimplExprcomplete.
Require Import Compilercomplete.
Require Compilercomplete_whole.
Require Cwfcheck Cwfchecksoundproof.
Require Import RTLsize.
Require Import Csizecomplete_measures.
Require Csizecomplete Csizecomplete_passes Csizecompleteproof.

Local Open Scope error_monad_scope.

(** * The predicate *)

(** The predicate of CompCert C joined with the clause on the size:
  the program is well formed, and every function of it satisfies the
  clause on the size for the budget of the back end. *)

Definition wf_program_csize (p: Csyntax.program) : Prop :=
  SimplExprcomplete.wf_program p /\ csize_within p.

(** A program that satisfies [wf_program_csize] satisfies
  [Compilercomplete.wf_program_limits], the predicate of CompCert C
  joined with the limits of the back end.  The clause on the limits,
  [Compilercomplete.wf_rtl_limits], holds by the statement
  [Csizecomplete.csize_gives_limits], which
  [Csizecomplete_passes.csize_gives_limits_of_at] derives from the
  theorem of [Csizecompleteproof]. *)

Lemma wf_program_csize_limits:
  forall p, wf_program_csize p -> wf_program_limits p.
Proof.
  intros p (WF & CS). split.
- exact WF.
- intros rp TR.
  exact (Csizecomplete_passes.csize_gives_limits_of_at
           Csizecompleteproof.csize_gives_limits_at_holds p rp WF CS TR).
Qed.

(** * Completeness of the compiler *)

(** [Compiler.transf_c_program] succeeds on every CompCert C program
  that is well formed and whose functions satisfy the clause on the
  size.  The proof applies
  [Compilercomplete_whole.transf_c_program_succeeds] to the lemma
  above. *)

Theorem transf_c_program_csize_complete:
  forall p: Csyntax.program,
  wf_program_csize p ->
  exists tp, Compiler.transf_c_program p = OK tp.
Proof.
  intros p WF.
  exact (Compilercomplete_whole.transf_c_program_succeeds p
           (wf_program_csize_limits p WF)).
Qed.

(** * The checker *)

(** [csize_refused p] is the name of the first internal function of
  [p], in the order of its definitions, that the function
  [csize_function_dec] refuses for the budget of the back end, if
  there is one. *)

Definition csize_refused (p: Csyntax.program) : option ident :=
  option_map fst
    (find (fun idg => match idg with
                      | (_, Gfun (Ctypes.Internal f)) =>
                          negb (csize_function_dec size_budget p f)
                      | _ => false
                      end)
          p.(Ctypes.prog_defs)).

(** The error message of the check of the clause on the size.  It
  names the clause and, when [csize_refused p] is a function, this
  function.  [Compilercomplete_csize_message] proves that the checker
  returns no other message for the clause. *)

Definition csize_error (p: Csyntax.program) : errmsg :=
  match csize_refused p with
  | Some id =>
      MSG "In function " :: CTX id
      :: MSG ": csize_within: the function does not satisfy the size clause" :: nil
  | None =>
      msg "csize_within: a function does not satisfy the size clause"
  end.

(** [check_program_csize p] succeeds only if the program [p]
  satisfies [wf_program_csize p].  It runs [Cwfcheck.check_program],
  the checker of [SimplExprcomplete.wf_program], and then
  [csize_within_dec], the function that decides the clause on the
  size. *)

Definition check_program_csize (p: Csyntax.program) : res unit :=
  do _ <- Cwfcheck.check_program p;
  if csize_within_dec p then OK tt else Error (csize_error p).

(** * Soundness *)

(** [check_program_csize] is sound: if it returns [OK tt], the program
  is well formed, by [Cwfchecksoundproof.check_program_sound], and it
  satisfies the clause on the size, by
  [Csizecomplete_measures.csize_within_dec_correct]. *)

Theorem check_program_csize_sound:
  forall p, check_program_csize p = OK tt -> wf_program_csize p.
Proof.
  unfold check_program_csize; intros p CHECK.
  monadInv CHECK. destruct x.
  destruct (csize_within_dec p) eqn:D; try discriminate.
  split.
- exact (Cwfchecksoundproof.check_program_sound p EQ).
- apply csize_within_dec_correct. exact D.
Qed.
