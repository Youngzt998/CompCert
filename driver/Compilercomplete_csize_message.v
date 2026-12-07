(** Completeness of the compiler on the size clause: the error message
  of the checker.

  When the decision function of the clause refuses a program,
  [Compilercomplete_csize.csize_refused] names an internal function
  of the program that does not satisfy the clause.  The message that
  [Compilercomplete_csize.check_program_csize] returns for the clause
  therefore names such a function. *)

Require Import Coqlib Errors AST.
Require Ctypes Csyntax.
Require Import RTLsize Csizecomplete_measures.
Require Import Compilercomplete_csize.

(** The function that [csize_refused] names is an internal function
  of the program that does not satisfy the clause. *)

Lemma csize_refused_some:
  forall p id, csize_refused p = Some id ->
  exists f, In (id, Gfun (Ctypes.Internal f)) p.(Ctypes.prog_defs)
         /\ ~ csize_function size_budget p f.
Proof.
  unfold csize_refused; intros p id H.
  destruct (find _ (Ctypes.prog_defs p)) as [[id' g]|] eqn:F; simpl in H; inv H.
  apply find_some in F. destruct F as [IN T].
  destruct g as [[f|ef targs tres cc]|v]; try discriminate.
  exists f; split; auto.
  intros C. apply csize_function_dec_correct in C. rewrite C in T. discriminate.
Qed.

(** When [csize_refused] names no function, the decision function of
  the clause accepts the program. *)

Lemma csize_refused_none:
  forall p, csize_refused p = None -> csize_within_dec p = true.
Proof.
  unfold csize_refused, csize_within_dec, csize_program_dec; intros p H.
  destruct (find _ (Ctypes.prog_defs p)) as [x|] eqn:F; simpl in H; try discriminate.
  apply forallb_forall. intros [id g] IN.
  generalize (find_none _ _ F _ IN). simpl.
  destruct g as [[f|ef targs tres cc]|v]; auto.
  intros T. destruct (csize_function_dec size_budget p f); auto; discriminate.
Qed.

(** When the checker of the predicate of CompCert C accepts a program
  and the size checker refuses it, the error names a function of the
  program that does not satisfy the clause. *)

Theorem check_program_csize_names:
  forall p e,
  Cwfcheck.check_program p = OK tt ->
  check_program_csize p = Error e ->
  exists id f,
     e = MSG "In function " :: CTX id
         :: MSG ": csize_within: the function does not satisfy the size clause" :: nil
  /\ In (id, Gfun (Ctypes.Internal f)) p.(Ctypes.prog_defs)
  /\ ~ csize_function size_budget p f.
Proof.
  unfold check_program_csize; intros p e W C. rewrite W in C. simpl in C.
  destruct (csize_within_dec p) eqn:D; try discriminate. inv C.
  unfold csize_error. destruct (csize_refused p) as [id|] eqn:R.
- destruct (csize_refused_some _ _ R) as (f & IN & NO). exists id, f; auto.
- rewrite (csize_refused_none _ R) in D. discriminate.
Qed.
