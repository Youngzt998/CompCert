(** Completeness of the pass [CleanupLabels]: the image of a
  well-formed program is well formed.

  The pass cannot fail.  The image of a function has the signature
  and the stack size of the function, and its code is the code of the
  function without the labels that [remove_unused] drops.  This is
  all that the proof reads of the pass: a function so obtained from a
  well-formed function is well formed
  ([CleanupLabelscomplete_support.wf_function_label_sublist]).  The
  image of a program is the program with each internal function
  replaced by its image. *)

Require Import Coqlib.
Require Import Linear.
Require Import Completeness_transform.
Require Import CleanupLabelscomplete.
Require Import CleanupLabels CleanupLabelsproof.
Require Import CleanupLabelscomplete_support.

(** * The code of the image of a function *)

(** The code that the pass builds is the code that it reads, without
  some of its labels. *)

Lemma remove_unused_labels_label_sublist:
  forall bto c, label_sublist c (remove_unused_labels bto c).
Proof.
  intros bto. induction c as [ | i c IH].
- apply label_sublist_nil.
- rewrite remove_unused_labels_cons.
  destruct i; try (apply label_sublist_keep; exact IH).
  (* The remaining case is the label. *)
  destruct (Labelset.mem _ bto).
  + apply label_sublist_keep. exact IH.
  + apply label_sublist_drop. exact IH.
Qed.

Lemma cleanup_labels_label_sublist:
  forall c, label_sublist c (cleanup_labels c).
Proof.
  intros c. unfold cleanup_labels. apply remove_unused_labels_label_sublist.
Qed.

(** * The image of a well-formed function *)

Lemma transf_function_wf:
  forall f, wf_function f -> wf_function (transf_function f).
Proof.
  intros f WF. apply wf_function_label_sublist with f.
- reflexivity.
- reflexivity.
- exact (cleanup_labels_label_sublist (fn_code f)).
- exact WF.
Qed.

(** * The image of a well-formed program *)

(** The definitions of the image of a program are the images of the
  definitions of the program, and the image of an internal function
  [f] is [transf_function f]. *)

Lemma transf_program_rel:
  forall p,
  program_rel (fun f tf => tf = transf_function f) p (transf_program p).
Proof.
  intros p. exact (transform_program_rel transf_function p).
Qed.

Theorem transf_program_wf:
  forall p, wf_program p -> wf_program (transf_program p).
Proof.
  intros p WF id tf IN.
  destruct (program_rel_internal_inv (transf_program_rel p) id tf IN)
    as (f & INF & EQ).
  subst tf. apply transf_function_wf. apply WF with id. exact INF.
Qed.

(** The statement of [CleanupLabelscomplete]. *)

Theorem transf_program_complete_proved:
  CleanupLabelscomplete.transf_program_complete.
Proof.
  exact transf_program_wf.
Qed.
