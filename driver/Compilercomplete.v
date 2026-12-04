(** Completeness of the compiler: composition of the statements of the
  passes.

  [Compiler.transf_c_program] applies the passes of the compiler one
  after the other.  The file [<Pass>complete] of each pass states the
  completeness of that pass.  This file states how these statements
  compose along the compiler.  It defines three parts of the compiler
  as functions: the passes from CompCert C to RTL, the passes over
  RTL, and the passes from RTL to Asm.  It states the completeness of
  each part and of the whole compiler, and it states that the
  statements of the passes imply them: a proof of the statement of
  every pass of a part gives the completeness of that part by one
  application. *)

Require Import Coqlib Errors Completeness.
Require Compopts.
Require Import Compiler.
Require Csyntax RTL Linear Asm.
Require SimplExpr SimplLocals Cshmgen Cminorgen Selection RTLgen.
Require Tailcall Inlining Renumber Constprop CSE Deadcode Unusedglob.
Require Allocation Tunneling Linearize CleanupLabels Debugvar Stacking Asmgen.
Require SimplExprcomplete SimplLocalscomplete Cshmgencomplete Cminorgencomplete.
Require Selectioncomplete RTLgencomplete Tailcallcomplete.
Require Tunnelingcomplete CleanupLabelscomplete Asmgencomplete.

(** * The three parts of the compiler *)

(** The functions of this section apply the passes in the order and
  under the flags of [Compiler.transf_c_program], with the operators
  [@@@] and [@@] of [Compiler].  They leave out the printers and the
  timers of the driver. *)

(** The passes from CompCert C to RTL.  The statement
  [transf_c_program_to_rtl_complete] is about this function. *)

Definition transf_c_program_to_rtl (p: Csyntax.program) : res RTL.program :=
   OK p
  @@@ SimplExpr.transl_program
  @@@ SimplLocals.transf_program
  @@@ Cshmgen.transl_program
  @@@ Cminorgen.transl_program
  @@@ Selection.sel_program
  @@@ RTLgen.transl_program.

(** The passes over RTL, from [Tailcall] to [Unusedglob], as
  [Compiler.transf_rtl_program] applies them: [Tailcall], [Constprop]
  and the second application of [Renumber] under [total_if], [CSE]
  and [Deadcode] under [partial_if].  The statement
  [transf_rtl_program_optim_complete] is about this function. *)

Definition transf_rtl_program_optim (p: RTL.program) : res RTL.program :=
   OK p
   @@ total_if Compopts.optim_tailcalls Tailcall.transf_program
  @@@ Inlining.transf_program
   @@ Renumber.transf_program
   @@ total_if Compopts.optim_constprop Constprop.transf_program
   @@ total_if Compopts.optim_constprop Renumber.transf_program
  @@@ partial_if Compopts.optim_CSE CSE.transf_program
  @@@ partial_if Compopts.optim_redundancy Deadcode.transf_program
  @@@ Unusedglob.transform_program.

(** The passes from RTL to Asm, from [Allocation] to [Asmgen], as
  [Compiler.transf_rtl_program] applies them: [Debugvar] under
  [partial_if].  The statement [transf_rtl_program_to_asm_complete] is
  about this function. *)

Definition transf_rtl_program_to_asm (p: RTL.program) : res Asm.program :=
   OK p
  @@@ Allocation.transf_program
   @@ Tunneling.tunnel_program
  @@@ Linearize.transf_program
   @@ CleanupLabels.transf_program
  @@@ partial_if Compopts.debug Debugvar.transf_program
  @@@ Stacking.transf_program
  @@@ Asmgen.transf_program.

(** * Completeness of the parts and of the compiler *)

(** The passes from CompCert C to RTL succeed on every well-formed
  CompCert C program and produce a well-formed RTL program. *)

Definition transf_c_program_to_rtl_complete : Prop :=
  complete SimplExprcomplete.wf_program transf_c_program_to_rtl
           Tailcallcomplete.wf_program.

(** The passes over RTL succeed on every well-formed RTL program and
  produce a well-formed RTL program. *)

Definition transf_rtl_program_optim_complete : Prop :=
  complete Tailcallcomplete.wf_program transf_rtl_program_optim
           Tailcallcomplete.wf_program.

(** The passes from RTL to Asm succeed on every well-formed RTL
  program.  [Asmgen] is the last pass of the compiler, so the output
  carries no requirement. *)

Definition transf_rtl_program_to_asm_complete : Prop :=
  accepts Tailcallcomplete.wf_program transf_rtl_program_to_asm.

(** The compiler succeeds on every well-formed CompCert C program. *)

Definition transf_c_program_complete : Prop :=
  accepts SimplExprcomplete.wf_program Compiler.transf_c_program.

(** The two statements above carry no limit on the size of a function.
  They are not proved.  The predicates from CompCert C to RTL do not
  bound the size of a function, and the passes after register
  allocation fail on a function that is too large.  The statement
  that is proved is [transf_c_program_limits_complete], in the last
  section of this file: it adds the limits of the back end to the
  predicate of CompCert C. *)

(** * The driver and the three parts *)

(** The two statements of this section relate the functions of the
  driver to the three parts.  The driver calls a printer between some
  passes and applies every pass through [time].  A printer returns
  the program that it receives ([Compiler.print_identity],
  [Compiler.compose_print_identity]), and [time name f] is [f] by
  definition. *)

(** [Compiler.transf_rtl_program] is the passes over RTL followed by
  the passes from RTL to Asm. *)

Definition transf_rtl_program_eq_statement : Prop :=
  forall p: RTL.program,
  Compiler.transf_rtl_program p
  = transf_rtl_program_optim p @@@ transf_rtl_program_to_asm.

(** [Compiler.transf_c_program] is the passes from CompCert C to RTL
  followed by [Compiler.transf_rtl_program]. *)

Definition transf_c_program_eq_statement : Prop :=
  forall p: Csyntax.program,
  Compiler.transf_c_program p
  = transf_c_program_to_rtl p @@@ Compiler.transf_rtl_program.

(** * The combinators of the driver *)

(** [Completeness] states the composition of two passes.  The driver
  also applies a pass under a flag, with [total_if] if the pass cannot
  fail and with [partial_if] if it can.  When the flag is off, the
  output is the input.  The statements of this section are the
  statements of composition for these two combinators. *)

(** A pass that cannot fail and that keeps a predicate keeps it under
  [total_if].  This is the case of [Tailcall], of [Constprop] and of
  the second application of [Renumber]. *)

Definition total_if_preserves_statement : Prop :=
  forall (A: Type) (wf: A -> Prop) (flag: unit -> bool) (f: A -> A),
  preserves wf f wf ->
  preserves wf (total_if flag f) wf.

(** A pass that is complete from [wf] to [wf'] is complete from [wf]
  to [wf'] under [partial_if], if [wf] implies [wf'].  This is the
  case of [CSE] and of [Deadcode], where the two predicates are the
  same, and of [Debugvar]. *)

Definition partial_if_complete_statement : Prop :=
  forall (A: Type) (wf wf': A -> Prop) (flag: unit -> bool) (f: A -> res A),
  complete wf f wf' ->
  (forall a, wf a -> wf' a) ->
  complete wf (partial_if flag f) wf'.

(** The implication that [partial_if_complete_statement] asks for
  [Debugvar]: the predicate of the input of [Debugvar] implies the
  predicate of its output, which is the predicate of the input of
  [Stacking].  The two predicates differ in the bound on the size of
  the code, which the first one states for the code after the
  insertions of [Debugvar], and in the bound on the analysis of
  [Debugvar], which the second one leaves out. *)

Definition wf_program_implies_expanded_statement : Prop :=
  forall p: Linear.program,
  CleanupLabelscomplete.wf_program p ->
  CleanupLabelscomplete.wf_program_expanded p.

(** * Composition of the statements of the passes *)

(** Each statement of this section has the form: the statements of
  the passes of a part imply the completeness of that part.  The
  premise of a pass is written in full, as [complete], [preserves] or
  [accepts] of the function of the pass between the predicate of its
  input and the predicate of its output, with no hypothesis on a
  function that is declared without a definition.  A comment beside a
  premise names the constant [transf_program_complete] of the file of
  the pass when the premise is the definition of that constant: a
  proof of the constant is then a proof of the premise. *)

(** The statements of the six passes from CompCert C to RTL imply
  [transf_c_program_to_rtl_complete]. *)

Definition transf_c_program_to_rtl_compose_statement : Prop :=
     complete SimplExprcomplete.wf_program SimplExpr.transl_program
              SimplLocalscomplete.wf_program
       (**r [SimplExprcomplete.transf_program_complete] *)
  -> complete SimplLocalscomplete.wf_program SimplLocals.transf_program
              Cshmgencomplete.wf_program
       (**r [SimplLocalscomplete.transf_program_complete] *)
  -> complete Cshmgencomplete.wf_program Cshmgen.transl_program
              Cminorgencomplete.wf_program
       (**r [Cshmgencomplete.transf_program_complete] *)
  -> complete Cminorgencomplete.wf_program Cminorgen.transl_program
              Selectioncomplete.wf_program
       (**r [Cminorgencomplete.transf_program_complete] *)
  -> complete Selectioncomplete.wf_program Selection.sel_program
              RTLgencomplete.wf_program
       (**r [Selectioncomplete.transf_program_complete] *)
  -> complete RTLgencomplete.wf_program RTLgen.transl_program
              Tailcallcomplete.wf_program
       (**r [RTLgencomplete.transf_program_complete] *)
  -> transf_c_program_to_rtl_complete.

(** The statements of the seven passes over RTL imply
  [transf_rtl_program_optim_complete].  The premise of [Renumber]
  serves its two applications. *)

Definition transf_rtl_program_optim_compose_statement : Prop :=
     preserves Tailcallcomplete.wf_program Tailcall.transf_program
               Tailcallcomplete.wf_program
       (**r [Tailcallcomplete.transf_program_complete] *)
  -> complete Tailcallcomplete.wf_program Inlining.transf_program
              Tailcallcomplete.wf_program
  -> preserves Tailcallcomplete.wf_program Renumber.transf_program
               Tailcallcomplete.wf_program
       (**r [Renumbercomplete.transf_program_complete] *)
  -> preserves Tailcallcomplete.wf_program Constprop.transf_program
               Tailcallcomplete.wf_program
       (**r [Constpropcomplete.transf_program_complete] *)
  -> complete Tailcallcomplete.wf_program CSE.transf_program
              Tailcallcomplete.wf_program
  -> complete Tailcallcomplete.wf_program Deadcode.transf_program
              Tailcallcomplete.wf_program
  -> complete Tailcallcomplete.wf_program Unusedglob.transform_program
              Tailcallcomplete.wf_program
       (**r [Unusedglobcomplete.transf_program_complete] *)
  -> transf_rtl_program_optim_complete.

(** The statements of the seven passes from RTL to Asm imply
  [transf_rtl_program_to_asm_complete]. *)

Definition transf_rtl_program_to_asm_compose_statement : Prop :=
     complete Tailcallcomplete.wf_program Allocation.transf_program
              Tunnelingcomplete.wf_program
       (**r not proved: [Allocationcomplete.transf_program_complete]
            adds the limits of the back end to the predicate of the input *)
  -> preserves Tunnelingcomplete.wf_program Tunneling.tunnel_program
               Tunnelingcomplete.wf_program
       (**r [Tunnelingcomplete.transf_program_complete] *)
  -> complete Tunnelingcomplete.wf_program Linearize.transf_program
              CleanupLabelscomplete.wf_program
  -> preserves CleanupLabelscomplete.wf_program CleanupLabels.transf_program
               CleanupLabelscomplete.wf_program
       (**r [CleanupLabelscomplete.transf_program_complete] *)
  -> complete CleanupLabelscomplete.wf_program Debugvar.transf_program
              CleanupLabelscomplete.wf_program_expanded
       (**r [Debugvarcomplete.transf_program_complete] *)
  -> complete CleanupLabelscomplete.wf_program_expanded Stacking.transf_program
              Asmgencomplete.wf_program
       (**r [Stackingcomplete.transf_program_complete] *)
  -> accepts Asmgencomplete.wf_program Asmgen.transf_program
       (**r [Asmgencomplete.transf_program_complete] *)
  -> transf_rtl_program_to_asm_complete.

(** The statements of the twenty passes of the compiler imply
  [transf_c_program_complete]. *)

Definition transf_c_program_compose_statement : Prop :=
     complete SimplExprcomplete.wf_program SimplExpr.transl_program
              SimplLocalscomplete.wf_program
       (**r [SimplExprcomplete.transf_program_complete] *)
  -> complete SimplLocalscomplete.wf_program SimplLocals.transf_program
              Cshmgencomplete.wf_program
       (**r [SimplLocalscomplete.transf_program_complete] *)
  -> complete Cshmgencomplete.wf_program Cshmgen.transl_program
              Cminorgencomplete.wf_program
       (**r [Cshmgencomplete.transf_program_complete] *)
  -> complete Cminorgencomplete.wf_program Cminorgen.transl_program
              Selectioncomplete.wf_program
       (**r [Cminorgencomplete.transf_program_complete] *)
  -> complete Selectioncomplete.wf_program Selection.sel_program
              RTLgencomplete.wf_program
       (**r [Selectioncomplete.transf_program_complete] *)
  -> complete RTLgencomplete.wf_program RTLgen.transl_program
              Tailcallcomplete.wf_program
       (**r [RTLgencomplete.transf_program_complete] *)
  -> preserves Tailcallcomplete.wf_program Tailcall.transf_program
               Tailcallcomplete.wf_program
       (**r [Tailcallcomplete.transf_program_complete] *)
  -> complete Tailcallcomplete.wf_program Inlining.transf_program
              Tailcallcomplete.wf_program
  -> preserves Tailcallcomplete.wf_program Renumber.transf_program
               Tailcallcomplete.wf_program
       (**r [Renumbercomplete.transf_program_complete] *)
  -> preserves Tailcallcomplete.wf_program Constprop.transf_program
               Tailcallcomplete.wf_program
       (**r [Constpropcomplete.transf_program_complete] *)
  -> complete Tailcallcomplete.wf_program CSE.transf_program
              Tailcallcomplete.wf_program
  -> complete Tailcallcomplete.wf_program Deadcode.transf_program
              Tailcallcomplete.wf_program
  -> complete Tailcallcomplete.wf_program Unusedglob.transform_program
              Tailcallcomplete.wf_program
       (**r [Unusedglobcomplete.transf_program_complete] *)
  -> complete Tailcallcomplete.wf_program Allocation.transf_program
              Tunnelingcomplete.wf_program
       (**r not proved: [Allocationcomplete.transf_program_complete]
            adds the limits of the back end to the predicate of the input *)
  -> preserves Tunnelingcomplete.wf_program Tunneling.tunnel_program
               Tunnelingcomplete.wf_program
       (**r [Tunnelingcomplete.transf_program_complete] *)
  -> complete Tunnelingcomplete.wf_program Linearize.transf_program
              CleanupLabelscomplete.wf_program
  -> preserves CleanupLabelscomplete.wf_program CleanupLabels.transf_program
               CleanupLabelscomplete.wf_program
       (**r [CleanupLabelscomplete.transf_program_complete] *)
  -> complete CleanupLabelscomplete.wf_program Debugvar.transf_program
              CleanupLabelscomplete.wf_program_expanded
       (**r [Debugvarcomplete.transf_program_complete] *)
  -> complete CleanupLabelscomplete.wf_program_expanded Stacking.transf_program
              Asmgencomplete.wf_program
       (**r [Stackingcomplete.transf_program_complete] *)
  -> accepts Asmgencomplete.wf_program Asmgen.transf_program
       (**r [Asmgencomplete.transf_program_complete] *)
  -> transf_c_program_complete.

(** * The statements of this file, as one proposition *)

(** The conjunction of the statements on the driver, on its
  combinators and on the composition of the statements of the
  passes. *)

Definition composition_statements : Prop :=
     transf_rtl_program_eq_statement
  /\ transf_c_program_eq_statement
  /\ total_if_preserves_statement
  /\ partial_if_complete_statement
  /\ wf_program_implies_expanded_statement
  /\ transf_c_program_to_rtl_compose_statement
  /\ transf_rtl_program_optim_compose_statement
  /\ transf_rtl_program_to_asm_compose_statement
  /\ transf_c_program_compose_statement.

(** * The passes from LTL to Asm *)

(** The passes from LTL to Asm, from [Tunneling] to [Asmgen], as
  [transf_rtl_program_to_asm] applies them after [Allocation]:
  [Debugvar] under [partial_if].  The statement
  [transf_ltl_program_to_asm_complete] is about this function. *)

Definition transf_ltl_program_to_asm (p: LTL.program) : res Asm.program :=
   OK p
   @@ Tunneling.tunnel_program
  @@@ Linearize.transf_program
   @@ CleanupLabels.transf_program
  @@@ partial_if Compopts.debug Debugvar.transf_program
  @@@ Stacking.transf_program
  @@@ Asmgen.transf_program.

(** The passes from LTL to Asm succeed on every well-formed LTL
  program. *)

Definition transf_ltl_program_to_asm_complete : Prop :=
  accepts Tunnelingcomplete.wf_program transf_ltl_program_to_asm.

(** [transf_rtl_program_to_asm] is [Allocation] followed by the passes
  from LTL to Asm. *)

Definition transf_rtl_program_to_asm_eq_statement : Prop :=
  forall p: RTL.program,
  transf_rtl_program_to_asm p
  = Allocation.transf_program p @@@ transf_ltl_program_to_asm.

(** * The passes from CompCert C to the RTL that enters register allocation *)

(** The passes from CompCert C to RTL followed by the passes over RTL:
  the thirteen passes from [SimplExpr] to [Unusedglob].  The output is
  the RTL program to which [Allocation] is applied.  The statement
  [transf_c_program_to_rtl_optim_complete] is about this function. *)

Definition transf_c_program_to_rtl_optim
    (p: Csyntax.program) : res RTL.program :=
  transf_c_program_to_rtl p @@@ transf_rtl_program_optim.

(** The thirteen passes succeed on every well-formed CompCert C
  program and produce a well-formed RTL program. *)

Definition transf_c_program_to_rtl_optim_complete : Prop :=
  complete SimplExprcomplete.wf_program transf_c_program_to_rtl_optim
           Tailcallcomplete.wf_program.

(** [Compiler.transf_c_program] is the thirteen passes followed by the
  passes from RTL to Asm.  This is the equation that
  [transf_c_program_eq_statement] and [transf_rtl_program_eq_statement]
  give together. *)

Definition transf_c_program_optim_eq_statement : Prop :=
  forall p: Csyntax.program,
  Compiler.transf_c_program p
  = transf_c_program_to_rtl_optim p @@@ transf_rtl_program_to_asm.

(** * The limits of the back end *)

(** [RTLlimits.wf_limits] states the limits of the back end as a
  predicate on RTL programs, beside [Tailcallcomplete.wf_program]:
  the size of every function is within a budget, and no signature has
  an argument of type [Xany32].  The passes that follow register
  allocation need these limits.  This section states them on CompCert
  C programs, and it states the completeness of the compiler on the
  programs that are well formed and within the limits. *)

Require RTLlimits RTLlimitscomplete.

(** The clause of CompCert C on the limits: the RTL program that the
  passes from CompCert C to RTL return for [p] is within the limits
  for the budget [RTLsize.size_budget].  On a well-formed program
  these passes succeed, as [transf_c_program_to_rtl_complete] says,
  and the clause is about the RTL program that they return. *)

Definition wf_rtl_limits (p: Csyntax.program) : Prop :=
  forall rp: RTL.program,
  transf_c_program_to_rtl p = OK rp ->
  RTLlimits.wf_limits RTLsize.size_budget rp.

(** The predicate of CompCert C joined with the limits: the program is
  well formed and it satisfies the clause on the limits. *)

Definition wf_program_limits (p: Csyntax.program) : Prop :=
  SimplExprcomplete.wf_program p /\ wf_rtl_limits p.

(** The compiler succeeds on every CompCert C program that is well
  formed and within the limits. *)

Definition transf_c_program_limits_complete : Prop :=
  accepts wf_program_limits Compiler.transf_c_program.

(** Three statements imply [transf_c_program_limits_complete].  The
  first two say that the passes over RTL keep the limits: the six
  passes other than [Inlining] for every budget, and [Inlining] for
  the budgets from [RTLsize.size_budget] on.  The third one is the
  completeness of [Allocation] on the RTL programs that are well
  formed and within the limits for the budget [RTLsize.size_budget].
  The completeness statements of the nineteen other passes are no
  premises: [Compilercomplete_limits] proves this statement with the
  theorems that prove them. *)

Definition transf_c_program_limits_compose_statement : Prop :=
     RTLlimitscomplete.rtl_passes_keep_limits
  -> RTLlimitscomplete.inlining_keeps_limits
  -> complete (fun p => Tailcallcomplete.wf_program p
                        /\ RTLlimits.wf_limits RTLsize.size_budget p)
              Allocation.transf_program
              Tunnelingcomplete.wf_program
  -> transf_c_program_limits_complete.
