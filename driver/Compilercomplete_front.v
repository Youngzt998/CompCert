(** Completeness of the compiler: the passes from CompCert C to RTL. *)

Require Compilercomplete Compilercomplete_compose.
Require SimplExprcompleteproof SimplLocalscompleteproof Cshmgencompleteproof.
Require Cminorgencompleteproof Selectioncompleteproof RTLgencompleteproof.

(** The passes from CompCert C to RTL succeed on every well-formed
  CompCert C program and produce a well-formed RTL program: the
  composition of the completeness theorems of the six passes. *)

Theorem transf_c_program_to_rtl_complete_holds:
  Compilercomplete.transf_c_program_to_rtl_complete.
Proof.
  exact (Compilercomplete_compose.transf_c_program_to_rtl_compose
           SimplExprcompleteproof.transf_program_complete_holds
           SimplLocalscompleteproof.transf_program_complete_holds
           Cshmgencompleteproof.transf_program_complete_holds
           Cminorgencompleteproof.transf_program_complete_holds
           Selectioncompleteproof.transf_program_complete_holds
           RTLgencompleteproof.transf_program_complete_holds).
Qed.
