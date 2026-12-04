(** Register allocation without an external allocator, for x86 in
  64-bit mode: every pseudo-register is kept in a stack slot. *)

Require Import Coqlib Maps.
Require Import AST Op Registers RTL RTLtyping Locations Conventions Machregs LTL.

(** This file defines [transf_function], which translates an RTL
  function to an LTL function without calling the external allocator
  [Allocation.regalloc].  Every pseudo-register of the function has a
  stack slot of its own, of type [Tany64].  The block of an
  instruction loads the pseudo-registers that the instruction reads
  from their slots into machine registers, executes the instruction on
  these machine registers, and stores its result into the slot of the
  pseudo-register that the instruction defines.  At the entry of every
  block, the value of a pseudo-register is therefore in its slot, and
  no machine register holds a value that the block needs.

  [Allocation.transf_function] uses the result when it cannot use the
  answer of the external allocator, and validates it against the
  equations "the pseudo-register is in its slot", which
  [transf_function] returns with the LTL function. *)

(** * The stack slot of a pseudo-register *)

(** The pseudo-registers that an instruction defines and reads. *)

Definition regs_of_instr (i: RTL.instruction) : list reg :=
  match instr_defs i with
  | Some r => r :: instr_uses i
  | None => instr_uses i
  end.

(** The parameters of a function and the pseudo-registers of its
  instructions.  A pseudo-register can occur several times. *)

Definition regs_of_function (f: RTL.function) : list reg :=
  PTree.fold (fun l pc i => regs_of_instr i ++ l) f.(RTL.fn_code) f.(RTL.fn_params).

(** The pseudo-registers of a list are numbered from 0, in the order
  of their first occurrence.  The numbers are consecutive, so that the
  slots take a space proportional to the number of pseudo-registers
  of the function, whatever their names. *)

Definition number_reg (acc: PTree.t Z * Z) (r: reg) : PTree.t Z * Z :=
  match (fst acc)!r with
  | Some _ => acc
  | None => (PTree.set r (snd acc) (fst acc), snd acc + 1)
  end.

Definition number_regs (l: list reg) : PTree.t Z :=
  fst (fold_left number_reg l (PTree.empty Z, 0)).

(** The slot of the pseudo-register of number [n] is the local slot of
  type [Tany64] at offset [2 * n]: a slot of this type takes two
  words, and it holds a value of any type. *)

Definition slot_ofs (nb: PTree.t Z) (r: reg) : Z :=
  match nb!r with Some n => 2 * n | None => 0 end.

(** The pseudo-registers that have a number, each with its slot. *)

Definition slots (nb: PTree.t Z) : list (reg * loc) :=
  map (fun rn => (fst rn, S Local (2 * snd rn) Tany64)) (PTree.elements nb).

(** * Machine registers *)

(** The machine registers into which a block loads the
  pseudo-registers that its instruction reads.  They are caller-save
  in the two calling conventions of the target, except [X6] and [X7],
  which are callee-save under Win64. *)

Definition int_scratch : list mreg :=
  AX :: CX :: DX :: R8 :: R9 :: R10 :: R11 :: nil.

Definition float_scratch : list mreg :=
  X0 :: X1 :: X2 :: X3 :: X4 :: X5 :: X6 :: X7 :: nil.

(** A value of type [Tfloat] or [Tsingle] goes into a floating-point
  register, a value of another type into an integer register. *)

Definition is_float_type (ty: typ) : bool :=
  match ty with Tfloat | Tsingle => true | _ => false end.

Definition first_of_class (ty: typ) (ints floats: list mreg) : mreg :=
  if is_float_type ty then hd X0 floats else hd AX ints.

(** The machine registers of a list of constraints. *)

Definition somes (l: list (option mreg)) : list mreg :=
  fold_right (fun o k => match o with Some m => m :: k | None => k end) nil l.

(** The registers of [l] that are not in [excl]. *)

Definition remove_regs (excl: list mreg) (l: list mreg) : list mreg :=
  filter (fun m => if In_dec mreg_eq m excl then false else true) l.

(** [assign tys cs ints floats] gives a machine register to each
  position of the list of types [tys].  The position takes the
  register that the list of constraints [cs] fixes for it, if any,
  and otherwise the first register of [ints] or of [floats],
  according to its type, that no earlier position took.  The result
  is [None] at a position for which no register is left. *)

Fixpoint assign (tys: list typ) (cs: list (option mreg)) (ints floats: list mreg)
                {struct tys} : list (option mreg) :=
  match tys with
  | nil => nil
  | ty :: tys' =>
      match cs with
      | Some m :: cs' => Some m :: assign tys' cs' ints floats
      | _ =>
          if is_float_type ty
          then hd_error floats :: assign tys' (tl cs) ints (tl floats)
          else hd_error ints :: assign tys' (tl cs) (tl ints) floats
      end
  end.

(** The same with the registers of [int_scratch] and [float_scratch]
  that are not in [excl]. *)

Definition scratch_regs (tys: list typ) (cs: list (option mreg)) (excl: list mreg)
                        : list (option mreg) :=
  assign tys cs (remove_regs excl int_scratch) (remove_regs excl float_scratch).

Definition regs_of (ml: list (option mreg)) : list mreg :=
  map (fun o => match o with Some m => m | None => AX end) ml.

(** The registers through which a block moves a value between two
  stack slots.  [R10] and [X15] receive an argument of a call that is
  passed on the stack, and [R10] the argument of a jump table; [R11]
  holds the address of the function of an indirect call.  A parameter
  that is passed on the stack is read into [AX], which the access to
  the frame of the caller destroys, or into [X15].  None of these
  registers passes an argument in either calling convention. *)

Definition tmp_of (ty: typ) : mreg :=
  if is_float_type ty then X15 else R10.

Definition param_tmp (ty: typ) : mreg :=
  if is_float_type ty then X15 else AX.

Definition callee_tmp : mreg := R11.

(** * The block of an instruction *)

Section BLOCKS.

Variable env: regenv.              (**r the types of the pseudo-registers *)
Variable nb: PTree.t Z.            (**r their numbers *)

Definition slot_of (r: reg) : loc := S Local (slot_ofs nb r) Tany64.

(** [reload r m] loads the pseudo-register [r] from its slot into the
  machine register [m]; [spill m r] stores [m] into the slot of [r]. *)

Definition reload (r: reg) (m: mreg) : instruction :=
  Lgetstack Local (slot_ofs nb r) Tany64 m.

Definition spill (m: mreg) (r: reg) : instruction :=
  Lsetstack m Local (slot_ofs nb r) Tany64.

Fixpoint reloads (rl: list reg) (ml: list (option mreg)) {struct rl} : list instruction :=
  match rl, ml with
  | r :: rl', Some m :: ml' => reload r m :: reloads rl' ml'
  | r :: rl', None :: ml' => reloads rl' ml'
  | _, _ => nil
  end.

(** The arguments of a call go into the locations of the calling
  convention, an argument that is passed on the stack through
  [tmp_of]. *)

Fixpoint arg_moves (args: list reg) (locs: list (rpair loc)) {struct args} : list instruction :=
  match args, locs with
  | a :: args', One (R m) :: locs' =>
      reload a m :: arg_moves args' locs'
  | a :: args', One (S sl ofs ty) :: locs' =>
      reload a (tmp_of ty) :: Lsetstack (tmp_of ty) sl ofs ty :: arg_moves args' locs'
  | _, _ => nil
  end.

Definition callee_of (ros: reg + ident) : list instruction * (mreg + ident) :=
  match ros with
  | inl r => (reload r callee_tmp :: nil, inl callee_tmp)
  | inr id => (nil, inr id)
  end.

Definition result_reg (sg: signature) : mreg :=
  match loc_result sg with One m => m | Twolong m _ => m end.

(** The arguments of a builtin.  [subst_leaves a ml] replaces the
  pseudo-registers of the argument [a], from left to right, by the
  machine registers of the list [ml]; a pseudo-register whose
  position holds [None], or for which the list is exhausted, is
  replaced by its slot.  The second component of the result is the
  rest of the list. *)

Fixpoint subst_leaves (a: builtin_arg reg) (ml: list (option mreg))
                      {struct a} : builtin_arg loc * list (option mreg) :=
  match a with
  | BA r =>
      match ml with
      | Some m :: ml' => (BA (R m), ml')
      | None :: ml' => (BA (slot_of r), ml')
      | nil => (BA (slot_of r), nil)
      end
  | BA_int n => (BA_int n, ml)
  | BA_long n => (BA_long n, ml)
  | BA_float n => (BA_float n, ml)
  | BA_single n => (BA_single n, ml)
  | BA_loadstack chunk ofs => (BA_loadstack chunk ofs, ml)
  | BA_addrstack ofs => (BA_addrstack ofs, ml)
  | BA_loadglobal chunk id ofs => (BA_loadglobal chunk id ofs, ml)
  | BA_addrglobal id ofs => (BA_addrglobal id ofs, ml)
  | BA_splitlong hi lo =>
      let (hi', ml1) := subst_leaves hi ml in
      let (lo', ml2) := subst_leaves lo ml1 in
      (BA_splitlong hi' lo', ml2)
  | BA_addptr a1 a2 =>
      let (a1', ml1) := subst_leaves a1 ml in
      let (a2', ml2) := subst_leaves a2 ml1 in
      (BA_addptr a1' a2', ml2)
  end.

Fixpoint subst_leaves_list (al: list (builtin_arg reg)) (ml: list (option mreg))
                           {struct al} : list (builtin_arg loc) :=
  match al with
  | nil => nil
  | a :: al' =>
      let (a', ml') := subst_leaves a ml in a' :: subst_leaves_list al' ml'
  end.

(** The pseudo-registers of the arguments of an annotation or of a
  debug builtin all stay in their slots: such a builtin takes its
  arguments in any location. *)

Definition keeps_slots (ef: external_function) : bool :=
  match ef with
  | EF_annot _ _ _ | EF_debug _ _ _ => true
  | _ => false
  end.

(** The pseudo-registers of the arguments of another builtin are
  loaded into machine registers: the register that
  [mregs_for_builtin] fixes for the position, or a register that the
  builtin neither fixes nor destroys.  A pseudo-register for which no
  such register is left stays in its slot.  The result goes into the
  register that [mregs_for_builtin] fixes, or into the first register
  of [int_scratch] or of [float_scratch], according to its type, that
  the builtin neither fixes nor destroys and that holds no argument.
  If no such register is left, the result goes into [AX] or [X0],
  which can then hold an argument. *)

Definition transf_builtin (ef: external_function) (args: list (builtin_arg reg))
                          (res: builtin_res reg) (s: node) : bblock :=
  let (cargs, cres) := mregs_for_builtin ef in
  let excl := somes cargs ++ somes cres ++ destroyed_by_builtin ef in
  let leaves := params_of_builtin_args args in
  let ml := if keeps_slots ef then nil
            else scratch_regs (map env leaves) cargs excl in
  let args' := subst_leaves_list args ml in
  match res with
  | BR r =>
      let m := match cres with
               | Some m :: _ => m
               | _ => first_of_class (env r)
                        (remove_regs (somes ml ++ excl) int_scratch)
                        (remove_regs (somes ml ++ excl) float_scratch)
               end in
      reloads leaves ml ++ Lbuiltin ef args' (BR m) :: spill m r :: Lbranch s :: nil
  | _ =>
      reloads leaves ml ++ Lbuiltin ef args' BR_none :: Lbranch s :: nil
  end.

(** The block of an instruction.  [fsig] is the signature of the
  function.  The registers of an operation are those that
  [mregs_for_operation] fixes and, for the other positions, the
  registers of [int_scratch] and [float_scratch] in their order; the
  result of a two-address operation is in the register of its first
  argument. *)

Definition transf_instr (fsig: signature) (i: RTL.instruction) : bblock :=
  match i with
  | Inop s =>
      Lbranch s :: nil
  | Iop Omove (a :: nil) res s =>
      let m := first_of_class (env a) int_scratch float_scratch in
      reload a m :: spill m res :: Lbranch s :: nil
  | Iop op args res s =>
      let (cargs, cres) := mregs_for_operation op in
      let excl := somes cargs ++ somes (cres :: nil) in
      let ml := scratch_regs (map env args) cargs excl in
      let mres :=
        match cres with
        | Some m => m
        | None =>
            if two_address_op op then hd AX (regs_of ml)
            else first_of_class (env res) (remove_regs excl int_scratch)
                                          (remove_regs excl float_scratch)
        end in
      reloads args ml ++ Lop op (regs_of ml) mres :: spill mres res :: Lbranch s :: nil
  | Iload chunk addr args dst s =>
      let ml := scratch_regs (map env args) nil nil in
      let mdst := first_of_class (env dst) int_scratch float_scratch in
      reloads args ml ++ Lload chunk addr (regs_of ml) mdst :: spill mdst dst :: Lbranch s :: nil
  | Istore chunk addr args src s =>
      let ml := scratch_regs (map env (src :: args)) nil nil in
      reloads (src :: args) ml
      ++ Lstore chunk addr (regs_of (tl ml)) (hd AX (regs_of ml)) :: Lbranch s :: nil
  | Icall sg ros args res s =>
      let (c, ros') := callee_of ros in
      arg_moves args (loc_arguments sg) ++ c
      ++ Lcall sg ros' :: spill (result_reg sg) res :: Lbranch s :: nil
  | Itailcall sg ros args =>
      let (c, ros') := callee_of ros in
      arg_moves args (loc_arguments sg) ++ c ++ Ltailcall sg ros' :: nil
  | Ibuiltin ef args res s =>
      transf_builtin ef args res s
  | Icond cond args s1 s2 =>
      let ml := scratch_regs (map env args) nil nil in
      reloads args ml ++ Lcond cond (regs_of ml) s1 s2 :: nil
  | Ijumptable arg tbl =>
      reload arg (tmp_of Tint) :: Ljumptable (tmp_of Tint) tbl :: nil
  | Ireturn None =>
      Lreturn :: nil
  | Ireturn (Some r) =>
      reload r (result_reg fsig) :: Lreturn :: nil
  end.

(** The moves of the entry block: every parameter goes from its
  location in the calling convention into its slot. *)

Fixpoint param_moves (params: list reg) (locs: list (rpair loc)) {struct params} : list instruction :=
  match params, locs with
  | p :: params', One (R m) :: locs' =>
      spill m p :: param_moves params' locs'
  | p :: params', One (S sl ofs ty) :: locs' =>
      Lgetstack sl ofs ty (param_tmp ty) :: spill (param_tmp ty) p :: param_moves params' locs'
  | _, _ => nil
  end.

End BLOCKS.

(** * The function *)

(** The LTL function has the block of every instruction of [f] at the
  node of this instruction, and an entry block at a node above the
  nodes of [f].  The second component of the result gives the slot of
  every pseudo-register of [f]. *)

Definition transf_function (f: RTL.function) (env: regenv) : LTL.function * list (reg * loc) :=
  let nb := number_regs (regs_of_function f) in
  let entry := Pos.succ (max_pc_function f) in
  (LTL.mkfunction
     f.(RTL.fn_sig)
     f.(RTL.fn_stacksize)
     (PTree.set entry
        (param_moves nb f.(RTL.fn_params) (loc_parameters f.(RTL.fn_sig))
         ++ Lbranch f.(RTL.fn_entrypoint) :: nil)
        (PTree.map1 (transf_instr env nb f.(RTL.fn_sig)) f.(RTL.fn_code)))
     entry,
   slots nb).
