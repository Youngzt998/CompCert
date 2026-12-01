(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the GNU Lesser General Public License as        *)
(*  published by the Free Software Foundation, either version 2.1 of   *)
(*  the License, or  (at your option) any later version.               *)
(*  This file is also distributed under the terms of the               *)
(*  INRIA Non-Commercial License Agreement.                            *)
(*                                                                     *)
(* *********************************************************************)

(* Evaluation and recognition of compile-time constants *)

open C
open Cutil
open Machine

(* Extra arith on int64 *)

(* Unsigned comparison: do signed comparison after shifting range *)

let int64_unsigned_compare x y =
  Int64.compare (Int64.add x Int64.min_int) (Int64.add y Int64.min_int)

(* Unsigned division and modulus: synthesized from signed division
   as described in "Hacker's Delight", section 9.3. *)

let int64_unsigned_div n d =
  if d < 0L then
    if int64_unsigned_compare n d < 0 then 0L else 1L
  else begin
    let q = Int64.shift_left (Int64.div (Int64.shift_right_logical n 1) d) 1 in
    let r = Int64.sub n (Int64.mul q d) in
    if int64_unsigned_compare r d >= 0 then Int64.succ q else q
  end

let int64_unsigned_mod n d =
  if d < 0L then
    if int64_unsigned_compare n d < 0 then n else Int64.sub n d
  else begin
    let q = Int64.shift_left (Int64.div (Int64.shift_right_logical n 1) d) 1 in
    let r = Int64.sub n (Int64.mul q d) in
    if int64_unsigned_compare r d >= 0 then Int64.sub r d else r
  end

exception Notconst

(* Reduce n to the range of representable integers of the given kind *)

let normalize_int n ik =
  if ik = IBool then
    if n = 0L then 0L else 1L
  else begin
    let bitsize = sizeof_ikind ik * 8
    and signed = is_signed_ikind ik in
    if bitsize >= 64 then n else begin
      let a = 64 - bitsize in
      let p = Int64.shift_left n a in
      if signed
      then Int64.shift_right p a
      else Int64.shift_right_logical p a
    end
  end

(* Reduce n to the range of representable floats of the given kind *)

type value =
  | I of int64
  | S of string
  | WS of int64 list * ikind

let boolean_value v =
  match v with
  | I n -> n <> 0L
  | S _ | WS _ -> true

let constant = function
  | CInt(v, ik, _) -> I (normalize_int v ik)
  | CFloat(v, fk) -> raise Notconst
  | CStr s -> S s
  | CWStr(s, ik) -> WS(s, ik)
  | CEnum(id, v) -> I v

let is_signed env ty =
  match unroll env ty with
  | TInt(ik, _) -> is_signed_ikind ik
  | TEnum(_, _) -> is_signed_ikind enum_ikind
  | _ -> false

let int_bit_size env ty =
  let byte_size =
    match unroll env ty with
    | TInt(ik, _) -> sizeof_ikind ik
    | TEnum(_, _) -> sizeof_ikind enum_ikind
    | _ -> 0 in
  Int64.of_int (byte_size * 8)

let cast env ty_to v =
  match unroll env ty_to, v with
  | TInt(IBool, _), _ ->
      if boolean_value v then I 1L else I 0L
  | TInt(ik, _), I n ->
      I(normalize_int n ik)
  | TInt(ik, _), (S _ | WS _) ->
      if sizeof_ikind ik >= !config.sizeof_ptr
      then v
      else raise Notconst
  | TPtr(ty, _), I n ->
      I (normalize_int n (ptr_t_ikind ()))
  | (TArray(ty, _, _) | TPtr (ty, _)), (S _ | WS _) ->
      v
  | TEnum(_, _), I n ->
      I (normalize_int n enum_ikind)
  | _, _ ->
      raise Notconst

(* Conversion of a floating constant to an integer type.
   Reference: ISO C99 sections 6.3.1.2 and 6.3.1.4.

   [float_cst_value f fk] is the value of the floating constant [f] of
   kind [fk], as a double-precision number.  It is the value that the
   conversion to CompCert C gives to the constant: the nearest
   single-precision number for [FFloat], the nearest double-precision
   number for [FDouble] and for [FLongDouble]. *)

let float_cst_value f fk =
  let module Z = Camlcoq.Z in
  (* The integer written with the digits [s] in the given base *)
  let z_of_digits base s =
    let digit c =
      match c with
      | '0'..'9' -> Char.code c - Char.code '0'
      | 'a'..'f' -> Char.code c - Char.code 'a' + 10
      | 'A'..'F' -> Char.code c - Char.code 'A' + 10
      | _ -> raise Notconst in
    let n = ref Z.zero in
    String.iter
      (fun c -> n := Z.add (Z.mul (Z.of_uint base) !n) (Z.of_uint (digit c)))
      s;
    !n in
  (* [f] denotes its mantissa multiplied by 10, or by 2 if [f] is
     hexadecimal, to the power of its exponent.  The digits of the
     fractional part are taken as digits of the mantissa. *)
  let mant = z_of_digits (if f.hex then 16 else 10) (f.intPart ^ f.fracPart) in
  let exp =
    let len = String.length f.exp in
    if len > 0 && f.exp.[0] = '-' then
      Z.neg (z_of_digits 10 (String.sub f.exp 1 (len - 1)))
    else if len > 0 && f.exp.[0] = '+' then
      z_of_digits 10 (String.sub f.exp 1 (len - 1))
    else
      z_of_digits 10 f.exp in
  let exp =
    Z.sub exp
          (Z.of_uint ((if f.hex then 4 else 1) * String.length f.fracPart)) in
  let base = Camlcoq.P.of_int (if f.hex then 2 else 10) in
  match mant, fk with
  | Z.Z0, (FFloat | FDouble | FLongDouble) ->
      Floats.Float.zero
  | Z.Zpos m, FFloat ->
      Floats.Float.of_single (Floats.Float32.from_parsed base m exp)
  | Z.Zpos m, (FDouble | FLongDouble) ->
      Floats.Float.from_parsed base m exp
  | _, _ ->
      raise Notconst

(* [int_of_float_cst f fk ik] is the value of the floating constant [f]
   of kind [fk] converted to the integer type of kind [ik].  The
   conversion to [_Bool] is 0 if the value is zero and 1 otherwise.  The
   conversion to another integer type discards the fractional part.
   There is no constant if the value of [f] is infinite, or if its
   integral part is out of the range of the integer type. *)

let int_of_float_cst f fk ik =
  let v = float_cst_value f fk in
  if ik = IBool then begin
    match v with
    | Binary.B754_zero _ -> 0L
    | Binary.B754_finite _ -> 1L
    | Binary.B754_infinity _ | Binary.B754_nan _ -> raise Notconst
  end else begin
    let integral_part =
      if is_signed_ikind ik
      then Floats.Float.to_long v
      else Floats.Float.to_longu v in
    match integral_part with
    | Some n ->
        let n = Camlcoq.camlint64_of_coqint n in
        if normalize_int n ik = n then n else raise Notconst
    | None ->
        raise Notconst
  end

(* The floating constant [f] of kind [fk] converted to the type [ty_to],
   if [ty_to] is an integer type *)

let cast_float_cst env ty_to f fk =
  match unroll env ty_to with
  | TInt(ik, _) -> I (int_of_float_cst f fk ik)
  | TEnum(_, _) -> I (int_of_float_cst f fk enum_ikind)
  | _ -> raise Notconst

let unop env op tyres ty v =
  let res =
   match op, tyres, v with
   | Ominus, TInt _, I n -> I (Int64.neg n)
   | Oplus, TInt _, I n -> I n
   | Olognot, _, _ -> if boolean_value v then I 0L else I 1L
   | Onot, _, I n -> I (Int64.lognot n)
   | _ -> raise Notconst
  in cast env tyres res

let comparison env direction ptraction tyop v1 v2 =
  (* tyop = type at which the comparison is done.
     v1, v2 have been converted to tyop already. *)
  let b =
    match v1, v2 with
    | I n1, I n2 ->
        if is_signed env tyop
        then direction (compare n1 n2) 0
        else direction (int64_unsigned_compare n1 n2) 0 (* including pointers *)
    | (S _ | WS _), I 0L ->
        begin match ptraction with None -> raise Notconst | Some b -> b end
    | I 0L, (S _ | WS _) ->
        begin match ptraction with None -> raise Notconst | Some b -> b end
    | _, _ ->
        raise Notconst
  in if b then I 1L else I 0L

let binop env op tyop tyres ty1 v1 ty2 v2 =
  (* tyop = type at which the computation is done
     tyres = expected result type
     [&&] and [||] are evaluated by [expr] below. *)
  let v1 = cast env tyop v1
  and v2 = cast env tyop v2 in
  let res =
    match op with
    | Oadd ->
        if is_arith_type env ty1 && is_arith_type env ty2 then begin
          match v1, v2 with
          | I n1, I n2 -> I (Int64.add n1 n2)
          | _, _ -> raise Notconst
        end else
          raise Notconst
    | Osub ->
        if is_arith_type env ty1 && is_arith_type env ty2 then begin
          match v1, v2 with
          | I n1, I n2 -> I (Int64.sub n1 n2)
          | _, _ -> raise Notconst
        end else
          raise Notconst
    | Omul ->
        begin match v1, v2 with
          | I n1, I n2 -> I (Int64.mul n1 n2)
          | _, _ -> raise Notconst
        end
    | Odiv ->
        begin match v1, v2 with
          | I n1, I n2 ->
              if n2 = 0L then raise Notconst else
              if is_signed env tyop then I (Int64.div n1 n2)
              else I (int64_unsigned_div n1 n2)
          | _, _ -> raise Notconst
        end
    | Omod ->
        begin match v1, v2 with
          | I n1, I n2 ->
              if n2 = 0L then raise Notconst else
              if is_signed env tyop then I (Int64.rem n1 n2)
              else I (int64_unsigned_mod n1 n2)
          | _, _ -> raise Notconst
        end
    | Oand ->
        begin match v1, v2 with
          | I n1, I n2 -> I (Int64.logand n1 n2)
          | _, _ -> raise Notconst
        end
    | Oor ->
        begin match v1, v2 with
          | I n1, I n2 -> I (Int64.logor n1 n2)
          | _, _ -> raise Notconst
        end
    | Oxor ->
        begin match v1, v2 with
          | I n1, I n2 -> I (Int64.logxor n1 n2)
          | _, _ -> raise Notconst
        end
    | Oshl ->
        begin match v1, v2 with
          | I n1, I n2 when n2 >= 0L && n2 < int_bit_size env tyop ->
               I (Int64.shift_left n1 (Int64.to_int n2))
          | _, _ -> raise Notconst
        end
    | Oshr ->
        begin match v1, v2 with
          | I n1, I n2 when n2 >= 0L && n2 < int_bit_size env tyop ->
              if is_signed env tyop
              then I (Int64.shift_right n1 (Int64.to_int n2))
              else I (Int64.shift_right_logical n1 (Int64.to_int n2))
          | _, _ -> raise Notconst
        end
    | Oeq ->
        comparison env (=) (Some false) tyop v1 v2
    | One ->
        comparison env (<>) (Some true) tyop v1 v2
    | Olt ->
        comparison env (<) None tyop v1 v2
    | Ogt ->
        comparison env (>) None tyop v1 v2
    | Ole ->
        comparison env (<=) None tyop v1 v2
    | Oge ->
        comparison env (>=) None tyop v1 v2
    | _ -> raise Notconst
  (* force normalization of result, e.g. of double to float *)
  in cast env tyres res

(* The value of an operand of [&&] or [||].  The operand is compared
   with 0 at its own type (C99 6.5.13 and 6.5.14): an integer value is
   not converted.  The address of a string literal is converted to
   [ty], the type of the result, as [binop] converts its operands. *)

let logical_operand env ty v =
  match v with
  | I _ -> v
  | S _ | WS _ -> cast env ty v

(* Operands that are not evaluated.
   Reference: ISO C99 section 6.6, paragraphs 3 and 6, and footnote 100.
   The second operand of [&&] is not evaluated if the first operand is
   zero, the second operand of [||] is not evaluated if the first
   operand is not zero, and one of the second and third operands of
   [?:] is not evaluated (6.5.13, 6.5.14, 6.5.15).  Such an operand need
   not evaluate to a constant: [2 || 1 / 0] is an integer constant
   expression with the value 1.  Paragraph 6 still applies to it.

   [integer_constant_operands env e] is true if the operands of [e] are
   those that paragraph 6 allows in an integer constant expression:
   integer constants, enumeration constants, character constants,
   [sizeof] and [_Alignof] expressions, and floating constants that are
   the immediate operands of casts; and if the casts of [e] convert to
   integer types.  The operators of [e] are not restricted: paragraph 3
   allows in an operand that is not evaluated the operators that a
   constant expression does not evaluate.  Among these, the comma
   operator is the one whose operands can be of the kinds above: the
   others apply to an lvalue or to a function. *)

let rec integer_constant_operands env e =
  match e.edesc with
  | EConst(CInt _ | CEnum _) | ESizeof _ | EAlignof _ ->
      true
  | EConst(CFloat _ | CStr _ | CWStr _) | EVar _ | ECompound _ | ECall _ ->
      false
  | ECast(ty, {edesc = EConst(CFloat _)}) ->
      is_integer_type env ty
  | ECast(ty, e1) ->
      is_integer_type env ty && integer_constant_operands env e1
  | EUnop(_, e1) ->
      integer_constant_operands env e1
  | EBinop(_, e1, e2, _) ->
      integer_constant_operands env e1 && integer_constant_operands env e2
  | EConditional(e1, e2, e3) ->
      integer_constant_operands env e1 && integer_constant_operands env e2
                                       && integer_constant_operands env e3

let rec expr env e =
  match e.edesc with
  | EConst c ->
      constant c
  | ESizeof ty ->
      begin match sizeof env ty with
      | None -> raise Notconst
      | Some n -> I(Int64.of_int n)
      end
  | EAlignof ty ->
      begin match alignof env ty with
      | None -> raise Notconst
      | Some n -> I(Int64.of_int n)
      end
  | EVar _ ->
      raise Notconst
  | EUnop(op, e1) ->
      unop env op e.etyp e1.etyp (expr env e1)
  | EBinop((Ologand | Ologor) as op, e1, e2, ty) ->
      let truth e = boolean_value (logical_operand env ty (expr env e)) in
      let b1 = truth e1 in
      let b =
        if b1 = (op = Ologor) then begin
          (* [e1] determines the result and [e2] is not evaluated.
             [e2] has the operands of an integer constant expression,
             or it has a value: this evaluator gives a value to more
             operands than these, such as a cast to a pointer type. *)
          if not (integer_constant_operands env e2) then ignore (truth e2);
          b1
        end else
          truth e2 in
      cast env e.etyp (if b then I 1L else I 0L)
  | EBinop(op, e1, e2, ty) ->
      binop env op ty e.etyp e1.etyp (expr env e1) e2.etyp (expr env e2)
  | EConditional(e1, e2, e3) ->
      if boolean_value (expr env e1)
      then cast env e.etyp (expr env e2)
      else cast env e.etyp (expr env e3)
  | ECast(ty, {edesc = EConst(CFloat(f, fk))}) ->
      (* A floating constant that is the immediate operand of a cast
         (C99 6.6 paragraph 6) *)
      cast_float_cst env ty f fk
  | ECast(ty, e1) ->
      cast env ty (expr env e1)
  | ECompound _ ->
      raise Notconst
  | ECall _ ->
      raise Notconst

let integer_expr env e =
  try
    match cast env (TInt(ILongLong, [])) (expr env e) with
    | I n -> Some n
    | _   -> None
  with Notconst -> None

let constant_expr env ty e =
  try
    match unroll env ty, cast env ty (expr env e) with
    | TInt(ik, _), I n -> Some(CInt(n, ik, ""))
    | TPtr(_, _), I n -> Some(CInt(n, ptr_t_ikind (), ""))
    | (TArray(_, _, _) | TPtr(_, _)), S s -> Some(CStr s)
    | (TArray(_, _, _) | TPtr(_, _)), WS(s, ik) -> Some(CWStr(s, ik))
    | TEnum(_, _), I n -> Some(CInt(n, enum_ikind, ""))
    | _   -> None
  with Notconst -> None

(* Recognition of constant initializers and constant expressions.
   This is just a check: no evaluation of the constants is done, except
   for the first operand of [&&], [||] and [?:], whose value tells which
   of the other operands is not evaluated.
   Reference: ISO C99 section 6.6 *)

(* The truth value that [expr] gives to the first operand of [e], which
   applies [&&], [||] or [?:]; [None] if [expr] gives it no value *)

let first_operand_truth env e =
  try
    match e.edesc with
    | EBinop((Ologand | Ologor), e1, _, ty) ->
        Some (boolean_value (logical_operand env ty (expr env e1)))
    | EConditional(e1, _, _) ->
        Some (boolean_value (expr env e1))
    | _ ->
        None
  with Notconst -> None

let rec is_constant_init env = function
  | Init_single e -> is_constant_expr env e
  | Init_array il -> List.for_all (is_constant_init env) il
  | Init_struct(id, fil) ->
      List.for_all (fun (f, i) -> is_constant_init env i) fil
  | Init_union(id, f, i) -> is_constant_init env i

and is_constant_expr env e =
  match e.edesc with
  | EConst cst -> true
  | ESizeof ty -> true
  | EAlignof ty -> true
  | EVar id ->
      begin match Env.find_ident env id with
      | Env.II_ident _ -> is_constant_rval_of_lval env e
      | Env.II_enum _ -> true   (* an enum value is a constant *)
      | exception Env.Error _ -> false  (* should not happen *)
      end
  | EUnop(op, e1) ->
      begin match op with
      | Ominus | Oplus | Olognot | Onot -> is_constant_expr env e1
      | Oderef | Odot _ | Oarrow _ -> is_constant_rval_of_lval env e
      | Oaddrof -> is_constant_lval env e1
      | Opreincr | Opredecr | Opostincr | Opostdecr -> false
        (* Constant expressions shall not contain increment or decrement *)
      end
  | EBinop(op, e1, e2, _) ->
      begin match op with
      | Oadd | Osub | Omul | Odiv | Omod
      | Oand | Oor  | Oxor | Oshl | Oshr
      | Oeq  | One  | Olt  | Ogt  | Ole  | Oge ->
          is_constant_expr env e1 && is_constant_expr env e2
      | Ologand | Ologor ->
          is_constant_expr env e1 &&
          begin match first_operand_truth env e with
          | Some b when b = (op = Ologor) ->
              is_not_evaluated_constant_expr env e2
          | _ ->
              is_constant_expr env e2
          end
      | Oindex ->
          is_constant_rval_of_lval env e
      | Oassign 
      | Oadd_assign | Osub_assign | Omul_assign | Odiv_assign | Omod_assign
      | Oand_assign | Oor_assign | Oxor_assign  | Oshl_assign | Oshr_assign ->
          false
        (* constant expressions shall not contain assignments *)
      | Ocomma ->
          false
        (* some C compilers accept "e1, e2" as a constant expression.
           But this is not standard ISO C. *)
      end
  | EConditional(e1, e2, e3) ->
      is_constant_expr env e1 &&
      begin match first_operand_truth env e with
      | Some true ->
          is_constant_expr env e2 && is_not_evaluated_constant_expr env e3
      | Some false ->
          is_not_evaluated_constant_expr env e2 && is_constant_expr env e3
      | None ->
          is_constant_expr env e2 && is_constant_expr env e3
      end
  | ECast(ty, e1) ->
      is_constant_expr env e1
  | ECompound(ty, i) ->
      is_constant_init env i
  | ECall(fn, args) ->
      false
      (* constant expressions shall not contain function calls *)

(* [is_not_evaluated_constant_expr env e] is the check of an operand [e]
   that is not evaluated: the second operand of [&&] or [||] when the
   first operand determines the result, the operand of [?:] that the
   first operand does not select.  A constant expression may contain a
   comma operator within a subexpression that is not evaluated (C99
   section 6.6, paragraph 3).  The check above knows that an operand is
   not evaluated when [expr] gives a value to the first operand; when it
   gives none (a first operand of a floating type, an address), the
   operand is checked as an operand that is evaluated. *)

and is_not_evaluated_constant_expr env e =
  match e.edesc with
  | EBinop(Ocomma, e1, e2, _) ->
      is_not_evaluated_constant_expr env e1
      && is_not_evaluated_constant_expr env e2
  | EUnop((Ominus | Oplus | Olognot | Onot), e1) ->
      is_not_evaluated_constant_expr env e1
  | EBinop((Oadd | Osub | Omul | Odiv | Omod
           | Oand | Oor  | Oxor | Oshl | Oshr
           | Oeq  | One  | Olt  | Ogt  | Ole  | Oge
           | Ologand | Ologor), e1, e2, _) ->
      is_not_evaluated_constant_expr env e1
      && is_not_evaluated_constant_expr env e2
  | EConditional(e1, e2, e3) ->
      is_not_evaluated_constant_expr env e1
      && is_not_evaluated_constant_expr env e2
      && is_not_evaluated_constant_expr env e3
  | ECast(_, e1) ->
      is_not_evaluated_constant_expr env e1
  | _ ->
      is_constant_expr env e

and is_constant_rval_of_lval env e =
  (* The value of an object shall not be accessed by use of the . -> * []
     operators.  This is the case if the object has array or function type.
     A scalar type or a composite type implies a memory access. *)
  match unroll env e.etyp with
  | TArray _ | TFun _ -> is_constant_lval env e
  | _ -> false

and is_constant_lval env e =
  match e.edesc with
  | EConst (CStr _)
  | EConst (CWStr _) -> true
  | EVar id ->
      begin match Env.find_ident env id with
      | Env.II_ident(sto, _) ->
          begin match sto with
          | Storage_default | Storage_extern | Storage_static -> true
          | Storage_auto | Storage_register -> false
          end
      | Env.II_enum _ -> false   (* should not happen *)
      | exception Env.Error _ -> false  (* should not happen *)
      end
  | EUnop(Oderef, e1) -> is_constant_expr env e1
  | EUnop(Odot f, e1) -> is_constant_lval env e1
  | EUnop(Oarrow f, e1) -> is_constant_expr env e1
  | EBinop(Oindex, e1, e2, _) -> 
      is_constant_expr env e1 && is_constant_expr env e2
  | ECompound(ty, i) ->
      is_constant_init env i
  | _ -> false

(* Evaluation of integer constant expressions.
   Reference: ISO C99 section 6.6, paragraphs 4 and 6.
   An integer constant expression has integer type.  Its operands are
   integer constants, enumeration constants, character constants,
   [sizeof] expressions, and floating constants that are the immediate
   operands of casts.  Its casts convert arithmetic types to integer
   types.  It evaluates to a constant in the range of representable
   values of its type.

   [integer_constant_expr env e] is the value of [e] if [e] is an
   integer constant expression, and [None] otherwise.  It is [None] if
   an operation of [e] that is evaluated overflows at a signed type,
   divides by zero, shifts by an amount that is negative or not less
   than the width of its type, or shifts a negative value to the left.
   It is [None] as well if a floating constant of [e] that is evaluated
   is infinite, or if its integral part is out of the range of the type
   of its cast.  An operand that is not evaluated (the second operand
   of [&&] or [||] when the first determines the result, the operand of
   [?:] that the first does not select) satisfies
   [integer_constant_operands] and need not have a value.
   [integer_expr] above evaluates more expressions than these and lets
   an operation at a signed type wrap around. *)

let integer_constant_expr env e =
  let ikind_of ty =
    match unroll env ty with
    | TInt(ik, _) -> ik
    | TEnum(_, _) -> enum_ikind
    | _ -> raise Notconst in
  (* Operations on 64-bit integers that fail if the result overflows *)
  let add n1 n2 =
    let n = Int64.add n1 n2 in
    if (n1 >= 0L) = (n2 >= 0L) && (n >= 0L) <> (n1 >= 0L)
    then raise Notconst else n
  and sub n1 n2 =
    let n = Int64.sub n1 n2 in
    if (n1 >= 0L) <> (n2 >= 0L) && (n >= 0L) <> (n1 >= 0L)
    then raise Notconst else n
  and mul n1 n2 =
    let n = Int64.mul n1 n2 in
    if n1 <> 0L && (Int64.div n n1 <> n2 || (n1 = -1L && n2 = Int64.min_int))
    then raise Notconst else n
  and div n1 n2 =
    if n1 = Int64.min_int && n2 = -1L
    then raise Notconst else Int64.div n1 n2
  and shl n1 n2 =
    let n = Int64.shift_left n1 (Int64.to_int n2) in
    if n < 0L || Int64.shift_right n (Int64.to_int n2) <> n1
    then raise Notconst else n in
  (* The result [n] of an operation at the signed type of kind [ik] is
     in the range of the type *)
  let in_range ik n =
    if normalize_int n ik <> n then raise Notconst else n in
  (* The result of an addition, a subtraction or a multiplication at
     the type of kind [ik].  [exact] is the operation that fails on
     overflow, [modular] the one that wraps around. *)
  let arith ik exact modular n1 n2 =
    if is_signed_ikind ik
    then in_range ik (exact n1 n2)
    else normalize_int (modular n1 n2) ik in
  let of_bool b = if b then 1L else 0L in
  (* [e] is an operand that is not evaluated *)
  let not_evaluated e =
    if not (integer_constant_operands env e) then raise Notconst in
  let rec eval e =
    let ik = ikind_of e.etyp in
    match e.edesc with
    | EConst(CInt(n, _, _) | CEnum(_, n)) ->
        normalize_int n ik
    | ESizeof ty ->
        begin match sizeof env ty with
        | Some n -> normalize_int (Int64.of_int n) ik
        | None -> raise Notconst
        end
    | EUnop(Oplus, e1) ->
        normalize_int (eval e1) ik
    | EUnop(Ominus, e1) ->
        arith ik sub Int64.sub 0L (normalize_int (eval e1) ik)
    | EUnop(Onot, e1) ->
        normalize_int (Int64.lognot (eval e1)) ik
    | EUnop(Olognot, e1) ->
        of_bool (eval e1 = 0L)
    | EBinop(Ologand, e1, e2, _) ->
        if eval e1 <> 0L
        then of_bool (eval e2 <> 0L)
        else (not_evaluated e2; 0L)
    | EBinop(Ologor, e1, e2, _) ->
        if eval e1 <> 0L
        then (not_evaluated e2; 1L)
        else of_bool (eval e2 <> 0L)
    | EBinop((Oshl | Oshr) as op, e1, e2, ty) ->
        let ikop = ikind_of ty in
        let n1 = normalize_int (eval e1) ikop in
        let n2 = eval e2 in
        if n2 < 0L || n2 >= Int64.of_int (8 * sizeof_ikind ikop) then
          raise Notconst;
        if is_signed_ikind ikop then begin
          if op = Oshr then Int64.shift_right n1 (Int64.to_int n2)
          else if n1 < 0L then raise Notconst
          else in_range ikop (shl n1 n2)
        end else begin
          if op = Oshr then Int64.shift_right_logical n1 (Int64.to_int n2)
          else normalize_int (Int64.shift_left n1 (Int64.to_int n2)) ikop
        end
    | EBinop(op, e1, e2, ty) ->
        let ikop = ikind_of ty in
        let signed = is_signed_ikind ikop in
        let n1 = normalize_int (eval e1) ikop in
        let n2 = normalize_int (eval e2) ikop in
        let cmp = if signed then compare n1 n2
                  else int64_unsigned_compare n1 n2 in
        begin match op with
        | Oadd -> arith ikop add Int64.add n1 n2
        | Osub -> arith ikop sub Int64.sub n1 n2
        | Omul -> arith ikop mul Int64.mul n1 n2
        | Odiv ->
            if n2 = 0L then raise Notconst;
            if signed then in_range ikop (div n1 n2)
            else int64_unsigned_div n1 n2
        | Omod ->
            if n2 = 0L then raise Notconst;
            if signed then begin
              ignore (in_range ikop (div n1 n2));
              Int64.rem n1 n2
            end else int64_unsigned_mod n1 n2
        | Oand -> Int64.logand n1 n2
        | Oor -> Int64.logor n1 n2
        | Oxor -> Int64.logxor n1 n2
        | Oeq -> of_bool (cmp = 0)
        | One -> of_bool (cmp <> 0)
        | Olt -> of_bool (cmp < 0)
        | Ogt -> of_bool (cmp > 0)
        | Ole -> of_bool (cmp <= 0)
        | Oge -> of_bool (cmp >= 0)
        | _ -> raise Notconst
        end
    | EConditional(e1, e2, e3) ->
        if eval e1 <> 0L
        then (not_evaluated e3; normalize_int (eval e2) ik)
        else (not_evaluated e2; normalize_int (eval e3) ik)
    | ECast(_, {edesc = EConst(CFloat(f, fk))}) ->
        int_of_float_cst f fk ik
    | ECast(_, e1) ->
        normalize_int (eval e1) ik
    | _ ->
        raise Notconst
  in
  try Some(eval e) with Notconst -> None

(* Recognition of null pointer constants.
   Reference: ISO C99 section 6.3.2.3, paragraph 3.
   A null pointer constant is an integer constant expression with the
   value 0, or such an expression cast to type [void *]. *)

let is_null_pointer_constant env e =
  let is_zero e = integer_constant_expr env e = Some 0L in
  is_zero e ||
  match e.edesc with
  | ECast(ty, e1) ->
      begin match unroll env ty with
      | TPtr(ty', []) -> unroll env ty' = TVoid [] && is_zero e1
      | _ -> false
      end
  | _ -> false



