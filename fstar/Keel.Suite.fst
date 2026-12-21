(* Keel.Suite — the C1 program suite for the PREVAIL / kernel loop (prevail-signed harness/cbc).

   pos: written in Keel.Lang, built only if the verified checker accepts (hence safe for every
        input: Keel.Check.soundness). The expected r0 for each input vector comes from running
        Keel.Core.run, the formal semantics itself, so the kernel's TEST_RUN checks the semantics
        too.
   neg: one program per checker rule, as raw instructions, each breaking exactly that rule. The
        checker must reject each one; PREVAIL's and the stock verifier's verdicts are recorded as
        data. They are never signed.

   Output (tsv): name, hex, expected (cb0,..,cb4=r0;...), prog type number, kind, checker verdict *)
module Keel.Suite

open FStar.Mul
open Keel.Core
open Keel.Check
open Keel.Lang
module U64 = FStar.UInt64
module I32 = FStar.Int32
module A = Ebpf.Ast
module E = Keel.Encode

(* ------------------------------------------------------------------ *)
(* shorthands                                                          *)
(* ------------------------------------------------------------------ *)

let r (x: A.reg) : A.operand = A.OpReg x
let k (n: I32.t) : A.operand = A.OpImm n
let mov (d: A.reg) (o: A.operand) : stmt = Do (A.Mov A.W64 d o)
let mov32 (d: A.reg) (o: A.operand) : stmt = Do (A.Mov A.W32 d o)
let alu (op: A.alu_op) (d: A.reg) (o: A.operand) : stmt = Do (A.Alu A.W64 op d o)
let if64 (c: cond) (d: A.reg) (o: A.operand) (t e: list stmt) : stmt = If A.W64 c d o t e
let if32 (c: cond) (d: A.reg) (o: A.operand) (t e: list stmt) : stmt = If A.W32 c d o t e

(* ------------------------------------------------------------------ *)
(* positive programs                                                   *)
(* ------------------------------------------------------------------ *)

let p_max2 = [In A.R2 0; In A.R3 1; if64 JGT A.R2 (r A.R3) [mov A.R0 (r A.R2)] [mov A.R0 (r A.R3)]; Ret]

let p_min3 = [In A.R2 0; In A.R3 1; In A.R4 2; mov A.R0 (r A.R2);
              if64 JLT A.R3 (r A.R0) [mov A.R0 (r A.R3)] [];
              if64 JLT A.R4 (r A.R0) [mov A.R0 (r A.R4)] []; Ret]

let p_clamp = [In A.R0 0; if64 JLT A.R0 (k 10l) [mov A.R0 (k 10l)] [];
               if64 JGT A.R0 (k 1000l) [mov A.R0 (k 1000l)] []; Ret]

(* Strict division: the not-taken edge of "r3 == 0" refines r3 to [1, 2^32-1] *)
let p_safe_div = [In A.R2 0; In A.R3 1; if64 JEQ A.R3 (k 0l) [mov A.R0 (k 0l); Ret] [];
                  mov A.R0 (r A.R2); alu A.DIV A.R0 (r A.R3); Ret]

let p_safe_mod = [In A.R2 0; In A.R3 1; if64 JNE A.R3 (k 0l) [mov A.R0 (r A.R2); alu A.MOD A.R0 (r A.R3)]
                                                          [mov A.R0 (r A.R2)]; Ret]

let p_absdiff = [In A.R2 0; In A.R3 1;
                 if64 JGT A.R2 (r A.R3) [mov A.R0 (r A.R2); alu A.SUB A.R0 (r A.R3)]
                                        [mov A.R0 (r A.R3); alu A.SUB A.R0 (r A.R2)]; Ret]

let p_sign32 = [In A.R2 0; if32 JSLT A.R2 (k 0l) [mov32 A.R0 (k (-1l))]
                             [if32 JEQ A.R2 (k 0l) [mov A.R0 (k 0l)] [mov A.R0 (k 1l)]]; Ret]

let p_bucket = [In A.R2 0; if64 JLT A.R2 (k 10l) [mov A.R0 (k 0l); Ret] [];
                if64 JLT A.R2 (k 100l) [mov A.R0 (k 1l); Ret] [];
                if64 JLT A.R2 (k 1000l) [mov A.R0 (k 2l); Ret] [];
                mov A.R0 (k 3l); Ret]

let p_bit7 = [In A.R2 0; mov A.R0 (k 0l); if64 JSET A.R2 (k 0x80l) [mov A.R0 (k 1l)] []; Ret]

let p_sat_add32 = [In A.R2 0; In A.R3 1; mov A.R0 (r A.R2); alu A.ADD A.R0 (r A.R3);
                   mov32 A.R4 (k (-1l)); if64 JGT A.R0 (r A.R4) [mov A.R0 (r A.R4)] []; Ret]

let p_port_class = [In A.R2 0; mov A.R0 (k 0l);
                    if64 JEQ A.R2 (k 22l) [mov A.R0 (k 1l)]
                      [if64 JEQ A.R2 (k 80l) [mov A.R0 (k 2l)]
                         [if64 JEQ A.R2 (k 443l) [mov A.R0 (k 2l)] []]]; Ret]

let p_shl_masked = [In A.R2 0; In A.R3 1; alu A.AND A.R3 (k 31l); mov A.R0 (r A.R2);
                    alu A.LSH A.R0 (r A.R3); Ret]

let p_wavg = [In A.R2 0; In A.R3 1; alu A.MUL A.R3 (k 3l); mov A.R0 (r A.R2);
              alu A.ADD A.R0 (r A.R3); alu A.RSH A.R0 (k 2l); Ret]

let p_collatz = [In A.R2 0; mov A.R0 (r A.R2);
                 if64 JSET A.R2 (k 1l) [alu A.MUL A.R0 (k 3l); alu A.ADD A.R0 (k 1l)]
                                       [alu A.RSH A.R0 (k 1l)]; Ret]

(* JMP32 sees the low half only: r3 = cb1 << 32 | cb0 *)
let p_jmp32_low = [In A.R2 0; In A.R3 1; alu A.LSH A.R3 (k 32l); alu A.OR A.R3 (r A.R2);
                   mov A.R0 (k 0l);
                   if32 JGT A.R3 (k 100l) [alu A.ADD A.R0 (k 1l)] [];
                   if64 JGT A.R3 (k 100l) [alu A.ADD A.R0 (k 2l)] []; Ret]

(* signed 64-bit compares on a sign-extended input *)
let p_signed64 = [In A.R2 0; alu A.LSH A.R2 (k 32l); alu A.ARSH A.R2 (k 32l); mov A.R0 (k 0l);
                  if64 JSLT A.R2 (k 0l) [alu A.ADD A.R0 (k 1l)] [];
                  if64 JSGE A.R2 (k (-5l)) [alu A.ADD A.R0 (k 2l)] [];
                  if64 JSGT A.R2 (k 1000l) [alu A.ADD A.R0 (k 4l)] [];
                  if64 JSLE A.R2 (k (-1000l)) [alu A.ADD A.R0 (k 8l)] []; Ret]

(* every condition once, reg and imm, JMP and JMP32: r0 is a bit mask of outcomes *)
let p_conds = [In A.R2 0; In A.R3 1; mov A.R0 (k 0l);
               if64 JEQ A.R2 (r A.R3) [alu A.OR A.R0 (k 0x1l)] [];
               if64 JNE A.R2 (r A.R3) [alu A.OR A.R0 (k 0x2l)] [];
               if32 JGT A.R2 (r A.R3) [alu A.OR A.R0 (k 0x4l)] [];
               if32 JGE A.R2 (k 7l) [alu A.OR A.R0 (k 0x8l)] [];
               if64 JLT A.R2 (r A.R3) [alu A.OR A.R0 (k 0x10l)] [];
               if32 JLE A.R2 (r A.R3) [alu A.OR A.R0 (k 0x20l)] [];
               if32 JSET A.R2 (r A.R3) [alu A.OR A.R0 (k 0x40l)] [];
               if32 JSGT A.R2 (r A.R3) [alu A.OR A.R0 (k 0x80l)] [];
               if32 JSGE A.R2 (k (-1l)) [alu A.OR A.R0 (k 0x100l)] [];
               if32 JSLT A.R2 (r A.R3) [alu A.OR A.R0 (k 0x200l)] [];
               if32 JSLE A.R2 (k 0l) [alu A.OR A.R0 (k 0x400l)] [];
               if64 JSGT A.R2 (r A.R3) [alu A.OR A.R0 (k 0x800l)] [];
               if64 JGE A.R2 (r A.R3) [alu A.OR A.R0 (k 0x1000l)] []; Ret]

(* skb->len: 50 for the harness's 64-byte test packet (Ethernet header pulled) *)
let p_len_bucket = [Len A.R2; if64 JLT A.R2 (k 60l) [mov A.R0 (k 1l)] [mov A.R0 (k 2l)]; Ret]

(* a small decision procedure: score inputs, then threshold *)
let p_score = [In A.R2 0; In A.R3 1; In A.R4 2; mov A.R0 (k 0l);
               if64 JGT A.R2 (k 1000l) [alu A.ADD A.R0 (k 3l)] [];
               if64 JEQ A.R3 (k 0l) [] [mov A.R5 (r A.R2); alu A.MOD A.R5 (r A.R3); alu A.ADD A.R0 (r A.R5)];
               if64 JSET A.R4 (k 4l) [alu A.ADD A.R0 (k 10l)] [];
               if64 JGE A.R0 (k 12l) [mov A.R0 (k 1l)] [mov A.R0 (k 0l)]; Ret]

let positives : list (string & ptype & list stmt) = [
  ("max2", SocketFilter, p_max2);
  ("min3", SocketFilter, p_min3);
  ("clamp", SocketFilter, p_clamp);
  ("safe_div", SocketFilter, p_safe_div);
  ("safe_mod", SocketFilter, p_safe_mod);
  ("absdiff", SocketFilter, p_absdiff);
  ("sign32", SocketFilter, p_sign32);
  ("bucket", SocketFilter, p_bucket);
  ("bit7", SocketFilter, p_bit7);
  ("sat_add32", SocketFilter, p_sat_add32);
  ("port_class", SocketFilter, p_port_class);
  ("shl_masked", SocketFilter, p_shl_masked);
  ("wavg", SocketFilter, p_wavg);
  ("collatz", SocketFilter, p_collatz);
  ("jmp32_low", SocketFilter, p_jmp32_low);
  ("signed64", SocketFilter, p_signed64);
  ("conds", SocketFilter, p_conds);
  ("len_bucket", SocketFilter, p_len_bucket);
  ("score", SocketFilter, p_score);
  ("cls_max2", SchedCls, p_max2);
  ("cls_safe_div", SchedCls, p_safe_div);
  ("cls_conds", SchedCls, p_conds);
  ("cls_score", SchedCls, p_score);
]

(* ------------------------------------------------------------------ *)
(* negative programs: each breaks exactly one checker rule             *)
(* ------------------------------------------------------------------ *)

let op_ (i: A.insn{is_op i}) : insn = Op i
let ld (d: A.reg) (kk: nat{kk < 5}) : insn = LdxW d A.R1 (48 + 4 * kk)

let negatives : list (string & string & list insn) = [
  ("neg_div_unguarded", "Strict: divisor interval contains 0",
    [ld A.R2 0; ld A.R3 1; op_ (A.Mov A.W64 A.R0 (r A.R2)); op_ (A.Alu A.W64 A.DIV A.R0 (r A.R3)); Exit]);
  ("neg_shift_unmasked", "Strict: shift amount may be >= 64",
    [ld A.R2 0; ld A.R3 1; op_ (A.Mov A.W64 A.R0 (r A.R2)); op_ (A.Alu A.W64 A.LSH A.R0 (r A.R3)); Exit]);
  ("neg_r0_uninit_path", "exit: r0 uninitialized on one path",
    [ld A.R2 0; Jcc A.W64 JGT A.R2 (k 5l) 1; Exit; op_ (A.Mov A.W64 A.R0 (k 1l)); Exit]);
  ("neg_write_r10", "r10 is read-only",
    [op_ (A.Mov A.W64 A.R10 (k 0l)); op_ (A.Mov A.W64 A.R0 (k 0l)); Exit]);
  ("neg_ctx_bad_off", "ctx load at an offset not in the field table",
    [LdxW A.R0 A.R1 4; Exit]);
  ("neg_ctx_not_ptr", "load through a scalar",
    [ld A.R2 0; LdxW A.R0 A.R2 0; Exit]);
  ("neg_ret_ptr", "r0 must be a scalar at exit (here the ctx pointer)",
    [op_ (A.Mov A.W64 A.R0 (r A.R1)); Exit]);
  ("neg_ptr_cmp", "jump compares a pointer",
    [op_ (A.Mov A.W64 A.R0 (k 0l)); Jcc A.W64 JEQ A.R1 (k 0l) 0; Exit]);
  ("neg_ptr_arith", "ALU on a pointer",
    [op_ (A.Alu A.W64 A.ADD A.R1 (k 8l)); op_ (A.Mov A.W64 A.R0 (k 0l)); Exit]);
  ("neg_fall_off", "no exit: falls off the end",
    [ld A.R0 0]);
  ("neg_jump_out", "jump target beyond the end",
    [op_ (A.Mov A.W64 A.R0 (k 0l)); Ja 5; Exit]);
  ("neg_uninit_read", "reads an uninitialized register",
    [op_ (A.Mov A.W64 A.R0 (r A.R5)); Exit]);
]

(* ------------------------------------------------------------------ *)
(* input vectors and expected results                                  *)
(* ------------------------------------------------------------------ *)

let u32 = x:nat{x < pow2 32}
let vectors : list (list u32) = [
  [0; 0; 0; 0; 0]; [1; 2; 3; 0; 0]; [10; 3; 7; 0; 0]; [100; 0; 5; 0; 0]; [1000; 999; 1; 0; 0];
  [1001; 7; 4; 0; 0]; [4294967295; 1; 2; 0; 0]; [2147483648; 2147483647; 0; 0; 0];
  [22; 80; 443; 0; 0]; [443; 443; 6; 0; 0]; [12345; 67; 89; 0; 0]; [7; 7; 7; 0; 0];
  [4294967291; 4294967295; 12; 0; 0]; [255; 128; 1; 0; 0]
]

let rec nth_or0 (l: list u32) (i: nat) : u32 =
  match l with
  | [] -> 0
  | x :: rest -> if i = 0 then x else nth_or0 rest (i - 1)

let skb_len_64 : u32 = 50

let env_of (t: ptype) (v: list u32) : env = {
  pt = t;
  ctx = (fun off ->
    if off = 0 then U64.uint_to_t skb_len_64
    else if off >= 48 && off < 68 && (off - 48) % 4 = 0 then U64.uint_to_t (nth_or0 v ((off - 48) / 4))
    else 0uL)
}

let rec join_str (sep: string) (l: list string) : string =
  match l with
  | [] -> ""
  | [x] -> x
  | x :: rest -> x ^ sep ^ join_str sep rest

let result_str (o: outcome) : string =
  match o with
  | Keel.Core.Ret v -> string_of_int (U64.v v % pow2 32)    (* TEST_RUN reports r0 as u32 *)
  | Stuck -> "STUCK"
  | Cont _ -> "CONT"

let expected_on (vs: list (list u32)) (t: ptype) (p: prog) : string =
  join_str ";" (List.Tot.map (fun v ->
    join_str "," (List.Tot.map (fun (x: u32) -> string_of_int x) v) ^ "=" ^
    result_str (run (env_of t v) p init)) vs)

let expected (t: ptype) (p: prog) : string = expected_on vectors t p

(* ------------------------------------------------------------------ *)
(* the suite                                                           *)
(* ------------------------------------------------------------------ *)

let pos_line_on (vs: list (list u32)) (x: string & ptype & list stmt) : string =
  let (name, t, b) = x in
  match build t b with
  | Some bt ->
    name ^ "\t" ^ E.hex bt.b_code ^ "\t" ^ expected_on vs t bt.b_prog ^ "\t" ^ string_of_int (ptype_num t) ^
    "\tpos\taccept\n"
  | None -> name ^ "\t-\t-\t" ^ string_of_int (ptype_num t) ^ "\tpos\tREJECT\n"

let pos_line (x: string & ptype & list stmt) : string = pos_line_on vectors x

(* ------------------------------------------------------------------ *)
(* ALU sweep: every op, both widths, reg and imm, on 64-bit operands   *)
(*   x = cb1:cb0, y = cb3:cb2; the result's half selected by cb4       *)
(*   (0 low, 1 high), so TEST_RUN's u32 r0 shows all 64 bits.          *)
(* ------------------------------------------------------------------ *)

let app (a b: list stmt) : list stmt = List.Tot.append a b

let operands : list stmt =
  [In A.R2 0; In A.R4 1; alu A.LSH A.R4 (k 32l); alu A.OR A.R2 (r A.R4);
   In A.R3 2; In A.R4 3; alu A.LSH A.R4 (k 32l); alu A.OR A.R3 (r A.R4)]

let readout : list stmt =
  [mov A.R0 (r A.R2); In A.R5 4; if64 JEQ A.R5 (k 1l) [alu A.RSH A.R0 (k 32l)] []; Ret]

let is_divmod (op: A.alu_op) : bool = A.DIV? op || A.SDIV? op || A.MOD? op || A.SMOD? op
let is_shift (op: A.alu_op) : bool = A.LSH? op || A.RSH? op || A.ARSH? op

(* make y a legal source for op at width w in Strict mode *)
let fix_src (w: A.width) (op: A.alu_op) : list stmt =
  if is_divmod op then
    (match w with
     | A.W64 -> [if64 JEQ A.R3 (k 0l) [mov A.R3 (k 1l)] []]
     | A.W32 -> [mov32 A.R3 (r A.R3); if64 JEQ A.R3 (k 0l) [mov A.R3 (k 1l)] []])
  else if is_shift op then
    [alu A.AND A.R3 (k (match w with A.W64 -> 63l | A.W32 -> 31l))]
  else []

let wname (w: A.width) : string = match w with A.W64 -> "64" | A.W32 -> "32"
let opname (op: A.alu_op) : string =
  match op with
  | A.ADD -> "add" | A.SUB -> "sub" | A.MUL -> "mul" | A.DIV -> "div" | A.SDIV -> "sdiv"
  | A.MOD -> "mod" | A.SMOD -> "smod" | A.AND -> "and" | A.OR -> "or" | A.XOR -> "xor"
  | A.LSH -> "lsh" | A.RSH -> "rsh" | A.ARSH -> "arsh"

let all_ops : list A.alu_op =
  [A.ADD; A.SUB; A.MUL; A.DIV; A.SDIV; A.MOD; A.SMOD; A.AND; A.OR; A.XOR; A.LSH; A.RSH; A.ARSH]

let imm_for (w: A.width) (op: A.alu_op) : list I32.t =
  match op with
  | A.ADD -> [7l; (-1l)] | A.SUB -> [(-3l)] | A.MUL -> [(-5l); 65537l]
  | A.DIV -> [7l; (-3l)] | A.SDIV -> [(-1l); 3l; (-7l)] | A.MOD -> [7l; (-3l)]
  | A.SMOD -> [(-1l); (-3l); 5l]
  | A.AND -> [0xff0fl; (-256l)] | A.OR -> [(-256l)] | A.XOR -> [0x5a5al; (-1l)]
  | A.LSH | A.RSH | A.ARSH -> (match w with A.W64 -> [13l; 63l; 0l] | A.W32 -> [13l; 31l; 0l])

let i32s (i: I32.t) : string =
  if I32.v i < 0 then "m" ^ string_of_int (0 - I32.v i) else string_of_int (I32.v i)

let sweep_reg (w: A.width) (op: A.alu_op) : string & ptype & list stmt =
  ("alu" ^ wname w ^ "_" ^ opname op ^ "_r", SocketFilter,
   app operands (app (fix_src w op) (Do (A.Alu w op A.R2 (r A.R3)) :: readout)))

let sweep_imm (w: A.width) (op: A.alu_op) (i: I32.t) : string & ptype & list stmt =
  ("alu" ^ wname w ^ "_" ^ opname op ^ "_i" ^ i32s i, SocketFilter,
   app operands (Do (A.Alu w op A.R2 (k i)) :: readout))

let unary (name: string) (i: op) : string & ptype & list stmt =
  (name, SocketFilter, app operands (Do i :: readout))

let sweep_alu : list (string & ptype & list stmt) =
  List.Tot.concatMap (fun w ->
    List.Tot.concatMap (fun op ->
      sweep_reg w op :: List.Tot.map (sweep_imm w op) (imm_for w op)) all_ops) [A.W64; A.W32]

let sweep_unary : list (string & ptype & list stmt) =
  [unary "neg64" (A.Neg A.W64 A.R2); unary "neg32" (A.Neg A.W32 A.R2);
   unary "mov32_r" (A.Mov A.W32 A.R2 (r A.R3)); unary "mov64_r" (A.Mov A.W64 A.R2 (r A.R3));
   unary "mov32_im1" (A.Mov A.W32 A.R2 (k (-1l))); unary "mov64_im1" (A.Mov A.W64 A.R2 (k (-1l)));
   unary "movsx64_8" (A.MovSX A.W64 A.SX8 A.R2 A.R3); unary "movsx64_16" (A.MovSX A.W64 A.SX16 A.R2 A.R3);
   unary "movsx64_32" (A.MovSX A.W64 A.SX32 A.R2 A.R3);
   unary "movsx32_8" (A.MovSX A.W32 A.SX8 A.R2 A.R3); unary "movsx32_16" (A.MovSX A.W32 A.SX16 A.R2 A.R3);
   unary "le16" (A.Swap A.ToLE A.SW16 A.R2); unary "le32" (A.Swap A.ToLE A.SW32 A.R2);
   unary "le64" (A.Swap A.ToLE A.SW64 A.R2);
   unary "be16" (A.Swap A.ToBE A.SW16 A.R2); unary "be32" (A.Swap A.ToBE A.SW32 A.R2);
   unary "be64" (A.Swap A.ToBE A.SW64 A.R2);
   unary "bswap16" (A.Swap A.Bswap A.SW16 A.R2); unary "bswap32" (A.Swap A.Bswap A.SW32 A.R2);
   unary "bswap64" (A.Swap A.Bswap A.SW64 A.R2)]

let sweep : list (string & ptype & list stmt) = List.Tot.append sweep_alu sweep_unary

(* (x_lo, x_hi, y_lo, y_hi), each read out low (cb4 = 0) and high (cb4 = 1) *)
let pairs : list (list u32) = [
  [0; 0; 0; 0];
  [5; 0; 3; 0];
  [4294967295; 4294967295; 4294967295; 4294967295];        (* -1, -1 *)
  [0; 2147483648; 4294967295; 4294967295];                 (* INT64_MIN, -1 *)
  [2147483648; 0; 4294967295; 0];                          (* low halves: INT32_MIN, -1 *)
  [4294967289; 4294967295; 3; 0];                          (* -7, 3 *)
  [7; 0; 4294967293; 4294967295];                          (* 7, -3 *)
  [2596069104; 305419896; 2271560481; 267242409];          (* 0x123456789abcdef0, 0x0fedcba987654321 *)
  [3735928559; 0; 33; 0];                                  (* 0xdeadbeef, 33 *)
  [4294934400; 128; 65663; 0];                             (* 0x80ffff8080, 0x1007f *)
  [4294967295; 0; 0; 0];                                   (* 2^32 - 1, 0 *)
  [32768; 2147483647; 2147483647; 2147483648]              (* 0x7fffffff00008000, 0x800000007fffffff *)
]

let sweep_vectors : list (list u32) =
  List.Tot.concatMap #(list u32) #(list u32) (fun (v: list u32) -> [List.Tot.append #u32 v [0]; List.Tot.append #u32 v [1]]) pairs

(* ------------------------------------------------------------------ *)
(* jump sweep: per (width, source) one program; bit j of r0 = outcome  *)
(* of condition j on x = cb1:cb0 vs (y = cb3:cb2 | imm)                *)
(* ------------------------------------------------------------------ *)

let all_conds : list cond = [JEQ; JNE; JGT; JGE; JLT; JLE; JSET; JSGT; JSGE; JSLT; JSLE]

let bits11 : list I32.t = [1l; 2l; 4l; 8l; 16l; 32l; 64l; 128l; 256l; 512l; 1024l]

let rec cond_tests (w: A.width) (src: A.operand) (cs: list cond) (bs: list I32.t) : list stmt =
  match cs, bs with
  | c :: rest, b :: brest -> If w c A.R2 src [alu A.OR A.R0 (k b)] [] :: cond_tests w src rest brest
  | _, _ -> []

let jprog (w: A.width) (src: A.operand) : list stmt =
  app operands (mov A.R0 (k 0l) :: List.Tot.append (cond_tests w src all_conds bits11) [Ret])

let jimms : list I32.t = [0l; 7l; (-1l); 0x7fffffffl; (-2147483648l)]

let jsweep : list (string & ptype & list stmt) =
  List.Tot.concatMap (fun w ->
    ("jmp" ^ wname w ^ "_r", SocketFilter, jprog w (r A.R3)) ::
    List.Tot.map (fun i -> ("jmp" ^ wname w ^ "_i" ^ i32s i, SocketFilter, jprog w (k i))) jimms)
    [A.W64; A.W32]

let jpairs : list (list u32) = List.Tot.append pairs [
  [5; 1; 5; 0];                       (* differ only in the high half *)
  [5; 0; 5; 1];
  [2147483653; 0; 5; 0];              (* differ only in bit 31 *)
  [5; 2147483648; 5; 0];              (* differ only in bit 63 *)
  [4294967295; 0; 4294967295; 4294967295];   (* low halves equal, x = 2^32-1, y = -1 *)
  [7; 0; 7; 0];
  [2147483647; 0; 2147483648; 0];
  [2147483648; 4294967295; 0; 0];     (* x = INT32_MIN sign-extended *)
  [2147483647; 0; 0; 0]
]

let jsweep_vectors : list (list u32) =
  List.Tot.map #(list u32) #(list u32) (fun (v: list u32) -> List.Tot.append #u32 v [0]) jpairs

let neg_line (x: string & string & list insn) : string =
  let (name, why, code) = x in
  let p = FStar.Seq.seq_of_list code in
  let verdict = if accepts SocketFilter p (infer p) then "ACCEPT" else "reject" in
  name ^ "\t" ^ E.hex code ^ "\t-\t1\tneg\t" ^ verdict ^ "\t" ^ why ^ "\n"

let tsv () : string =
  "# name\thex\texpected\tprog_type\tkind\tchecker\n" ^
  List.Tot.fold_left (fun acc x -> acc ^ pos_line x) "" positives ^
  List.Tot.fold_left (fun acc x -> acc ^ neg_line x) "" negatives

let jsweep_tsv () : string =
  "# name\thex\texpected\tprog_type\tkind\tchecker\n" ^
  List.Tot.fold_left (fun acc x -> acc ^ pos_line_on jsweep_vectors x) "" jsweep

let sweep_tsv () : string =
  "# name\thex\texpected\tprog_type\tkind\tchecker\n" ^
  List.Tot.fold_left (fun acc x -> acc ^ pos_line_on sweep_vectors x) "" sweep
