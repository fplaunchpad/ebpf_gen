(* Keel.Core — Keel v2 machine: ISA subset and small-step semantics (phase C1).

   State shape follows Veritas spec-v2 (rs3lab/veritas, eBPF-spec/states.dfy): registers hold
   typed values, the configuration carries the program type, and memory is region-based. Content
   does not follow Veritas: CALL, map-pointer arithmetic and NEG are not taken from it (see
   docs/CBC-ROADMAP.md in prevail-signed).

   C1 scope:
   - straight-line ALU/MOV/NEG/MOVSX/SWAP: the v1 instruction type Ebpf.Ast.insn and its verified
     semantics Ebpf.Semantics.stepx (ALU table generated from spec/ebpf_alu.kspec)
   - u32 loads from ctx fields (the program's inputs): r1 holds the ctx pointer at entry
   - conditional jumps (all 11 conditions, JMP and JMP32, imm and reg) and JA, FORWARD only, so
     the program counter strictly increases and every run terminates
   - EXIT, r0 must hold a scalar
   Pointers are opaque in C1: no arithmetic, comparison, or store. The frame pointer r10 is
   read-only and unusable until the stack arrives (C2).

   Semantics is Defensive (Ebpf.Semantics): division by zero and shift amounts >= width are
   stuck. This is Keel's Strict mode, a POLICY: on the P4 trusted path the kernel still applies
   its div/mod fixups (div by 0 = 0, sdiv/smod by -1), so these are not crashes there, but Keel
   programs must not depend on them (open decision in docs/CBC-ROADMAP.md). *)
module Keel.Core

open FStar.Mul
open Ebpf.Int
module U64 = FStar.UInt64
module I32 = FStar.Int32
module Seq = FStar.Seq
module A = Ebpf.Ast
module S = Ebpf.Semantics

(* ------------------------------------------------------------------ *)
(* ISA                                                                 *)
(* ------------------------------------------------------------------ *)

type cond =
  | JEQ | JNE | JGT | JGE | JLT | JLE | JSET    (* unsigned / bit test *)
  | JSGT | JSGE | JSLT | JSLE                   (* signed *)

(* a straight-line v1 instruction: not EXIT, not the erased ASSERT *)
let is_op (i: A.insn) : bool = not (A.Exit? i) && not (A.Assert_? i)
type op = i:A.insn{is_op i}

let off_t = o:nat{o < 32768}                    (* forward jump offset (s16 >= 0) *)

type insn =
  | Op   : i:op -> insn
  | LdxW : dst:A.reg -> src:A.reg -> off:off_t -> insn   (* dst = *(u32 * )(src + off) *)
  | Jcc  : w:A.width -> c:cond -> dst:A.reg -> src:A.operand -> off:off_t -> insn
  | Ja   : off:off_t -> insn
  | Exit : insn

type prog = Seq.seq insn

(* program types in scope (BPF_PROG_TYPE_* numbers) *)
type ptype = | SocketFilter | SchedCls
let ptype_num (t: ptype) : nat = match t with | SocketFilter -> 1 | SchedCls -> 3

(* readable u32 ctx fields: struct __sk_buff len (0) and cb[0..4] (48..64).
   Same table for both types in C1; the kernel allows these reads for both. *)
let ctx_u32_ok (t: ptype) (off: nat) : bool =
  off = 0 || off = 48 || off = 52 || off = 56 || off = 60 || off = 64

(* ------------------------------------------------------------------ *)
(* machine state                                                       *)
(* ------------------------------------------------------------------ *)

type value =
  | Sc  : U64.t -> value     (* scalar *)
  | Ctx : value              (* pointer to the context, offset 0 *)
  | Fp  : value              (* frame pointer *)

type regs = A.reg -> option value     (* None = uninitialized *)

(* the environment: program type and ctx contents (u32 per field offset) *)
noeq type env = {
  pt  : ptype;
  ctx : nat -> x:U64.t{U64.v x < pow2 32};
}

noeq type state = { pc: nat; rs: regs }

let upd (rs: regs) (r: A.reg) (v: value) : regs = fun r' -> if r' = r then Some v else rs r'

let init_regs : regs = fun r ->
  match r with
  | A.R1 -> Some Ctx
  | A.R10 -> Some Fp
  | _ -> None

let init : state = { pc = 0; rs = init_regs }

(* scalar view of the register file, as the v1 semantics sees it *)
let scal (rs: regs) : S.regfile = fun r ->
  match rs r with
  | Some (Sc v) -> Some v
  | _ -> None

let op_dst (i: op) : A.reg =
  match i with
  | A.Alu _ _ d _ -> d | A.Neg _ d -> d | A.Mov _ d _ -> d
  | A.MovSX _ _ d _ -> d | A.Swap _ _ d -> d

(* ------------------------------------------------------------------ *)
(* jump conditions                                                     *)
(* ------------------------------------------------------------------ *)

let cond_holds (n: pos) (c: cond) (a: int{fits n a}) (b: int{fits n b}) : bool =
  match c with
  | JEQ -> a = b   | JNE -> a <> b
  | JGT -> a > b   | JGE -> a >= b
  | JLT -> a < b   | JLE -> a <= b
  | JSET -> FStar.UInt.logand #n a b <> 0
  | JSGT -> sval n a > sval n b  | JSGE -> sval n a >= sval n b
  | JSLT -> sval n a < sval n b  | JSLE -> sval n a <= sval n b

(* ------------------------------------------------------------------ *)
(* step                                                                *)
(* ------------------------------------------------------------------ *)

noeq type outcome =
  | Cont  : state -> outcome
  | Ret   : U64.t -> outcome      (* EXIT, r0 *)
  | Stuck : outcome

let advances (s: state) (o: outcome) : bool =
  match o with
  | Cont s' -> s'.pc > s.pc
  | _ -> true

let goto (p: prog) (s: state) (t: nat) (rs: regs) : o:outcome{advances s o} =
  if t > s.pc && t < Seq.length p then Cont ({ pc = t; rs = rs }) else Stuck

let step (e: env) (p: prog) (s: state{s.pc < Seq.length p}) : o:outcome{advances s o} =
  match Seq.index p s.pc with
  | Op i ->
    let d = op_dst i in
    if d = A.R10 then Stuck
    else (match S.stepx S.Defensive (scal s.rs) i with
          | Some rf' ->
            (match rf' d with
             | Some v -> goto p s (s.pc + 1) (upd s.rs d (Sc v))
             | None -> Stuck)
          | None -> Stuck)
  | LdxW dst src off ->
    if dst = A.R10 then Stuck
    else (match s.rs src with
          | Some Ctx -> if ctx_u32_ok e.pt off then goto p s (s.pc + 1) (upd s.rs dst (Sc (e.ctx off)))
                        else Stuck
          | _ -> Stuck)
  | Jcc w c dst src off ->
    (match S.opbits (scal s.rs) w (A.OpReg dst), S.opbits (scal s.rs) w src with
     | Some a, Some b ->
       if cond_holds (S.bits w) c a b then goto p s (s.pc + 1 + off) s.rs
       else goto p s (s.pc + 1) s.rs
     | _, _ -> Stuck)
  | Ja off -> goto p s (s.pc + 1 + off) s.rs
  | Exit ->
    (match s.rs A.R0 with
     | Some (Sc v) -> Ret v
     | _ -> Stuck)

let measure (p: prog) (s: state) : nat =
  if s.pc >= Seq.length p then 0 else Seq.length p - s.pc

let rec run (e: env) (p: prog) (s: state) : Tot outcome (decreases (measure p s)) =
  if s.pc >= Seq.length p then Stuck
  else match step e p s with
       | Cont s' -> run e p s'
       | o -> o

(* the safety property: no input makes the program get stuck *)
let safe (p: prog) : prop = forall (e: env). ~(Stuck? (run e p init))
