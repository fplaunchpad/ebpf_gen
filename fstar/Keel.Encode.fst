(* Keel.Encode — Keel v2 instructions to eBPF bytes (little-endian, 8 bytes each).
   Straight-line instructions use the v1 encoder (Ebpf.Serialize, fields generated from
   spec/ebpf_alu.kspec). Opcodes follow RFC 9669 (Instruction Set Architecture):
     LDX MEM W   0x61
     JMP class 0x05, JMP32 class 0x06; source K 0x00 / X 0x08; ops JEQ 0x10 JGT 0x20 JGE 0x30
     JSET 0x40 JNE 0x50 JSGT 0x60 JSGE 0x70 JLT 0xa0 JLE 0xb0 JSLT 0xc0 JSLE 0xd0
     JA 0x05, EXIT 0x95
   Not proved here: that the kernel decodes these bytes to the same instruction. That is
   checked by running them (PREVAIL decodes them, and the kernel executes them under TEST_RUN). *)
module Keel.Encode

open Keel.Core
module A = Ebpf.Ast
module SER = Ebpf.Serialize

let cond_bits (c: cond) : n:nat{n <= 0xd0} =
  match c with
  | JEQ -> 0x10 | JGT -> 0x20 | JGE -> 0x30 | JSET -> 0x40 | JNE -> 0x50
  | JSGT -> 0x60 | JSGE -> 0x70 | JLT -> 0xa0 | JLE -> 0xb0 | JSLT -> 0xc0 | JSLE -> 0xd0

let jcls (w: A.width) : n:nat{n <= 0x06} = match w with | A.W64 -> 0x05 | A.W32 -> 0x06

let encode_insn (i: insn) : list SER.byte =
  match i with
  | Op o -> SER.encode_insn o
  | LdxW dst src off -> SER.fields 0x61 dst (SER.reg_num src) off 0
  | Jcc w c dst src off ->
    SER.fields (cond_bits c + SER.src_bit src + jcls w) dst (SER.op_src src) off (SER.op_imm src)
  | Ja off -> SER.fields 0x05 A.R0 0 off 0
  | Exit -> SER.fields 0x95 A.R0 0 0 0

let rec encode_list (l: list insn) : list SER.byte =
  match l with
  | [] -> []
  | i :: rest -> encode_insn i `List.Tot.append` encode_list rest

let hex (l: list insn) : string = SER.hex_of (encode_list l)
