(* Keel.Check — the C1 safety checker and its soundness theorem.

   A program comes with an annotation: for each instruction, either None (claimed unreachable)
   or an abstract register file (per register: uninitialized, a scalar in an unsigned 64-bit
   interval, the ctx pointer, or the frame pointer). The checker verifies the annotation
   locally:
   - the entry state is at least as precise as annotation 0;
   - every reachable instruction is safe under its annotation;
   - each successor's annotation is implied by the post-state.
   Conditional jumps refine the compared register on each edge (64-bit compare with a
   non-negative immediate), which is how "if (y != 0) x / y" checks in Strict mode.

   Theorem (soundness): accepts t p ann ==> for every environment of type t (every ctx
   content), run never gets stuck. With forward-only jumps, run also always terminates.

   Who computes the annotation does not matter for safety: Keel.Lang infers it (untrusted),
   and this checker decides. *)
module Keel.Check

open FStar.Mul
open Ebpf.Int
open Ebpf.Interval
open Keel.Core
module U64 = FStar.UInt64
module I32 = FStar.Int32
module Seq = FStar.Seq
module A = Ebpf.Ast
module S = Ebpf.Semantics
module C1 = Ebpf.Check
module S1 = Ebpf.Sound

(* ------------------------------------------------------------------ *)
(* abstract state                                                      *)
(* ------------------------------------------------------------------ *)

type aty =
  | ASc  : iv 64 -> aty
  | ACtx : aty
  | AFp  : aty

type ats = A.reg -> option aty

let aupd (a: ats) (r: A.reg) (t: aty) : ats = fun r' -> if r' = r then Some t else a r'

let a0 : ats = fun r ->
  match r with
  | A.R1 -> Some ACtx
  | A.R10 -> Some AFp
  | _ -> None

(* scalar view: what the v1 checker sees *)
let sview (a: ats) : C1.tystate = fun r ->
  match a r with
  | Some (ASc i) -> Some i
  | _ -> None

let u32iv : iv 64 = mk 0 (pow2 32 - 1)

(* ------------------------------------------------------------------ *)
(* agreement                                                           *)
(* ------------------------------------------------------------------ *)

let agree_v (t: aty) (v: value) : prop =
  match t, v with
  | ASc i, Sc x -> inb i (U64.v x) == true
  | ACtx, Ctx -> True
  | AFp, Fp -> True
  | _, _ -> False

let agree_r (a: ats) (rs: regs) (r: A.reg) : prop =
  Some? (a r) ==> (Some? (rs r) /\ agree_v (Some?.v (a r)) (Some?.v (rs r)))

let agree (a: ats) (rs: regs) : prop =
  agree_r a rs A.R0 /\ agree_r a rs A.R1 /\ agree_r a rs A.R2 /\ agree_r a rs A.R3 /\
  agree_r a rs A.R4 /\ agree_r a rs A.R5 /\ agree_r a rs A.R6 /\ agree_r a rs A.R7 /\
  agree_r a rs A.R8 /\ agree_r a rs A.R9 /\ agree_r a rs A.R10

let agree_at (a: ats) (rs: regs) (r: A.reg)
  : Lemma (requires agree a rs) (ensures agree_r a rs r) =
  match r with
  | A.R0 -> () | A.R1 -> () | A.R2 -> () | A.R3 -> () | A.R4 -> () | A.R5 -> ()
  | A.R6 -> () | A.R7 -> () | A.R8 -> () | A.R9 -> () | A.R10 -> ()

let agree_upd_r (a: ats) (rs: regs) (r: A.reg) (t: aty) (v: value) (r': A.reg)
  : Lemma (requires agree a rs /\ agree_v t v) (ensures agree_r (aupd a r t) (upd rs r v) r') =
  if r' = r then assert (aupd a r t r' == Some t /\ upd rs r v r' == Some v)
  else (agree_at a rs r'; assert (aupd a r t r' == a r' /\ upd rs r v r' == rs r'))

let agree_upd (a: ats) (rs: regs) (r: A.reg) (t: aty) (v: value)
  : Lemma (requires agree a rs /\ agree_v t v) (ensures agree (aupd a r t) (upd rs r v)) =
  agree_upd_r a rs r t v A.R0; agree_upd_r a rs r t v A.R1; agree_upd_r a rs r t v A.R2;
  agree_upd_r a rs r t v A.R3; agree_upd_r a rs r t v A.R4; agree_upd_r a rs r t v A.R5;
  agree_upd_r a rs r t v A.R6; agree_upd_r a rs r t v A.R7; agree_upd_r a rs r t v A.R8;
  agree_upd_r a rs r t v A.R9; agree_upd_r a rs r t v A.R10

let sview_r (a: ats) (rs: regs) (r: A.reg)
  : Lemma (requires agree_r a rs r) (ensures S1.agree_at (sview a) (scal rs) r) =
  match a r with
  | Some (ASc i) -> (match rs r with Some (Sc x) -> assert (sview a r == Some i /\ scal rs r == Some x) | _ -> ())
  | _ -> assert (sview a r == None)

let sview_agree (a: ats) (rs: regs)
  : Lemma (requires agree a rs) (ensures S1.agree (sview a) (scal rs)) =
  sview_r a rs A.R0; sview_r a rs A.R1; sview_r a rs A.R2; sview_r a rs A.R3;
  sview_r a rs A.R4; sview_r a rs A.R5; sview_r a rs A.R6; sview_r a rs A.R7;
  sview_r a rs A.R8; sview_r a rs A.R9; sview_r a rs A.R10

(* ------------------------------------------------------------------ *)
(* subsumption                                                         *)
(* ------------------------------------------------------------------ *)

let le_ty (x y: aty) : bool =
  match x, y with
  | ASc i, ASc j -> j.ilo <= i.ilo && i.ihi <= j.ihi
  | ACtx, ACtx -> true
  | AFp, AFp -> true
  | _, _ -> false

let le_r (a b: ats) (r: A.reg) : bool =
  match b r with
  | None -> true
  | Some y -> (match a r with Some x -> le_ty x y | None -> false)

let le (a b: ats) : bool =
  le_r a b A.R0 && le_r a b A.R1 && le_r a b A.R2 && le_r a b A.R3 && le_r a b A.R4 &&
  le_r a b A.R5 && le_r a b A.R6 && le_r a b A.R7 && le_r a b A.R8 && le_r a b A.R9 &&
  le_r a b A.R10

let le_agree_r (a b: ats) (rs: regs) (r: A.reg)
  : Lemma (requires agree_r a rs r /\ le_r a b r) (ensures agree_r b rs r) = ()

let le_agree (a b: ats) (rs: regs)
  : Lemma (requires agree a rs /\ le a b) (ensures agree b rs) =
  le_agree_r a b rs A.R0; le_agree_r a b rs A.R1; le_agree_r a b rs A.R2;
  le_agree_r a b rs A.R3; le_agree_r a b rs A.R4; le_agree_r a b rs A.R5;
  le_agree_r a b rs A.R6; le_agree_r a b rs A.R7; le_agree_r a b rs A.R8;
  le_agree_r a b rs A.R9; le_agree_r a b rs A.R10

(* ------------------------------------------------------------------ *)
(* branch refinement (64-bit compare against a non-negative immediate) *)
(* ------------------------------------------------------------------ *)

(* interval for x given (cond c x k) = taken; None = no x in i satisfies it (infeasible edge) *)
let rfn (c: cond) (taken: bool) (i: iv 64) (k: nat{k < pow2 31}) : option (iv 64) =
  let lo = i.ilo in
  let hi = i.ihi in
  match c, taken with
  | JEQ, true | JNE, false -> if lo <= k && k <= hi then Some (mk k k) else None
  | JEQ, false | JNE, true ->
    if lo = hi && lo = k then None
    else if k = lo && lo < hi then Some (mk (lo + 1) hi)
    else if k = hi && lo < hi then Some (mk lo (hi - 1))
    else Some i
  | JGT, true | JLE, false -> if k + 1 <= hi then Some (mk (if lo > k + 1 then lo else k + 1) hi) else None
  | JGT, false | JLE, true -> if lo <= k then Some (mk lo (if hi < k then hi else k)) else None
  | JGE, true | JLT, false -> if k <= hi then Some (mk (if lo > k then lo else k) hi) else None
  | JGE, false | JLT, true -> if lo < k then Some (mk lo (if hi < k - 1 then hi else k - 1)) else None
  | _, _ -> Some i

let rfn_sound (c: cond) (taken: bool) (i: iv 64) (k: nat{k < pow2 31}) (x: int{fits 64 x})
  : Lemma (requires inb i x /\ cond_holds 64 c x k == taken)
          (ensures Some? (rfn c taken i k) /\ inb (Some?.v (rfn c taken i k)) x) = ()

(* the abstract state on one edge of a conditional jump; None = the edge cannot be taken *)
let refine (w: A.width) (c: cond) (dst: A.reg) (src: A.operand) (taken: bool) (a: ats) : option ats =
  match w, src with
  | A.W64, A.OpImm i ->
    if I32.v i >= 0 then
      (match a dst with
       | Some (ASc iv) ->
         (match rfn c taken iv (I32.v i) with
          | Some iv' -> Some (aupd a dst (ASc iv'))
          | None -> None)
       | _ -> Some a)
    else Some a
  | _, _ -> Some a

let imm64_pos (i: I32.t)
  : Lemma (requires I32.v i >= 0) (ensures imm64 i == I32.v i) =
  FStar.Math.Lemmas.pow2_lt_compat 64 31;
  FStar.Math.Lemmas.small_mod (I32.v i) (pow2 64)

#push-options "--z3rlimit 50 --ifuel 2"
let refine_sound (w: A.width) (c: cond) (dst: A.reg) (src: A.operand) (taken: bool)
                 (a: ats) (rs: regs)
  : Lemma (requires agree a rs /\
                    Some? (S.opbits (scal rs) w (A.OpReg dst)) /\ Some? (S.opbits (scal rs) w src) /\
                    cond_holds (S.bits w) c (Some?.v (S.opbits (scal rs) w (A.OpReg dst)))
                                            (Some?.v (S.opbits (scal rs) w src)) == taken)
          (ensures Some? (refine w c dst src taken a) /\ agree (Some?.v (refine w c dst src taken a)) rs) =
  match w, src with
  | A.W64, A.OpImm i ->
    if I32.v i >= 0 then
      (match a dst with
       | Some (ASc iv) ->
         agree_at a rs dst;
         imm64_pos i;
         let Some (Sc x) = rs dst in
         assert (scal rs dst == Some x);
         assert (S.regbits A.W64 x == U64.v x);
         assert (Some?.v (S.opbits (scal rs) A.W64 (A.OpReg dst)) == U64.v x);
         assert (Some?.v (S.opbits (scal rs) A.W64 (A.OpImm i)) == imm64 i);
         assert (S.bits A.W64 == 64);
         rfn_sound c taken iv (I32.v i) (U64.v x);
         agree_upd a rs dst (ASc (Some?.v (rfn c taken iv (I32.v i)))) (Sc x)
       | _ -> ())
    else ()
  | _, _ -> ()
#pop-options

(* ------------------------------------------------------------------ *)
(* the checker                                                         *)
(* ------------------------------------------------------------------ *)

type annot = Seq.seq (option ats)

let succ_ok (ann: annot) (t: nat) (a: ats) : bool =
  t < Seq.length ann &&
  (match Seq.index ann t with
   | Some b -> le a b
   | None -> false)

(* an edge that refinement shows infeasible needs no successor annotation *)
let succ_ok_opt (ann: annot) (t: nat) (a: option ats) : bool =
  match a with
  | Some a -> succ_ok ann t a
  | None -> true

let is_ctx (a: ats) (r: A.reg) : bool = match a r with Some ACtx -> true | _ -> false
let is_sc (a: ats) (r: A.reg) : bool = match a r with Some (ASc _) -> true | _ -> false

let op_post (a: ats) (i: op) : option ats =
  let d = op_dst i in
  if d = A.R10 then None
  else match C1.check C1.Strict (sview a) i with
       | Some ts' -> (match ts' d with Some iv -> Some (aupd a d (ASc iv)) | None -> None)
       | None -> None

let ok_at (t: ptype) (p: prog) (ann: annot{Seq.length ann = Seq.length p})
          (pc: nat{pc < Seq.length p}) : bool =
  match Seq.index ann pc with
  | None -> true
  | Some a ->
    match Seq.index p pc with
    | Op i ->
      (match op_post a i with
       | Some a' -> succ_ok ann (pc + 1) a'
       | None -> false)
    | LdxW dst src off ->
      dst <> A.R10 && is_ctx a src && ctx_u32_ok t off &&
      succ_ok ann (pc + 1) (aupd a dst (ASc u32iv))
    | Jcc w c dst src off ->
      Some? (C1.aiv (sview a) w (A.OpReg dst)) && Some? (C1.aiv (sview a) w src) &&
      succ_ok_opt ann (pc + 1 + off) (refine w c dst src true a) &&
      succ_ok_opt ann (pc + 1) (refine w c dst src false a)
    | Ja off -> succ_ok ann (pc + 1 + off) a
    | Exit -> is_sc a A.R0

let rec all_ok (t: ptype) (p: prog) (ann: annot{Seq.length ann = Seq.length p}) (pc: nat)
  : Tot bool (decreases (Seq.length p - pc)) =
  if pc >= Seq.length p then true
  else ok_at t p ann pc && all_ok t p ann (pc + 1)

let accepts (t: ptype) (p: prog) (ann: annot) : bool =
  Seq.length ann = Seq.length p && Seq.length p > 0 &&
  (match Seq.index ann 0 with Some a -> le a0 a | None -> false) &&
  all_ok t p ann 0

(* ------------------------------------------------------------------ *)
(* soundness                                                           *)
(* ------------------------------------------------------------------ *)

let rec all_ok_at (t: ptype) (p: prog) (ann: annot{Seq.length ann = Seq.length p})
                  (from: nat) (pc: nat{pc < Seq.length p})
  : Lemma (requires all_ok t p ann from /\ from <= pc) (ensures ok_at t p ann pc)
          (decreases (pc - from)) =
  if from = pc then () else all_ok_at t p ann (from + 1) pc

(* the invariant at a state *)
let inv (p: prog) (ann: annot) (s: state) : prop =
  Seq.length ann = Seq.length p /\ s.pc < Seq.length p /\
  Some? (Seq.index ann s.pc) /\ agree (Some?.v (Seq.index ann s.pc)) s.rs

let succ_inv (p: prog) (ann: annot{Seq.length ann = Seq.length p}) (s: state{s.pc < Seq.length p})
             (tgt: nat) (a: ats) (rs: regs)
  : Lemma (requires succ_ok ann tgt a /\ agree a rs /\ tgt > s.pc)
          (ensures (match goto p s tgt rs with
                    | Cont s' -> inv p ann s'
                    | _ -> False)) =
  le_agree a (Some?.v (Seq.index ann tgt)) rs

#push-options "--z3rlimit 100 --fuel 1 --ifuel 2"
let op_sound (a: ats) (rs: regs) (i: op)
  : Lemma (requires agree a rs /\ Some? (op_post a i))
          (ensures (let d = op_dst i in
                    d <> A.R10 /\
                    Some? (S.stepx S.Defensive (scal rs) i) /\
                    Some? ((Some?.v (S.stepx S.Defensive (scal rs) i)) d) /\
                    agree (Some?.v (op_post a i))
                          (upd rs d (Sc (Some?.v ((Some?.v (S.stepx S.Defensive (scal rs) i)) d)))))) =
  let d = op_dst i in
  sview_agree a rs;
  S1.check_insn_sound C1.Strict (sview a) (scal rs) i;
  let ts' = Some?.v (C1.check C1.Strict (sview a) i) in
  let rf' = Some?.v (S.stepx S.Defensive (scal rs) i) in
  S1.agree_lookup ts' rf' d;
  agree_upd a rs d (ASc (Some?.v (ts' d))) (Sc (Some?.v (rf' d)))

let step_sound (e: env) (p: prog) (ann: annot) (s: state)
  : Lemma (requires inv p ann s /\ all_ok e.pt p ann 0)
          (ensures (match step e p s with
                    | Stuck -> False
                    | Cont s' -> inv p ann s'
                    | Ret _ -> True)) =
  all_ok_at e.pt p ann 0 s.pc;
  let a = Some?.v (Seq.index ann s.pc) in
  match Seq.index p s.pc with
  | Op i ->
    op_sound a s.rs i;
    let d = op_dst i in
    let v = Some?.v ((Some?.v (S.stepx S.Defensive (scal s.rs) i)) d) in
    succ_inv p ann s (s.pc + 1) (Some?.v (op_post a i)) (upd s.rs d (Sc v))
  | LdxW dst src off ->
    agree_at a s.rs src;
    agree_upd a s.rs dst (ASc u32iv) (Sc (e.ctx off));
    succ_inv p ann s (s.pc + 1) (aupd a dst (ASc u32iv)) (upd s.rs dst (Sc (e.ctx off)))
  | Jcc w c dst src off ->
    sview_agree a s.rs;
    S1.aiv_sound (sview a) (scal s.rs) w (A.OpReg dst);
    S1.aiv_sound (sview a) (scal s.rs) w src;
    let av = Some?.v (S.opbits (scal s.rs) w (A.OpReg dst)) in
    let bv = Some?.v (S.opbits (scal s.rs) w src) in
    if cond_holds (S.bits w) c av bv then begin
      refine_sound w c dst src true a s.rs;
      succ_inv p ann s (s.pc + 1 + off) (Some?.v (refine w c dst src true a)) s.rs
    end else begin
      refine_sound w c dst src false a s.rs;
      succ_inv p ann s (s.pc + 1) (Some?.v (refine w c dst src false a)) s.rs
    end
  | Ja off -> succ_inv p ann s (s.pc + 1 + off) a s.rs
  | Exit -> agree_at a s.rs A.R0
#pop-options

let rec run_sound (e: env) (p: prog) (ann: annot) (s: state)
  : Lemma (requires inv p ann s /\ all_ok e.pt p ann 0)
          (ensures ~(Stuck? (run e p s)))
          (decreases (measure p s)) =
  step_sound e p ann s;
  match step e p s with
  | Cont s' -> run_sound e p ann s'
  | _ -> ()

let init_agree () : Lemma (agree a0 init_regs) = ()

(* MAIN THEOREM: an accepted program is safe for every input of its program type *)
let soundness (t: ptype) (p: prog) (ann: annot) (e: env)
  : Lemma (requires accepts t p ann /\ e.pt == t)
          (ensures ~(Stuck? (run e p init))) =
  init_agree ();
  le_agree a0 (Some?.v (Seq.index ann 0)) init_regs;
  run_sound e p ann init
