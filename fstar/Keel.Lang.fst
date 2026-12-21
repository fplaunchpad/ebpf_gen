(* Keel.Lang — structured programs over the C1 machine, compiled to Keel.Core.

   Statements: read an input (skb cb[k] or len) into a register, a straight-line op, if/else on
   a jump condition, return r0. Compilation lays out if/else with forward jumps only and emits
   no dead code; the stock verifier rejects unreachable instructions, so dead code would make it
   disagree.

   Annotation inference is a forward pass over the DAG that joins at merge points. It is
   untrusted: build (below) emits a program only if Keel.Check.accepts holds, and
   Keel.Check.soundness then makes it safe for every input. *)
module Keel.Lang

open FStar.Mul
open Ebpf.Interval
open Keel.Core
open Keel.Check
module U64 = FStar.UInt64
module Seq = FStar.Seq
module A = Ebpf.Ast

type cbk = k:nat{k < 5}

type stmt =
  | In   : dst:A.reg -> k:cbk -> stmt                      (* dst = skb->cb[k] *)
  | Len  : dst:A.reg -> stmt                               (* dst = skb->len *)
  | Do   : op -> stmt                                      (* straight-line instruction *)
  | If   : w:A.width -> c:cond -> dst:A.reg -> src:A.operand -> thn:list stmt -> els:list stmt -> stmt
  | Ret  : stmt                                            (* return r0 *)

(* does every path through the statement end in a return *)
let rec rets (s: stmt) : bool =
  match s with
  | Ret -> true
  | If _ _ _ _ t e -> rets_block t && rets_block e
  | _ -> false
and rets_block (b: list stmt) : bool =
  match b with
  | [] -> false
  | s :: rest -> rets s || rets_block rest

(* ------------------------------------------------------------------ *)
(* compilation                                                         *)
(* ------------------------------------------------------------------ *)

let mk_off (n: nat) : option off_t = if n < 32768 then Some n else None

let rec comp_stmt (s: stmt) : option (list insn) =
  match s with
  | In dst k -> Some [LdxW dst A.R1 (48 + 4 * k)]
  | Len dst -> Some [LdxW dst A.R1 0]
  | Do o -> Some [Op o]
  | Ret -> Some [Exit]
  | If w c dst src t e ->
    (match comp_block t, comp_block e with
     | Some ct, Some ce ->
       if rets_block e then
         (* jcc -> then;  else (ends in exit);  then *)
         (match mk_off (List.Tot.length ce) with
          | Some o -> Some ((Jcc w c dst src o :: ce) `List.Tot.append` ct)
          | None -> None)
       else
         (* jcc -> then;  else;  ja -> end;  then *)
         (match mk_off (List.Tot.length ce + 1), mk_off (List.Tot.length ct) with
          | Some o1, Some o2 -> Some ((Jcc w c dst src o1 :: ce) `List.Tot.append` (Ja o2 :: ct))
          | _, _ -> None)
     | _, _ -> None)
and comp_block (b: list stmt) : option (list insn) =
  match b with
  | [] -> Some []
  | s :: rest ->
    (match comp_stmt s with
     | Some cs ->
       if rets s then Some cs          (* the rest is unreachable: not emitted *)
       else (match comp_block rest with
             | Some cr -> Some (cs `List.Tot.append` cr)
             | None -> None)
     | None -> None)

(* ------------------------------------------------------------------ *)
(* annotation inference (untrusted)                                    *)
(* ------------------------------------------------------------------ *)

let hull (i j: iv 64) : iv 64 =
  mk (if i.ilo < j.ilo then i.ilo else j.ilo) (if i.ihi > j.ihi then i.ihi else j.ihi)

let join_ty (x y: aty) : option aty =
  match x, y with
  | ASc i, ASc j -> Some (ASc (hull i j))
  | ACtx, ACtx -> Some ACtx
  | AFp, AFp -> Some AFp
  | _, _ -> None

let join (a b: ats) : ats = fun r ->
  match a r, b r with
  | Some x, Some y -> join_ty x y
  | _, _ -> None

let add_in (ann: annot) (t: nat) (a: ats) : annot =
  if t < Seq.length ann then
    Seq.upd ann t (match Seq.index ann t with None -> Some a | Some b -> Some (join a b))
  else ann

let flow (ann: annot) (p: prog) (pc: nat{pc < Seq.length p}) (a: ats) : annot =
  match Seq.index p pc with
  | Op i -> (match op_post a i with Some a' -> add_in ann (pc + 1) a' | None -> ann)
  | LdxW dst _ _ -> add_in ann (pc + 1) (aupd a dst (ASc u32iv))
  | Jcc w c dst src off ->
    let add_opt (ann: annot) (t: nat) (o: option ats) = match o with Some a -> add_in ann t a | None -> ann in
    add_opt (add_opt ann (pc + 1 + off) (refine w c dst src true a)) (pc + 1) (refine w c dst src false a)
  | Ja off -> add_in ann (pc + 1 + off) a
  | Exit -> ann

let rec infer_from (p: prog) (ann: annot{Seq.length ann = Seq.length p}) (pc: nat)
  : Tot (r:annot{Seq.length r = Seq.length p}) (decreases (Seq.length p - pc)) =
  if pc >= Seq.length p then ann
  else
    let ann' = match Seq.index ann pc with
               | Some a -> flow ann p pc a
               | None -> ann in
    infer_from p ann' (pc + 1)

let infer (p: prog) : r:annot{Seq.length r = Seq.length p} =
  if Seq.length p = 0 then Seq.empty
  else infer_from p (Seq.upd (Seq.create (Seq.length p) None) 0 (Some a0)) 0

(* ------------------------------------------------------------------ *)
(* build: compile, infer, check                                         *)
(* ------------------------------------------------------------------ *)

noeq type built = {
  b_type : ptype;
  b_code : list insn;
  b_prog : prog;
  b_ann  : annot;
}

(* Some b only if the verified checker accepts; then b is safe (Keel.Check.soundness) *)
let build (t: ptype) (b: list stmt) : option (x:built{accepts x.b_type x.b_prog x.b_ann}) =
  match comp_block b with
  | None -> None
  | Some code ->
    let p = Seq.seq_of_list code in
    let ann = infer p in
    if accepts t p ann then Some ({ b_type = t; b_code = code; b_prog = p; b_ann = ann }) else None

let built_safe (x: built{accepts x.b_type x.b_prog x.b_ann}) (e: env{e.pt == x.b_type})
  : Lemma (~(Stuck? (run e x.b_prog init))) =
  soundness x.b_type x.b_prog x.b_ann e
