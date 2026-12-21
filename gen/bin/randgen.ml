(* randgen: seeded random Keel.Lang programs (UNTRUSTED generator).

   The generator is biased toward programs Keel's checker accepts: it tracks initialized
   registers, guards register divisors, masks register shift amounts, and makes r0 a scalar
   before every return. It does not decide safety. Each program goes through the extracted
   Keel_Suite.pos_line_on, which calls Keel_Lang.build: the verified checker emits the program
   only if it accepts it, and the expected r0 per vector comes from Keel_Core.run (the F*
   semantics). A program the checker rejects is printed as a REJECT line and never loaded. *)

module A = Ebpf_Ast
module L = Keel_Lang
module C = Keel_Core

let st = ref (Random.State.make [| 0 |])
let rnd n = Random.State.int !st n
let pick l = List.nth l (rnd (List.length l))
let chance p = Random.State.float !st 1.0 < p

let i32 n = Stdint.Int32.of_int n
let z = Z.of_int

let scratch = [A.R0; A.R2; A.R3; A.R4; A.R5; A.R6; A.R7; A.R8; A.R9]
let widths = [A.W64; A.W32]
let conds = [C.JEQ; C.JNE; C.JGT; C.JGE; C.JLT; C.JLE; C.JSET; C.JSGT; C.JSGE; C.JSLT; C.JSLE]
let ops = [A.ADD; A.SUB; A.MUL; A.DIV; A.SDIV; A.MOD; A.SMOD; A.AND; A.OR; A.XOR; A.LSH; A.RSH; A.ARSH]

let imms = [0; 1; 2; 3; 7; 10; 31; 32; 63; 100; 255; 1000; 65535; 0x7fffffff; -1; -2; -7; -100; -0x80000000]
let rand_imm () = if chance 0.7 then pick imms else rnd 2000 - 1000

module RS = Set.Make (struct type t = A.reg let compare = compare end)

let pick_init (init : RS.t) = pick (RS.elements init)
let fresh_dst () = pick scratch

let mov w d o = L.Do (A.Mov (w, d, o))
let alu w op d o = L.Do (A.Alu (w, op, d, o))

let is_divmod op = List.mem op [A.DIV; A.SDIV; A.MOD; A.SMOD]
let is_shift op = List.mem op [A.LSH; A.RSH; A.ARSH]

(* one ALU statement (plus the guard it needs in Strict mode) on an initialized dst *)
let gen_alu init =
  let w = pick widths and op = pick ops and d = pick_init init in
  let bits = (match w with A.W64 -> 64 | A.W32 -> 32) in
  if chance 0.5 && RS.cardinal init > 1 then begin
    let s = pick (List.filter (fun r -> r <> d) (RS.elements init)) in
    let guard =
      if is_divmod op then
        (match w with
         | A.W64 -> [L.If (A.W64, C.JEQ, s, A.OpImm (i32 0), [mov A.W64 s (A.OpImm (i32 1))], [])]
         | A.W32 -> [mov A.W32 s (A.OpReg s);
                     L.If (A.W64, C.JEQ, s, A.OpImm (i32 0), [mov A.W64 s (A.OpImm (i32 1))], [])])
      else if is_shift op then [alu A.W64 A.AND s (A.OpImm (i32 (bits - 1)))]
      else [] in
    guard @ [alu w op d (A.OpReg s)]
  end else begin
    let k =
      if is_shift op then rnd bits
      else if is_divmod op then (let v = rand_imm () in if v = 0 then 3 else v)
      else rand_imm () in
    [alu w op d (A.OpImm (i32 k))]
  end

let gen_unary init =
  let d = pick_init init in
  match rnd 4 with
  | 0 -> [L.Do (A.Neg (pick widths, d))]
  | 1 -> let s = pick_init init in
         let w = pick widths in
         let sz = (match w with A.W64 -> pick [A.SX8; A.SX16; A.SX32] | A.W32 -> pick [A.SX8; A.SX16]) in
         [L.Do (A.MovSX (w, sz, fresh_dst (), s))]
  | 2 -> [L.Do (A.Swap (pick [A.ToLE; A.ToBE; A.Bswap], pick [A.SW16; A.SW32; A.SW64], d))]
  | _ -> [mov (pick widths) (fresh_dst ()) (A.OpReg (pick_init init))]

(* make r0 a scalar and return *)
let ret init =
  let set_r0 =
    if RS.mem A.R0 init && chance 0.6 then []
    else if chance 0.7 && not (RS.is_empty init) then [mov A.W64 A.R0 (A.OpReg (pick_init init))]
    else [mov A.W64 A.R0 (A.OpImm (i32 (rand_imm ())))] in
  set_r0 @ [L.Ret]

(* a block of statements; returns (stmts, initialized after, ends in return) *)
let rec gen_block t depth n init =
  if n = 0 then ([], init, false)
  else
    let (s, init', rets) = gen_stmt t depth init in
    if rets then (s, init', true)
    else
      let (rest, init'', r) = gen_block t depth (n - 1) init' in
      (s @ rest, init'', r)

and gen_stmt t depth init =
  let has = not (RS.is_empty init) in
  match rnd 10 with
  | 0 | 1 ->
    let d = fresh_dst () in
    let s = if t = C.SocketFilter && chance 0.1 then L.Len d else L.In (d, z (rnd 5)) in
    ([s], RS.add d init, false)
  | 2 | 3 | 4 when has ->
    (gen_alu init, init, false)
  | 5 when has ->
    let ss = gen_unary init in
    let init' = List.fold_left (fun acc s -> match s with
        | L.Do (A.MovSX (_, _, d, _)) | L.Do (A.Mov (_, d, _)) -> RS.add d acc
        | _ -> acc) init ss in
    (ss, init', false)
  | 6 | 7 | 8 when has && depth < 3 ->
    let w = pick widths and c = pick conds and d = pick_init init in
    let src = if chance 0.5 && RS.cardinal init > 1 then A.OpReg (pick_init init)
              else A.OpImm (i32 (rand_imm ())) in
    let (tb, ti, tr) = gen_block t (depth + 1) (1 + rnd 3) init in
    let (eb, ei, er) = if chance 0.3 then ([], init, false) else gen_block t (depth + 1) (1 + rnd 3) init in
    let tb, ti, tr = if (not tr) && chance 0.25 then (tb @ ret ti, ti, true) else (tb, ti, tr) in
    let init' =
      if tr && er then init
      else if tr then ei
      else if er then ti
      else RS.inter ti ei in
    ([L.If (w, c, d, src, tb, eb)], init', tr && er)
  | _ when has && chance 0.2 -> (ret init, init, true)
  | _ ->
    let d = fresh_dst () in
    ([L.In (d, z (rnd 5))], RS.add d init, false)

let gen_prog t =
  let (b, init, rets) = gen_block t 0 (4 + rnd 8) RS.empty in
  if rets then b else b @ ret init

(* ------------------------------------------------------------------ *)
(* mutations: one rule-breaking edit per program (mode "mut")          *)
(* ------------------------------------------------------------------ *)

(* map over every statement, nested blocks included, with a chance to rewrite *)
let rec map_block f (b : L.stmt Prims.list) : L.stmt Prims.list =
  List.concat_map (fun s ->
    match s with
    | L.If (w, c, d, o, tb, eb) -> f (L.If (w, c, d, o, map_block f tb, map_block f eb))
    | _ -> f s) b

let is_guard = function
  | L.If (A.W64, C.JEQ, s, A.OpImm k, [L.Do (A.Mov (A.W64, s', A.OpImm _))], []) ->
    s = s' && Stdint.Int32.to_int k = 0
  | _ -> false
let is_mask = function
  | L.Do (A.Alu (A.W64, A.AND, _, A.OpImm k)) -> let k = Stdint.Int32.to_int k in k = 63 || k = 31
  | _ -> false

let rec count p b = List.fold_left (fun n s -> n + (if p s then 1 else 0) +
  (match s with L.If (_, _, _, _, tb, eb) -> count p tb + count p eb | _ -> 0)) 0 b

(* drop the k-th statement satisfying p *)
let drop_nth p k b =
  let i = ref (-1) in
  map_block (fun s -> if p s then (incr i; if !i = k then [] else [s]) else [s]) b

let rec uses_r9 b = List.exists (fun s -> match s with
  | L.In (d, _) | L.Len d -> d = A.R9
  | L.Do (A.Alu (_, _, d, o)) | L.Do (A.Mov (_, d, o)) -> d = A.R9 || o = A.OpReg A.R9
  | L.Do (A.Neg (_, d)) | L.Do (A.Swap (_, _, d)) -> d = A.R9
  | L.Do (A.MovSX (_, _, d, s)) -> d = A.R9 || s = A.R9
  | L.If (_, _, d, o, tb, eb) -> d = A.R9 || o = A.OpReg A.R9 || uses_r9 tb || uses_r9 eb
  | _ -> false) b

let rec uses_r0_anywhere b = List.exists (fun s -> match s with
  | L.In (d, _) | L.Len d -> d = A.R0
  | L.Do (A.Alu (_, _, d, _)) | L.Do (A.Mov (_, d, _)) | L.Do (A.Neg (_, d)) | L.Do (A.Swap (_, _, d))
  | L.Do (A.MovSX (_, _, d, _)) -> d = A.R0
  | L.If (_, _, _, _, tb, eb) -> uses_r0_anywhere tb || uses_r0_anywhere eb
  | _ -> false) b

(* returns (mutation name, mutated block) or None if this mutation does not apply *)
let mutate b =
  match rnd 5 with
  | 0 -> let n = count is_guard b in
         if n = 0 then None else Some ("drop_div_guard", drop_nth is_guard (rnd n) b)
  | 1 -> let n = count is_mask b in
         if n = 0 then None else Some ("drop_shift_mask", drop_nth is_mask (rnd n) b)
  | 2 -> if uses_r9 b then None
         else Some ("read_uninit_r9", L.Do (A.Alu (A.W64, A.ADD, A.R0, A.OpReg A.R9)) :: b)
  | 3 -> Some ("clobber_ctx", L.Do (A.Mov (A.W64, A.R1, A.OpImm (i32 0))) :: L.In (A.R2, z 0) :: b)
  | _ -> (* return without setting r0: strip r0 setup before the final return *)
         (match List.rev b with
          | L.Ret :: L.Do (A.Mov (A.W64, A.R0, _)) :: rest when not (List.exists (fun s -> match s with
              | L.In (A.R0, _) | L.Len A.R0 -> true | L.Do (A.Mov (_, A.R0, _)) -> true | _ -> false) rest)
              && not (uses_r0_anywhere rest) -> Some ("ret_r0_uninit", List.rev (L.Ret :: rest))
          | _ -> None)


let emit name t b why =
  let line = Keel_Suite.pos_line_on Keel_Suite.vectors (name, t, b) in
  if String.length line > 7 && String.sub line (String.length line - 7) 7 = "REJECT\n" then
    (match L.comp_block b with
     | Some code ->
       Printf.printf "%s\t%s\t-\t%s\tneg\treject\t%s\n" name (Keel_Encode.hex code)
         (Z.to_string (C.ptype_num t)) why
     | None -> print_string line)
  else print_string line

let () =
  let mode_mut = Array.length Sys.argv > 3 && Sys.argv.(3) = "mut" in
  let seed = int_of_string Sys.argv.(1) and n = int_of_string Sys.argv.(2) in
  st := Random.State.make [| seed |];
  print_string "# name\thex\texpected\tprog_type\tkind\tchecker\n";
  let i = ref 0 and tries = ref 0 in
  while !i < n && !tries < 50 * n do
    incr tries;
    let t = if chance 0.8 then C.SocketFilter else C.SchedCls in
    let b = gen_prog t in
    if not mode_mut then begin
      emit (Printf.sprintf "r%d_%04d" seed !i) t b "random program the checker rejects"; incr i
    end else
      match mutate b with
      | Some (m, b') ->
        emit (Printf.sprintf "m%d_%04d_%s" seed !i m) t b' ("mutation " ^ m); incr i
      | None -> ()
  done
