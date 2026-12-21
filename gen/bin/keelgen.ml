(* keelgen: print a Keel v2 suite (extracted from fstar/Keel.Suite.fst) as tsv.
   keelgen         C1 programs + negatives
   keelgen sweep   ALU sweep (every op, both widths, reg/imm, 64-bit operands)
   keelgen jsweep  jump sweep (11 conditions x {64,32} x {reg, 5 imms}, bitmask of outcomes) *)
let () =
  let a = if Array.length Sys.argv > 1 then Sys.argv.(1) else "" in
  print_string (if a = "sweep" then Keel_Suite.sweep_tsv ()
                else if a = "jsweep" then Keel_Suite.jsweep_tsv ()
                else Keel_Suite.tsv ())
