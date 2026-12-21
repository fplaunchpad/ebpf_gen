# F* verification for the PCC-eBPF arithmetic milestone.
# Module order: Ast <- Int <- Semantics <- Interval <- Check <- Sound <- Build <- Serialize
FSTAR ?= fstar.exe
CACHE := .cache
FSTAR_FLAGS := --cache_checked_modules --cache_dir $(CACHE) --already_cached 'Prims FStar' --odir out

# Keel v2: the proof-certificate modules (Formula Proof Annot CertCheck CertClaim) and the irc
# certifier are archived on branch keel-v1-archive (future work: certificates are not needed
# when the toolchain signs). v1 straight-line core below; v2 core (Keel.*) in v2/.
MODULES := Ebpf.Ast Ebpf.Int Ebpf.Semantics Ebpf.Interval Ebpf.Check Ebpf.Sound Ebpf.Build Ebpf.Serialize \
           Ebpf.Dsl Ebpf.Lower Ebpf.Emit

verify: $(addsuffix .checked,$(MODULES))

# manifest for the differential harness (tactic-print bridge)
manifest: verify
	$(FSTAR) $(FSTAR_FLAGS) Ebpf.Dump.fst | python3 ../harness/gen_manifest.py > ../harness/manifest.tsv
	cat ../harness/manifest.tsv

%.checked: %.fst | $(CACHE)
	$(FSTAR) $(FSTAR_FLAGS) $<

$(CACHE):
	mkdir -p $(CACHE)

# OCaml extraction of all pipeline modules (needs opam fstar.lib).
# Produces out/Ebpf_*.ml consumed by ir/certifier (bpfc).
extract: | $(CACHE)
	$(FSTAR) $(FSTAR_FLAGS) --codegen OCaml \
	  --extract 'Ebpf.Ast Ebpf.Int Ebpf.Semantics Ebpf.Interval Ebpf.Check Ebpf.Serialize Ebpf.Dsl Ebpf.Lower Ebpf.Emit' \
	  Ebpf.Check.fst Ebpf.Serialize.fst Ebpf.Emit.fst

clean:
	rm -rf $(CACHE) out

# ---- Keel v2 (C1: jumps, ctx inputs; docs: prevail-signed docs/CBC-ROADMAP.md) ----
V2 := Keel.Core Keel.Check Keel.Encode Keel.Lang Keel.Suite
verify2: verify $(addsuffix .checked,$(V2))

# OCaml extraction of the v2 suite generator, consumed by ../gen (make -C ../gen suite)
extract2: verify2
	$(FSTAR) $(FSTAR_FLAGS) --codegen OCaml \
	  --extract 'Ebpf.Ast Ebpf.Int Ebpf.Semantics Ebpf.Interval Ebpf.Check Ebpf.Sound Ebpf.Serialize Keel' \
	  Keel.Suite.fst

.PHONY: verify verify2 extract extract2 clean
