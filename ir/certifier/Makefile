# Keel DSL front end (bpfc). Depends on the F* OCaml extraction (../../fstar/out).
# The irc certifier was archived on branch keel-v1-archive (Keel v2: the toolchain signs,
# no proof certificate is shipped).
FSTAR_OUT := ../../fstar/out

# Copy the extracted verified modules in, then build.
setup:
	@test -f $(FSTAR_OUT)/Ebpf_Emit.ml || \
	  (echo "run 'make extract' in ../../fstar first" && exit 1)
	cp $(FSTAR_OUT)/Ebpf_*.ml bin/

build: setup
	dune build

# bpfc — write the DSL corpus (bytecode + expected results) to ../examples/corpus
corpus: build
	./_build/default/bin/bpfc.exe

clean:
	rm -rf _build bin/Ebpf_*.ml

.PHONY: setup build corpus clean
