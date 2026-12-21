# Keel v2 suite generator: F* -> OCaml extraction -> keelgen -> suite tsv
# (run in VM test-clone after: eval $(opam env --switch=default))
FSTAR_OUT := ../fstar/out

suite: build
	./_build/default/bin/keelgen.exe > c1.suite.tsv
	./_build/default/bin/keelgen.exe sweep > sweep.suite.tsv
	./_build/default/bin/keelgen.exe jsweep > jsweep.suite.tsv
	@echo "wrote c1.suite.tsv ($$(grep -c . c1.suite.tsv) lines), sweep.suite.tsv ($$(grep -c . sweep.suite.tsv) lines)"

build:
	$(MAKE) -C ../fstar extract2
	cp $(FSTAR_OUT)/Ebpf_*.ml $(FSTAR_OUT)/Keel_*.ml bin/
	dune build

.PHONY: suite build
