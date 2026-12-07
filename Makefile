LAKE ?= lake
TECTONIC ?= tectonic
JOBS ?= 4
THEOREM_AUDIT_OUTPUT ?=

.PHONY: check manifest replay paper clean
check:
	LEAN_NUM_THREADS=$(JOBS) $(LAKE) build

manifest: check
	python3 -m unittest discover -s scripts -p 'test_*.py'
	LEAN_NUM_THREADS=$(JOBS) python3 scripts/check_theorems.py $(if $(THEOREM_AUDIT_OUTPUT),--output "$(THEOREM_AUDIT_OUTPUT)")

replay: manifest
	@set -e; for module in Solidity \
		Solidity.Pilots.AliasCallRollbackResourceTests \
		Solidity.Pilots.AliasCallRollbackGroupTests \
		Solidity.Pilots.OrderAliasRollbackTests \
		Solidity.Conformance.ScalarMachineTests Solidity.Conformance.MessageCallTests \
		Solidity.Conformance.MessageOpcodeTests Solidity.Conformance.ForkFrameTests \
		Solidity.Conformance.ClosedEffects Solidity.Conformance.FunctionPruningTests; do \
		echo "Replaying $$module"; \
		LEAN_NUM_THREADS=1 $(LAKE) env leanchecker --fresh "$$module"; \
	done

paper:
	mkdir -p paper/build
	$(TECTONIC) --keep-logs --outdir paper/build paper/solidity-semantics.tex
	cp paper/build/solidity-semantics.pdf paper/solidity-semantics.pdf

clean:
	rm -rf paper/build
