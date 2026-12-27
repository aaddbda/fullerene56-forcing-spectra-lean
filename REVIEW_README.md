# Reviewer Quick-Start Guide

This self-contained package contains the manuscript, reproducible computational artifacts, dual-engine verifiers, and pure-core Lean `4.36.0` proofs for *"Anti-forcing spectrum gaps, frame packing, and complete forcing in real carbon $`(5,6)`$-fullerenes"*.

## Suggested Inspection Order

1. **Manuscript:** [paper/fullerene56_forcing.pdf](paper/fullerene56_forcing.pdf) (source: `paper/fullerene56_forcing.tex`, bibliography: `paper/refs.bib`).
2. **Prior-art and definition audit:** [docs/OPEN_STATUS_AUDIT.md](docs/OPEN_STATUS_AUDIT.md).
3. **Formalization map:** [docs/FORMALIZATION.md](docs/FORMALIZATION.md) and [logs/axioms.txt](logs/axioms.txt) (`95` declarations audited, strictly within `{propext, Classical.choice, Quot.sound}`).
4. **Reproduction instructions:** [docs/REPRODUCTION.md](docs/REPRODUCTION.md).
5. **Automated non-mutating verification:**
   ```bash
   bash verify.sh --quick
   bash verify.sh --paper
   ```
   Both modes verify `sha256sum -c --quiet SHA256SUMS.txt` before and after running all checks in a temporary directory and leave all repository files untouched.

## Integrity

Every tracked file in this archive is listed in `SHA256SUMS.txt`. Virtual environments, bytecode caches, and temporary binaries are excluded.
