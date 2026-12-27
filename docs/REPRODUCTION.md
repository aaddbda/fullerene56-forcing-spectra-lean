# Reproduction Guide

## Prerequisites

- **C/C++:** `gcc` (with `-std=gnu89` for unmodified third-party `buckygen.c`) and `g++` (C++17 + OpenMP).
- **Python:** Python 3.11+ with `numpy`, `scipy` (HiGHS LP/MILP), and `python-sat` (`PySAT`, `RC2`, `Glucose3`).
- **Lean 4:** `leanprover/lean4:v4.36.0` on `PATH` (pure core/Std, zero Mathlib).
- **LaTeX (optional, for `--paper`):** `tectonic`.

## Non-Mutating Verification Modes

Run from the root of `track9_fullerene56_forcing/`:

```bash
bash verify.sh --quick   # SHA-256 + report56 --check + Lean 4.36.0 audit
bash verify.sh --check   # Adds C++17 C20-C40 rebuild + independent_verify + nanotubes56 + ipr_census
bash verify.sh --paper   # Adds clean tectonic PDF rebuild in a temp dir with zero-warning gate
```

## Regenerating Outputs from Scratch

```bash
# 1. Exhaustive C20-C48 summary + Kasteleyn Pfaffian PM cross-check (541 isomers)
.venv/bin/python -B src/report56.py --write

# 2. Capped nanotube families -> results/nanotubes56.json
.venv/bin/python -B src/nanotubes56.py --write

# 3. IPR fullerene census (C60-C80) -> results/ipr_census.json
.venv/bin/python -B src/ipr_census.py --write

# 4. Engine B independent cross-verification -> results/independent_verify.json
.venv/bin/python -B src/independent_verify.py --write

# 5. Regenerate Lean 4.36.0 proof certificates & audit axioms
PYTHONPATH=src .venv/bin/python -B src/gen_lean_certs.py
bash src/lean.sh /tmp/t9_lean_check
cp /tmp/t9_lean_check/axioms.txt logs/axioms.txt
rm -rf /tmp/t9_lean_check

# 6. Rebuild manuscript PDF cleanly
cd paper && tectonic -C --reruns 2 --keep-logs fullerene56_forcing.tex
```

Note: `src/third_party/buckygen.c` and `src/third_party/splay.c` are unmodified third-party sources (Brinkmann–Goedgebeur–McKay 2012) and are compiled into a temporary directory during verification.
