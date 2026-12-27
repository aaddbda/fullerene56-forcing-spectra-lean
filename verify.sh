#!/usr/bin/env bash
set -euo pipefail

MODE=${1:---quick}
case "$MODE" in
  --quick|--check|--paper) ;;
  *)
    echo "usage: $0 [--quick|--check|--paper]" >&2
    exit 2
    ;;
esac

ROOT=$(cd "$(dirname "$0")" && pwd)
cd "$ROOT"

TMP=$(mktemp -d "${TMPDIR:-/tmp}/t9_verify.XXXXXX")
trap 'rm -rf "$TMP"' EXIT

PY="$ROOT/.venv/bin/python"
if [[ ! -x "$PY" ]]; then
  PY=python3
fi

sha256sum -c --quiet SHA256SUMS.txt

echo "[1/4] Verifying C20-C48 summary and Kasteleyn PM counts (541 isomers)..."
"$PY" -B src/report56.py --check

echo "[2/4] Compiling and auditing Lean 4.36.0 pure-core formalization..."
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
bash src/lean.sh "$TMP/lean"
diff -u logs/axioms.txt "$TMP/lean/axioms.txt"

if [[ "$MODE" == "--check" || "$MODE" == "--paper" ]]; then
  echo "[3/4] Rebuilding C20-C40 census and running Engine B / nanotube / IPR checks..."
  gcc -O3 -std=gnu89 -w src/third_party/buckygen.c -o "$TMP/buckygen"
  g++ -O3 -std=c++17 -fopenmp -Wall -Wextra -Werror src/fullerene_forcing.cpp -o "$TMP/fullerene_forcing"
  first=1
  : > "$TMP/census_20_40.csv"
  for f in 12 14 15 16 17 18 19 20 21 22; do
    "$TMP/buckygen" "$f" 2>/dev/null | "$TMP/fullerene_forcing" --full --orbits > "$TMP/one.csv"
    if [[ "$first" -eq 1 ]]; then
      cat "$TMP/one.csv" > "$TMP/census_20_40.csv"
      first=0
    else
      tail -n +2 "$TMP/one.csv" >> "$TMP/census_20_40.csv"
    fi
  done
  cmp -s results/census_20_40.csv "$TMP/census_20_40.csv" || {
    echo "ERROR: census_20_40.csv mismatch" >&2
    exit 1
  }
  "$PY" -B src/independent_verify.py --check
  "$PY" -B src/nanotubes56.py --check
  "$PY" -B src/ipr_census.py --check
else
  echo "[3/4] Skipping full census/Engine B/IPR checks (pass --check or --paper)."
fi

if [[ "$MODE" == "--paper" ]]; then
  echo "[4/4] Recompiling LaTeX manuscript in isolated temp directory..."
  mkdir -p "$TMP/paper"
  cp paper/fullerene56_forcing.tex paper/refs.bib "$TMP/paper/"
  (
    cd "$TMP/paper"
    tectonic -C --reruns 2 --keep-logs fullerene56_forcing.tex >/dev/null
    if grep -E "Overfull|Underfull|Warning:|undefined|Missing character:" fullerene56_forcing.log; then
      echo "LaTeX log warnings detected!" >&2
      exit 1
    fi
    test -s fullerene56_forcing.pdf
  )
  if command -v pdftotext >/dev/null 2>&1; then
    pdftotext -layout paper/fullerene56_forcing.pdf "$TMP/paper_orig.txt"
    pdftotext -layout "$TMP/paper/fullerene56_forcing.pdf" "$TMP/paper_new.txt"
    cmp -s "$TMP/paper_orig.txt" "$TMP/paper_new.txt" || {
      echo "ERROR: pdftotext layout mismatch against paper/fullerene56_forcing.pdf" >&2
      exit 1
    }
  fi
else
  echo "[4/4] Skipping LaTeX recompile (pass --paper to rebuild PDF)."
fi

sha256sum -c --quiet SHA256SUMS.txt
echo "PASS ($MODE, hashes unchanged)"
