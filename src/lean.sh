#!/usr/bin/env bash
set -euo pipefail
dest=$1
mkdir -p "$dest"
cp lean/*.lean lean/lean-toolchain "$dest/"
cd "$dest"
export LEAN_PATH=.
lean --version | grep -F 'version 4.36.0'
while read -r keyword mod; do
  if [[ "$keyword" != import ]]; then break; fi
  echo "Lean $mod"
  lean -o "$mod.olean" "$mod.lean" > "$mod.log" || { cat "$mod.log"; exit 1; }
  if [[ -s "$mod.log" ]]; then cat "$mod.log"; exit 1; fi
done < Audit.lean
lean Audit.lean > axioms.txt || { cat axioms.txt; exit 1; }
python3 -B - <<'PY'
import re
from pathlib import Path
expected=set()
for f in Path('.').glob('*.lean'):
    s=f.read_text()
    assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b',s),f
    if f.stem=='Audit': continue
    ns=re.findall('^namespace (.*)',s,re.M)
    assert len(ns)==1
    decl=re.findall(r'^theorem ([\w.]+)',s,re.M)
    assert decl and len(re.findall(r'\btheorem\s+[\w.]+',s))==len(decl),f
    expected|={ns[0]+'.'+x for x in decl}
printed=re.findall(r'^#print axioms ([\w.]+)$',Path('Audit.lean').read_text(),re.M)
assert set(printed)==expected and len(printed)==len(expected)
verified=[]
for l in Path('axioms.txt').read_text().splitlines():
    match=re.fullmatch(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",l)
    assert match,l
    verified.append(match[1])
    if match[2]:
        assert set(match[2].split(', '))<={'propext','Classical.choice','Quot.sound'}
assert verified==printed
print('Lean axiom checks:',len(verified))
PY
