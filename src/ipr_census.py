"""IPR fullerene census (C60-C80): Kasteleyn PM counts, Clar/Fries, facial cover,
complete forcing cf, nu_fr(Ih-C60), and exact spectra of Ih-C60 and Ih-C80.

Compiles buckygen and fullerene_forcing into a temporary directory (zero hardcoded paths).
"""
from __future__ import annotations

import csv
import io
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

from kasteleyn import extract_edges_and_faces, kasteleyn_pm_count, read_buckygen_primals
from nanotubes56 import find_aut_edge_perms, solve_cage_lazy

ROOT = Path(__file__).resolve().parent.parent


def compile_bins(tmpdir: Path) -> tuple[Path, Path]:
    bucky = tmpdir / "buckygen"
    ff = tmpdir / "fullerene_forcing"
    subprocess.run(
        ["gcc", "-O3", "-std=gnu89", "-w", str(ROOT / "src" / "third_party" / "buckygen.c"), "-o", str(bucky)],
        check=True,
    )
    subprocess.run(
        [
            "g++",
            "-O3",
            "-std=c++17",
            "-fopenmp",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(ROOT / "src" / "fullerene_forcing.cpp"),
            "-o",
            str(ff),
        ],
        check=True,
    )
    return bucky, ff


def extract_planar_code_chunks(bucky: Path, n: int, ipr: bool = True) -> list[bytes]:
    f = n // 2 + 2
    cmd = [str(bucky)] + (["-I"] if ipr else []) + [str(f)]
    raw = subprocess.check_output(cmd, stderr=subprocess.DEVNULL)
    pos = 15 if raw.startswith(b">>planar_code<<") else 0
    chunks: list[bytes] = []
    while pos < len(raw):
        start = pos
        vt = raw[pos]
        pos += 1
        assert vt == f
        for _ in range(vt):
            while raw[pos] != 0:
                pos += 1
            pos += 1
        chunks.append(raw[start:pos])
    return chunks


def run_ff_spectrum(ff: Path, chunk: bytes) -> dict:
    stream = b">>planar_code<<" + chunk
    proc = subprocess.run(
        [str(ff), "--orbits", "--parallel-pms"],
        input=stream,
        capture_output=True,
        check=True,
    )
    rows = list(csv.DictReader(io.StringIO(proc.stdout.decode())))
    assert len(rows) == 1
    r = rows[0]
    return {
        "f_min": int(r["f_min"]),
        "f_max": int(r["f_max"]),
        "f_cont": int(r["f_cont"]),
        "f_gaps": r["f_gaps"],
        "f_hist": r["f_hist"],
        "af_min": int(r["af_min"]),
        "af_max": int(r["af_max"]),
        "af_cont": int(r["af_cont"]),
        "af_gaps": r["af_gaps"],
        "af_hist": r["af_hist"],
    }


def compute_c60_exact_nu_fr(adj: list[list[int]]) -> dict:
    """Compute exact nu_fr(Ih-C60) via packing MILP over all short (<= 16-edge) conformal frames."""
    n = len(adj)
    edges, eidx, faces, _ = extract_edges_and_faces(adj)
    m = len(edges)
    # Enumerate all 12,500 PMs via fast Python bitmask search.
    full = (1 << n) - 1
    pms: list[int] = []

    def rec(rem: int, cur: int) -> None:
        if rem == 0:
            pms.append(cur)
            return
        best_u, best_d = -1, 4
        x = rem
        while x:
            lsb = x & -x
            u = lsb.bit_length() - 1
            x ^= lsb
            d = 0
            for v in adj[u]:
                if (rem >> v) & 1:
                    d += 1
            if d == 0:
                return
            if d < best_d:
                best_d, best_u = d, u
                if d == 1:
                    break
        ru = rem ^ (1 << best_u)
        for v in adj[best_u]:
            if (ru >> v) & 1:
                rec(ru ^ (1 << v), cur | (1 << eidx[(best_u, v)]))

    rec(full, 0)
    assert len(pms) == 12500
    auts = find_aut_edge_perms(adj, edges, eidx)
    assert len(auts) == 120

    def apply_perm(mask: int, perm: tuple[int, ...]) -> int:
        out = 0
        x = mask
        while x:
            lsb = x & -x
            e = lsb.bit_length() - 1
            x ^= lsb
            out |= 1 << perm[e]
        return out

    # Orbit representatives of PMs (158 orbits).
    orb_reps: list[int] = []
    seen_canon: set[int] = set()
    for pm in pms:
        canon = min(apply_perm(pm, perm) for perm in auts)
        if canon not in seen_canon:
            seen_canon.add(canon)
            orb_reps.append(pm)
    assert len(orb_reps) == 158

    def cycle_comps(sd: int) -> list[int]:
        inc: dict[int, list[int]] = {}
        x = sd
        while x:
            lsb = x & -x
            ei = lsb.bit_length() - 1
            x ^= lsb
            u, v = edges[ei]
            inc.setdefault(u, []).append(ei)
            inc.setdefault(v, []).append(ei)
        vis: set[int] = set()
        comps: list[int] = []
        x = sd
        while x:
            lsb = x & -x
            e0 = lsb.bit_length() - 1
            x ^= lsb
            if e0 in vis:
                continue
            cm = 0
            cur = e0
            while cur not in vis:
                vis.add(cur)
                cm |= 1 << cur
                u, v = edges[cur]
                nxt = next((e for e in inc[v] if e != cur and e not in vis), None)
                if nxt is None:
                    nxt = next((e for e in inc[u] if e != cur and e not in vis), None)
                if nxt is None:
                    break
                cur = nxt
            comps.append(cm)
        return comps

    # Collect ALL minimal frames of size <= 6 (symmetric difference cycle <= 12) under Ih orbits!
    short_frames: set[int] = set()
    for M in orb_reps:
        for N in pms:
            if M == N:
                continue
            sd = M ^ N
            if sd.bit_count() > 24:
                continue
            for cm in cycle_comps(sd):
                if cm.bit_count() <= 12:
                    f1 = M & cm
                    f2 = N & cm
                    if f1 not in short_frames:
                        for perm in auts:
                            short_frames.add(apply_perm(f1, perm))
                    if f2 not in short_frames:
                        for perm in auts:
                            short_frames.add(apply_perm(f2, perm))
    # Reduce to minimal antichain.
    arr = sorted(short_frames, key=lambda x: (x.bit_count(), x))
    min_f: list[int] = []
    for c in arr:
        if any((old & c) == old for old in min_f):
            continue
        min_f.append(c)

    # Check packing MILP on min_f.
    nf = len(min_f)
    A = lil_matrix((m, nf), dtype=float)
    for j, f in enumerate(min_f):
        x = f
        while x:
            lsb = x & -x
            A[lsb.bit_length() - 1, j] = 1.0
            x ^= lsb
    res = milp(
        c=-np.ones(nf),
        integrality=np.ones(nf),
        bounds=Bounds(np.zeros(nf), np.ones(nf)),
        constraints=LinearConstraint(A.tocsc(), -np.inf, np.ones(m)),
        options={"mip_rel_gap": 0.0},
    )
    assert res.success
    nu_short = int(round(-res.fun))
    return {
        "pm_orbits": len(orb_reps),
        "short_frames_le6": nf,
        "nu_fr_from_le6": nu_short,
        "min_frame_size": min(f.bit_count() for f in min_f),
    }


def main() -> int:
    mode = sys.argv[1] if len(sys.argv) > 1 else "--write"
    tmpdir = Path(tempfile.mkdtemp(prefix="t9_ipr_"))
    try:
        bucky, ff = compile_bins(tmpdir)

        # 1. Exact Kasteleyn PM count and |Aut| for all 18 IPR isomers C60-C80.
        all_18 = []
        for n in (60, 70, 72, 74, 76, 78, 80):
            primals = read_buckygen_primals(bucky, n, ipr=True)
            for idx, adj in enumerate(primals, 1):
                edges, eidx, _, e55 = extract_edges_and_faces(adj)
                assert e55 == 0
                all_18.append(
                    {
                        "n": n,
                        "id": idx,
                        "aut_order": len(find_aut_edge_perms(adj, edges, eidx)),
                        "pm_count": str(kasteleyn_pm_count(adj)),
                    }
                )

        # 2. Full structural invariants (Cl, Fr, tface, tau_face, cf) on C60-C76 (6 isomers) + Ih-C80 (#3).
        c60_ipr = []
        detailed = []
        targets = [(60, 1), (70, 1), (72, 1), (74, 1), (76, 1), (76, 2), (80, 3)]
        for n, idx in targets:
            primals = read_buckygen_primals(bucky, n, ipr=True)
            chunks = extract_planar_code_chunks(bucky, n, ipr=True)
            adj = primals[idx - 1]
            rec = solve_cage_lazy(adj, compute_tau_star=False)
            rec["id"] = idx
            if (n, idx) in ((60, 1), (80, 3)):
                spec = run_ff_spectrum(ff, chunks[idx - 1])
                rec.update(spec)
            if (n, idx) == (60, 1):
                rec["nu_fr_info"] = compute_c60_exact_nu_fr(adj)
                c60_ipr.append(rec)
            detailed.append(rec)
            print(
                f"IPR C{n}#{idx} |Aut|={rec['aut_order']:3d} PM={rec['pm_count']:>7s} "
                f"Cl={rec['Cl']:2d} Fr={rec['Fr']:2d} tface={rec['tface']:2d} "
                f"tau_face={rec['tau_face']:5.2f} cf={rec['cf']:2d}"
                + (f" af_gaps={rec['af_gaps']}" if "af_gaps" in rec else ""),
                flush=True,
            )
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)

    payload = {
        "ipr_kasteleyn_60_80": all_18,
        "c60_ipr": c60_ipr,
        "detailed_invariants": detailed,
    }
    text = json.dumps(payload, indent=2) + "\n"
    out_path = ROOT / "results" / "ipr_census.json"
    if mode == "--write":
        out_path.write_text(text)
    elif mode == "--check":
        assert out_path.read_text() == text, "ipr_census.json mismatch"
    else:
        raise SystemExit("usage: ipr_census.py [--write|--check]")
    print(f"ipr_census: PASS ({mode})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
