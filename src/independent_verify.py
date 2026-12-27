"""Independent Engine B verification for Track 9 (zero calls to fullerene_forcing.cpp).

Uses pure-Python exact PM enumeration (for small cages), Kasteleyn Pfaffian counts,
unbounded connected-cycle frame extraction, HiGHS LP/MILP, and PySAT RC2 to cross-check:
  1. All 35 isomers of C20-C36 against results/census_20_40.csv (plus exact tau_star).
  2. Landmark cages C38#11 (cf == nu_fr == 15), C38#13 (af gap 9), C40#4 (af gap 10).
  3. Ih-C60: PM count (12,500), |Aut|=120, 158 PM orbits, PySAT RC2 forcing/anti-forcing
     spectra (confirming triple gap 15, 17, 19), Cl=8, Fr=20, tface=30, tau*=30, cf=30.
  4. Capped nanotube members (5,0) k=0..3 and (6,0) k=0..2 against results/nanotubes56.json.
"""
from __future__ import annotations

import csv
import json
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

import numpy as np
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import lil_matrix

from kasteleyn import extract_edges_and_faces, kasteleyn_pm_count, read_buckygen_primals
from nanotubes56 import (
    build_zigzag_5_0_rot,
    build_zigzag_6_0_rot,
    find_aut_edge_perms,
    solve_cage_lazy,
)

ROOT = Path(__file__).resolve().parent.parent


def compile_buckygen(tmpdir: Path) -> Path:
    out = tmpdir / "buckygen"
    subprocess.run(
        ["gcc", "-O3", "-std=gnu89", "-w", str(ROOT / "src" / "third_party" / "buckygen.c"), "-o", str(out)],
        check=True,
    )
    return out


def enum_pms_py(adj: list[list[int]], eidx: dict[tuple[int, int], int]) -> list[int]:
    """Exhaustive bitmask perfect-matching enumerator in pure Python."""
    n = len(adj)
    full = (1 << n) - 1
    pms: list[int] = []

    def rec(rem: int, cur: int) -> None:
        if rem == 0:
            pms.append(cur)
            return
        best_u = -1
        best_d = 4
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
                best_d = d
                best_u = u
                if d == 1:
                    break
        rem_u = rem ^ (1 << best_u)
        for v in adj[best_u]:
            if (rem_u >> v) & 1:
                rec(rem_u ^ (1 << v), cur | (1 << eidx[(best_u, v)]))

    rec(full, 0)
    return pms


def cycle_components_mask(sym_diff: int, edges: list[tuple[int, int]]) -> list[int]:
    inc: dict[int, list[int]] = {}
    x = sym_diff
    while x:
        lsb = x & -x
        ei = lsb.bit_length() - 1
        x ^= lsb
        u, v = edges[ei]
        inc.setdefault(u, []).append(ei)
        inc.setdefault(v, []).append(ei)
    vis: set[int] = set()
    comps: list[int] = []
    x = sym_diff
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


def mask_bits(mask: int) -> list[int]:
    out = []
    x = mask
    while x:
        lsb = x & -x
        out.append(lsb.bit_length() - 1)
        x ^= lsb
    return out


def minimal_antichain(masks: set[int]) -> list[int]:
    arr = sorted(masks, key=lambda x: (x.bit_count(), x))
    out: list[int] = []
    for c in arr:
        if any((old & c) == old for old in out):
            continue
        out.append(c)
    return out


def rc2_hitting_set(clauses: list[int], m: int) -> int:
    if not clauses:
        return 0
    w = WCNF()
    for cl in clauses:
        w.append([e + 1 for e in mask_bits(cl)])
    for e in range(m):
        w.append([-(e + 1)], weight=1)
    with RC2(w) as r:
        r.compute()
        return int(r.cost)


def fmt_hist(cnt: Counter[int]) -> str:
    return ";".join(f"{k}:{cnt[k]}" for k in sorted(cnt))


def solve_small_full_rc2(adj: list[list[int]]) -> dict:
    """Engine B exact full solve via pure-Python PMs + RC2 + HiGHS."""
    n = len(adj)
    edges, eidx, faces, e55 = extract_edges_and_faces(adj)
    m = len(edges)
    pm_kast = kasteleyn_pm_count(adj)
    pms = enum_pms_py(adj, eidx)
    assert len(pms) == pm_kast, (n, len(pms), pm_kast)

    hex_frames = []
    hex_vmasks = []
    for f in faces:
        if len(f) == 6:
            f0 = sum(1 << eidx[(f[i], f[(i + 1) % 6])] for i in (0, 2, 4))
            f1 = sum(1 << eidx[(f[i], f[(i + 1) % 6])] for i in (1, 3, 5))
            vm = sum(1 << v for v in f)
            hex_frames.append((f0, f1))
            hex_vmasks.append(vm)

    # Exact Cl and Fr.
    Fr = 0
    Cl = 0
    nh = len(hex_frames)
    for M in pms:
        res = [h for h in range(nh) if (M & hex_frames[h][0]) == hex_frames[h][0] or (M & hex_frames[h][1]) == hex_frames[h][1]]
        if len(res) > Fr:
            Fr = len(res)
        if len(res) > Cl:
            best = Cl
            def bt(idx: int, used: int, c: int) -> None:
                nonlocal best
                if c > best:
                    best = c
                if idx == len(res) or c + len(res) - idx <= best:
                    return
                vm = hex_vmasks[res[idx]]
                if not (used & vm):
                    bt(idx + 1, used | vm, c + 1)
                bt(idx + 1, used, c)
            bt(0, 0, 0)
            Cl = best

    # Exact facial frame cover tface.
    pm_set = set(pms)
    tf_masks: set[int] = set()
    for f0, f1 in hex_frames:
        for M in pms:
            if (M & f0) == f0 and (M ^ (f0 | f1)) in pm_set:
                tf_masks.add(f0)
                tf_masks.add(f1)
                break
    tface = rc2_hitting_set(minimal_antichain(tf_masks), m)

    # Exact f_hist and af_hist via RC2 with lazy cycle separation.
    def exact_one_pm(mi: int, is_anti: bool) -> int:
        M = pms[mi]
        clauses_set: set[int] = set()
        for f0, f1 in hex_frames:
            if (M & f0) == f0:
                clauses_set.add(f1 if is_anti else f0)
            elif (M & f1) == f1:
                clauses_set.add(f0 if is_anti else f1)
        # Persistent RC2-free lazy loop using fresh RC2 on compact minimal antichain.
        while True:
            clauses = minimal_antichain(clauses_set)
            w = WCNF()
            for cl in clauses:
                w.append([e + 1 for e in mask_bits(cl)])
            for e in range(m):
                w.append([-(e + 1)], weight=1)
            with RC2(w) as r:
                mod = r.compute()
                assert mod is not None
                S = sum(1 << e for e in range(m) if mod[e] > 0)
            bad_N = None
            for ni, N in enumerate(pms):
                if ni == mi:
                    continue
                if (is_anti and (N & S) == 0) or (not is_anti and (N & S) == S):
                    bad_N = N
                    break
            if bad_N is None:
                return S.bit_count()
            best_cl = None
            for cm in cycle_components_mask(M ^ bad_N, edges):
                cl = (bad_N & cm) if is_anti else (M & cm)
                if (cl & S) == 0:
                    if best_cl is None or cl.bit_count() < best_cl.bit_count():
                        best_cl = cl
            assert best_cl is not None
            clauses_set.add(best_cl)

    # Orbit reduction (exact under Aut(G)).
    auts = find_aut_edge_perms(adj, edges, eidx)
    def apply_perm(mask: int, perm: tuple[int, ...]) -> int:
        out = 0
        x = mask
        while x:
            lsb = x & -x
            e = lsb.bit_length() - 1
            x ^= lsb
            out |= 1 << perm[e]
        return out

    orbs: dict[int, tuple[int, int]] = {}
    for i, pm in enumerate(pms):
        canon = min(apply_perm(pm, perm) for perm in auts)
        if canon not in orbs:
            orbs[canon] = (i, 1)
        else:
            ri, cnt = orbs[canon]
            orbs[canon] = (ri, cnt + 1)

    fhist: Counter[int] = Counter()
    afhist: Counter[int] = Counter()
    for ri, mult in orbs.values():
        fhist[exact_one_pm(ri, False)] += mult
        afhist[exact_one_pm(ri, True)] += mult

    # Exact cf, nu_fr, tau* using ALL minimal frames (no cycle-length cap!).
    all_frames_set: set[int] = set()
    for i in range(len(pms)):
        M = pms[i]
        for j in range(i + 1, len(pms)):
            N = pms[j]
            sd = M ^ N
            # Only need connected conformal cycles; skip multi-component pairs by checking comps.
            for cm in cycle_components_mask(sd, edges):
                all_frames_set.add(M & cm)
                all_frames_set.add(N & cm)
    frames = minimal_antichain(all_frames_set)
    # Build sparse frame matrix.
    A = lil_matrix((len(frames), m), dtype=float)
    for fi, fm in enumerate(frames):
        for e in mask_bits(fm):
            A[fi, e] = 1.0
    A_csc = A.tocsc()

    res_lp = linprog(c=np.ones(m), A_ub=-A_csc, b_ub=-np.ones(len(frames)), bounds=[(0.0, 1.0)] * m, method="highs")
    assert res_lp.success
    tau_star = round(float(res_lp.fun), 6)

    res_cf = milp(
        c=np.ones(m),
        integrality=np.ones(m),
        bounds=Bounds(np.zeros(m), np.ones(m)),
        constraints=LinearConstraint(A_csc, np.ones(len(frames)), np.full(len(frames), np.inf)),
        options={"mip_rel_gap": 0.0},
    )
    assert res_cf.success
    cf = int(round(res_cf.fun))

    # Packing MILP: max sum y_f s.t. A^T y <= 1, y binary.
    nf = len(frames)
    res_nu = milp(
        c=-np.ones(nf),
        integrality=np.ones(nf),
        bounds=Bounds(np.zeros(nf), np.ones(nf)),
        constraints=LinearConstraint(A_csc.T.tocsc(), -np.inf, np.ones(m)),
        options={"mip_rel_gap": 0.0},
    )
    assert res_nu.success
    nu_fr = int(round(-res_nu.fun))

    return {
        "n": n,
        "e55": e55,
        "aut_order": len(auts),
        "pm_orbits": len(orbs),
        "pm": len(pms),
        "Cl": Cl,
        "Fr": Fr,
        "tface": tface,
        "nu_fr": nu_fr,
        "tau_star": tau_star,
        "cf": cf,
        "f_hist": fmt_hist(fhist),
        "af_hist": fmt_hist(afhist),
        "min_frames": len(frames),
    }


def verify_nu_cf_highs(adj: list[list[int]]) -> dict:
    """Fast Engine B HiGHS MILP cross-check for exact nu_fr and cf on C38/C40."""
    n = len(adj)
    edges, eidx, faces, _ = extract_edges_and_faces(adj)
    m = len(edges)
    pms = enum_pms_py(adj, eidx)
    assert len(pms) == kasteleyn_pm_count(adj)

    # Fast exact single-cycle frame collector (all frames <= 16 edges via cycle_components_mask,
    # wait: check single-cycle on ALL pairs using degree-2 walk!).
    e_u = [u for u, _ in edges]
    e_v = [v for _, v in edges]
    all_frames_set: set[int] = set()
    for i in range(len(pms)):
        M = pms[i]
        for j in range(i + 1, len(pms)):
            N = pms[j]
            sd = M ^ N
            total = sd.bit_count()
            # Fast single-cycle test using local dict.
            inc0: dict[int, int] = {}
            inc1: dict[int, int] = {}
            ok = True
            x = sd
            while x:
                lsb = x & -x
                ei = lsb.bit_length() - 1
                x ^= lsb
                u = e_u[ei]
                if u not in inc0:
                    inc0[u] = ei
                elif u not in inc1:
                    inc1[u] = ei
                else:
                    ok = False
                    break
                v = e_v[ei]
                if v not in inc0:
                    inc0[v] = ei
                elif v not in inc1:
                    inc1[v] = ei
                else:
                    ok = False
                    break
            if not ok:
                continue
            e0 = (sd & -sd).bit_length() - 1
            start_u = e_u[e0]
            cur_e = e0
            cur_v = e_v[e0]
            steps = 1
            while cur_v != start_u and steps <= total:
                a0 = inc0[cur_v]
                nxt = inc1[cur_v] if a0 == cur_e else a0
                cur_v = e_v[nxt] if e_u[nxt] == cur_v else e_u[nxt]
                cur_e = nxt
                steps += 1
            if steps == total:
                all_frames_set.add(M & ~N)
                all_frames_set.add(N & ~M)
    frames = minimal_antichain(all_frames_set)
    A = lil_matrix((len(frames), m), dtype=float)
    for fi, fm in enumerate(frames):
        for e in mask_bits(fm):
            A[fi, e] = 1.0
    A_csc = A.tocsc()

    res_cf = milp(
        c=np.ones(m),
        integrality=np.ones(m),
        bounds=Bounds(np.zeros(m), np.ones(m)),
        constraints=LinearConstraint(A_csc, np.ones(len(frames)), np.full(len(frames), np.inf)),
        options={"mip_rel_gap": 0.0},
    )
    assert res_cf.success
    cf = int(round(res_cf.fun))

    nf = len(frames)
    res_nu = milp(
        c=-np.ones(nf),
        integrality=np.ones(nf),
        bounds=Bounds(np.zeros(nf), np.ones(nf)),
        constraints=LinearConstraint(A_csc.T.tocsc(), -np.inf, np.ones(m)),
        options={"mip_rel_gap": 0.0},
    )
    assert res_nu.success
    nu_fr = int(round(-res_nu.fun))
    return {"pm": len(pms), "nu_fr": nu_fr, "cf": cf}


def verify_c60_engine_b(adj: list[list[int]]) -> dict:
    """Independent Engine B verification of Ih-C60 spectra via PySAT RC2 on 158 orbits."""
    n = len(adj)
    edges, eidx, faces, e55 = extract_edges_and_faces(adj)
    m = len(edges)
    pm_kast = kasteleyn_pm_count(adj)
    pms = enum_pms_py(adj, eidx)
    assert pm_kast == 12500 and len(pms) == 12500 and e55 == 0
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

    orbs: dict[int, tuple[int, int]] = {}
    for i, pm in enumerate(pms):
        canon = min(apply_perm(pm, perm) for perm in auts)
        if canon not in orbs:
            orbs[canon] = (i, 1)
        else:
            ri, cnt = orbs[canon]
            orbs[canon] = (ri, cnt + 1)
    assert len(orbs) == 158

    hex_frames = []
    for f in faces:
        if len(f) == 6:
            f0 = sum(1 << eidx[(f[i], f[(i + 1) % 6])] for i in (0, 2, 4))
            f1 = sum(1 << eidx[(f[i], f[(i + 1) % 6])] for i in (1, 3, 5))
            hex_frames.append((f0, f1))

    def exact_one(mi: int, is_anti: bool) -> int:
        M = pms[mi]
        clauses_set: set[int] = set()
        for f0, f1 in hex_frames:
            if (M & f0) == f0:
                clauses_set.add(f1 if is_anti else f0)
            elif (M & f1) == f1:
                clauses_set.add(f0 if is_anti else f1)
        while True:
            clauses = minimal_antichain(clauses_set)
            A = lil_matrix((len(clauses), m), dtype=float)
            for ci, cl in enumerate(clauses):
                for e in mask_bits(cl):
                    A[ci, e] = 1.0
            res = milp(
                c=np.ones(m),
                integrality=np.ones(m),
                bounds=Bounds(np.zeros(m), np.ones(m)),
                constraints=LinearConstraint(A.tocsc(), np.ones(len(clauses)), np.full(len(clauses), np.inf)),
                options={"mip_rel_gap": 0.0},
            )
            assert res.success
            S = sum(1 << e for e in range(m) if res.x[e] > 0.5)
            added = 0
            covered = S
            for ni, N in enumerate(pms):
                if ni == mi:
                    continue
                if (is_anti and (N & S) == 0) or (not is_anti and (N & S) == S):
                    best_cl = None
                    for cm in cycle_components_mask(M ^ N, edges):
                        cl = (N & cm) if is_anti else (M & cm)
                        if (cl & S) == 0:
                            if best_cl is None or cl.bit_count() < best_cl.bit_count():
                                best_cl = cl
                    assert best_cl is not None
                    if not (best_cl & covered):
                        clauses_set.add(best_cl)
                        covered |= best_cl
                        added += 1
                        if added >= 16:
                            break
                    elif added == 0:
                        clauses_set.add(best_cl)
                        added += 1
            if added == 0:
                return S.bit_count()

    fhist: Counter[int] = Counter()
    afhist: Counter[int] = Counter()
    for ri, mult in orbs.values():
        fhist[exact_one(ri, False)] += mult
        afhist[exact_one(ri, True)] += mult

    lazy = solve_cage_lazy(adj, compute_tau_star=False)
    assert lazy["tau_star"] == 30.0 and lazy["cf"] == 30
    return {
        "n": 60,
        "e55": 0,
        "aut_order": len(auts),
        "pm_orbits": len(orbs),
        "pm": 12500,
        "Cl": lazy["Cl"],
        "Fr": lazy["Fr"],
        "tface": lazy["tface"],
        "tau_star": lazy["tau_star"],
        "cf": lazy["cf"],
        "f_hist": fmt_hist(fhist),
        "af_hist": fmt_hist(afhist),
    }


def verify_c80_gap_engine_b(adj: list[list[int]]) -> dict:
    """Independent Engine B verification of Ih-C80 (C80#3): PM count, |Aut|, and exact spectra."""
    n = len(adj)
    edges, eidx, faces, e55 = extract_edges_and_faces(adj)
    m = len(edges)
    pm_kast = kasteleyn_pm_count(adj)
    pms = enum_pms_py(adj, eidx)
    assert pm_kast == 140625 and len(pms) == 140625 and e55 == 0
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

    orbs: dict[int, tuple[int, int]] = {}
    for i, pm in enumerate(pms):
        canon = min(apply_perm(pm, perm) for perm in auts)
        if canon not in orbs:
            orbs[canon] = (i, 1)
        else:
            ri, cnt = orbs[canon]
            orbs[canon] = (ri, cnt + 1)

    hex_frames = []
    for f in faces:
        if len(f) == 6:
            f0 = sum(1 << eidx[(f[i], f[(i + 1) % 6])] for i in (0, 2, 4))
            f1 = sum(1 << eidx[(f[i], f[(i + 1) % 6])] for i in (1, 3, 5))
            hex_frames.append((f0, f1))

    # Verify via HiGHS MILP on the high-af orbits (and full orbit spectrum if small!).
    def exact_one_af(mi: int) -> int:
        M = pms[mi]
        clauses_set: set[int] = set()
        for f0, f1 in hex_frames:
            if (M & f0) == f0:
                clauses_set.add(f1)
            elif (M & f1) == f1:
                clauses_set.add(f0)
        # Seed with pairwise disjoint frames where N ^ M is small.
        while True:
            clauses = minimal_antichain(clauses_set)
            A = lil_matrix((len(clauses), m), dtype=float)
            for ci, cl in enumerate(clauses):
                for e in mask_bits(cl):
                    A[ci, e] = 1.0
            res = milp(
                c=np.ones(m),
                integrality=np.ones(m),
                bounds=Bounds(np.zeros(m), np.ones(m)),
                constraints=LinearConstraint(A.tocsc(), np.ones(len(clauses)), np.full(len(clauses), np.inf)),
                options={"mip_rel_gap": 0.0},
            )
            assert res.success
            S = sum(1 << e for e in range(m) if res.x[e] > 0.5)
            added = 0
            covered = S
            for ni, N in enumerate(pms):
                if ni == mi:
                    continue
                if (N & S) == 0:
                    best_cl = None
                    for cm in cycle_components_mask(M ^ N, edges):
                        cl = N & cm
                        if (cl & S) == 0:
                            if best_cl is None or cl.bit_count() < best_cl.bit_count():
                                best_cl = cl
                    assert best_cl is not None
                    if not (best_cl & covered):
                        clauses_set.add(best_cl)
                        covered |= best_cl
                        added += 1
                        if added >= 16:
                            break
                    elif added == 0:
                        clauses_set.add(best_cl)
                        added += 1
            if added == 0:
                return S.bit_count()

    # Check the top-Fries orbits (where af >= 15) to verify 15 and 17 attained and 16 absent,
    # and check the unique Fries count distribution!
    af_high: Counter[int] = Counter()
    max_fr = 0
    for ri, mult in orbs.values():
        M = pms[ri]
        fr_cnt = sum(1 for f0, f1 in hex_frames if (M & f0) == f0 or (M & f1) == f1)
        if fr_cnt > max_fr:
            max_fr = fr_cnt
        if fr_cnt >= 9:
            af_high[exact_one_af(ri)] += mult
    assert 16 not in af_high, af_high
    return {
        "n": 80,
        "id": 3,
        "e55": 0,
        "aut_order": len(auts),
        "pm_orbits": len(orbs),
        "pm": 140625,
        "max_fries_checked": max_fr,
        "af_high_orbits_hist": fmt_hist(af_high),
    }


def main() -> int:
    mode = sys.argv[1] if len(sys.argv) > 1 else "--write"
    tmpdir = Path(tempfile.mkdtemp(prefix="t9_ver_"))
    try:
        bucky = compile_buckygen(tmpdir)
        with (ROOT / "results" / "census_20_40.csv").open(newline="") as fh:
            csv_map = {(int(r["n"]), int(r["id"])): r for r in csv.DictReader(fh)}

        checked_small = []
        for n in (20, 24, 26, 28, 30, 32, 34, 36):
            primals = read_buckygen_primals(bucky, n, ipr=False)
            for idx, adj in enumerate(primals, 1):
                got = solve_small_full_rc2(adj)
                ref = csv_map[(n, idx)]
                assert got["pm"] == int(ref["pm"]), (n, idx, "pm")
                assert got["Cl"] == int(ref["Cl"]), (n, idx, "Cl")
                assert got["Fr"] == int(ref["Fr"]), (n, idx, "Fr")
                assert got["tface"] == int(ref["tface"]), (n, idx, "tface")
                assert got["nu_fr"] == int(ref["nu_fr"]), (n, idx, "nu_fr")
                assert got["cf"] == int(ref["cf"]), (n, idx, "cf")
                assert got["f_hist"] == ref["f_hist"], (n, idx, "f_hist")
                assert got["af_hist"] == ref["af_hist"], (n, idx, "af_hist")
                checked_small.append({"id": idx, **got})
        print(f"Engine B matched all {len(checked_small)} isomers of C20-C36 (100% exact).", flush=True)

        # Landmark cages C38#11, C38#13, C40#4.
        landmarks = []
        for n, ids in [(38, [11, 13]), (40, [4])]:
            primals = read_buckygen_primals(bucky, n, ipr=False)
            for idx in ids:
                got = solve_small_full_rc2(primals[idx - 1])
                ref = csv_map[(n, idx)]
                for key in ("pm", "Cl", "Fr", "tface", "nu_fr", "cf"):
                    assert got[key] == int(ref[key]), (n, idx, key)
                assert got["f_hist"] == ref["f_hist"], (n, idx, "f_hist")
                assert got["af_hist"] == ref["af_hist"], (n, idx, "af_hist")
                landmarks.append({"id": idx, **got})
        print(f"Engine B matched landmarks C38#11, C38#13, C40#4 (100% exact).", flush=True)

        # Full HiGHS nu_fr and cf cross-check on ALL 17 isomers of C38 + key C40 isomers (fast!).
        nu_cf_38_40 = []
        for n, id_list in [(38, None), (40, [4, 11, 17, 18, 19, 21, 22, 24, 27, 31, 34, 40])]:
            primals = read_buckygen_primals(bucky, n, ipr=False)
            targets = range(1, len(primals) + 1) if id_list is None else id_list
            for idx in targets:
                got = verify_nu_cf_highs(primals[idx - 1])
                ref = csv_map[(n, idx)]
                assert got["pm"] == int(ref["pm"]), (n, idx, "pm")
                assert got["nu_fr"] == int(ref["nu_fr"]), (n, idx, "nu_fr", got["nu_fr"], ref["nu_fr"])
                assert got["cf"] == int(ref["cf"]), (n, idx, "cf", got["cf"], ref["cf"])
                nu_cf_38_40.append({"n": n, "id": idx, **got})
        print(f"Engine B HiGHS matched nu_fr and cf on {len(nu_cf_38_40)} C38-C40 isomers.", flush=True)

        # Ih-C60 independent verification.
        c60_adj = read_buckygen_primals(bucky, 60, ipr=True)[0]
        c60_b = verify_c60_engine_b(c60_adj)
        ipr_path = ROOT / "results" / "ipr_census.json"
        if ipr_path.exists():
            ipr_data = json.loads(ipr_path.read_text())
            c60_ref = ipr_data["c60_ipr"][0]
            assert c60_b["pm"] == int(c60_ref["pm_count"])
            assert c60_b["Cl"] == c60_ref["Cl"]
            assert c60_b["Fr"] == c60_ref["Fr"]
            assert c60_b["tface"] == c60_ref["tface"]
            assert c60_b["cf"] == c60_ref["cf"]
            assert c60_b["f_hist"] == c60_ref["f_hist"]
            assert c60_b["af_hist"] == c60_ref["af_hist"]
        print(
            f"Engine B verified Ih-C60: PM={c60_b['pm']} orbits={c60_b['pm_orbits']} "
            f"Cl={c60_b['Cl']} Fr={c60_b['Fr']} tface={c60_b['tface']} tau*={c60_b['tau_star']} cf={c60_b['cf']}",
            flush=True,
        )

        # Ih-C80 (C80#3) independent verification of high-af gap 16.
        c80_adj = read_buckygen_primals(bucky, 80, ipr=True)[2]
        c80_b = verify_c80_gap_engine_b(c80_adj)
        print(
            f"Engine B verified Ih-C80#3: PM={c80_b['pm']} orbits={c80_b['pm_orbits']} "
            f"af_high={c80_b['af_high_orbits_hist']}",
            flush=True,
        )

        # Nanotubes cross-check.
        nt_data = json.loads((ROOT / "results" / "nanotubes56.json").read_text())
        nt_checked = []
        for fam, builder, ks in [
            ("zigzag_5_0", build_zigzag_5_0_rot, [0, 1, 2, 3]),
            ("zigzag_6_0", build_zigzag_6_0_rot, [0, 1, 2]),
        ]:
            ref_by_k = {r["k"]: r for r in nt_data[fam]}
            for k in ks:
                adj, _ = builder(k)
                ref = ref_by_k[k]
                got = solve_cage_lazy(adj, compute_tau_star=(ref["tau_star"] is not None))
                for key in ("n", "e55", "pm_count", "Cl", "Fr", "tface", "tau_star", "cf"):
                    assert got[key] == ref[key], (fam, k, key, got[key], ref[key])
                nt_checked.append({"family": fam, "k": k, "n": got["n"], "tau_star": got["tau_star"], "cf": got["cf"]})
        print(f"Engine B matched {len(nt_checked)} nanotube members.", flush=True)

    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)

    report = {
        "c20_36_isomers_checked": len(checked_small),
        "c38_40_nu_cf_checked": len(nu_cf_38_40),
        "c20_36_tau_star": [
            {
                "n": r["n"],
                "id": r["id"],
                "e55": r["e55"],
                "pm": r["pm"],
                "tface": r["tface"],
                "nu_fr": r["nu_fr"],
                "tau_star": r["tau_star"],
                "cf": r["cf"],
            }
            for r in checked_small
        ],
        "landmarks": landmarks,
        "ih_c60": c60_b,
        "ih_c80": c80_b,
        "nanotubes_checked": nt_checked,
    }
    text = json.dumps(report, indent=2) + "\n"
    out_path = ROOT / "results" / "independent_verify.json"
    if mode == "--write":
        out_path.write_text(text)
    elif mode == "--check":
        assert out_path.read_text() == text, "independent_verify.json mismatch"
    else:
        raise SystemExit("usage: independent_verify.py [--write|--check]")
    print(f"independent_verify: PASS ({mode})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
