"""Exact capped (5,6)-fullerene nanotube families and lazy SAT/MILP forcing solvers.

Families:
  1. (5,0) zigzag C_{20+10k}     (non-IPR, e_55 = 20 for k >= 1, 30 at k = 0)
  2. (6,0) zigzag C_{24+12k}     (non-IPR, e_55 = 12 for k >= 0)
  3. (5,5) armchair C_{60+10k}   (IPR, e_55 = 0; k = 0 is Ih-C60, k = 1 is D5h-C70)
  4. (10,0) zigzag C_{80+20k}    (IPR, e_55 = 0)

Uses exact Kasteleyn Pfaffian matching counts and lazy SAT/MILP conformal-cycle
separation (zero O(|M|^2) blowup) for Cl, Fr, tface, nu_fr, tau*, cf.
"""
from __future__ import annotations

import json
import math
import sys
from collections import deque
from pathlib import Path

import numpy as np
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
from pysat.solvers import Solver as SatSolver
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import lil_matrix

from kasteleyn import extract_edges_and_faces, kasteleyn_pm_count

ROOT = Path(__file__).resolve().parent.parent


def find_aut_edge_perms(
    adj: list[list[int]], edges: list[tuple[int, int]], eidx: dict[tuple[int, int], int]
) -> list[tuple[int, ...]]:
    """Exact automorphism group of a 3-connected cubic planar rotation system."""
    n = len(adj)
    m = len(edges)
    seen: set[tuple[int, ...]] = set()
    for a0 in range(n):
        for d0 in range(3):
            for orient in (1, -1):
                vmap = [-1] * n
                rmap = [-1] * n
                vmap[0] = a0
                rmap[a0] = 0
                u1 = adj[0][0]
                v1 = adj[a0][d0]
                vmap[u1] = v1
                rmap[v1] = u1
                q = deque([0, u1])
                ok = True
                while q and ok:
                    u = q.popleft()
                    fu = vmap[u]
                    anchor_k = -1
                    anchor_d = -1
                    for k in range(3):
                        nu = adj[u][k]
                        if vmap[nu] != -1:
                            try:
                                anchor_d = adj[fu].index(vmap[nu])
                            except ValueError:
                                ok = False
                                break
                            anchor_k = k
                            break
                    if not ok or anchor_k == -1:
                        ok = False
                        break
                    for j in range(3):
                        nu = adj[u][(anchor_k + j) % 3]
                        nfu = adj[fu][(anchor_d + orient * j) % 3]
                        if vmap[nu] == -1:
                            if rmap[nfu] != -1:
                                ok = False
                                break
                            vmap[nu] = nfu
                            rmap[nfu] = nu
                            q.append(nu)
                        elif vmap[nu] != nfu:
                            ok = False
                            break
                if not ok or any(x == -1 for x in vmap):
                    continue
                ep = tuple(eidx[(vmap[u], vmap[v])] for (u, v) in edges)
                seen.add(ep)
    return sorted(seen)


def build_zigzag_5_0_rot(k: int) -> tuple[list[list[int]], int]:
    """D5h/D5d capped (5,0) fullerene C_{20+10k} with explicit clockwise planar rotation."""
    L = 2 * k + 4
    n = 5 * L
    # Cylindrical coordinates (r, z, theta) projected stereographically from south pole (layer L-1):
    # Actually assign exact 3D points on a cylinder with pole caps, then order each vertex's 3
    # neighbors cyclically by tangent-plane angle using the outward unit normal!
    import math
    pts = []
    for l in range(L):
        z = (L - 1) / 2.0 - l
        rad = 0.65 if (l == 0 or l == L - 1) else 1.0
        twist = -0.5 * (l // 2)
        for i in range(5):
            ang = 2.0 * math.pi * (i + twist) / 5.0
            pts.append((rad * math.cos(ang), rad * math.sin(ang), z))
    adj: list[set[int]] = [set() for _ in range(n)]

    def ae(u: int, v: int) -> None:
        adj[u].add(v)
        adj[v].add(u)

    for i in range(5):
        ae(i, (i + 1) % 5)
        ae(i, 5 + i)
    for l in range(1, 2 * k + 2, 2):
        for i in range(5):
            ae(5 * l + i, 5 * (l + 1) + i)
            ae(5 * l + i, 5 * (l + 1) + (i + 1) % 5)
        for i in range(5):
            ae(5 * (l + 1) + i, 5 * (l + 2) + i)
    last = 2 * k + 3
    for i in range(5):
        ae(5 * last + i, 5 * last + (i + 1) % 5)
    return orient_3d_star_convex(pts, adj, f"(5,0)_k{k}"), n


def build_zigzag_6_0_rot(k: int) -> tuple[list[list[int]], int]:
    import math
    L = 2 * k + 4
    n = 6 * L
    pts = []
    for l in range(L):
        z = (L - 1) / 2.0 - l
        rad = 0.65 if (l == 0 or l == L - 1) else 1.0
        twist = -0.5 * (l // 2)
        for i in range(6):
            ang = 2.0 * math.pi * (i + twist) / 6.0
            pts.append((rad * math.cos(ang), rad * math.sin(ang), z))
    adj: list[set[int]] = [set() for _ in range(n)]

    def ae(u: int, v: int) -> None:
        adj[u].add(v)
        adj[v].add(u)

    for i in range(6):
        ae(i, (i + 1) % 6)
        ae(i, 6 + i)
    for l in range(1, 2 * k + 2, 2):
        for i in range(6):
            ae(6 * l + i, 6 * (l + 1) + i)
            ae(6 * l + i, 6 * (l + 1) + (i + 1) % 6)
        for i in range(6):
            ae(6 * (l + 1) + i, 6 * (l + 2) + i)
    last = 2 * k + 3
    for i in range(6):
        ae(6 * last + i, 6 * last + (i + 1) % 6)
    return orient_3d_star_convex(pts, adj, f"(6,0)_k{k}"), n


def build_armchair_5_5_rot(k: int) -> tuple[list[list[int]], int]:
    import math
    num_10 = k + 4
    n = 10 + 10 * num_10 + 10
    z_top = (num_10 + 3) / 2.0
    pts = [(0.0, 0.0, 0.0)] * n
    for i in range(5):
        ang = 2.0 * math.pi * i / 5.0
        pts[i] = (0.4 * math.cos(ang), 0.4 * math.sin(ang), z_top)
        pts[5 + i] = (0.75 * math.cos(ang), 0.75 * math.sin(ang), z_top - 0.8)
    for m in range(num_10):
        base = 10 + 10 * m
        z = z_top - 1.6 - m * 1.0
        for i in range(5):
            ang0 = 2.0 * math.pi * (i - 0.22) / 5.0
            ang1 = 2.0 * math.pi * (i + 0.22) / 5.0
            pts[base + 2 * i] = (1.0 * math.cos(ang0), 1.0 * math.sin(ang0), z)
            pts[base + 2 * i + 1] = (1.0 * math.cos(ang1), 1.0 * math.sin(ang1), z)
    b1 = 10 + 10 * num_10
    b0 = b1 + 5
    shift = 0 if (num_10 - 1) % 2 == 0 else 1
    z_bot = z_top - 1.6 - (num_10 - 1) * 1.0 - 0.8
    for i in range(5):
        ang = 2.0 * math.pi * (i + 0.5 * shift) / 5.0
        pts[b1 + i] = (0.75 * math.cos(ang), 0.75 * math.sin(ang), z_bot)
        pts[b0 + i] = (0.4 * math.cos(ang), 0.4 * math.sin(ang), z_bot - 0.8)
    adj: list[set[int]] = [set() for _ in range(n)]

    def ae(u: int, v: int) -> None:
        adj[u].add(v)
        adj[v].add(u)

    for i in range(5):
        ae(i, (i + 1) % 5)
        ae(i, 5 + i)
        ae(5 + i, 10 + 2 * i)
        ae(5 + i, 10 + 2 * i + 1)
    for m in range(num_10):
        base = 10 + 10 * m
        if m % 2 == 0:
            for i in range(5):
                ae(base + 2 * i + 1, base + (2 * i + 2) % 10)
        else:
            for i in range(5):
                ae(base + 2 * i, base + 2 * i + 1)
        if m + 1 < num_10:
            nxt = 10 + 10 * (m + 1)
            for j in range(10):
                ae(base + j, nxt + j)
    last_base = 10 + 10 * (num_10 - 1)
    for i in range(5):
        ae(b1 + i, last_base + (2 * i + shift) % 10)
        ae(b1 + i, last_base + (2 * i + shift + 1) % 10)
        ae(b0 + i, b1 + i)
        ae(b0 + i, b0 + (i + 1) % 5)
    return orient_3d_star_convex(pts, adj, f"(5,5)_k{k}"), n


def build_zigzag_10_0_rot(k: int) -> tuple[list[list[int]], int]:
    import math
    num_10 = 2 * k + 6
    n = 10 + 10 * num_10 + 10
    z_top = (num_10 + 3) / 2.0
    pts = [(0.0, 0.0, 0.0)] * n
    for i in range(5):
        ang = 2.0 * math.pi * i / 5.0
        pts[i] = (0.4 * math.cos(ang), 0.4 * math.sin(ang), z_top)
        pts[5 + i] = (0.75 * math.cos(ang), 0.75 * math.sin(ang), z_top - 0.8)
    for m in range(num_10):
        base = 10 + 10 * m
        z = z_top - 1.6 - m * 1.0
        twist = -0.5 * (m // 2)
        for j in range(10):
            ang = 2.0 * math.pi * (j - 0.5 + twist) / 10.0
            pts[base + j] = (1.0 * math.cos(ang), 1.0 * math.sin(ang), z)
    b1 = 10 + 10 * num_10
    b0 = b1 + 5
    z_bot = z_top - 1.6 - (num_10 - 1) * 1.0 - 0.8
    twist_last = -0.5 * ((num_10 - 1) // 2)
    for i in range(5):
        ang = 2.0 * math.pi * (2 * i + twist_last) / 10.0
        pts[b1 + i] = (0.75 * math.cos(ang), 0.75 * math.sin(ang), z_bot)
        pts[b0 + i] = (0.4 * math.cos(ang), 0.4 * math.sin(ang), z_bot - 0.8)
    adj: list[set[int]] = [set() for _ in range(n)]

    def ae(u: int, v: int) -> None:
        adj[u].add(v)
        adj[v].add(u)

    for i in range(5):
        ae(i, (i + 1) % 5)
        ae(i, 5 + i)
        ae(5 + i, 10 + 2 * i)
        ae(5 + i, 10 + 2 * i + 1)
        ae(10 + 2 * i + 1, 10 + (2 * i + 2) % 10)
    for j in range(10):
        ae(10 + j, 20 + j)
    for m in range(1, num_10 - 2):
        base = 10 + 10 * m
        nxt = 10 + 10 * (m + 1)
        if m % 2 == 1:
            for j in range(10):
                ae(base + j, nxt + j)
                ae(base + j, nxt + (j + 1) % 10)
        else:
            for j in range(10):
                ae(base + j, nxt + j)
    m_prev = num_10 - 2
    m_last = num_10 - 1
    b_prev = 10 + 10 * m_prev
    b_last = 10 + 10 * m_last
    for j in range(10):
        ae(b_prev + j, b_last + j)
    for i in range(5):
        ae(b_last + 2 * i + 1, b_last + (2 * i + 2) % 10)
        ae(b_last + 2 * i, b1 + i)
        ae(b_last + 2 * i + 1, b1 + i)
        ae(b1 + i, b0 + i)
        ae(b0 + i, b0 + (i + 1) % 5)
    return orient_3d_star_convex(pts, adj, f"(10,0)_k{k}"), n


def orient_3d_star_convex(pts: list[tuple[float, float, float]], adj: list[set[int]], name: str) -> list[list[int]]:
    """Order each vertex's 3 neighbors clockwise when viewed from outside the origin."""
    import math
    n = len(pts)
    rot: list[list[int]] = []
    for u in range(n):
        ux, uy, uz = pts[u]
        un = math.sqrt(ux * ux + uy * uy + uz * uz)
        nx, ny, nz = ux / un, uy / un, uz / un
        # Build tangent basis (t1, t2) with t1 x t2 = n.
        ref = (0.0, 0.0, 1.0) if abs(nz) < 0.9 else (1.0, 0.0, 0.0)
        t1x = ref[1] * nz - ref[2] * ny
        t1y = ref[2] * nx - ref[0] * nz
        t1z = ref[0] * ny - ref[1] * nx
        t1n = math.sqrt(t1x * t1x + t1y * t1y + t1z * t1z)
        t1x, t1y, t1z = t1x / t1n, t1y / t1n, t1z / t1n
        t2x = ny * t1z - nz * t1y
        t2y = nz * t1x - nx * t1z
        t2z = nx * t1y - ny * t1x
        nbrs = list(adj[u])
        assert len(nbrs) == 3, f"{name}: deg({u})={len(nbrs)}"

        def ang(v: int) -> float:
            vx, vy, vz = pts[v][0] - ux, pts[v][1] - uy, pts[v][2] - uz
            return math.atan2(vx * t2x + vy * t2y + vz * t2z, vx * t1x + vy * t1y + vz * t1z)

        nbrs.sort(key=ang)
        rot.append(nbrs)
    # Verify exact fullerene face counts (12 pentagons, n/2 - 10 hexagons).
    vis = set()
    c5 = c6 = 0
    for u0 in range(n):
        for v0 in rot[u0]:
            if (u0, v0) in vis:
                continue
            cu, cv = u0, v0
            fl = 0
            while (cu, cv) not in vis:
                vis.add((cu, cv))
                fl += 1
                nb = rot[cv]
                cu, cv = cv, nb[(nb.index(cu) - 1) % 3]
            if fl == 5:
                c5 += 1
            elif fl == 6:
                c6 += 1
            else:
                raise AssertionError(f"{name}: bad face length {fl}")
    assert c5 == 12 and c6 == n // 2 - 10, f"{name}: c5={c5}, c6={c6}"
    return rot


def solve_cage_lazy(adj: list[list[int]], compute_tau_star: bool = True) -> dict:
    """Exact Cl, Fr, tface, tau*, and orbit-cut lazy-MILP cf."""
    n = len(adj)
    edges, eidx, faces, e55 = extract_edges_and_faces(adj)
    m = len(edges)
    v_edges = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        v_edges[u].append(ei)
        v_edges[v].append(ei)

    pm_count = kasteleyn_pm_count(adj)
    auts = find_aut_edge_perms(adj, edges, eidx)

    # Hexagonal faces only (pentagons have odd length 5).
    hexes = []
    for f in faces:
        if len(f) == 6:
            f0 = [eidx[(f[i], f[(i + 1) % 6])] for i in (0, 2, 4)]
            f1 = [eidx[(f[i], f[(i + 1) % 6])] for i in (1, 3, 5)]
            hexes.append((f, f0, f1))

    # Build base PM SAT constraints (variables 1..m).
    def add_pm_clauses(solver: SatSolver, off: int = 0) -> None:
        for u in range(n):
            a, b, c = (off + e + 1 for e in v_edges[u])
            solver.add_clause([a, b, c])
            solver.add_clause([-a, -b])
            solver.add_clause([-a, -c])
            solver.add_clause([-b, -c])

    def has_pm_with(forced_in: list[int], forced_out: list[int]) -> bool:
        with SatSolver(name="g3") as s:
            add_pm_clauses(s)
            assump = [e + 1 for e in forced_in] + [-(e + 1) for e in forced_out]
            return s.solve(assumptions=assump)

    # Exact Fries & Clar via PySAT RC2 on hexagonal faces (variables m+1..m+nh).
    nh = len(hexes)
    tface_clauses: list[list[int]] = []
    w_fr = WCNF()
    w_cl = WCNF()
    for u in range(n):
        a, b, c = (e + 1 for e in v_edges[u])
        for w in (w_fr, w_cl):
            w.append([a, b, c])
            w.append([-a, -b])
            w.append([-a, -c])
            w.append([-b, -c])
    for h, (verts, f0, f1) in enumerate(hexes):
        ah = m + 1 + 3 * h
        bh = m + 2 + 3 * h
        yh = m + 3 + 3 * h
        for e in f0:
            w_fr.append([-ah, e + 1])
            w_cl.append([-ah, e + 1])
        for e in f1:
            w_fr.append([-bh, e + 1])
            w_cl.append([-bh, e + 1])
        w_fr.append([-yh, ah, bh])
        w_cl.append([-yh, ah, bh])
        w_fr.append([yh], weight=1)
        w_cl.append([yh], weight=1)
    for h1 in range(nh):
        v1 = set(hexes[h1][0])
        y1 = m + 3 + 3 * h1
        for h2 in range(h1 + 1, nh):
            if v1 & set(hexes[h2][0]):
                y2 = m + 3 + 3 * h2
                w_cl.append([-y1, -y2])
    with RC2(w_fr) as r:
        r.compute()
        Fr = nh - r.cost
    with RC2(w_cl) as r:
        r.compute()
        Cl = nh - r.cost

    # Conformal hexagonal faces -> exact tface and tau_face.
    for h, (_, f0, f1) in enumerate(hexes):
        if has_pm_with(f0, f1) or has_pm_with(f1, f0):
            tface_clauses.append(f0)
            tface_clauses.append(f1)

    def build_matrix(frame_list: list[frozenset[int]]):
        rows = len(frame_list)
        A = lil_matrix((rows, m), dtype=float)
        for i, fs in enumerate(frame_list):
            for e in fs:
                A[i, e] = 1.0
        return A.tocsc()

    if tface_clauses:
        A_tf = build_matrix([frozenset(cl) for cl in tface_clauses])
        res_tf = milp(
            c=np.ones(m),
            integrality=np.ones(m),
            bounds=Bounds(np.zeros(m), np.ones(m)),
            constraints=LinearConstraint(A_tf, np.ones(len(tface_clauses)), np.full(len(tface_clauses), np.inf)),
            options={"mip_rel_gap": 0.0},
        )
        assert res_tf.success
        tface = int(round(res_tf.fun))
        res_lpf = linprog(
            c=np.ones(m),
            A_ub=-A_tf,
            b_ub=-np.ones(len(tface_clauses)),
            bounds=[(0.0, 1.0)] * m,
            method="highs",
        )
        assert res_lpf.success
        tau_face = round(float(res_lpf.fun), 6)
    else:
        tface = 0
        tau_face = 0.0

    def decompose_cycles(mask_M: set[int], mask_N: set[int]) -> list[list[int]]:
        sd = mask_M ^ mask_N
        inc: dict[int, list[int]] = {}
        for ei in sd:
            u, v = edges[ei]
            inc.setdefault(u, []).append(ei)
            inc.setdefault(v, []).append(ei)
        vis: set[int] = set()
        comps: list[list[int]] = []
        for ei0 in sd:
            if ei0 in vis:
                continue
            comp = []
            cur = ei0
            while cur not in vis:
                vis.add(cur)
                comp.append(cur)
                u, v = edges[cur]
                nxt = next((x for x in inc[v] if x != cur and x not in vis), None)
                if nxt is None:
                    nxt = next((x for x in inc[u] if x != cur and x not in vis), None)
                if nxt is None:
                    break
                cur = nxt
            comps.append(comp)
        return comps

    seen_frames: set[frozenset[int]] = set()
    frame_list: list[frozenset[int]] = []

    def add_frame_orbit(fr: list[int] | frozenset[int]) -> int:
        added = 0
        for perm in auts:
            img = frozenset(perm[e] for e in fr)
            if img not in seen_frames:
                seen_frames.add(img)
                frame_list.append(img)
                added += 1
        return added

    for cl in tface_clauses:
        add_frame_orbit(cl)

    # Exact fractional optimum tau* = nu* via lazy LP + HiGHS MILP separation.
    # Shortcut: if tface == tau_face (checked later when cf == tau_face), skip LP sep.
    tau_star: float | None = None
    lp_iters = 0
    if compute_tau_star:
        # Static separation matrix for variables: [M_0..M_{m-1}, N_0..N_{m-1}, d_0..d_{m-1}, z_0..z_{m-1}].
        nvar = 4 * m
        rows_sep = 2 * n + 3 * m + 1
        A_sep = lil_matrix((rows_sep, nvar), dtype=float)
        lb_sep = np.empty(rows_sep)
        ub_sep = np.empty(rows_sep)
        r = 0
        for u in range(n):
            for e in v_edges[u]:
                A_sep[r, e] = 1.0
            lb_sep[r] = ub_sep[r] = 1.0
            r += 1
        for u in range(n):
            for e in v_edges[u]:
                A_sep[r, m + e] = 1.0
            lb_sep[r] = ub_sep[r] = 1.0
            r += 1
        for e in range(m):
            A_sep[r, 2 * m + e] = 1.0
            A_sep[r, e] = -1.0
            lb_sep[r], ub_sep[r] = -np.inf, 0.0
            r += 1
            A_sep[r, 2 * m + e] = 1.0
            A_sep[r, m + e] = 1.0
            lb_sep[r], ub_sep[r] = -np.inf, 1.0
            r += 1
            A_sep[r, 3 * m + e] = 1.0
            A_sep[r, e] = -1.0
            A_sep[r, m + e] = 1.0
            lb_sep[r], ub_sep[r] = 0.0, np.inf
            r += 1
        for e in range(m):
            A_sep[r, 2 * m + e] = 1.0
        lb_sep[r], ub_sep[r] = 1.0, np.inf
        r += 1
        assert r == rows_sep
        A_sep_csc = A_sep.tocsc()
        integ_sep = np.array([1] * (3 * m) + [0] * m)
        bounds_sep = Bounds(np.zeros(nvar), np.ones(nvar))
        constr_sep = LinearConstraint(A_sep_csc, lb_sep, ub_sep)

        while True:
            lp_iters += 1
            if frame_list:
                A_lp = build_matrix(frame_list)
                lp_res = linprog(
                    c=np.ones(m),
                    A_ub=-A_lp,
                    b_ub=-np.ones(len(frame_list)),
                    bounds=[(0.0, 1.0)] * m,
                    method="highs",
                )
                assert lp_res.success
                w = np.clip(lp_res.x, 0.0, 1.0)
                cur_val = float(lp_res.fun)
            else:
                w = np.zeros(m)
                cur_val = 0.0
            c_sep = np.zeros(nvar)
            c_sep[3 * m :] = w
            sres = milp(
                c=c_sep,
                integrality=integ_sep,
                bounds=bounds_sep,
                constraints=constr_sep,
                options={"mip_rel_gap": 0.0},
            )
            assert sres.success
            min_f = float(sres.fun)
            if min_f >= 1.0 - 1e-6:
                tau_star = round(cur_val, 6)
                break
            x = sres.x
            mask_M = {e for e in range(m) if x[e] > 0.5}
            mask_N = {e for e in range(m) if x[m + e] > 0.5}
            added = 0
            for comp in decompose_cycles(mask_M, mask_N):
                fm = [e for e in comp if e in mask_M]
                if sum(w[e] for e in fm) < 1.0 - 1e-6:
                    added += add_frame_orbit(fm)
            assert added > 0, f"LP sep stalled at min_f={min_f}"

    # Persistent SAT separation oracle for exact complete forcing cf(G).
    sep = SatSolver(name="g3")
    add_pm_clauses(sep, 0)
    add_pm_clauses(sep, m)
    for e in range(m):
        me = e + 1
        ne = m + e + 1
        de = 2 * m + e + 1
        sep.add_clause([-de, me])
        sep.add_clause([-de, -ne])
    sep.add_clause([2 * m + e + 1 for e in range(m)])
    for e in range(m):
        me = e + 1
        ne = m + e + 1
        se = 3 * m + e + 1
        sep.add_clause([-se, -me, ne])

    cf_lb = max(tface, int(math.ceil(tau_star - 1e-6)) if tau_star is not None else 0)
    cf_iters = 0
    while True:
        cf_iters += 1
        if frame_list:
            A_cf = build_matrix(frame_list)
            mres = milp(
                c=np.ones(m),
                integrality=np.ones(m),
                bounds=Bounds(np.zeros(m), np.ones(m)),
                constraints=LinearConstraint(A_cf, np.ones(len(frame_list)), np.full(len(frame_list), np.inf)),
                options={"mip_rel_gap": 0.0},
            )
            assert mres.success
            S = {e for e in range(m) if mres.x[e] > 0.5}
        else:
            S = set()
        if len(S) < cf_lb:
            # Should not occur when tau_star warm-started, safeguard only.
            pass
        assump = [3 * m + e + 1 for e in S]
        if not sep.solve(assumptions=assump):
            cf = len(S)
            break
        smod = sep.get_model()
        assert smod is not None
        mask_M = {e for e in range(m) if smod[e] > 0}
        mask_N = {e for e in range(m) if smod[m + e] > 0}
        added = 0
        for comp in decompose_cycles(mask_M, mask_N):
            fm = [e for e in comp if e in mask_M]
            if not (set(fm) & S):
                added += add_frame_orbit(fm)
        assert added > 0
    sep.delete()
    if tau_star is None and abs(tau_face - cf) < 1e-6:
        tau_star = float(cf)

    return {
        "n": n,
        "m": m,
        "e55": e55,
        "aut_order": len(auts),
        "pm_count": str(pm_count),
        "Cl": Cl,
        "Fr": Fr,
        "tface": tface,
        "tau_face": tau_face,
        "tau_star": tau_star,
        "cf": cf,
        "cf_frames_found": len(frame_list),
        "lp_iters": lp_iters,
        "cf_iters": cf_iters,
    }


def main() -> int:
    mode = sys.argv[1] if len(sys.argv) > 1 else "--write"
    results = {}
    configs = [
        ("zigzag_5_0", build_zigzag_5_0_rot, [0, 1, 2, 3, 4, 5, 6], 60),
        ("zigzag_6_0", build_zigzag_6_0_rot, [0, 1, 2, 3], 36),
        ("armchair_5_5_ipr", build_armchair_5_5_rot, [0, 1, 2], 0),
        ("zigzag_10_0_ipr", build_zigzag_10_0_rot, [0], 0),
    ]
    for name, builder, ks, tau_max_n in configs:
        print(f"=== {name} ===", flush=True)
        rows = []
        for k in ks:
            adj, n = builder(k)
            rec = solve_cage_lazy(adj, compute_tau_star=(n <= tau_max_n))
            rec["k"] = k
            rows.append(rec)
            ts = f"{rec['tau_star']:.3f}" if rec["tau_star"] is not None else "-"
            print(
                f"  k={k} n={rec['n']:3d} e55={rec['e55']:2d} |Aut|={rec['aut_order']:3d} "
                f"PM={rec['pm_count']:>14s} Cl={rec['Cl']:2d} Fr={rec['Fr']:2d} "
                f"tface={rec['tface']:2d} tau*={ts:>6s} cf={rec['cf']:2d} "
                f"(cf-Cl-Fr={rec['cf']-rec['Cl']-rec['Fr']:+d}, lp={rec['lp_iters']}, cf_it={rec['cf_iters']})",
                flush=True,
            )
        results[name] = rows
    out_path = ROOT / "results" / "nanotubes56.json"
    text = json.dumps(results, indent=2) + "\n"
    if mode == "--write":
        out_path.write_text(text)
    elif mode == "--check":
        assert out_path.read_text() == text, "nanotubes56.json mismatch"
    else:
        raise SystemExit("usage: nanotubes56.py [--write|--check]")
    print(f"nanotubes56: PASS ({mode})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
