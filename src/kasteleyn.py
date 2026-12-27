"""Exact Kasteleyn planar Pfaffian perfect-matching counter and planar_code reader.

Computes exact |M(G)| = sqrt(|det K|) using arbitrary-precision integer Bareiss
elimination (zero floating-point rounding error for any fullerene order n <= 160).
"""
from __future__ import annotations

import math
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def read_buckygen_primals(buckygen_bin: str | Path, n: int, ipr: bool = False) -> list[list[list[int]]]:
    """Read planar rotation systems of all (or IPR) fullerenes on n vertices."""
    f = n // 2 + 2
    cmd = [str(buckygen_bin)]
    if ipr:
        cmd.append("-I")
    cmd.append(str(f))
    raw = subprocess.check_output(cmd, stderr=subprocess.DEVNULL)
    pos = 15 if raw.startswith(b">>planar_code<<") else 0
    primals: list[list[list[int]]] = []
    while pos < len(raw):
        vt = raw[pos]
        pos += 1
        assert vt == f, (vt, f)
        dadj: list[list[int]] = []
        for _ in range(f):
            nbrs = []
            while raw[pos] != 0:
                nbrs.append(raw[pos] - 1)
                pos += 1
            pos += 1
            dadj.append(nbrs)
        primals.append(dual_to_primal(dadj))
    return primals


def dual_to_primal(dadj: list[list[int]]) -> list[list[int]]:
    t = len(dadj)
    vis: dict[tuple[int, int], int] = {}
    tris: list[list[tuple[int, int]]] = []
    for u0 in range(t):
        for v0 in dadj[u0]:
            if (u0, v0) in vis:
                continue
            cu, cv = u0, v0
            f = []
            while (cu, cv) not in vis:
                vis[(cu, cv)] = len(tris)
                f.append((cu, cv))
                nb = dadj[cv]
                i = nb.index(cu)
                cu, cv = cv, nb[(i - 1) % len(nb)]
            assert len(f) == 3
            tris.append(f)
    assert len(tris) == 2 * t - 4
    return [[vis[(v, u)] for (u, v) in f] for f in tris]


def extract_edges_and_faces(adj: list[list[int]]):
    n = len(adj)
    edges: list[tuple[int, int]] = []
    eidx: dict[tuple[int, int], int] = {}
    for u in range(n):
        for v in adj[u]:
            if u < v:
                ei = len(edges)
                eidx[(u, v)] = eidx[(v, u)] = ei
                edges.append((u, v))
    vis: dict[tuple[int, int], int] = {}
    faces: list[list[int]] = []
    for u0 in range(n):
        for v0 in adj[u0]:
            if (u0, v0) in vis:
                continue
            fid = len(faces)
            cu, cv = u0, v0
            f = []
            while (cu, cv) not in vis:
                vis[(cu, cv)] = fid
                f.append(cu)
                nb = adj[cv]
                i = nb.index(cu)
                cu, cv = cv, nb[(i - 1) % len(nb)]
            faces.append(f)
    e55 = 0
    for u, v in edges:
        if len(faces[vis[(u, v)]]) == 5 and len(faces[vis[(v, u)]]) == 5:
            e55 += 1
    assert n - len(edges) + len(faces) == 2
    return edges, eidx, faces, e55


def bareiss_det(mat: list[list[int]]) -> int:
    """Exact integer determinant via Bareiss fraction-free elimination."""
    n = len(mat)
    A = [row[:] for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap = -1
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    swap = i
                    break
            if swap == -1:
                return 0
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * piv - aik * A[k][j]) // prev_piv
            A[i][k] = 0
        prev_piv = piv
    return sign * A[n - 1][n - 1]


def kasteleyn_pm_count(adj: list[list[int]]) -> int:
    """Exact number of perfect matchings of a planar graph via Kasteleyn Pfaffian."""
    n = len(adj)
    edges, eidx, faces, _ = extract_edges_and_faces(adj)
    # Build dual spanning tree on faces (face 0 is outer face).
    m = len(edges)
    dir_face: dict[tuple[int, int], int] = {}
    for fid, f in enumerate(faces):
        fl = len(f)
        for i in range(fl):
            dir_face[(f[i], f[(i + 1) % fl])] = fid
    # Build primal spanning tree to orient tree edges arbitrarily,
    # then orient remaining edges by dual BFS on faces so every finite face has odd cw edges.
    # Actually simplest exact Kasteleyn algorithm:
    # 1. Start with a primal spanning tree T oriented arbitrarily.
    # 2. Build the dual graph of E \ T (which is a spanning tree T* of the dual!).
    # 3. Traverse T* bottom-up (leaves to root = outer face 0): each non-root face f has
    #    exactly ONE unoriented edge e* connecting f to its parent face in T*; orient e* so
    #    the number of clockwise-oriented edges on f is odd.
    in_tree = [False] * m
    seen_v = [False] * n
    seen_v[0] = True
    stack = [0]
    orient: dict[tuple[int, int], int] = {}  # +1 if oriented u->v, -1 if v->u
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if not seen_v[v]:
                seen_v[v] = True
                ei = eidx[(u, v)]
                in_tree[ei] = True
                orient[(u, v)] = 1
                orient[(v, u)] = -1
                stack.append(v)
    assert all(seen_v)
    # Build dual adjacency using ONLY non-tree edges.
    dual_adj: list[list[tuple[int, int, int, int]]] = [[] for _ in range(len(faces))]
    for ei, (u, v) in enumerate(edges):
        if in_tree[ei]:
            continue
        f1 = dir_face[(u, v)]
        f2 = dir_face[(v, u)]
        dual_adj[f1].append((f2, ei, u, v))
        dual_adj[f2].append((f1, ei, v, u))
    # BFS from face 0 to build dual spanning tree T*.
    parent = [-1] * len(faces)
    parent_edge: list[tuple[int, int, int] | None] = [None] * len(faces)
    order = [0]
    parent[0] = 0
    for f in order:
        for nf, ei, u, v in dual_adj[f]:
            if parent[nf] == -1:
                parent[nf] = f
                parent_edge[nf] = (ei, u, v)
                order.append(nf)
    assert len(order) == len(faces)
    # Assign remaining dual-non-tree edges? Actually |E \ T| = m - (n - 1) = F - 1 = |E(T*)|!
    # So T* uses EVERY non-tree edge!
    for f in reversed(order[1:]):
        pe = parent_edge[f]
        assert pe is not None
        ei, pu, pv = pe  # (pu, pv) is the boundary step along face f
        # Count already-oriented edges along f directed in f's traversal order.
        cyc = faces[f]
        fl = len(cyc)
        cw = 0
        for i in range(fl):
            a, b = cyc[i], cyc[(i + 1) % fl]
            if (a, b) in orient:
                if orient[(a, b)] == 1:
                    cw += 1
        # Need total cw odd along f; note (pu, pv) is directed along parent, so (pv, pu) is along f.
        if cw % 2 == 1:
            orient[(pv, pu)] = -1
            orient[(pu, pv)] = 1
        else:
            orient[(pv, pu)] = 1
            orient[(pu, pv)] = -1
    assert len(orient) == 2 * m
    K = [[0] * n for _ in range(n)]
    for u, v in edges:
        s = orient[(u, v)]
        K[u][v] = s
        K[v][u] = -s
    det = abs(bareiss_det(K))
    r = math.isqrt(det)
    assert r * r == det, f"Non-square Kasteleyn det: {det}"
    return r
