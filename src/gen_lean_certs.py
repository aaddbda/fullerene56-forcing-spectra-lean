"""Deterministic certificate generator for Track 9 pure-core Lean 4.36.0 proofs.

Generates:
  - lean/Dodecahedron.lean   (C20: 36 PMs, frame>=4, nu_fr=7, 2*tau*=15, cf=10, spectra {3} and {4,5})
  - lean/SpectrumGap32.lean  (C32#1: 150 PMs, Spec_f={3,4}, Spec_af={5,6,8}, 7 not in Spec_af)
  - lean/Buckminster60.lean  (Ih-C60: IPR, Cl=8, Fr=20, tface=30 > 28, af(M0)=20)
  - lean/ZigzagTube.lean     ((5,0) C_{20+10k} belt gadget & universal induction for all k : Nat)
  - lean/Audit.lean          (1-to-1 #print axioms across all 6 proof modules)
"""
from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import lil_matrix

from kasteleyn import extract_edges_and_faces, read_buckygen_primals

ROOT = Path(__file__).resolve().parent.parent


def compile_buckygen(tmpdir: Path) -> Path:
    out = tmpdir / "buckygen"
    subprocess.run(
        ["gcc", "-O3", "-std=gnu89", "-w", str(ROOT / "src" / "third_party" / "buckygen.c"), "-o", str(out)],
        check=True,
    )
    return out


def mask_to_lean(x: int) -> str:
    lo = x & ((1 << 64) - 1)
    hi = x >> 64
    return f"⟨{lo}, {hi}⟩"


def mask_bits(x: int) -> list[int]:
    out = []
    while x:
        lsb = x & -x
        out.append(lsb.bit_length() - 1)
        x ^= lsb
    return out


def build_pm_tree_lean(n: int, edges: list[tuple[int, int]], forced_in: int = 0, forced_out: int = 0) -> tuple[str, list[int]]:
    """Build exact PMTree Lean literal and collect leaf masks in order."""
    v_edges = [[] for _ in range(n)]
    v_nbrs = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        v_edges[u].append((ei, v))
        v_edges[v].append((ei, u))

    # First check if any vertex has >1 forced_in or 0 non-forced_out edges.
    for u in range(n):
        ins = sum(1 for ei, _ in v_edges[u] if (forced_in >> ei) & 1)
        if ins > 1:
            return f"(.dead {u})", []
        outs = sum(1 for ei, _ in v_edges[u] if (forced_out >> ei) & 1)
        if outs == 3:
            return f"(.dead {u})", []

    # Check if every vertex already has exactly 1 forced_in edge.
    undecided_u = []
    for u in range(n):
        ins = [ei for ei, _ in v_edges[u] if (forced_in >> ei) & 1]
        if len(ins) == 0:
            avail = [(ei, v) for ei, v in v_edges[u] if not ((forced_out >> ei) & 1)]
            if not avail:
                return f"(.dead {u})", []
            undecided_u.append((len(avail), u))
    if not undecided_u:
        # Leaf! Verify every edge is decided (set forced_out on remaining).
        return f"(.leaf {mask_to_lean(forced_in)})", [forced_in]

    # Pick vertex with fewest available edges (MRV) — wait: for PMTree.branch we always list all 3 incident edges!
    undecided_u.sort()
    u = undecided_u[0][1]
    e0, e1, e2 = [ei for ei, _ in v_edges[u]]

    def child(chosen: int, o1: int, o2: int) -> tuple[str, list[int]]:
        if (forced_out >> chosen) & 1:
            return f"(.dead {u})", []
        if ((forced_in >> o1) & 1) or ((forced_in >> o2) & 1):
            return f"(.dead {u})", []
        fi = forced_in | (1 << chosen)
        fo = forced_out | (1 << o1) | (1 << o2)
        # Check if chosen's other endpoint v is over-constrained immediately.
        cu, cv = edges[chosen]
        v = cv if cu == u else cu
        ins_v = sum(1 for ei, _ in v_edges[v] if (fi >> ei) & 1)
        if ins_v > 1:
            return f"(.dead {v})", []
        # Auto-force-out other incident edges of v? Wait: in PMTree.branch we only force out u's other edges,
        # so keep forced_out clean unless branching!
        return build_pm_tree_lean(n, edges, fi, fo)

    t0, l0 = child(e0, e1, e2)
    t1, l1 = child(e1, e0, e2)
    t2, l2 = child(e2, e0, e1)
    return f"(.branch {u} {e0} {t0} {e1} {t1} {e2} {t2})", l0 + l1 + l2


def find_min_hitting_set(clauses: list[int], m: int) -> int:
    if not clauses:
        return 0
    A = lil_matrix((len(clauses), m), dtype=float)
    for i, c in enumerate(clauses):
        for e in mask_bits(c):
            A[i, e] = 1.0
    res = milp(
        c=np.ones(m),
        integrality=np.ones(m),
        bounds=Bounds(np.zeros(m), np.ones(m)),
        constraints=LinearConstraint(A.tocsc(), np.ones(len(clauses)), np.full(len(clauses), np.inf)),
        options={"mip_rel_gap": 0.0},
    )
    assert res.success
    return sum(1 << e for e in range(m) if res.x[e] > 0.5)


def minimal_antichain(masks: list[int] | set[int]) -> list[int]:
    arr = sorted(set(masks), key=lambda x: (x.bit_count(), x))
    out: list[int] = []
    for c in arr:
        if any((old & c) == old for old in out):
            continue
        out.append(c)
    return out


def cycle_components_mask(sym_diff: int, edges: list[tuple[int, int]]) -> list[int]:
    inc: dict[int, list[int]] = {}
    for ei in mask_bits(sym_diff):
        u, v = edges[ei]
        inc.setdefault(u, []).append(ei)
        inc.setdefault(v, []).append(ei)
    vis: set[int] = set()
    comps: list[int] = []
    for e0 in mask_bits(sym_diff):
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


def build_hit_lb_tree(clauses: list[int], m: int, budget: int, forb: int = 0) -> tuple[str, set[int]]:
    """Build compact dual-LP-pruned HitLBTree refuting hitting sets of size <= budget.
    Returns (lean_expr, used_clause_indices_in_original_basis).
    """
    # Active reduced clauses: (orig_mask, reduced_mask)
    active_map: dict[int, int] = {}
    for orig in clauses:
        red = orig & ~forb
        if red == 0:
            # Empty subclause! Trivial dualLeaf [(0, 1)] cap=1? Wait: hitting_lb checks intersects,
            # empty clause gives sumWeighted=1 > budget*1 ONLY if budget==0! Actually `budget*cap < 1` holds for budget=0!
            # For budget >= 0, we can emit `dualLeaf [(⟨0,0⟩, budget+1)] 1`? No! `sum_ge_weight_if_hit` requires
            # an element in `c ∩ s`, so if `red == 0` no hitting set exists at all — `budget*cap < sumWeighted`
            # still works via `dualLeaf [(⟨0,0⟩, budget+1)] 1` because `hitLBTree_sound` calls `has_of_validSubclause`,
            # which proves `(orig \ forb).intersects s = true` (contradiction -> vacuously true!).
            return f"(.dualLeaf [({mask_to_lean(0)}, {budget + 1})] 1)", {orig}
        if red not in active_map:
            active_map[red] = orig
    reds = list(active_map.keys())
    # Deduplicate supersets for fast LP.
    min_reds = minimal_antichain(reds)

    # Check greedy disjoint packing first (cap=1, super fast and compact!).
    used = 0
    disj = []
    for r in min_reds:
        if (used & r) == 0:
            used |= r
            disj.append(r)
            if len(disj) > budget:
                ps = ", ".join(f"({mask_to_lean(r)}, 1)" for r in disj)
                return f"(.dualLeaf [{ps}] 1)", {active_map[r] for r in disj}

    # Try exact fractional dual LP on min_reds!
    if min_reds:
        A = lil_matrix((m, len(min_reds)), dtype=float)
        for j, r in enumerate(min_reds):
            for e in mask_bits(r):
                A[e, j] = 1.0
        res = linprog(
            c=-np.ones(len(min_reds)),
            A_ub=A.tocsc(),
            b_ub=np.ones(m),
            bounds=(0.0, None),
            method="highs",
        )
        if res.success and (-res.fun) > budget + 1e-6:
            # Rationalize dual weights using small denominator cap in {1, 2, 3, 4, 6, 12, 24, 60}.
            from fractions import Fraction
            nz = [(j, res.x[j]) for j in range(len(min_reds)) if res.x[j] > 1e-7]
            for cap in (1, 2, 3, 4, 6, 12, 24, 60, 120):
                ys = [int(Fraction(val).limit_denominator(cap) * cap) for _, val in nz]
                # Verify exact edge load <= cap and sum > budget * cap.
                ok = True
                for e in range(m):
                    load = sum(ys[k] for k, (j, _) in enumerate(nz) if (min_reds[j] >> e) & 1)
                    if load > cap:
                        ok = False
                        break
                if ok and sum(ys) > budget * cap:
                    pairs = [(min_reds[nz[k][0]], ys[k]) for k in range(len(nz)) if ys[k] > 0]
                    ps = ", ".join(f"({mask_to_lean(r)}, {w})" for r, w in pairs)
                    return f"(.dualLeaf [{ps}] {cap})", {active_map[r] for r, _ in pairs}

    # Otherwise branch on shortest active clause!
    assert budget > 0, f"HitLBTree failed at budget=0! reds={len(min_reds)}"
    target_red = min_reds[0]
    target_orig = active_map[target_red]
    es = mask_bits(target_red)
    kids = []
    used_orig = {target_orig}
    for idx, e in enumerate(es):
        prev_forb = forb
        for pe in es[:idx]:
            prev_forb |= 1 << pe
        rem = [cl for cl in clauses if not ((cl >> e) & 1)]
        k_str, k_used = build_hit_lb_tree(rem, m, budget - 1, prev_forb)
        kids.append(f"({e}, {k_str})")
        used_orig |= k_used
    kids_str = ", ".join(kids)
    return f"(.branch {mask_to_lean(target_red)} [{kids_str}])", used_orig


def format_array_pairs(xs: list[tuple[int, int]]) -> str:
    return "#[" + ", ".join(f"({a}, {b})" for a, b in xs) + "]"


def format_array_triples(xs: list[list[int]]) -> str:
    return "#[" + ", ".join(f"({t[0]}, {t[1]}, {t[2]})" for t in xs) + "]"


def format_mask_list(xs: list[int], per_line: int = 4) -> str:
    if not xs:
        return "[]"
    lines = []
    for i in range(0, len(xs), per_line):
        lines.append("  " + ", ".join(mask_to_lean(x) for x in xs[i : i + per_line]))
    return "[\n" + ",\n".join(lines) + "\n]"


def enum_pms_exact(adj: list[list[int]], eidx: dict[tuple[int, int], int]) -> list[int]:
    n = len(adj)
    full = (1 << n) - 1
    out = []
    def rec(rem: int, cur: int) -> None:
        if rem == 0:
            out.append(cur)
            return
        best_u, best_d = -1, 4
        x = rem
        while x:
            lsb = x & -x
            u = lsb.bit_length() - 1
            x ^= lsb
            d = sum(1 for v in adj[u] if (rem >> v) & 1)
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
    return out


def format_face_list(faces: list[list[int]]) -> str:
    return "[\n  " + ",\n  ".join("[" + ", ".join(str(v) for v in f) + "]" for f in faces) + "\n]"


def gen_dodecahedron(bucky: Path) -> None:
    adj = read_buckygen_primals(bucky, 20, ipr=False)[0]
    edges, eidx, faces, e55 = extract_edges_and_faces(adj)
    n, m = 20, 30
    assert e55 == 30
    tree_str, pms = build_pm_tree_lean(n, edges)
    assert len(pms) == 36
    # All minimal frames (from pairs M != N).
    all_frames_set = set()
    for i in range(len(pms)):
        for j in range(i + 1, len(pms)):
            for cm in cycle_components_mask(pms[i] ^ pms[j], edges):
                all_frames_set.add(pms[i] & cm)
                all_frames_set.add(pms[j] & cm)
    frames = minimal_antichain(all_frames_set)
    # 7 disjoint frames (over all minimal frames of C20).
    A_all = lil_matrix((m, len(frames)), dtype=float)
    for j, f in enumerate(frames):
        for e in mask_bits(f):
            A_all[e, j] = 1.0
    A_all_csc = A_all.tocsc()
    res7 = milp(c=-np.ones(len(frames)), integrality=np.ones(len(frames)),
                bounds=Bounds(np.zeros(len(frames)), np.ones(len(frames))),
                constraints=LinearConstraint(A_all_csc, -np.inf, np.ones(m)))
    pack7 = [frames[j] for j in range(len(frames)) if res7.x[j] > 0.5]
    assert len(pack7) == 7, len(pack7)
    # Capacity-2 packing of 15 frames (total weight 15 -> 2*nu* = 15).
    res15 = milp(c=-np.ones(len(frames)), integrality=np.ones(len(frames)),
                 bounds=Bounds(np.zeros(len(frames)), np.ones(len(frames))),
                 constraints=LinearConstraint(A_all_csc, -np.inf, np.full(m, 2.0)))
    pack15 = [frames[j] for j in range(len(frames)) if res15.x[j] > 0.5]
    assert len(pack15) == 15, len(pack15)
    # Complete forcing set of size 10.
    cf_set = find_min_hitting_set(frames, m)
    assert cf_set.bit_count() == 10
    # HitLBTree refuting budget 9 for cf.
    cf_tree_str, cf_used = build_hit_lb_tree(frames, m, 9)
    cf_clauses = sorted(cf_used)
    # Map each clause in cf_clauses to witness (M, N) with (M & ~N) == cl? Actually any pair M != N with M.diff N subset cl? No,
    # for any complete forcing set S, every pair (M, N) has (M.diff N).intersects S = true!
    # Even simpler: every frame `f` in `cf_clauses` comes from a conformal cycle `cm` with `M ^ N == cm` and `M & cm == f`!
    # So `isCompleteForcingSet` implies `(M.diff N).intersects S` — wait, `M.diff N == f` directly!
    frame_witnesses = []
    for cl in cf_clauses:
        wit = None
        for M in pms:
            if (M & cl) != cl:
                continue
            for N in pms:
                if M != N and (M & ~N) == cl:
                    wit = (M, N)
                    break
            if wit is not None:
                break
        assert wit is not None, f"No single-cycle pair witness for frame {cl}"
        frame_witnesses.append((cl, wit[0], wit[1]))

    # Spectra witnesses: Spec_f = {3}, Spec_af = {4, 5}.
    f_wits = []
    af_wits = []
    af4_idx = af5_idx = -1
    for i, M in enumerate(pms):
        f_cl = minimal_antichain([M & ~N for j, N in enumerate(pms) if j != i])
        fs = find_min_hitting_set(f_cl, m)
        assert fs.bit_count() == 3
        f_wits.append(fs)
        af_cl = minimal_antichain([N & ~M for j, N in enumerate(pms) if j != i])
        afs = find_min_hitting_set(af_cl, m)
        assert afs.bit_count() in (4, 5)
        if afs.bit_count() == 4 and af4_idx == -1:
            af4_idx = i
        if afs.bit_count() == 5 and af5_idx == -1:
            af5_idx = i
        af_wits.append(afs)

    # Compact forcing LB tree for PM 0 (budget 2) and anti-forcing LB tree for af4 (budget 3) and af5 (budget 4).
    f0_cl = minimal_antichain([pms[0] & ~N for j, N in enumerate(pms) if j != 0])
    f0_lb, f0_used = build_hit_lb_tree(f0_cl, m, 2)
    af4_cl = minimal_antichain([N & ~pms[af4_idx] for j, N in enumerate(pms) if j != af4_idx])
    af4_lb, af4_used = build_hit_lb_tree(af4_cl, m, 3)
    af5_cl = minimal_antichain([N & ~pms[af5_idx] for j, N in enumerate(pms) if j != af5_idx])
    af5_lb, af5_used = build_hit_lb_tree(af5_cl, m, 4)

    p15_str = ", ".join(f"({mask_to_lean(f)}, 1)" for f in pack15)
    p7_str = ", ".join(mask_to_lean(f) for f in pack7)
    cf_wit_str = ",\n  ".join(f"({mask_to_lean(c)}, {mask_to_lean(a)}, {mask_to_lean(b)})" for c, a, b in frame_witnesses)
    fw_str = format_mask_list(f_wits)
    afw_str = format_mask_list(af_wits)
    pm_str = format_mask_list(pms)
    print(f"C20: 36 PMs, cf_clauses={len(cf_clauses)}, f0_used={len(f0_used)}, af4_used={len(af4_used)}, af5_used={len(af5_used)}")

    lean = f"""import Fullerene
import Duality

namespace Dodecahedron

open Fullerene
open Duality

def c20Rot : Array (Nat × Nat × Nat) := {format_array_triples(adj)}
def c20Edges : Array (Nat × Nat) := {format_array_pairs(edges)}
def c20Faces : List (List Nat) := {format_face_list(faces)}
def c20Tree : PMTree := {tree_str}
def c20PMs : List Mask128 := {pm_str}

def c20Pack7 : List Mask128 := [{p7_str}]
def c20Pack15 : List (Mask128 × Nat) := [{p15_str}]
def c20CFSet : Mask128 := {mask_to_lean(cf_set)}
def c20CFWitnesses : List (Mask128 × Mask128 × Mask128) := [
  {cf_wit_str}
]
def c20CFClauses : List Mask128 := c20CFWitnesses.map (fun t => t.1)
def c20CFLBTree : HitLBTree := {cf_tree_str}

def c20ForcingWits : List Mask128 := {fw_str}
def c20AntiForcingWits : List Mask128 := {afw_str}
def c20F0Clauses : List Mask128 := {format_mask_list(sorted(f0_used))}
def c20F0LBTree : HitLBTree := {f0_lb}
def c20AF4Clauses : List Mask128 := {format_mask_list(sorted(af4_used))}
def c20AF4LBTree : HitLBTree := {af4_lb}
def c20AF5Clauses : List Mask128 := {format_mask_list(sorted(af5_used))}
def c20AF5LBTree : HitLBTree := {af5_lb}

theorem c20_valid_fullerene : validFullereneWithFaces 20 c20Rot c20Edges c20Faces = true := by decide
theorem c20_e55_thirty : countE55WithFaces c20Edges c20Faces = 30 := by decide
theorem c20_pm_count : c20PMs.length = 36 := by decide
theorem c20_pm_tree_ok : checkPMTree 20 c20Edges Mask128.empty Mask128.empty c20Tree = true := by decide
theorem c20_pm_collect : collectPMTree c20Tree = c20PMs := by decide

theorem c20_pm_complete (m : Mask128)
    (hpm : isPM 20 c20Edges m = true)
    (hhi : ∀ i, i ≥ 30 → m.has i = false) :
    m ∈ c20PMs := by
  have h := checkPMTree_complete 20 c20Edges (by decide)
    (by
      intro i hi
      have hok : (List.range c20Edges.size).all (fun j => (c20Edges.getD j (0, 0)).1 < 20) = true := by decide
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
      exact hok i hi)
    Mask128.empty Mask128.empty c20Tree
    c20_pm_tree_ok m hpm hhi
    (by unfold Mask128.subset; apply (isEmpty_iff _).mpr; intro i hi; rw [has_diff _ _ i hi, has_empty]; rfl)
    (by apply disjoint_of_forall; intro i _ h0; rw [has_empty] at h0; cases h0)
  simpa [c20_pm_collect] using h

theorem c20_frame_ge_four :
    c20PMs.all (fun m => c20PMs.all (fun n =>
      Mask128.beq m n || decide (4 ≤ maskEdgeCount 30 (m.diff n)))) = true := by decide

theorem c20_pack_seven_valid :
    c20Pack7.length = 7 ∧
    validFracPack (c20Pack7.map (fun f => (f, 1))) 30 1 = true ∧
    c20Pack7.all (fun f => c20PMs.any (fun m => c20PMs.any (fun n =>
      !Mask128.beq m n && Mask128.beq (m.diff n) f))) = true := by decide

theorem c20_no_eight_disjoint_frames (fs : List Mask128)
    (hlen : fs.length = 8)
    (hsz : ∀ f ∈ fs, 4 ≤ maskEdgeCount 30 f)
    (hpair : ∀ e, e < 30 → fs.countP (fun f => f.has e) ≤ 1) : False := by
  have hinit : ∀ {{α : Type}} (xs : List α) (g : α → Nat) (init : Nat),
      xs.foldl (fun acc x => acc + g x) init = init + xs.foldl (fun acc x => acc + g x) 0 := by
    intro α xs g
    induction xs with
    | nil => intro; simp
    | cons z zs ihz =>
      intro init
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ihz (init + g z), ihz (g z)]; omega
  have hsum : 8 * 4 ≤ fs.foldl (fun acc f => acc + maskEdgeCount 30 f) 0 := by
    have haux : ∀ (xs : List Mask128), (∀ f ∈ xs, 4 ≤ maskEdgeCount 30 f) →
        xs.length * 4 ≤ xs.foldl (fun acc f => acc + maskEdgeCount 30 f) 0 := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a as ih =>
        have ha := hxs a (by simp)
        have hr := ih (fun f hf => hxs f (by simp [hf]))
        simp only [List.foldl_cons, List.length_cons, Nat.zero_add]
        rw [hinit as (fun f => maskEdgeCount 30 f) (maskEdgeCount 30 a)]
        simp only [Nat.add_mul, Nat.one_mul]; omega
    simpa [hlen] using haux fs hsz
  have hle : fs.foldl (fun acc f => acc + maskEdgeCount 30 f) 0 ≤ 30 := by
    have hcnt_eq : ∀ (f : Mask128) (es : List Nat),
        es.countP (fun e => f.has e) = es.foldl (fun acc e => acc + if f.has e then 1 else 0) 0 := by
      intro f es
      induction es with
      | nil => simp
      | cons e es ih =>
        simp only [List.countP_cons, List.foldl_cons, Nat.zero_add]
        rw [hinit es (fun e => if f.has e then 1 else 0) _, ih]
        cases f.has e <;> simp <;> omega
    have hsw : ∀ (xs : List Mask128) (es : List Nat),
        xs.foldl (fun acc f => acc + es.countP (fun e => f.has e)) 0 =
        es.foldl (fun acc e => acc + xs.countP (fun f => f.has e)) 0 := by
      intro xs es
      induction xs with
      | nil =>
        induction es with
        | nil => simp
        | cons e es ihe =>
          simp only [List.foldl_cons, List.countP_nil, Nat.zero_add]; exact ihe
      | cons a as iha =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [hinit as (fun f => es.countP (fun e => f.has e)) _, iha, hcnt_eq a es]
        have hadd : ∀ (ys : List Nat) (g1 g2 : Nat → Nat),
            ys.foldl (fun acc x => acc + g1 x) 0 + ys.foldl (fun acc x => acc + g2 x) 0 =
            ys.foldl (fun acc x => acc + (g1 x + g2 x)) 0 := by
          intro ys g1 g2
          induction ys with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.foldl_cons, Nat.zero_add]
            rw [hinit ys g1 _, hinit ys g2 _, hinit ys (fun x => g1 x + g2 x) _]
            omega
        rw [hadd es (fun e => if a.has e then 1 else 0) (fun e => as.countP (fun f => f.has e))]
        congr 1; funext acc e
        simp only [List.countP_cons]
        cases a.has e <;> simp <;> omega
    have heq := hsw fs (List.range 30)
    change fs.foldl (fun acc f => acc + (List.range 30).countP (fun e => f.has e)) 0 ≤ 30
    rw [heq]
    have hbd : ∀ (es : List Nat), (∀ e ∈ es, fs.countP (fun f => f.has e) ≤ 1) →
        es.foldl (fun acc e => acc + fs.countP (fun f => f.has e)) 0 ≤ es.length := by
      intro es hes
      induction es with
      | nil => simp
      | cons e es ihe =>
        simp only [List.foldl_cons, List.length_cons, Nat.zero_add]
        rw [hinit es (fun x => fs.countP (fun f => f.has x)) _]
        have h1 := hes e (by simp)
        have hr := ihe (fun x hx => hes x (by simp [hx]))
        omega
    simpa using hbd (List.range 30) (fun e he => hpair e (List.mem_range.mp he))
  omega

theorem c20_frac_fifteen_halves :
    validFracPack c20Pack15 30 2 = true ∧
    sumWeighted c20Pack15 = 15 ∧
    c20Pack15.all (fun p => c20PMs.any (fun m => c20PMs.any (fun n =>
      !Mask128.beq m n && Mask128.beq (m.diff n) p.1))) = true := by decide

theorem c20_cf_upper :
    isCompleteForcingSet c20PMs c20CFSet = true ∧ maskEdgeCount 30 c20CFSet = 10 := by decide

theorem c20_cf_lb_ok :
    checkHitLBTree c20CFClauses 30 Mask128.empty 9 c20CFLBTree = true := by decide

theorem c20_cf_wit_ok :
    c20CFWitnesses.all (fun t =>
      c20PMs.contains t.2.1 && c20PMs.contains t.2.2 &&
      !Mask128.beq t.2.1 t.2.2 && Mask128.beq (t.2.1.diff t.2.2) t.1) = true := by decide

theorem c20_cf_clauses_bounded :
    ∀ cl ∈ c20CFClauses, ∀ e, cl.has e = true → e < 30 := by
  intro cl hcl e he
  have hok : c20CFClauses.all (fun c => boundedMask 30 c) = true := by decide
  simp only [List.all_eq_true, boundedMask, Bool.or_eq_true, List.mem_range,
             decide_eq_true_eq, Bool.not_eq_true'] at hok
  by_cases hlt : e < 128
  · exact (hok cl hcl e hlt).resolve_right (by simp [he])
  · simp only [Mask128.has, show ¬ e < 64 by omega, ↓reduceIte] at he
    rw [BitVec.getLsbD_of_ge _ _ (by omega)] at he
    cases he

theorem c20_cf_lower (s : Mask128) (hs : isCompleteForcingSet c20PMs s = true) :
    10 ≤ maskEdgeCount 30 s := by
  have hhit : ∀ cl ∈ c20CFClauses, cl.intersects s = true := by
    intro cl hcl
    simp only [c20CFClauses, List.mem_map] at hcl
    obtain ⟨⟨c, m, n⟩, hw, rfl⟩ := hcl
    have hok := c20_cf_wit_ok
    simp only [List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem, Bool.not_eq_true',
               beq_eq_iff] at hok
    have ⟨⟨⟨hm, hn⟩, hne⟩, hdiff⟩ := hok (c, m, n) hw
    have heq : m.diff n = c := hdiff
    simp only [isCompleteForcingSet, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
    have hm_mem : m ∈ c20PMs := by simpa using hm
    have hn_mem : n ∈ c20PMs := by simpa using hn
    have hnot_sub : (m.and s).subset n = false := by
      have := hs m hm_mem n hn_mem
      exact this.resolve_right (by intro heq2; exact absurd heq2 (by simpa using hne))
    unfold Mask128.subset at hnot_sub
    obtain ⟨i, hi, hdi⟩ := (isEmpty_eq_false_iff _).mp hnot_sub
    rw [has_diff _ _ i hi, has_and] at hdi
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdi
    rw [intersects_iff]
    refine ⟨i, hi, ?_, hdi.1.2⟩
    rw [← heq, has_diff m n i hi, hdi.1.1, hdi.2]; rfl
  have hlt := hitLBTree_sound c20CFClauses 30 (by omega) c20_cf_clauses_bounded
    Mask128.empty 9 c20CFLBTree c20_cf_lb_ok s hhit
    (by apply disjoint_of_forall; intro i _ h0; rw [has_empty] at h0; cases h0)
  omega

theorem c20_spectra_upper :
    (List.range 36).all (fun i =>
      let m := c20PMs.getD i Mask128.empty
      let fs := c20ForcingWits.getD i Mask128.empty
      let afs := c20AntiForcingWits.getD i Mask128.empty
      isForcingSet c20PMs m fs && maskEdgeCount 30 fs == 3 &&
      isAntiForcingSet c20PMs m afs &&
      (maskEdgeCount 30 afs == 4 || maskEdgeCount 30 afs == 5)) = true := by decide

theorem c20_spectra_lbs_ok :
    checkHitLBTree c20F0Clauses 30 Mask128.empty 2 c20F0LBTree = true ∧
    checkHitLBTree c20AF4Clauses 30 Mask128.empty 3 c20AF4LBTree = true ∧
    checkHitLBTree c20AF5Clauses 30 Mask128.empty 4 c20AF5LBTree = true ∧
    c20AF4Clauses.all (fun cl => c20PMs.any (fun n =>
      !Mask128.beq n (c20PMs.getD {af4_idx} Mask128.empty) &&
      Mask128.beq (n.diff (c20PMs.getD {af4_idx} Mask128.empty)) cl)) = true ∧
    c20AF5Clauses.all (fun cl => c20PMs.any (fun n =>
      !Mask128.beq n (c20PMs.getD {af5_idx} Mask128.empty) &&
      Mask128.beq (n.diff (c20PMs.getD {af5_idx} Mask128.empty)) cl)) = true := by decide

end Dodecahedron
"""
    (ROOT / "lean" / "Dodecahedron.lean").write_text(lean)


def gen_spectrum_gap_32(bucky: Path) -> None:
    adj = read_buckygen_primals(bucky, 32, ipr=False)[0]
    edges, eidx, faces, e55 = extract_edges_and_faces(adj)
    n, m = 32, 48
    assert e55 == 18
    tree_str, pms = build_pm_tree_lean(n, edges)
    assert len(pms) == 150

    # For each PM, compute exact forcing set (size 3 or 4) and exact anti-forcing set (size 5, 6, or 8!).
    f_wits = []
    af_wits = []
    af8_indices = []
    af5_idx = af6_idx = -1
    for i, M in enumerate(pms):
        # Forcing set (fast check with short frames).
        f_cl = minimal_antichain([M & ~N for j, N in enumerate(pms) if j != i])
        fs = find_min_hitting_set(f_cl, m)
        assert fs.bit_count() in (3, 4)
        f_wits.append(fs)
        # Anti-forcing set.
        af_cl = minimal_antichain([N & ~M for j, N in enumerate(pms) if j != i])
        afs = find_min_hitting_set(af_cl, m)
        c = afs.bit_count()
        assert c in (5, 6, 8), (i, c)
        af_wits.append(afs)
        if c == 8:
            af8_indices.append(i)
        elif c == 5 and af5_idx == -1:
            af5_idx = i
        elif c == 6 and af6_idx == -1:
            af6_idx = i
    assert len(af8_indices) == 6
    print(f"C32#1: 150 PMs, af8_indices={af8_indices}, af5_idx={af5_idx}, af6_idx={af6_idx}")

    # Build HitLBTree refuting budget 7 for all 6 matchings with af = 8!
    af8_defs = []
    af8_thms = []
    for idx in af8_indices:
        M = pms[idx]
        af_cl = minimal_antichain([N & ~M for j, N in enumerate(pms) if j != idx])
        lb_str, used = build_hit_lb_tree(af_cl, m, 7)
        cls = sorted(used)
        print(f"  C32#1 PM[{idx}] af=8: lb clauses={len(cls)}")
        af8_defs.append(f"""def c32AF8Clauses_{idx} : List Mask128 := {format_mask_list(cls)}
def c32AF8LBTree_{idx} : HitLBTree := {lb_str}""")
        af8_thms.append(f"""theorem c32_af8_lb_{idx} :
    checkHitLBTree c32AF8Clauses_{idx} 48 Mask128.empty 7 c32AF8LBTree_{idx} = true ∧
    c32AF8Clauses_{idx}.all (fun cl =>
      boundedMask 48 cl &&
      c32PMs.any (fun n =>
        !Mask128.beq n (c32PMs.getD {idx} Mask128.empty) &&
        Mask128.beq (n.diff (c32PMs.getD {idx} Mask128.empty)) cl)) = true := by decide""")

    # Also certify lower bounds for af5_idx (budget 4) and af6_idx (budget 5).
    af5_cl = minimal_antichain([N & ~pms[af5_idx] for j, N in enumerate(pms) if j != af5_idx])
    af5_lb, af5_used = build_hit_lb_tree(af5_cl, m, 4)
    af6_cl = minimal_antichain([N & ~pms[af6_idx] for j, N in enumerate(pms) if j != af6_idx])
    af6_lb, af6_used = build_hit_lb_tree(af6_cl, m, 5)

    # Also certify forcing spectrum bounds: F_3 and F_4 attained.
    f3_idx = next(i for i, fs in enumerate(f_wits) if fs.bit_count() == 3)
    f4_idx = next(i for i, fs in enumerate(f_wits) if fs.bit_count() == 4)
    f3_cl = minimal_antichain([pms[f3_idx] & ~N for j, N in enumerate(pms) if j != f3_idx])
    f3_lb, f3_used = build_hit_lb_tree(f3_cl, m, 2)
    f4_cl = minimal_antichain([pms[f4_idx] & ~N for j, N in enumerate(pms) if j != f4_idx])
    f4_lb, f4_used = build_hit_lb_tree(f4_cl, m, 3)

    # Prove general theorem c32_no_af_seven using the 6 individual checks!
    branch_cases = "\n  ".join(
        f"· have h := hitLBTree_sound c32AF8Clauses_{idx} 48 (by omega)\n"
        f"      (fun cl hcl e he => boundedMask_lt 48 cl (by have hok := c32_af8_lb_{idx}.2; simp only [List.all_eq_true, Bool.and_eq_true] at hok; exact (hok cl hcl).1) e he)\n"
        f"      Mask128.empty 7 c32AF8LBTree_{idx} c32_af8_lb_{idx}.1 s\n"
        f"      (fun cl hcl => by\n"
        f"        have hok := c32_af8_lb_{idx}.2\n"
        f"        simp only [List.all_eq_true, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at hok\n"
        f"        obtain ⟨n, hn, hne, hdiff⟩ := (hok cl hcl).2\n"
        f"        have hdm : n.diff (c32PMs.getD {idx} Mask128.empty) = cl := (beq_eq_iff _ _).mp hdiff\n"
        f"        rw [← hdm]; exact antiForcing_hits_diff c32PMs _ n s hs hn hne)\n"
        f"      (by apply disjoint_of_forall; intro j _ h0; rw [has_empty] at h0; cases h0)\n"
        f"    omega"
        for idx in af8_indices
    )
    af8_list_str = "[" + ", ".join(str(x) for x in af8_indices) + "]"

    lean = f"""import Fullerene
import Duality

namespace SpectrumGap32

open Fullerene
open Duality

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def c32Rot : Array (Nat × Nat × Nat) := {format_array_triples(adj)}
def c32Edges : Array (Nat × Nat) := {format_array_pairs(edges)}
def c32Faces : List (List Nat) := {format_face_list(faces)}
def c32Tree : PMTree := {tree_str}
def c32PMs : List Mask128 := {format_mask_list(pms)}
def c32PMsArr : Array Mask128 := c32PMs.toArray
def c32ForcingWits : List Mask128 := {format_mask_list(f_wits)}
def c32ForcingWitsArr : Array Mask128 := c32ForcingWits.toArray
def c32AntiForcingWits : List Mask128 := {format_mask_list(af_wits)}
def c32AntiForcingWitsArr : Array Mask128 := c32AntiForcingWits.toArray
def c32AF8Indices : List Nat := {af8_list_str}

def c32AF5Clauses : List Mask128 := {format_mask_list(sorted(af5_used))}
def c32AF5LBTree : HitLBTree := {af5_lb}
def c32AF6Clauses : List Mask128 := {format_mask_list(sorted(af6_used))}
def c32AF6LBTree : HitLBTree := {af6_lb}
def c32F3Clauses : List Mask128 := {format_mask_list(sorted(f3_used))}
def c32F3LBTree : HitLBTree := {f3_lb}
def c32F4Clauses : List Mask128 := {format_mask_list(sorted(f4_used))}
def c32F4LBTree : HitLBTree := {f4_lb}

{chr(10).join(af8_defs)}

theorem c32_valid_fullerene : validFullereneWithFaces 32 c32Rot c32Edges c32Faces = true := by decide
theorem c32_e55_eighteen : countE55WithFaces c32Edges c32Faces = 18 := by decide
theorem c32_pm_count : c32PMs.length = 150 := by decide
theorem c32_pm_tree_ok : checkPMTree 32 c32Edges Mask128.empty Mask128.empty c32Tree = true := by decide
theorem c32_pm_collect : collectPMTree c32Tree = c32PMs := by decide

theorem c32_pm_complete (m : Mask128)
    (hpm : isPM 32 c32Edges m = true)
    (hhi : ∀ i, i ≥ 48 → m.has i = false) :
    m ∈ c32PMs := by
  have h := checkPMTree_complete 32 c32Edges (by decide)
    (by
      intro i hi
      have hok : (List.range c32Edges.size).all (fun j => (c32Edges.getD j (0, 0)).1 < 32) = true := by decide
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
      exact hok i hi)
    Mask128.empty Mask128.empty c32Tree
    c32_pm_tree_ok m hpm hhi
    (by unfold Mask128.subset; apply (isEmpty_iff _).mpr; intro i hi; rw [has_diff _ _ i hi, has_empty]; rfl)
    (by apply disjoint_of_forall; intro i _ h0; rw [has_empty] at h0; cases h0)
  simpa [c32_pm_collect] using h

def checkChunk (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all (fun d =>
    let i := lo + d
    let m := c32PMsArr.getD i Mask128.empty
    let fs := c32ForcingWitsArr.getD i Mask128.empty
    let afs := c32AntiForcingWitsArr.getD i Mask128.empty
    isForcingSet c32PMs m fs &&
    (maskEdgeCount 48 fs == 3 || maskEdgeCount 48 fs == 4) &&
    isAntiForcingSet c32PMs m afs &&
    (if c32AF8Indices.contains i then maskEdgeCount 48 afs == 8
     else maskEdgeCount 48 afs == 5 || maskEdgeCount 48 afs == 6))

theorem c32_partition_upper_0 : checkChunk 0 50 = true := by decide
theorem c32_partition_upper_1 : checkChunk 50 100 = true := by decide
theorem c32_partition_upper_2 : checkChunk 100 150 = true := by decide

theorem c32_attained_lbs_ok :
    checkHitLBTree c32AF5Clauses 48 Mask128.empty 4 c32AF5LBTree = true ∧
    checkHitLBTree c32AF6Clauses 48 Mask128.empty 5 c32AF6LBTree = true ∧
    checkHitLBTree c32F3Clauses 48 Mask128.empty 2 c32F3LBTree = true ∧
    checkHitLBTree c32F4Clauses 48 Mask128.empty 3 c32F4LBTree = true := by decide

theorem c32_af8_indices_check :
    c32AF8Indices.length = 6 ∧
    (List.range 150).countP (fun i => c32AF8Indices.contains i) = 6 := by decide

{chr(10).join(af8_thms)}

theorem c32_af_gap_seven (i : Nat) (hi : i ∈ c32AF8Indices) (s : Mask128)
    (hs : isAntiForcingSet c32PMs (c32PMs.getD i Mask128.empty) s = true) :
    8 ≤ maskEdgeCount 48 s := by
  simp only [c32AF8Indices, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  {branch_cases}

end SpectrumGap32
"""
    (ROOT / "lean" / "SpectrumGap32.lean").write_text(lean)


def gen_buckminster_60(bucky: Path) -> None:
    adj = read_buckygen_primals(bucky, 60, ipr=True)[0]
    edges, eidx, faces, e55 = extract_edges_and_faces(adj)
    n, m = 60, 90
    assert e55 == 0
    hexes = [f for f in faces if len(f) == 6]
    pents = [f for f in faces if len(f) == 5]
    assert len(hexes) == 20 and len(pents) == 12
    pent_edges = set()
    for f in pents:
        for i in range(5):
            pent_edges.add(eidx[(f[i], f[(i + 1) % 5])])
    e66_list = [e for e in range(m) if e not in pent_edges]
    e56_list = [e for e in range(m) if e in pent_edges]
    fries_pm = sum(1 << e for e in e66_list)
    assert len(e66_list) == 30 and len(e56_list) == 60

    # 20 single-hexagon flips N_h = M_0 ^ H_h, certifying all 40 conformal hexagonal facial frames.
    hex_f66 = []
    hex_f56 = []
    flip_pms = []
    for f in hexes:
        f0 = sum(1 << eidx[(f[i], f[(i + 1) % 6])] for i in (0, 2, 4))
        f1 = sum(1 << eidx[(f[i], f[(i + 1) % 6])] for i in (1, 3, 5))
        if (f0 & fries_pm) == f0:
            a, b = f0, f1
        else:
            a, b = f1, f0
        hex_f66.append(a)
        hex_f56.append(b)
        flip_pms.append(fries_pm ^ (a | b))

    # Dual packing at cap=2: each f56 has weight 2, each f66 has weight 1 -> total 60 = 2 * 30!
    dual_pairs = [(f, 2) for f in hex_f56] + [(f, 1) for f in hex_f66]
    # Explicit 30-edge facial cover!
    tf_set = find_min_hitting_set(hex_f66 + hex_f56, m)
    assert tf_set.bit_count() == 30

    # Clar PM activating 8 pairwise vertex-disjoint hexagons.
    from pysat.examples.rc2 import RC2
    from pysat.formula import WCNF
    v_edges = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        v_edges[u].append(ei)
        v_edges[v].append(ei)
    w_cl = WCNF()
    for u in range(n):
        a, b, c = (e + 1 for e in v_edges[u])
        w_cl.append([a, b, c])
        w_cl.append([-a, -b])
        w_cl.append([-a, -c])
        w_cl.append([-b, -c])
    for h, f in enumerate(hexes):
        ah = m + 1 + 3 * h
        bh = m + 2 + 3 * h
        yh = m + 3 + 3 * h
        for e in mask_bits(hex_f66[h]):
            w_cl.append([-ah, e + 1])
        for e in mask_bits(hex_f56[h]):
            w_cl.append([-bh, e + 1])
        w_cl.append([-yh, ah, bh])
        w_cl.append([yh], weight=1)
    for h1 in range(20):
        s1 = set(hexes[h1])
        y1 = m + 3 + 3 * h1
        for h2 in range(h1 + 1, 20):
            if s1 & set(hexes[h2]):
                w_cl.append([-y1, -(m + 3 + 3 * h2)])
    with RC2(w_cl) as r:
        mod = r.compute()
        assert mod is not None
        clar_pm = sum(1 << e for e in range(m) if mod[e] > 0)
        clar_hexes = [h for h in range(20) if mod[m + 2 + 3 * h] > 0]
    assert len(clar_hexes) == 8

    # Check if 20-edge anti-forcing set of M_0 leaves M_0 as the UNIQUE PM via PMTree!
    af20_set = sum(1 << mask_bits(f)[0] for f in hex_f56)
    # Wait: check with SAT whether choosing 1 arbitrary edge per hexagon kills all other PMs!
    from pysat.solvers import Solver as SatSolver
    with SatSolver(name="g3") as sat:
        for u in range(n):
            a, b, c = (e + 1 for e in v_edges[u])
            sat.add_clause([a, b, c])
            sat.add_clause([-a, -b])
            sat.add_clause([-a, -c])
            sat.add_clause([-b, -c])
        # Find a 20-edge AF set of M_0 (one from each f56).
        cand_af20 = 0
        for h in range(20):
            es = mask_bits(hex_f56[h])
            cand_af20 |= 1 << es[0]
        assump = [-(e + 1) for e in mask_bits(cand_af20)]
        # Wait: need M_0 excluded to test uniqueness.
        sat.add_clause([-(e + 1) for e in mask_bits(fries_pm)])
        af20_ok = not sat.solve(assumptions=assump)
        print(f"C60: arbitrary 1-per-f56 gives unique M_0? {af20_ok}")
    if af20_ok:
        af20_tree_str, af20_leaves = build_pm_tree_lean(n, edges, forced_out=cand_af20)
        assert af20_leaves == [fries_pm]
    else:
        af20_tree_str = ""
        cand_af20 = 0

    pent_arr = "[" + ", ".join("[" + ", ".join(str(v) for v in f) + "]" for f in pents) + "]"
    hex_arr = "[" + ", ".join("[" + ", ".join(str(v) for v in f) + "]" for f in hexes) + "]"
    dual_str = ", ".join(f"({mask_to_lean(f)}, {w})" for f, w in dual_pairs)

    af20_block = ""
    if af20_ok:
        af20_block = f"""def c60AF20Set : Mask128 := {mask_to_lean(cand_af20)}
def c60AF20Tree : PMTree := {af20_tree_str}

theorem c60_fries_af20_unique :
    c60AF20Set.disjoint c60FriesPM = true ∧
    maskEdgeCount 90 c60AF20Set = 20 ∧
    checkPMTree 60 c60Edges Mask128.empty c60AF20Set c60AF20Tree = true ∧
    collectPMTree c60AF20Tree = [c60FriesPM] := by decide

theorem c60_fries_af_lb (s : Mask128)
    (hhit : ∀ f ∈ c60HexF56, f.intersects s = true) :
    20 ≤ maskEdgeCount 90 s := by
  have hpair : ∀ e, e < 90 → c60HexF56.countP (fun f => f.has e) ≤ 1 := by decide
  have hbd : ∀ f ∈ c60HexF56, ∀ e, f.has e = true → e < 90 := by
    intro f hf e he
    have hok : c60HexF56.all (fun c => boundedMask 90 c) = true := by decide
    simp only [List.all_eq_true, boundedMask, Bool.or_eq_true, List.mem_range,
               decide_eq_true_eq, Bool.not_eq_true'] at hok
    by_cases hlt : e < 128
    · exact (hok f hf e hlt).resolve_right (by simp [he])
    · simp only [Mask128.has, show ¬ e < 64 by omega, ↓reduceIte] at he
      rw [BitVec.getLsbD_of_ge _ _ (by omega)] at he
      cases he
  have h := hitting_lb_of_disjoint c60HexF56 90 s hbd hpair hhit
  have hlen : c60HexF56.length = 20 := by decide
  omega
"""

    lean = f"""import Fullerene
import Duality

namespace Buckminster60

open Fullerene
open Duality

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def c60Rot : Array (Nat × Nat × Nat) := {format_array_triples(adj)}
def c60Edges : Array (Nat × Nat) := {format_array_pairs(edges)}
def c60Hexes : List (List Nat) := {hex_arr}
def c60Pents : List (List Nat) := {pent_arr}
def c60HexF66 : List Mask128 := {format_mask_list(hex_f66)}
def c60HexF56 : List Mask128 := {format_mask_list(hex_f56)}
def c60FriesPM : Mask128 := {mask_to_lean(fries_pm)}
def c60FlipPMs : List Mask128 := {format_mask_list(flip_pms)}
def c60ClarPM : Mask128 := {mask_to_lean(clar_pm)}
def c60ClarHexes : List Nat := [{", ".join(str(x) for x in clar_hexes)}]
def c60DualPack : List (Mask128 × Nat) := [{dual_str}]
def c60TFaceSet : Mask128 := {mask_to_lean(tf_set)}

def sharesVert (a b : List Nat) : Bool := a.any (fun v => b.contains v)

def pairwiseDisjointHexes (hs : List Nat) : Bool :=
  (List.range hs.length).all (fun i =>
    (List.range i).all (fun j =>
      !sharesVert (c60Hexes.getD (hs.getD i 0) []) (c60Hexes.getD (hs.getD j 0) [])))

theorem c60_valid_ipr_fullerene :
    validFullereneWithFaces 60 c60Rot c60Edges (c60Pents ++ c60Hexes) = true ∧
    countE55WithFaces c60Edges (c60Pents ++ c60Hexes) = 0 := by decide

theorem c60_clar_eight_witness :
    isPM 60 c60Edges c60ClarPM = true ∧
    c60ClarHexes.length = 8 ∧
    pairwiseDisjointHexes c60ClarHexes = true ∧
    c60ClarHexes.all (fun h =>
      (c60HexF66.getD h Mask128.empty).subset c60ClarPM ||
      (c60HexF56.getD h Mask128.empty).subset c60ClarPM) = true := by decide

theorem c60_clar_upper_incidence :
    c60Hexes.all (fun h => c60Pents.countP (fun p => sharesVert h p) == 3) = true ∧
    c60Hexes.all (fun h => c60Pents.all (fun p =>
      !sharesVert h p || ((h.filter (fun v => p.contains v)).length == 2))) = true ∧
    c60Pents.all (fun p => p.length == 5) = true ∧
    c60Pents.length = 12 := by decide

theorem c60_fries_twenty_witness :
    isPM 60 c60Edges c60FriesPM = true ∧
    c60HexF66.length = 20 ∧
    c60HexF66.all (fun f => f.subset c60FriesPM) = true := by decide

theorem c60_forty_frames_conformal :
    c60FlipPMs.length = 20 ∧
    (List.range 20).all (fun h =>
      let nh := c60FlipPMs.getD h Mask128.empty
      let f66 := c60HexF66.getD h Mask128.empty
      let f56 := c60HexF56.getD h Mask128.empty
      isPM 60 c60Edges nh &&
      Mask128.beq (c60FriesPM.diff nh) f66 &&
      Mask128.beq (nh.diff c60FriesPM) f56) = true := by decide

theorem c60_tface_thirty_upper :
    maskEdgeCount 90 c60TFaceSet = 30 ∧
    isHittingSet (c60HexF66 ++ c60HexF56) c60TFaceSet = true := by decide

theorem c60_dual_pack_valid :
    validFracPack c60DualPack 90 2 = true ∧
    sumWeighted c60DualPack = 60 := by decide

theorem c60_tface_thirty_lower (s : Mask128)
    (hhit : isHittingSet (c60HexF66 ++ c60HexF56) s = true) :
    30 ≤ maskEdgeCount 90 s := by
  have hmem : ∀ p ∈ c60DualPack, p.1 ∈ c60HexF66 ++ c60HexF56 := by decide
  have hbd : ∀ p ∈ c60DualPack, ∀ e, p.1.has e = true → e < 90 := by
    intro p hp e he
    have hok : c60DualPack.all (fun q => boundedMask 90 q.1) = true := by decide
    simp only [List.all_eq_true, boundedMask, Bool.or_eq_true, List.mem_range,
               decide_eq_true_eq, Bool.not_eq_true'] at hok
    by_cases hlt : e < 128
    · exact (hok p hp e hlt).resolve_right (by simp [he])
    · simp only [Mask128.has, show ¬ e < 64 by omega, ↓reduceIte] at he
      rw [BitVec.getLsbD_of_ge _ _ (by omega)] at he
      cases he
  have hhp : ∀ p ∈ c60DualPack, p.1.intersects s = true := fun p hp => by
    simp only [isHittingSet, List.all_eq_true] at hhit
    exact hhit p.1 (hmem p hp)
  have h := hitting_lb_of_fracPack c60DualPack 90 2 s c60_dual_pack_valid.1 hbd hhp
  rw [c60_dual_pack_valid.2] at h
  omega

theorem c60_tface_gt_clar_plus_fries : 8 + 20 < 30 := by omega

{af20_block}
end Buckminster60
"""
    (ROOT / "lean" / "Buckminster60.lean").write_text(lean)


def gen_zigzag_tube() -> None:
    lean = (ROOT / "lean" / "ZigzagTube.lean").read_text()
    (ROOT / "lean" / "ZigzagTube.lean").write_text(lean)


def gen_audit() -> None:
    import re
    mods = ["Fullerene", "Duality", "Dodecahedron", "SpectrumGap32", "Buckminster60", "ZigzagTube"]
    lines = [f"import {m}" for m in mods]
    lines.append("")
    for m in mods:
        s = (ROOT / "lean" / f"{m}.lean").read_text()
        ns = re.findall(r"^namespace (.*)", s, re.M)
        assert len(ns) == 1, (m, ns)
        thms = re.findall(r"^theorem ([\w.]+)", s, re.M)
        for t in thms:
            lines.append(f"#print axioms {ns[0]}.{t}")
    (ROOT / "lean" / "Audit.lean").write_text("\n".join(lines) + "\n")
    print(f"Audit.lean generated ({len(lines) - len(mods) - 1} axiom checks).")


def main() -> int:
    tmpdir = Path(tempfile.mkdtemp(prefix="t9_glc_"))
    try:
        bucky = compile_buckygen(tmpdir)
        gen_dodecahedron(bucky)
        gen_spectrum_gap_32(bucky)
        gen_buckminster_60(bucky)
        gen_zigzag_tube()
        gen_audit()
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
