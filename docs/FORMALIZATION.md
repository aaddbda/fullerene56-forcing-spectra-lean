# Lean 4.36.0 Formalization Map

All formal proofs in `lean/` use **pure Lean `4.36.0` core/Std** with **zero Mathlib dependencies**, zero `sorry`, zero `admit`, zero `native_decide`, zero `unsafe`, zero `implemented_by`, and zero custom declarations. Every theorem is audited via `#print axioms` in `lean/Audit.lean` (`95` total checks, output recorded in `logs/axioms.txt`), confirming dependencies strictly within `{propext, Classical.choice, Quot.sound}`.

## Module Summary

| File | Namespace | Core Role |
| :--- | :--- | :--- |
| `lean/Fullerene.lean` | `Fullerene` | 128-bit `Mask128` bitsets with `BitVec` soundness lemmas, cubic planar rotation/face validator (`validFullereneWithFaces`, `countE55WithFaces`), `isPM`, `isForcingSet`, `isAntiForcingSet`, `isCompleteForcingSet`, `boundedMask_lt`, `antiForcing_hits_diff`, and exhaustive `PMTree` completeness (`checkPMTree_complete`). |
| `lean/Duality.lean` | `Duality` | Integer-scaled fractional packing (`validFracPack`), weak LP duality (`hitting_lb_of_fracPack`, `hitting_lb_of_disjoint`), and dual-LP-pruned branch-and-bound hitting-set refutation trees (`HitLBTree`, `hitLBTree_sound`). |
| `lean/Dodecahedron.lean` | `Dodecahedron` | Complete kernel-certified characterization of $`C_{20}`$ (dodecahedron). |
| `lean/SpectrumGap32.lean` | `SpectrumGap32` | Complete kernel-certified characterization of minimal anti-forcing gap fullerene $`C_{32}\#1`$. |
| `lean/Buckminster60.lean` | `Buckminster60` | Kernel-certified IPR, Clar/Fries, closed-form facial cover duality, and Fries anti-forcing witness for $`I_h\text{-}C_{60}`$. |
| `lean/ZigzagTube.lean` | `ZigzagTube` | Belt-level Clar/Fries bounds, universal degree-2 conformal-hexagon dual packing, and infinite $`(5,0)`$ defect theorem for all $`k \in \mathbb{N}`$. |
| `lean/Audit.lean` | (top-level) | 1-to-1 `#print axioms` audit across all `95` theorems in the six proof modules. |

## Paper-to-Lean Theorem Mapping

| Mathematical Result | Lean Theorem(s) | Exact Scope Certified by Kernel |
| :--- | :--- | :--- |
| Weak LP duality for hitting sets & frame packing | `Duality.hitting_lb_of_fracPack`, `Duality.hitting_lb_of_disjoint` | For any finite family of `Mask128` clauses on $`m`$ edges, valid capacity-`cap` packing bounds `sumWeighted ≤ maskEdgeCount m s * cap`. |
| Dual-pruned branch-and-bound soundness | `Duality.hitLBTree_sound` | Verified `HitLBTree` certifies `budget < maskEdgeCount m s` for every hitting set `s` disjoint from `forb`. |
| Exhaustive PM enumeration completeness | `Fullerene.checkPMTree_complete` | Any valid `PMTree` contains every bounded perfect matching compatible with `(forcedIn, forcedOut)`. |
| $`C_{20}`$ validity, $`e_{55} = 30`$, and $`\lvert \mathcal{M}\rvert = 36`$ | `Dodecahedron.c20_valid_fullerene`, `c20_e55_thirty`, `c20_pm_count`, `c20_pm_complete` | Complete rotation-system validation and all `36` PMs of $`C_{20}`$. |
| $`C_{20}`$ frame size $`\ge 4`$ & packing $`\nu_{\mathrm{fr}}(C_{20}) = 7`$ | `Dodecahedron.c20_frame_ge_four`, `c20_pack_seven_valid`, `c20_no_eight_disjoint_frames` | Every distinct PM pair differs by $`\ge 4`$ edges; 7 disjoint frames exist; 8 cannot fit in 30 edges. |
| $`C_{20}`$ fractional optimum $`2\nu^* = 2\tau^* = 15`$ | `Dodecahedron.c20_frac_fifteen_halves` | Capacity-2 packing of 15 frames of total weight 15 (dual to uniform weight-1 cover). |
| $`C_{20}`$ complete forcing $`\mathrm{cf}(C_{20}) = 10`$ | `Dodecahedron.c20_cf_upper`, `c20_cf_lb_ok`, `c20_cf_lower` | Explicit 10-edge complete forcing set and `HitLBTree` lower bound `≥ 10`. |
| $`C_{20}`$ spectra $`\mathrm{Spec}_f = \{3\}`$, $`\mathrm{Spec}_{\mathrm{af}} = \{4,5\}`$ | `Dodecahedron.c20_spectra_upper`, `c20_spectra_lbs_ok` | All 36 PMs certified with forcing size 3 and anti-forcing size in `{4,5}`, plus lower bounds refuting 2, 3, and 4 respectively. |
| $`C_{32}\#1`$ validity, $`e_{55} = 18`$, and $`\lvert \mathcal{M}\rvert = 150`$ | `SpectrumGap32.c32_valid_fullerene`, `c32_e55_eighteen`, `c32_pm_count`, `c32_pm_complete` | Complete rotation-system validation and all `150` PMs of $`C_{32}\#1`$. |
| $`C_{32}\#1`$ anti-forcing spectrum gap $`7 \notin \mathrm{Spec}_{\mathrm{af}}(C_{32}\#1) = \{5,6,8\}`$ | `SpectrumGap32.c32_partition_upper_0..2`, `c32_attained_lbs_ok`, `c32_af8_indices_check`, `c32_af8_lb_*`, `c32_af_gap_seven` | Partition of all `150` PMs into `144` with anti-forcing sets of size `5` or `6` and `6` with disjoint-frame lower bounds `≥ 8`; values `5,6,8` and forcing values `3,4` attained with lower bounds. |
| $`I_h\text{-}C_{60}`$ IPR validity, $`\mathrm{Cl} = 8`$, $`\mathrm{Fr} = 20`$ | `Buckminster60.c60_valid_ipr_fullerene`, `c60_clar_eight_witness`, `c60_clar_upper_incidence`, `c60_fries_twenty_witness` | `12` pentagons, `20` hexagons, `e55 = 0`; explicit Clar PM (`8` disjoint hexagons) + `(3,2)` pentagon-hexagon double-count incidence; Fries PM activating all `20` hexagons. |
| $`I_h\text{-}C_{60}`$ closed-form facial cover $`\tau_{\mathrm{face}} = 30 > 28 = \mathrm{Cl} + \mathrm{Fr}`$ | `Buckminster60.c60_forty_frames_conformal`, `c60_tface_thirty_upper`, `c60_dual_pack_valid`, `c60_tface_thirty_lower`, `c60_tface_gt_clar_plus_fries` | 21 valid PMs witness all 40 conformal hexagonal frames; capacity-2 dual packing `(20×2 + 20×1 = 60)` proves lower bound `30`; explicit 30-edge cover achieves `30`. |
| $`I_h\text{-}C_{60}`$ Fries anti-forcing $`\mathrm{af}(I_h\text{-}C_{60}, M_0) = 20`$ | `Buckminster60.c60_fries_af20_unique`, `c60_fries_af_lb` | 20 pairwise disjoint 3-edge $`E_{56}`$ frames give lower bound `20`; explicit 20-edge set gives unique PM `[M_0]` via `PMTree`. |
| $`(5,0)`$ zigzag nanotube Clar–Fries defect $`\ge k`$ ($`\forall k \in \mathbb{N}`$) | `ZigzagTube.belt_odd_cut_fries_le_two`, `belt_sum_fries_le`, `universal_tface_ge_conformal_hexes`, `zigzag_5_0_clar_fries_defect` | All `32×32` odd-cut belt states obey `pop5 am ≤ 2` (`Fr ≤ 2k`, `Cl + Fr ≤ 4k`); degree-2 conformal hexagon packing yields `2 * maskEdgeCount ≥ frames.length`; arithmetic gives `k ≤ tface - (cl + fr)`. |

## Computational-Only Results (Outside Lean Kernel)

The following large-scale results are established via dual-engine exact computation (Engine A: C++17 `fullerene_forcing.cpp` with `buckygen` + orbit-cut HiGHS LP/MILP; Engine B: arbitrary-precision Kasteleyn Pfaffian + pure-Python exhaustive PM enumeration + PySAT `RC2` / HiGHS in `independent_verify.py`):

- Exhaustive $`C_{20}\text{–}C_{48}`$ spectra (`541` isomers, `617,672` PMs) and $`C_{20}\text{–}C_{40}`$ exact `cf`/`nu_fr` (`92` isomers);
- Triple anti-forcing gap `{15, 17, 19}` in $`I_h\text{-}C_{60}`$ (`12,500` PMs, `158` orbits) and single gap `{16}` in $`I_h\text{-}C_{80}`$ (`140,625` PMs, `1,242` orbits);
- Exact `cf = 30` and `nu_fr` on $`I_h\text{-}C_{60}`$, full IPR invariants on `C60..C76` + `Ih-C80`, and Kasteleyn PM counts on all `18` IPR isomers `C60..C80`;
- Exact finite members of the four capped nanotube families `(5,0)`, `(6,0)`, `(5,5)`, `(10,0)` in `results/nanotubes56.json`.
