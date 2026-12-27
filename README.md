# Track 9: Forcing Spectra, Anti-Forcing Spectra, and Complete Forcing in Real Carbon (5,6)-Fullerenes

Self-contained computational, analytical, and pure-core Lean `4.36.0` companion repository for:

> Wangchaohong Ke, *"Anti-forcing spectrum gaps, frame packing, and complete forcing in real carbon $(5,6)$-fullerenes"* (2026).

## Main Results

1. **Exhaustive $C_{20}\text{–}C_{48}$ census (`541` isomers, `617,672` perfect matchings):**
   - Zero counterexamples to Che–Chen forcing-spectrum continuity ($\operatorname{Spec}_f(C_n)$ is an integer interval on all `541` isomers).
   - Exactly `16` isomers exhibit discontinuous anti-forcing spectra $\operatorname{Spec}_{\mathrm{af}}(C_n)$, all missing $\operatorname{Af}(G) - 1$; the unique smallest is $C_{32}\#1$ ($n = 32$, $e_{55} = 18$, $|\mathcal{M}| = 150$, $\operatorname{Spec}_{\mathrm{af}}(C_{32}\#1) = \{5, 6, 8\}$).
   - On $C_{20}\text{–}C_{40}$ (`92` isomers), `91/92` satisfy $\operatorname{cf}(G) > \nu_{\mathrm{fr}}(G)$ (the unique exception is $C_{38}\#11$ with $\nu_{\mathrm{fr}} = \operatorname{cf} = 15$), `cf - nu_fr` has distribution `{0:1, 1:7, 2:45, 3:39}`, `C40#4` uniquely exhibits $\nu_{\mathrm{fr}} = 15 < 16 = \tau_{\mathrm{face}}$ ($\tau^* = 16.5$, $\operatorname{cf} = 18$), and `92/92` violate the bipartite $(4,6)$-fullerene identity $\operatorname{cf} = \operatorname{Cl} + \operatorname{Fr}$ (`cf - Cl - Fr` $\in [4, 13]$).
2. **IPR fullerenes ($C_{60}\text{–}C_{80}$) and first icosahedral spectrum-gap discoveries:**
   - Buckminsterfullerene $I_h\text{-}C_{60}$ ($|\mathcal{M}| = 12{,}500$) has continuous $\operatorname{Spec}_f = \{5,\dots,10\}$ but a **triple anti-forcing spectrum gap** $\operatorname{Spec}_{\mathrm{af}}(I_h\text{-}C_{60}) = \{8,9,10,11,12,13,14,16,18,20\}$ (missing `15, 17, 19`).
   - Icosahedral $I_h\text{-}C_{80}$ (`C80#3`, $|\mathcal{M}| = 140{,}625$) has continuous $\operatorname{Spec}_f = \{5,\dots,9\}$ and a **discontinuous anti-forcing spectrum** $\operatorname{Spec}_{\mathrm{af}}(I_h\text{-}C_{80}) = \{8,9,10,11,12,13,14,15,17\}$ (missing `16`).
   - Closed-form dual proof on $I_h\text{-}C_{60}$: $\operatorname{Cl} = 8$, $\operatorname{Fr} = 20$, $\tau_{\mathrm{face}} = \tau^* = \operatorname{cf} = 30 > 28 = \operatorname{Cl} + \operatorname{Fr}$.
   - Exact invariants for IPR $C_{60}\#1, C_{70}\#1, C_{72}\#1, C_{74}\#1, C_{76}\#1, C_{76}\#2, C_{80}\#3$, plus Kasteleyn Pfaffian PM counts and $|\operatorname{Aut}|$ for all `18` IPR isomers of $C_{60}\text{–}C_{80}$.
3. **Capped fullerene nanotube families & unbounded Clar–Fries divergence:**
   - Exact values for $(5,0)$ zigzag $C_{20+10k}$ ($k=0..6$), $(6,0)$ zigzag $C_{24+12k}$ ($k=0..3$), $(5,5)$ IPR armchair $C_{60+10k}$ ($k=0..2$), and $(10,0)$ IPR zigzag $C_{80}$.
   - Universal odd-cut belt bound for all $k \ge 0$ in $(5,0)$ $C_{20+10k}$: $\operatorname{Fr} \le 2k$, $\operatorname{Cl} + \operatorname{Fr} \le 4k$, $\tau_{\mathrm{face}} \ge 5k$, hence $\tau_{\mathrm{face}} - (\operatorname{Cl} + \operatorname{Fr}) \ge k \to \infty$ (observed $10..20$ for $k=0..6$).
4. **Pure-core Lean `4.36.0` formalization (`95` axiom checks, zero Mathlib):**
   - Modules: `Fullerene.lean`, `Duality.lean`, `Dodecahedron.lean`, `SpectrumGap32.lean`, `Buckminster60.lean`, `ZigzagTube.lean`, `Audit.lean`.
   - Zero `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, or custom declarations; axioms strictly $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$ (`logs/axioms.txt`).

## Quick Verification

```bash
bash verify.sh --quick   # Check SHA-256, C20-C48 Kasteleyn summary, and Lean 4.36.0 audit
bash verify.sh --check   # Adds C++17 C20-C40 census rebuild, Engine B, nanotubes, and IPR census
bash verify.sh --paper   # Adds clean tectonic PDF rebuild in a temp dir with zero-warning gate
```

## Directory Layout

- `paper/` — `fullerene56_forcing.tex`, `refs.bib`, `fullerene56_forcing.pdf`
- `lean/` — pure-core Lean `4.36.0` modules and `lean-toolchain`
- `logs/axioms.txt` — exact `#print axioms` audit output
- `src/` — C++17 solver (`fullerene_forcing.cpp`), third-party `buckygen`, Python solvers/verifiers (`kasteleyn.py`, `nanotubes56.py`, `ipr_census.py`, `report56.py`, `independent_verify.py`, `gen_lean_certs.py`), and `lean.sh`
- `results/` — reproducible CSV/JSON census and verification artifacts
- `docs/` — `OPEN_STATUS_AUDIT.md`, `FORMALIZATION.md`, `REPRODUCTION.md`

## License

- All original code, data, verification scripts, and pure-core Lean `4.36.0` proofs are licensed under the **Apache License, Version 2.0** (`LICENSE`).
- Unmodified third-party files `src/third_party/buckygen.c` and `src/third_party/splay.c` (`Copyright (c) 2012 Ghent University`, Brinkmann–Goedgebeur–McKay 2012) remain under **GNU GPL v3 or later** and are invoked solely as an external subprocess via stdin/stdout pipes. See `src/third_party/NOTICE`.
