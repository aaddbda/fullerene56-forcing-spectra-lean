# Open-Status, Prior-Art, and Exact-Definition Audit — Track 9 (2026-12-26)

## Decision

We target **real carbon $`(5,6)`$-fullerenes $`C_n`$** (non-bipartite $`3`$-regular planar graphs with $`12`$ pentagonal faces and $`n/2 - 10`$ hexagonal faces), uniting:
1. **Sub-Target 9A (Forcing & Anti-Forcing Spectra):** Extending spectrum verification beyond Han, Zhou, and Wang (2023, who computed $`\mathrm{Spec}_f`$ and $`\mathrm{Spec}_{\mathrm{af}}`$ for the $`3{,}958`$ non-IPR isomers of $`C_{20}\text{–}C_{58}`$ via ILP) into **IPR fullerenes ($`C_{60}\text{–}C_{80}`$)** and **capped carbon nanotubes**, while providing the **first kernel-checked Lean 4.36.0 proof** of a minimal anti-forcing spectrum gap ($`7 \notin \mathrm{Spec}_{\mathrm{af}}(C_{32}\#1) = \{5,6,8\}`$) and of $`\mathrm{Spec}_f(C_{20}) = \{3\}`$, $`\mathrm{Spec}_{\mathrm{af}}(C_{20}) = \{4,5\}`$.
2. **Sub-Target 9B (Complete Forcing, Frame Packing, and Clar/Fries Relations on Non-Bipartite Fullerenes):** While He and Zhang (2024) and Xu and Yan (2026) resolved $`\mathrm{cf} = \mathrm{Cl} + \mathrm{Fr}`$ on *bipartite* $`(4,6)`$-fullerenes, **no published determination** of $`\mathrm{cf}(C_n)`$, $`\nu_{\mathrm{fr}}(C_n)`$, $`\tau^*(C_n)`$, or their exact relationship to $`\mathrm{Cl}(C_n)`$, $`\mathrm{Fr}(C_n)`$, $`F(C_n)`$, and $`\mathrm{Af}(C_n)`$ exists for general non-bipartite $`(5,6)`$-fullerenes, $`I_h\text{-}C_{60}`$, $`D_{5h}\text{-}C_{70}`$, or capped $`(5,0)`$/$`(6,0)`$/$`(5,5)`$/$`(10,0)`$ fullerene nanotubes.

Because non-bipartite pentagons have odd length $`5`$, they generate **girth-$`5`$ parity frustration** immediately at $`C_{20}`$ (dodecahedron), yielding $`\tau_{\mathrm{face}} = \mathrm{Cl} = \mathrm{Fr} = 0`$, $`\nu_{\mathrm{fr}} = 7`$, $`\tau^* = 15/2`$, and $`\mathrm{cf} = 10`$ — a strict packing gap $`\mathrm{cf} - \nu_{\mathrm{fr}} = 3`$ and fractional gap $`\mathrm{cf} - \tau^* = 5/2`$ already at $`n = 20`$ (far smaller than the bipartite Barnette order $`n = 32`$).

## Exact Definitions and Conventions (Non-Bipartite $`(5,6)`$-Fullerenes)

For a finite $`(5,6)`$-fullerene graph $`G = (V, E)`$ ($`|V| = n`$, $`|E| = 3n/2`$, $`12`$ pentagonal faces, $`n/2 - 10`$ hexagonal faces, set of perfect matchings / Kekulé structures $`\mathcal{M}(G)`$):

1. **Forcing number and spectrum:** For $`M \in \mathcal{M}(G)`$, a subset $`S \subseteq M`$ is a *forcing set* if $`S \subseteq N \implies N = M`$ for all $`N \in \mathcal{M}(G)`$. Then $`f(G, M) = \min |S|`$, $`F(G) = \max_M f(G, M)`$, and $`\mathrm{Spec}_f(G) = \{f(G, M) : M \in \mathcal{M}(G)\}`$.
2. **Anti-forcing number and spectrum:** For $`M \in \mathcal{M}(G)`$, a subset $`S \subseteq E(G) \setminus M`$ is an *anti-forcing set* if $`G - S`$ has $`M`$ as its unique perfect matching (equivalently $`N \cap S = \emptyset \implies N = M`$). Then $`\mathrm{af}(G, M) = \min |S|`$, $`\mathrm{Af}(G) = \max_M \mathrm{af}(G, M)`$, and $`\mathrm{Spec}_{\mathrm{af}}(G) = \{\mathrm{af}(G, M) : M \in \mathcal{M}(G)\}`$.
3. **Complete forcing, frames, packing, and LP duality:** A cycle $`C \subseteq G`$ is *conformal* if $`G - V(C)`$ has a perfect matching. Every symmetric difference $`M \triangle N`$ ($`M \neq N`$) decomposes into vertex-disjoint even conformal cycles, each splitting into two alternating halves called *frames*. A *complete forcing set* $`S \subseteq E(G)`$ hits every frame (equivalently $`M \cap S \subseteq N \implies M = N`$ for all $`M, N \in \mathcal{M}(G)`$). Then $`\mathrm{cf}(G) = \min |S|`$, $`\nu_{\mathrm{fr}}(G)`$ is the maximum number of pairwise edge-disjoint frames, and $`\nu^*(G) = \tau^*(G)`$ is the common LP optimum. Weak LP duality yields the two-branch relations:

$$
\mathrm{cf}(G) \;\ge\; \tau^*(G) \;=\; \nu^*(G) \;\ge\; \nu_{\mathrm{fr}}(G) \;\ge\; \nu_{\mathrm{face}}(G), \qquad \mathrm{cf}(G) \;\ge\; \tau_{\mathrm{face}}(G) \;\ge\; \tau_{\mathrm{face}}^{\mathrm{LP}}(G) \;\ge\; \nu_{\mathrm{face}}(G),
$$

   with $`\tau^*(G) \ge \tau_{\mathrm{face}}^{\mathrm{LP}}(G)`$. Note that $`\nu_{\mathrm{fr}}(G)`$ and $`\tau_{\mathrm{face}}(G)`$ are incomparable in general (e.g., on $`C_{40}\#4`$, $`\nu_{\mathrm{fr}} = 15 < 16 = \tau_{\mathrm{face}} < 16.5 = \tau^* < 18 = \mathrm{cf}`$).
4. **Hexagon-only chemistry conventions for $`\mathrm{Cl}`$, $`\mathrm{Fr}`$, and $`\tau_{\mathrm{face}}`$:** Because every pentagon has odd length $`5`$, **no pentagonal face can ever be an alternating cycle or a conformal face**. Following standard chemical graph theory, $`\mathrm{Fr}(G)`$ is the maximum number of $`M`$-alternating *hexagonal* faces over $`M \in \mathcal{M}(G)`$; $`\mathrm{Cl}(G)`$ is the maximum number of pairwise vertex-disjoint $`M`$-alternating *hexagonal* faces over $`M \in \mathcal{M}(G)`$; and $`\tau_{\mathrm{face}}(G)`$ is the minimum cardinality of an edge set meeting both alternating halves of every *conformal hexagonal face*.
5. **Isolated Pentagon Rule (IPR):** $`e_{55}(G)`$ counts edges shared by two pentagonal faces. A fullerene is IPR iff $`e_{55}(G) = 0`$.

## Verified Reference Values (Sanity Checks)

- **$`C_{20}`$ (dodecahedron):** $`|\mathcal{M}| = 36`$, $`e_{55} = 30`$, $`\mathrm{Cl} = \mathrm{Fr} = \tau_{\mathrm{face}} = 0`$, $`\mathrm{Spec}_f = \{3\}`$, $`\mathrm{Spec}_{\mathrm{af}} = \{4, 5\}`$.
- **$`C_{24}`$:** $`|\mathcal{M}| = 54`$, $`\mathrm{Spec}_f = \{2, 3\}`$, $`\mathrm{Spec}_{\mathrm{af}} = \{4, 5, 6\}`$.
- **$`C_{26}`$:** $`|\mathcal{M}| = 63`$, $`\mathrm{af}(C_{26}) = 5`$ (Yang–Zhang–Lin 2015), $`\mathrm{Spec}_f = \{3\}`$, $`\mathrm{Spec}_{\mathrm{af}} = \{5, 6\}`$.
- **$`I_h\text{-}C_{60}`$ (buckminsterfullerene):** $`|\mathcal{M}| = 12{,}500`$, $`\mathrm{Spec}_f = \{5, 6, 7, 8, 9, 10\}`$ (Vukičević–Randić 2005), **triple anti-forcing spectrum gap** $`\mathrm{Spec}_{\mathrm{af}} = \{8,9,10,11,12,13,14,16,18,20\}`$ (missing `15, 17, 19`), $`\mathrm{Cl} = 8`$, $`\mathrm{Fr} = 20`$, $`\tau_{\mathrm{face}} = \tau^* = \mathrm{cf} = 30 > 28 = \mathrm{Cl} + \mathrm{Fr}`$.
- **$`D_{5h}\text{-}C_{70}`$:** $`|\mathcal{M}| = 52{,}168`$, $`\mathrm{Cl} = 9`$, $`\mathrm{Fr} = 20`$, $`\tau_{\mathrm{face}} = 31 > 30 = \tau_{\mathrm{face}}^{\mathrm{LP}}`$, $`\mathrm{cf} = 33`$.
- **$`I_h\text{-}C_{80}`$ (`C80#3`):** $`|\mathcal{M}| = 140{,}625`$, $`\mathrm{Spec}_f = \{5,6,7,8,9\}`$, **discontinuous anti-forcing spectrum** $`\mathrm{Spec}_{\mathrm{af}} = \{8,9,10,11,12,13,14,15,17\}`$ (missing `16`), $`\mathrm{Cl} = 4`$, $`\mathrm{Fr} = 10`$, $`\tau_{\mathrm{face}} = \mathrm{cf} = 36 > 30 = \tau_{\mathrm{face}}^{\mathrm{LP}}`$.

## Verified Prior Art (Through 2026-12-26)

1. **P. W. Kasteleyn**, *"Graph Theory and Crystal Physics"*, in F. Harary (ed.), *Graph Theory and Theoretical Physics*, Academic Press, London (1967), 43–110. Pfaffian orientation method for exact planar perfect matching counts $`|\mathcal{M}(G)| = \sqrt{|\det K|}`$.
2. **Damir Vukičević and Milan Randić**, *"On Kekulé structures of buckminsterfullerene"*, *Chemical Physics Letters* 401(4–6) (2005), 446–450. Classifies the $`12{,}500`$ Kekulé structures ($`158`$ symmetry-distinct) of $`I_h\text{-}C_{60}`$ with innate degrees of freedom $`\mathrm{Spec}_f(C_{60}) = \{5,6,7,8,9,10\}`$.
3. **Heping Zhang, Dong Ye, and Wai-Chee Shiu**, *"Forcing matching numbers of fullerene graphs"*, *Discrete Applied Mathematics* 158(5) (2010), 573–582, `doi:10.1016/j.dam.2009.10.013`.
4. **Zhongyuan Che and Zhibo Chen**, *"Forcing on perfect matchings — A survey"*, *MATCH Communications in Mathematical and in Computer Chemistry* 66(1) (2011), 93–136. Popularized the fullerene forcing-spectrum continuity question.
5. **Gunnar Brinkmann, Jan Goedgebeur, and Brendan D. McKay**, *"The Generation of Fullerenes"*, *Journal of Chemical Information and Modeling* 52(11) (2012), 2910–2918, `doi:10.1021/ci3003107`. Source of `buckygen` (copied locally in `src/third_party/`).
6. **Qin Yang, Heping Zhang, and Yuqing Lin**, *"On the anti-forcing number of fullerene graphs"*, *MATCH Communications in Mathematical and in Computer Chemistry* 74(3) (2015), 673–692 (`arXiv:1503.01900`). Proves $`\mathrm{af}(C_n) \ge 4`$ for every fullerene and $`\mathrm{af}(C_{26}) = 5`$.
7. **Kai Deng and Heping Zhang**, *"Anti-forcing spectrum of any cata-condensed hexagonal system is continuous"*, *Frontiers of Mathematics in China* 12(2) (2017), 325–337, `doi:10.1007/s11464-016-0605-0`.
8. **Hui Han, Yuyu Zhou, and Yantong Wang**, *"Continuity of Matching Forcing Spectra and Anti-Forcing Spectra for Lower-Order Fullerenes"*, *Advances in Applied Mathematics* 12(3) (2023), 1173–1187, `doi:10.12677/aam.2023.123119`. ILP computation of $`\mathrm{Spec}_f`$ and $`\mathrm{Spec}_{\mathrm{af}}`$ for the $`3{,}958`$ non-IPR isomers of $`C_{20}\text{–}C_{58}`$, reporting continuity and gap cases. Leaves IPR fullerenes ($`n \ge 60`$), formal Lean proofs, and complete forcing / frame packing ($`\mathrm{cf}, \nu_{\mathrm{fr}}, \tau^*`$) open.
9. **Xin He and Heping Zhang**, *"Complete forcing numbers of $`(4,6)`$-fullerenes"*, *Discrete Applied Mathematics* 357 (2024), 385–398, `doi:10.1016/j.dam.2024.07.001`.
10. **Javad B. Ebrahimi, Aref Namayandeh, and Elahe Tohidi**, *"Bounds on the complete forcing numbers of graphs"*, *Discrete Applied Mathematics* 379 (2026), 895–906, `doi:10.1016/j.dam.2025.10.030`.
11. **Tianyi Xu and Hechun Yan**, *"A Proof of the He–Zhang Conjecture on Complete Forcing in $`(4,6)`$-Fullerenes"*, Zenodo preprint v2.0 (2026), `doi:10.5281/zenodo.25041472`.
12. **Wangchaohong Ke**, *"Frame packing and complete forcing in cubic bipartite plane graphs"*, HAL preprint `hal-05922644v1`, Zenodo `10.5281/zenodo.25656931`, submitted to *Journal of Graph Theory* (2026) — baseline P12 on Barnette graphs.
13. **Wangchaohong Ke**, *"Unbounded frame-packing and linear-programming integrality gaps in cubic bipartite polyhedra"*, HAL preprint `hal-05922745v1`, Zenodo `10.5281/zenodo.25660500`, submitted to *Journal of Combinatorial Theory, Series B* (2026) — companion P13 on Barnette packing gaps.
