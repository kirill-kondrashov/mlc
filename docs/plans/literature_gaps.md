# What is missing, and where the literature has it

Search of 2026-12-28 (arXiv and the web), for the parts that are open in [`bounded_satellites.md`](bounded_satellites.md) and [`links.md`](links.md). "Read" says what was read; everything else is from abstracts or citations.

| Missing | Source | What it gives | Read | Verdict |
|---|---|---|---|---|
| Stage 4: thin-thick decomposition | Kahn, Lyubich, *A priori bounds IV. Elephant Eyes*, [2601.21905](https://arxiv.org/abs/2601.21905), section 3 | Theorem 3.7 for a marked disc, 3.9 and 3.10 for surfaces with holes, with an error `O(p)`, `O(\|χ\|)`; the proof is one page: hyperbolic area and disjoint discs | sections 3, 4.0 | **the best source.** The marked line is in Lean (`MarkedLine.lean`), with an error `8 n²` and an elementary proof. For surfaces: Tau Ceti has Gauss-Bonnet for hyperbolic polygons (`Analysis/Complex/UpperHalfPlane/Polygon`) |
| Stage 4, second source | Kahn, Kapiamba, Lyubich, *MLC for parabolically bounded primitive renormalization*, [2606.27272](https://arxiv.org/abs/2606.27272), Appendix A | the same theorem for ideal markings (A.3), pull-backs and domination of laminations | introduction, 2.1-2.7, A.3 (beginning), D | its value calculus (2.7) is already in `Mlc/Research/Wave/WD1Eigen.lean`. It treats primitive types only |
| Stage 7, primitive levels | Kahn, [math/0609045](https://arxiv.org/abs/math/0609045); 2606.27272, 2.7 | loss of horizontal weight from positive core entropy | as above | not for satellite levels: there the core eigenvalue is `1` |
| Widths to moduli | Kahn, math/0609045, Theorem 7.3 (Theorem 2.1 of 2606.27272) | a bounded width gives a quadratic-like restriction of definite modulus | statement | an alternative to stage 10 |
| Stage 9, compactness (`UniformFirstLevels`) | Dudko, Lyubich, [2309.02107](https://arxiv.org/abs/2309.02107), Proposition 2.7 | "by compactness", after removing a neighbourhood of the cusp of every satellite copy; **no details** | the proof | the details have to be ours. The inequality of Pommerenke, Levin and Yoccoz, which the plan uses, is in Lean (`yoccoz_inequality`, `exists_rayTurn`) |
| The same, for polynomial-like maps | Blokh, Oversteegen, Timorin, [2202.01282](https://arxiv.org/abs/2202.01282), Theorem 1.4 | an explicit *upper* bound for the modulus from the number of cuts | introduction | the wrong direction for `UniformFirstLevels` |
| `UnboundedLink`, `WildLink` | Dudko, *On the MLC Conjecture and the Renormalization Theory in Complex Dynamics*, [2512.24171](https://arxiv.org/abs/2512.24171) | Problems 4.3 (unbounded satellite levels) and 4.4 (near the molecule) are stated as **open** | section 4 | no proof in this literature. Partial results: Cheraghi and Shishikura, [1509.07843](https://arxiv.org/abs/1509.07843) (a growth condition); the primitive tails of 2606.27272 |
| | Jaswal, Kurik | a proof; not used here by the owner's rule | | |

Not found: a written proof of the compactness in Proposition 2.7, and an independent proof for the unbounded satellite levels.

Seen, not read: *Rigidity of the attractor of neutral renormalization*, [2609.37383](https://arxiv.org/abs/2609.37383); *Uniform bounds for bubbles of neutral quadratic polynomials*, [2609.15500](https://arxiv.org/abs/2609.15500) (beginning only). They are on neutral maps.

## Next translations, in this order

1. **Theorem 3.9 of 2601.21905**, for the plane minus finitely many full compact sets. Needed: the width of a quadrilateral against the length of the thin part of a geodesic (Lemma 3.1 there), a fundamental polygon with Gauss-Bonnet from Tau Ceti, and disjoint discs. The error may depend on the number of holes in any way.
2. **The inequality `2 ∑ W_{ij} ≤ ∑ W_i`**, after a correction of each width: disjoint rectangles (Lemma 3.3 there, "square buffers").
3. **Transformation rules** (Lemma 3.12 there) in the language of `ArcWidth.lean`; for conformal maps and maps of bounded degree they are there.

### Two ways to Theorem 3.9 (2026-12-28)

* **Hyperbolic area**, as in the paper. The hard part in Lean is a fundamental polygon with a bounded number of sides for the plane without `n` continua. Gauss-Bonnet for the polygon is in Tau Ceti.
* **Tripods**, without hyperbolic geometry (own idea). A thick point of the domain is one that can be joined, inside the domain and at a bounded cost, to three different holes. Three disjoint tripods to the same three holes would draw `K_{3,3}` in the plane, so there are at most two for each triple of holes. The tripods must lie in the domain: discs that meet three holes are not enough, as three parallel segments show.
  **In Lean** (`ThreeBridges.lean`, `Tripods.lean`): `not_three_bridges`, `not_three_tripods`, `card_tripods_le` (at most `2 n³` disjoint tripods for `n` holes). The proof is by logarithms of `(z - a) / (z - b)` off each bridge and the value of the majority; the Jordan curve theorem is not used.
  **Left:** the geometry. On paper only, not checked in full:
  1. A maximal family of disjoint discs `B(z, d(z)/4)`, `d` the distance to the holes, at points `z` that are joined to two different holes within `C d(z)` in the domain. Those that are also joined to a third one are tripods, so there are at most `2 n³` of them.
  2. The others form chains, and in a chain the two holes are the same: a chain of length `N` is a rectangle between two holes of width comparable to `N`.
  3. The metric `1 / d` on the discs of a hole bounds the width of all nontrivial arcs from it by `C` times the number of its discs.

**What is needed of the decomposition.** For the bounded types a weaker form seems to be enough: there is `C = C(n)`, such that a hole with `W ≥ C` has a class of arcs of width at least `W / C`. The factor is harmless where the argument has amplification (`C_δ → ∞`), and the pull-backs compare a rectangle with its own lift, which is sharp by conformal invariance. To be checked against sections 4 and 6 of [2309.02107](https://arxiv.org/abs/2309.02107) before it is used.
