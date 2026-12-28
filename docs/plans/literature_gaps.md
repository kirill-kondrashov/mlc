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

### Four ways to Theorem 3.9 (2026-12-28); the fourth is in Lean

* **Hyperbolic area**, as in the paper. The hard part in Lean is a fundamental polygon with a bounded number of sides for the plane without `n` continua. Gauss-Bonnet for the polygon is in Tau Ceti.
* **Tripods**, without hyperbolic geometry (own idea). A thick point of the domain is one that can be joined, inside the domain and at a bounded cost, to three different holes. Three disjoint tripods to the same three holes would draw `K_{3,3}` in the plane, so there are at most two for each triple of holes. The tripods must lie in the domain: discs that meet three holes are not enough, as three parallel segments show.
  **In Lean** (`ThreeBridges.lean`, `Tripods.lean`): `not_three_bridges`, `not_three_tripods`, `card_tripods_le` (at most `2 n³` disjoint tripods for `n` holes). The proof is by logarithms of `(z - a) / (z - b)` off each bridge and the value of the majority; the Jordan curve theorem is not used.
  **Left:** the geometry. On paper only, not checked in full:
  1. A maximal family of disjoint discs `B(z, d(z)/4)`, `d` the distance to the holes, at points `z` that are joined to two different holes within `C d(z)` in the domain. Those that are also joined to a third one are tripods, so there are at most `2 n³` of them.
  2. The others form chains, and in a chain the two holes are the same: a chain of length `N` is a rectangle between two holes of width comparable to `N`.
  3. The metric `1 / d` on the discs of a hole bounds the width of all nontrivial arcs from it by `C` times the number of its discs.

  **Two gaps found on 2026-12-28.** (a) "Within `C d(z)` in the domain" is not the right cost: next to the apex of a cone between two holes, with a tiny third hole at the apex, all points are near the third hole in this sense, and there are arbitrarily many disjoint ones. The cost has to be quasihyperbolic. (b) Thick points can be joined to the *same* hole in two different homotopy classes; the count by `K_{3,3}` does not see them.
  So tripods alone do not give Theorem 3.9.

**What is needed of the decomposition** (checked against the proof of Theorem 4.1 of [2309.02107](https://arxiv.org/abs/2309.02107), 4.1-4.3, on 2026-12-28). The constants `14`, `20` there must not depend on the level `n`: `δ` is chosen first, by `C_δ > 20 Δ`, and `n` after it. So a factor `C(n)` is **not** allowed. What is enough: the widths of the holes satisfy `∑ W_i ≤ C ∑ W(α) + C(n)` with an *absolute* `C`, and the number of wide classes is at most `C n`. Then some class has width at least `W / C'`, with `C'` absolute, because every hole has width at least `W / 2`.
An earlier version of this file proposed a factor `C(n)`; that was wrong.

* **In Lean with absolute constants** (`BalancedPoints.lean`): `width_le_card` (width from above by the number of disjoint discs at balanced points), `le_width_of_circles` (from below by arcs of circles), `sum_width_le` (disjoint supports).

* **Third way: cuts along shortest segments** (own idea, 2026-12-28, on paper, not checked in full). Join the holes one after another by segments `e_1, …, e_n` that realize the distance from the holes already joined to the others (a minimal spanning tree). The domain cut along them is simply connected, with at most `4 n` marked intervals, so `thin_thick` applies to it. An arc of the domain is described by the sequence of the cuts it crosses.
  1. Sequences without repetition: finitely many classes, and subadditivity gives `W_i ≤ ∑ W(class) + rest` with factor `1`.
  2. The rest are nontrivial arcs that cross one cut twice, essentially. **To be proved:** their width is at most `C(n)`. Reason: such an arc goes around one of the two groups of holes that the cut joins, and the discs around the points of a shortest segment are free of holes.
  3. The number of wide classes is `O(n)`: they do not cross (`width_le_of_interleaved` in the cut domain).
  This avoids hyperbolic area and a fundamental polygon.
  **In Lean** (2026-12-28): `exists_cutTree`, `CutTree.meet` (two cuts meet only at a common end), `CutTree.full` (holes and cuts together are connected and do not separate the plane, so the cut domain is simply connected), `width_through_cut_le` (the arcs between the two groups of holes through the cut between them have width at most `8 π`). **Next:** point 2.
  **Sketch for point 2** (on paper, 2026-12-28). Let `T` cross the cut `e` twice so that a part `T'` of it, closed up by a piece of `e`, separates a group `X_1` of holes from the others. There are at most `2^n` groups, so it is enough to bound the width for one of them by an absolute constant. Take the annular cover for the loop around `X_1`: a strip with the translation by `1`.
  `T` comes to one of the two sides of the strip, because it ends at a hole, and `T'` makes a full turn. Take the metric that is constant on the part of the strip within `5` of that side, and `0` farther away. Either the turn is made there, or `T` crosses that part; in both cases the length is at least a constant, and the area is a constant. So the scales do not add up, although at each scale there is a family of definite width.
  **Not clear yet:** the lift of `e` can be slanted, and then a full turn from `e` to `e + 1` can be short. It has to be shown that a shortest segment is nearly vertical in the strip, or the crossings have to be counted in another way.

* **Fourth way: disjoint representatives** (own idea, 2026-12-28). **In Lean, complete**, for the arcs sorted by pairs of holes (`DisjointArcs.lean`, `LinearCount.lean`, `PlanarBridges.lean`, `ThinThick.lean`).
  1. `exists_disjoint`: `N` families of compact arcs, each of width more than `81 π N`, have pairwise disjoint representatives. Take an arc of almost the smallest diameter; the arcs that meet it and are not smaller have width at most `81 π`; drop them and go on. No topology of the domain is used, so it holds for every finite sorting of the arcs, also by homotopy classes.
  2. `Drawn.card_le`: disjoint bridges join at most `5 n` pairs of `n` holes. A bridge with its two holes is a new hole (`Drawing.contract`), `K_{3,3}` cannot be drawn (`not_three_tripods`, now for holes that need not be full), and a graph with these two properties has at most `5 n` edges (`Graph.card_edges_le`, Mader's argument).
  3. `exists_wide_pair`: `w ≤ 10 W_{ij} + 81 π n³` for some pair, if every hole has width at least `w`.

  So points 1 to 3 of the third way are not needed for pairs of holes. For *homotopy classes* there are infinitely many families, and the rest has to be bounded.
  **On paper, for that** (2026-12-28, not in Lean): let `e = [a, b]` be a shortest cut between the groups `A ∋ a` and `B ∋ b`. For every `σ > 0` the arcs that come to `A`, meet `e`, and meet the circle `|z - a| = σ` have width at most an absolute constant: if they meet `e` at the scale `r` from `a`, then either `r < σ / 2` or `r > 2 σ`, and they cross a ring of modulus `log 2 / 2 π`, or `r` is comparable to `σ`, and they go from there to `A`, at a distance at least `r`. Take for `σ` the smallest and the largest distance from `a` to each hole, `2 n` numbers. The other arcs that meet `e` lie in a ring around `a` that every hole either misses or crosses, and one crosses it; there an arc cannot go around anything, so it does not cross `e` twice essentially. This answers the question on the slanted lift: the lift is not needed.
  4. **With the arcs from a hole to itself** (`Laminar.lean`, `PlanarLoops.lean`, `LocalWidth.lean`): such an arc is sorted by the set `X` of the holes that it separates, with its hole, from a point outside the domain. Disjoint ones give nested or disjoint sets, different for different holes, so at most `2 n` classes are wide (`card_loops_le`). `exists_wide_class`: one class has width at least `w / 12 - C(n)`, if all local widths are at least `w`.

## From the decomposition to stage 7 (2026-12-28, on paper, not checked in full)

Read for this: 2.3, 2.4, 3.5, 4 of [2309.02107](https://arxiv.org/abs/2309.02107), and the notes `DL-frame.md`, `DL-depth.md`, `DL-waves.md`, `AL-proof.md` (beginning) of the external project. **[K]** marks what is from there.

* **What has to be shown.** Let `w` be the local width at a level, `p` the number of the bushes. If the vertical part is small, then two *neighbouring* bushes of one flower are joined by a family of width at least `w / C`, `C` absolute, all but the part `δ` of which passes through the periodic lift of the same family.
* **[K]** Only `m = m(b)` levels are needed at once (annular covers of the level `n - m`), so constants that depend on the number of bushes are harmless; the maximum of `w_n λ^{-n}` replaces the iterated renormalizations (we have this argument as `eventually_le_of_records`). Small vertical width comes from the Quasi-Additivity Law of Kahn and Lyubich; the notes replace it by a count of Jaswal, which is *not* to be used here.
* **The gap in our language: widths of lifts.** The lift of a class by `f^s` lives in a domain with more holes. For the class in the universal cover the width does not change. For families in the plane we have only `W(class) ≤ W(lift)`, by pushing metrics forward. The paper uses that the canonical rectangles embed. Without that:
  * **An idea to avoid it (own).** The plane widths of the lifts of one class increase with `s` and are bounded by the width in the cover. If this is at most an absolute constant times the plane width, then by the pigeonhole principle there is a bounded `s`, in terms of `δ`, after which the width grows by a factor of at most `1 + δ` over the next step. That is what the almost periodic family needs, with the time `s` as the starting point.
  * **To be proved for it:** the width of the annular cover at a hole is at most an absolute constant times `width (localArcs …)`, plus `C(n)`.
* **Alignment.** Not solved in our language: an arc between two bushes may go around the Julia set outside. The paper and the notes pull back a vertical arc that is disjoint from the wide classes. `exists_disjoint` gives disjoint representatives of the wide classes; the vertical arc is still needed.
