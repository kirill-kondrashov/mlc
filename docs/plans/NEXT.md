# What to do next

**Branch `necklace_unification`** (not merged into `main`; the owner decides when). Work there.

## The goal (the owner, 2026-12-27)

A proof of the necklace statement (NS, equivalent to MLC) without the code of Kurik and without the results of Jaswal, from general facts. Any mathematics is allowed; Mathlib and Tau Ceti wherever they have what is needed. It is open mathematics: no promise.

* **What is left**, on the copies: `CoreLink`; in the words of our own library: `RayCoreLink` (copies by rays, only the core) and `DetachedLink`, both equivalent to MLC. The list of all dependencies, what was tried, the literature: [`links.md`](links.md). Pictures: [`../ns_dependencies.pdf`](../ns_dependencies.pdf), [`../ns_links.pdf`](../ns_links.pdf),
  [`../ns_components.pdf`](../ns_components.pdf) (in Russian).

## The next steps, in this order

1. **Copies in our own words.** `prop_9_2` is removed ([`links.md`](links.md), end of section 3). What is left of the external project under `NS ⇔ MLC` enters through the definition of the copies. `OwnCopies.lean` defines a copy by rays in the words of `Mlc`, and `OwnConverse.lean` has `NS by rays ⇔ MLC` with nothing external (`rayNecklace_iff_locallyConnected`). `GapCopies.lean` has the theorems on large copies and fast levels, also with nothing external ([`gap_copies.md`](gap_copies.md)). `RayCore.lean` has the core and what is left there as one statement, `RayCoreLink ⇔ MLC`, with nothing external. `RayRings.lean` splits what is left into `BoundedLink` and `UnboundedLink`, and needs no rigidity theorem. **Next there:** the bounded types, by the programme in [`bounded_satellites.md`](bounded_satellites.md): the paper of Dudko and Lyubich stage by stage (the owner's decision of 2026-12-27: as many sessions as it takes). In Lean: stage 1, stage 2 (`ArcWidth.lean`), and of stage 3 the Wave Lemma in a strip (`WaveLemma.lean`, `wave_lemma`). The hypothesis `Lift` holds for a tree in the whole plane (`WavePlane.lean`, bound `56 D + 3`); and for a disc `V` in round coordinates (`WaveDisc.lean`, bound `56 D / h + 3 h`); and the cover of every ring is a strip (`RingCover.lean`); and an iterate that is a covering between the rings gives the lemma with no given coordinates (`WaveCovering.lean`); the annular covers of bounded domains are in Lean too (`AnnularCover.lean`); and the levels of a parameter with their coverings (`Levels.lean`); and the Wave Lemma for petals (`SideMap.lean`); next: (a) the free parts of the petals, from the rays at the attaching points, (b) the growth of the widths: the straightening of quadratic-like maps with bounds by the modulus is in Lean (`QuadraticModel.lean`, `exists_hybrid`), and the growth `Δⁿ E₀` of the energies over the levels (`LevelGrowth.lean`, `exists_growth`) for a set of parameters with uniform first levels that is closed under straightening, and the chains of bounded type are closed under it (`BoundedChains.lean`); for *tame* parameters (one bound for all first levels) the growth holds with no further hypothesis (`TameTypes.lean`), and the width of a ring is at most the energy (`RingEnergy.lean`); the rings of the levels with widths at most `Δⁿ E₀` that avoid the other small Julia sets of the next level are in `SeparatedLevels.lean`; the annular covers of the levels have widths at most `Δⁿ E₀` (`LevelCovers.lean`); stage 4 for holes in the plane is in Lean by pairs of holes (`ThinThick.lean`, `exists_wide_pair`; [`literature_gaps.md`](literature_gaps.md), the fourth way); with the arcs from a hole to itself: `LocalWidth.lean`, `exists_wide_class`; the next step is what stages 5 and 7 need of it ([`literature_gaps.md`](literature_gaps.md), "From the decomposition to stage 7"): the classes have embedded disjoint cores in every covering with marked intervals (`SurfaceCores.lean`); and the width of a class in the cover is that in the surface up to an absolute constant (`ClassWidth.lean`); the covering of a bounded plane domain by the half plane with real Möbius maps is there too (`HalfPlaneCover.lean`); next the marked intervals over the holes, then stage 8, and, separately, that the bounded types are tame (plan, section "Growth", what is left), (c) the pull-off for periodic rectangles from the Wave Lemma and `groetzsch_step`, and the choices for the later stages listed in the plan. **Before any new general lemma read the inventory there: `Mlc/Research/Wave` and `Mlc/Foundations` already have much.** Then the consequences for the preprint: `∂M` as an image of the circle, its lamination, density of hyperbolicity for `z² + c` (not in Kurik's project).
2. **The Covering Lemma**: [`covering_lemma.md`](covering_lemma.md). In Lean for the rational self-maps of the half plane (`Covering.covering`); the next step is 5b: every proper self-map of the half plane has this form, then general domains by the Riemann map.
3. A special case of the first link from the literature, as a nest for `DetachedLink`.
4. The satellite range `q (p/q)² ≥ C N²`: [`explicit_growth.md`](explicit_growth.md).

## Rules that are easy to forget

* New files of the independent line import only Mathlib, Tau Ceti and `Mlc`. After every change of `MlcUnconditional/` run `scripts/proof_size.lean` (what a theorem uses), `scripts/proof_path.lean` (how it comes to use it), `scripts/general_lemmas.lean` (copies of one lemma), and
  `python3 scripts/necklace_graph.py` with its test.
* **Not to be claimed:** that NS without hypotheses, or any theorem on the copies, is independent of Jaswal. Free of the size estimates is not independent.
* `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* `lake comparator` (about 11 minutes) after a change of `NsChallenge.lean` or `NsSolution.lean`.
* Cores 1 to 21, never core 0.
* Finished plans are in [`archive/`](archive/README.md); do not read them without need.

## Waiting for the owner

A human reading of the preprint [`../necklace_statement.pdf`](../necklace_statement.pdf), its publication, the merge into `main`. Later: join the new graph with the old spine page.
