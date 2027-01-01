# The necklace statement and the local connectivity of the Mandelbrot set, in Lean 4

[![build](https://github.com/kirill-kondrashov/mlc/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/kirill-kondrashov/mlc/actions/workflows/lean_action_ci.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean-toolchain)
[![axioms](https://img.shields.io/badge/axioms-propext%20%7C%20Quot.sound%20%7C%20Classical.choice-brightgreen)](#build-and-check)
[![license](https://img.shields.io/badge/license-MIT-green)](LICENSE)

**Our contribution.** [Preprint, version 179](docs/independent/main.pdf), §1.1, introduces a [two-point criterion](docs/independent/ch_pair.tex) for shrinking classical copies. At infinitely many levels one pair spanning a fixed fraction of the diameter suffices if its hyperbolic distance in the specified parameter domain stays bounded. [Harnack’s inequality, Lemma 2.3](docs/independent/ch_sizes.tex), forces the separation to vanish. This gives a deduction of local connectivity of the Mandelbrot set (MLC) in [Theorem 4.1](docs/independent/ch_conclusion.tex) [P] with cited inputs [D]. The earlier proof of MLC is due to [Manvir Jaswal](https://doi.org/10.5281/zenodo.25542974).

**Dependence on Manvir Jaswal.** [§3.1](docs/independent/ch_pair.tex) collects the two chart inputs: [primitive tuning, v3, (8.2) and Corollary 9.2](https://doi.org/10.5281/zenodo.25506930), and [satellite multipliers, v2, Theorem 2.1, §§13 and 22](https://doi.org/10.5281/zenodo.25506943). A local disc at the attachment suffices, even if its radius tends to zero. Theorem 4.1 uses neither his diameter bounds nor divergent sums. [Proposition B.4 and Corollary B.5](docs/independent/app_routes.tex) use Levin’s results to obtain the two-point estimate after one fixed straightening unless both limits in (B.3) hold. The [expert question](docs/plans/QUESTION_SIZE_INPUT.md) addresses this remaining satellite case.

**Appendices.** [Appendix A](docs/independent/app_lean.tex) records proof status. [Theorem B.1](docs/independent/ch_jaswal.tex) gives a separate proof from Jaswal’s size estimates. The two sums are consequences in Corollary B.3. [Appendix B](docs/independent/app_routes.tex) also locates the proposed [primitive](docs/independent/ch_marked.tex) and [satellite](docs/independent/ch_barrier.tex) replacements [P?], the [necklace statement (NS)](docs/independent/ch02_reduction.tex), [fibers](docs/independent/ch15_fibers.tex) and [orbit lifts](docs/independent/app_lifts.tex).

**Independent proof and Lean.** An independent paper proof remains open here. The active Lean build does not yet prove MLC unconditionally. The historical integration with Kurik's formalization is in [the archive](archive/kurik/ARCHIVE.md) outside Lake.

## Independent results

[Long preprint](docs/independent/main.pdf) · [Current plan](docs/plans/NEXT.md) · [Interactive proof graph](https://htmlpreview.github.io/?https://github.com/kirill-kondrashov/mlc/blob/necklace_unification/docs/necklace_graph.html) · [Progress report](docs/mlc_progress.pdf)

[The aggregate](MlcUnconditional.lean) uses the historical module name. Its theorem **boundedOrbitMLC_iff_links** states the exact remaining problem for the set of parameters whose critical orbit is bounded. Both conditions ask for rings of divergent total modulus around copies defined by rays. [BoundedLink and UnboundedLink](MlcUnconditional/RayRings.lean) concern bounded relative periods and the remaining unbounded types respectively.

| Result | Lean |
|---|---|
| **NS for copies defined by rays is equivalent to MLC**: our own library only, not a line of the external project in either direction | [`rayNecklace_iff_locallyConnected`](MlcUnconditional/OwnConverse.lean) |
| **Copies by rays with a large gap in the periods are small**: for all `D`, `δ` there is `Q` such that a copy of period `q ≥ Q` at `c` has diameter `< δ`, if `c` has no puzzle period between `D` and `q`. `D = 1` are the prime copies, primitive and satellite. So `M` is locally connected at parameters with fast levels. Our own library only | [`small_of_gap`, `locallyConnectedAt_of_fast`](MlcUnconditional/GapCopies.lean) |
| **What is left, by rays**: `M` is locally connected if and only if at every parameter of the core (unbounded puzzle periods without fast levels) there are nested copies with `κ_n · diam(K_{n+1})² ≤ area(cl P_n ∖ cl P_{n+2})`, `∑ κ_n = ∞`. Our own library only | [`locallyConnectedSpace_iff_rayCoreLink`](MlcUnconditional/RayCore.lean) |
| **Rings around copies by rays, with moduli of divergent sum, give local connectivity**, with no theorem on rigidity; so what is left splits into the parameters of bounded type and the others ([plan](docs/plans/bounded_satellites.md)). Our own library only | [`locallyConnectedAt_of_rings`, `locallyConnectedSpace_iff_links`](MlcUnconditional/RayRings.lean) |
| **The angles of a copy of period `q` are within `2^{-(q-1)}` of one of two angles**; no hypothesis on `M`, only our own library | [`RayCopy.exists_two_centers`](MlcUnconditional/OwnConverse.lean) |
| **The same without the external project**: the statement on nests of pieces in the parameter plane is equivalent to MLC; only our own library is used | [`locallyConnectedSpace_iff_detachedLink`](MlcUnconditional/Detached.lean) |
| **The Covering Lemma of Kahn and Lyubich** for proper holomorphic maps between domains conformal to the disc, after [Drach](https://arxiv.org/abs/2611.17326), by hyperbolic area and Hardy's inequality ([plan](docs/plans/covering_lemma.md)) | [`Covering.covering_proper`](MlcUnconditional/CoveringDomains.lean) |
| **The Quasi-Additivity Law of [Kahn and Lyubich](https://arxiv.org/abs/math/0505191)** in a domain conformal to the disc, with another proof, by hyperbolic area and Hardy's inequality; the error is linear in the number of islands | [`Covering.quasi_additivity_domain`](MlcUnconditional/CoveringDomains.lean) |
| **A bounded plane domain is covered by the disc**, holomorphically and with its deck transformations, and a loop in it gives an annular cover: a strip or a half plane with the translation by `1` | [`Waves.exists_discCov`, `exists_annular_cover`](MlcUnconditional/AnnularCover.lean) |
| **The universal cover of a ring is a strip**: for a compact connected `H` around a disc in the unit disc, with connected `𝔻 ∖ H`, the cover of `𝔻 ∖ H` by `exp (2πi z)` is conformally `0 < im w < h`, and the deck transformation is `w ↦ w + 1` | [`Waves.exists_strip`](MlcUnconditional/RingCover.lean) |
| **The Wave Lemma of [Dudko and Lyubich](https://arxiv.org/abs/2309.02107) in a strip**, one step to the bounded types: wide waves above a side of a small Julia set make its complement wide. If an iterate is a covering of degree at most `D` between the complements, the waves above every side have width at most `56 D / h + 3 h`, where `1 / h` is the width of the complement; for a tree in the whole plane `56 D + 3`. What is left is a statement on the angles of the sides ([plan](docs/plans/bounded_satellites.md)) | [`Waves.wave_lemma`](MlcUnconditional/WaveLemma.lean), [`RingSystem.width_above_le`](MlcUnconditional/WaveCovering.lean), [`width_above_le_of_plane`](MlcUnconditional/WavePlane.lean) |
| One inequality for an invariant strip at a repelling point, which contains those of Yoccoz and of Levin; the one-sided inequality for parameters off M | [`strip_inequality`](MlcUnconditional/StripInequality.lean), [`one_sided_inequality`](MlcUnconditional/BrokenRays.lean) |
| A priori bounds for towers of bounded primitive type | [PrimTower.a_priori_bounds](MlcUnconditional/PrimitiveBounds.lean) |
| Uniform dilatation of the marking near a parameter | [NearDisc.marking_qc](MlcUnconditional/NearDilatation.lean) |

## Build and check

```bash
make build
make check
lake build MlcUnconditional AxiomCheck
lake env lean --run scripts/check_independent.lean
lake env lean --run scripts/proof_size.lean MLC.boundedOrbitMLC_iff_links
python3 scripts/necklace_graph.py
```

The independent audit checks the imported module names and the axioms of the theorems in the independent line and its vendored analysis package. It does not certify the provenance of mathematical ideas.

The author directs the work and uses artificial intelligence (AI) assistants. Earlier work used Claude and Codex. GitHub Copilot helped compare source statements, draft the direct proof, organize the appendices and examine expert replies. The author also checks expert replies personally. The manuscript has not undergone independent review. Lean checks the results marked [L]. Paper proofs [P] await formalization; [D] indicates a cited input. See [Appendix A](docs/independent/app_lean.tex) for the scope of review.

## Sources

The [measurable Riemann mapping theorem of Li and Luo and the Carleson library](vendor/measurable-riemann-mapping/SOURCE.md) are vendored under Apache 2.0. [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) are dependencies. [`Ray/`](Ray) ([girving/ray](https://github.com/girving/ray), Apache 2.0) and [`Yoccoz/`](Yoccoz) are vendored.
More: [roadmap](ROADMAP.md), [scripts](scripts/README.md), [continuous integration](docs/ci.md). Released under the [MIT License](LICENSE).
