# Local connectivity of the Mandelbrot set and the necklace statement

[![build](https://github.com/kirill-kondrashov/mlc/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/kirill-kondrashov/mlc/actions/workflows/lean_action_ci.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean-toolchain)
[![axioms](https://img.shields.io/badge/axioms-propext%20%7C%20Quot.sound%20%7C%20Classical.choice-brightgreen)](#build-and-check)
[![license](https://img.shields.io/badge/license-MIT-green)](LICENSE)

**[Working paper, version 182](docs/independent/main.pdf).** Towards a second, independent proof of local connectivity of the Mandelbrot set (MLC). Zenodo: [doi:10.5281/zenodo.25882618](https://doi.org/10.5281/zenodo.25882618).

**One pair instead of a size bound.** Our [two-point criterion](docs/independent/ch_pair.tex) avoids estimating a copy’s diameter in terms of a conformal radius. At each of infinitely many levels, one pair with a boundary endpoint suffices if it spans a fixed fraction of the diameter at bounded hyperbolic distance in the specified domain. [Harnack’s inequality](docs/independent/ch_sizes.tex) then gives shrinking.

**Status.** [Theorem 4.1](docs/independent/ch_conclusion.tex) (MLC) is **verified in Lean [L]** in [theorem41/](theorem41/README.md), in Jaswal's formulation and with the three standard axioms; the formal proof follows its case analysis and takes the cited inputs and the shrinking of the levels from [Kaarel Kurik's Lean library](https://github.com/KaarelKurik/mandelbrot-mlc). The paper proof deduces MLC [P] with cited inputs [D]. [Manvir Jaswal](https://doi.org/10.5281/zenodo.25542974) gave the first proof. Appendices S1–S12 follow his satellite strategy; §3.1 still cites his [primitive tuning comparison](https://doi.org/10.5281/zenodo.25506930). The [proposed replacement](docs/independent/ch_marked.tex) [P?] remains under review.

**Acknowledgements.** Thanks to [Sergey](https://github.com/kirill-kondrashov/mlc/pull/99) for the Lean area formula, [Ilya](https://github.com/ilerik) for discussions, and Dmitry Redkin for [raising the satellite case](https://github.com/kirill-kondrashov/mlc/issues/101) and [reviewing the code](https://github.com/kirill-kondrashov/mlc/pull/102).

[Proof status](docs/independent/app_lean.tex) · [Current plan](docs/plans/NEXT.md) · [Interactive proof graph](https://htmlpreview.github.io/?https://github.com/kirill-kondrashov/mlc/blob/main/docs/necklace_graph.html) · [Progress report](docs/mlc_progress.pdf)

## Lean 4

The active library proves that the [necklace statement (NS) for copies defined by rays is equivalent to MLC](MlcUnconditional/OwnConverse.lean). It does not prove MLC by itself; the Lean proof of MLC is in [theorem41/](theorem41/README.md). The historical integration with Kaarel Kurik’s formalization is [archived outside Lake](archive/kurik/ARCHIVE.md).

**Two-point criterion in Lean.** The standalone project [palomar/](palomar/README.md) formalizes Lemma 2.3 and criterion (3.4) for maps of the unit disc, and the primitive test domains $\{|B_p|<4^p\}$ of §3.2. [Challenge.lean](palomar/Challenge.lean) states them with Mathlib alone, [Solution.lean](palomar/Solution.lean) proves them, and `lake comparator` checks the pair with three kernels. The project follows the format of the [Palomar registry](https://palomar-registry.org); its submission is deferred. MLC itself is deduced from this criterion only on paper [P].

**Theorem 4.1 in Lean.** The project [theorem41/](theorem41/README.md) proves [`mandelbrot_locallyConnected`](theorem41/Theorem41Challenge.lean), the statement of Jaswal's preprint, as [`MLC.Theorem41.theorem_4_1`](theorem41/Theorem41.lean). The proof runs through the cases of Theorem 4.1: Yoccoz's theorem, bounded relative periods, infinitely many primitive levels, satellite records, the fixed prefix and the closing step. The cited inputs and the shrinking in the primitive and satellite cases come from [Kurik's library](https://github.com/KaarelKurik/mandelbrot-mlc) (Apache-2.0), pinned to commit `77150622` in [lakefile.toml](theorem41/lakefile.toml); the two-point criterion is not on this path. `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`.

<details>
<summary>Independent results and Lean declarations</summary>

[The aggregate](MlcUnconditional.lean) uses the historical module name. Its theorem **boundedOrbitMLC_iff_links** states the exact remaining problem for the set of parameters whose critical orbit is bounded. Both conditions ask for rings of divergent total modulus around copies defined by rays. [BoundedLink and UnboundedLink](MlcUnconditional/RayRings.lean) concern bounded relative periods and the remaining unbounded types respectively.

| Result | Lean |
|---|---|
| **NS for copies defined by rays is equivalent to MLC**: our own library only, not a line of the external project in either direction | [`rayNecklace_iff_locallyConnected`](MlcUnconditional/OwnConverse.lean) |
| **Copies by rays with a large gap in the periods are small**: for all $D,\delta$ there is $Q$ such that a copy of period $q\ge Q$ at $c$ has diameter $<\delta$ if $c$ has no puzzle period between $D$ and $q$. The case $D=1$ covers prime copies, primitive and satellite. So $M$ is locally connected at parameters with fast levels. Our own library only | [`small_of_gap`, `locallyConnectedAt_of_fast`](MlcUnconditional/GapCopies.lean) |
| **What is left, by rays**: $M$ is locally connected if and only if at every parameter of the core (unbounded puzzle periods without fast levels) there are nested copies with $\kappa_n\operatorname{diam}(K_{n+1})^2\le\operatorname{area}(\overline{P_n}\setminus\overline{P_{n+2}})$ and $\sum\kappa_n=\infty$. Our own library only | [`locallyConnectedSpace_iff_rayCoreLink`](MlcUnconditional/RayCore.lean) |
| **Rings around copies by rays, with moduli of divergent sum, give local connectivity**, with no theorem on rigidity; so what is left splits into the parameters of bounded type and the others ([plan](docs/plans/bounded_satellites.md)). Our own library only | [`locallyConnectedAt_of_rings`, `locallyConnectedSpace_iff_links`](MlcUnconditional/RayRings.lean) |
| **The angles of a copy of period $q$ are within $2^{-(q-1)}$ of one of two angles**; no hypothesis on $M$, only our own library | [`RayCopy.exists_two_centers`](MlcUnconditional/OwnConverse.lean) |
| **The same without the external project**: the statement on nests of pieces in the parameter plane is equivalent to MLC; only our own library is used | [`locallyConnectedSpace_iff_detachedLink`](MlcUnconditional/Detached.lean) |
| **The Covering Lemma of Kahn and Lyubich** for proper holomorphic maps between domains conformal to the disc, after [Drach](https://arxiv.org/abs/2611.17326), by hyperbolic area and Hardy's inequality ([plan](docs/plans/covering_lemma.md)) | [`Covering.covering_proper`](MlcUnconditional/CoveringDomains.lean) |
| **The Quasi-Additivity Law of [Kahn and Lyubich](https://arxiv.org/abs/math/0505191)** in a domain conformal to the disc, with another proof, by hyperbolic area and Hardy's inequality; the error is linear in the number of islands | [`Covering.quasi_additivity_domain`](MlcUnconditional/CoveringDomains.lean) |
| **A bounded plane domain is covered by the disc**, holomorphically and with its deck transformations, and a loop in it gives an annular cover: a strip or a half plane with the translation by $1$ | [`Waves.exists_discCov`, `exists_annular_cover`](MlcUnconditional/AnnularCover.lean) |
| **The universal cover of a ring is a strip**: for a compact connected $H$ around a disc in the unit disc, with connected $\mathbb D\setminus H$, the cover of $\mathbb D\setminus H$ by $\exp(2\pi i z)$ is conformally $0<\operatorname{Im} w<h$, and the deck transformation is $w\mapsto w+1$ | [`Waves.exists_strip`](MlcUnconditional/RingCover.lean) |
| **The Wave Lemma of [Dudko and Lyubich](https://arxiv.org/abs/2309.02107) in a strip**, one step to the bounded types: wide waves above a side of a small Julia set make its complement wide. If an iterate is a covering of degree at most $D$ between the complements, the waves above every side have width at most $56D/h+3h$, where $1/h$ is the width of the complement; for a tree in the whole plane $56D+3$. What is left is a statement on the angles of the sides ([plan](docs/plans/bounded_satellites.md)) | [`Waves.wave_lemma`](MlcUnconditional/WaveLemma.lean), [`RingSystem.width_above_le`](MlcUnconditional/WaveCovering.lean), [`width_above_le_of_plane`](MlcUnconditional/WavePlane.lean) |
| One inequality for an invariant strip at a repelling point, which contains those of Yoccoz and of Levin; the one-sided inequality for parameters off M | [`strip_inequality`](MlcUnconditional/StripInequality.lean), [`one_sided_inequality`](MlcUnconditional/BrokenRays.lean) |
| A priori bounds for towers of bounded primitive type | [PrimTower.a_priori_bounds](MlcUnconditional/PrimitiveBounds.lean) |
| Uniform dilatation of the marking near a parameter | [NearDisc.marking_qc](MlcUnconditional/NearDilatation.lean) |

</details>

## Build and check

```bash
make build
make check
lake build MlcUnconditional AxiomCheck
lake env lean --run scripts/check_independent.lean
lake env lean --run scripts/proof_size.lean MLC.boundedOrbitMLC_iff_links
python3 scripts/necklace_graph.py
cd palomar && ./scripts/verify_comparator.sh
cd theorem41 && lake exe cache get && lake build && lake env lean Axioms.lean   # several CPU hours: builds Kurik's library
```

<details>
<summary>Conditional root checked in continuous integration</summary>

Expected `make check` output:

```text
✅ The proof of 'MLC.mlc_conjecture' is free of 'sorry'.
All axioms used:
- propext
- Quot.sound
- Classical.choice
```

</details>

The independent audit checks the imported module names and the axioms of the theorems in the independent line and its vendored analysis package. It does not certify the provenance of mathematical ideas.

The author directs the work and uses artificial intelligence (AI) assistants. Earlier work used Claude and Codex. GitHub Copilot helped compare source statements, draft the direct proof, organize the appendices and examine expert replies. The author also checks expert replies personally. The manuscript has not undergone independent review. Lean checks the results marked [L]. Paper proofs [P] await formalization; [D] indicates a cited input. See [Appendix A](docs/independent/app_lean.tex) for the scope of review.

## Sources

The [measurable Riemann mapping theorem of Li and Luo and the Carleson library](vendor/measurable-riemann-mapping/SOURCE.md) are vendored under Apache 2.0. [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) are dependencies. [`Ray/`](Ray) ([girving/ray](https://github.com/girving/ray), Apache 2.0) and [`Yoccoz/`](Yoccoz) are vendored.
More: [roadmap](ROADMAP.md), [scripts](scripts/README.md), [continuous integration](docs/ci.md). Released under the [MIT License](LICENSE).
