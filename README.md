# Local connectivity of the Mandelbrot set and the necklace statement

[![build](https://github.com/kirill-kondrashov/mlc/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/kirill-kondrashov/mlc/actions/workflows/lean_action_ci.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean-toolchain)
[![axioms](https://img.shields.io/badge/axioms-propext%20%7C%20Quot.sound%20%7C%20Classical.choice-brightgreen)](#build-and-check)
[![license](https://img.shields.io/badge/license-MIT-green)](LICENSE)

**[Working paper, version 183](docs/independent/main.pdf):** *Local connectivity of the Mandelbrot set by comparing two parameters, and prospective routes*. Zenodo, all versions: [doi:10.5281/zenodo.25873871](https://doi.org/10.5281/zenodo.25873871).

**One pair instead of a size bound.** Our [two-point criterion](docs/independent/ch_pair.tex) ends the proof of local connectivity of the Mandelbrot set (MLC) without estimating a copy's diameter in terms of a conformal radius. At each of infinitely many levels one pair with a boundary endpoint suffices if it spans a fixed fraction of the diameter at bounded hyperbolic distance in an explicit domain. [Harnack's inequality](docs/independent/ch_sizes.tex) then gives shrinking.

**Status.** [Theorem 4.1](docs/independent/ch_conclusion.tex) (MLC) is **verified in Lean** in [theorem41/](theorem41/README.md), with the three standard axioms. [Manvir Jaswal](https://doi.org/10.5281/zenodo.25542974) announced the first proof (preprints, not refereed), and [Kaarel Kurik's library](https://github.com/KaarelKurik/mandelbrot-mlc) already proves the theorem in Lean following them. Our contribution is a different last step: the two-point argument, formalized on Mathlib and Tau Ceti; the cited inputs come from Kurik's library. No independent expert has reviewed the manuscript.

**Acknowledgments.** Thanks to [Sergey](https://github.com/kirill-kondrashov/mlc/pull/99) for the Lean area formula, [Ilya](https://github.com/ilerik) for discussions, and Dmitry Redkin for [raising the satellite case](https://github.com/kirill-kondrashov/mlc/issues/101) and [reviewing the code](https://github.com/kirill-kondrashov/mlc/pull/102). The author thanks his wife, [Hanna Kondrashova](https://github.com/hannakond), for her love, comments and support, and for the link to J. Shallit's [talk](https://cow-seminar.github.io/slides/2026/20261222shallit.pdf), whose prompts we used to check the manuscript.

[Documentation](docs/README.md) · [Preprint](docs/independent/main.pdf) · [Interactive proof graph](https://kirill-kondrashov.github.io/mlc/) · [Progress report](docs/report/progress.pdf) · [Current plan](docs/plans/NEXT.md)

## Lean 4

The active library proves that the [necklace statement (NS) for copies defined by rays is equivalent to MLC](MlcUnconditional/OwnConverse.lean). It does not prove MLC by itself; the Lean proof of MLC is in [theorem41/](theorem41/README.md). The historical integration with Kaarel Kurik’s formalization is [archived outside Lake](archive/kurik/ARCHIVE.md).

**Two-point criterion in Lean.** The standalone project [palomar/](palomar/README.md) formalizes Lemma 2.3 and criterion (3.5) for maps of the unit disc, and the primitive test domains $\{|B_p|<4^p\}$ of §3.2, with Mathlib alone. [Challenge.lean](palomar/Challenge.lean) states them, [Solution.lean](palomar/Solution.lean) proves them, and `lake comparator` checks the pair with three kernels. The project follows the format of the [Palomar registry](https://palomar-registry.org); its submission is deferred.

**Theorem 4.1 in Lean.** The project [theorem41/](theorem41/README.md) proves [`mandelbrot_locallyConnected`](theorem41/Theorem41Challenge.lean), the statement of Jaswal's preprint, by the two-point argument: [Expansion.lean](theorem41/Theorem41/Expansion.lean) and [Pairs.lean](theorem41/Theorem41/Pairs.lean) construct both pairs without Kurik's library, and [Theorem41.lean](theorem41/Theorem41.lean) runs the cases of Theorem 4.1. The cited inputs (Yoccoz's theorem, the Dudko and Lyubich case, the tunings and the two comparisons) come from [Kurik's library](https://github.com/KaarelKurik/mandelbrot-mlc) (Apache-2.0), pinned to commit `77150622`. [Audit.lean](theorem41/Audit.lean) checks that no size bound of that library is read. `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`.

<details>
<summary>Independent results and Lean declarations</summary>

[The aggregate](MlcUnconditional.lean) uses the historical module name. Its theorem **boundedOrbitMLC_iff_links** states what this library leaves open for the set of parameters whose critical orbit is bounded. Both conditions ask for rings of divergent total modulus around copies defined by rays. [BoundedLink and UnboundedLink](MlcUnconditional/RayRings.lean) concern bounded relative periods and the remaining unbounded types respectively.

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
cd theorem41 && lake exe cache get && lake build && lake env lean Audit.lean    # several CPU hours: builds Kurik's library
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

The author directs the work and uses artificial intelligence (AI) assistants. Earlier work used Claude and Codex. GitHub Copilot helped compare source statements, draft the two-point proof, write the Lean projects `palomar/` and `theorem41/`, organize the appendices and examine expert replies. The author also checks expert replies personally. The manuscript has not undergone independent review; the [self-check reports](docs/reviews/) are part of the preparation. §5 of the [preprint](docs/independent/main.pdf) states the scope of review.

## Sources

The [measurable Riemann mapping theorem of Li and Luo and the Carleson library](vendor/measurable-riemann-mapping/SOURCE.md) are vendored under Apache 2.0. [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) are dependencies. [`Ray/`](Ray) ([girving/ray](https://github.com/girving/ray), Apache 2.0) and [`Yoccoz/`](Yoccoz) are vendored.
More: [documentation](docs/README.md), [roadmap](ROADMAP.md), [scripts](scripts/README.md), [continuous integration](docs/guides/ci.md). Released under the [MIT License](LICENSE).
