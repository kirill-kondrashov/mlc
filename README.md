# The necklace statement and the local connectivity of the Mandelbrot set, in Lean 4

[![build](https://github.com/kirill-kondrashov/mlc/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/kirill-kondrashov/mlc/actions/workflows/lean_action_ci.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean-toolchain)
[![axioms](https://img.shields.io/badge/axioms-propext%20%7C%20Quot.sound%20%7C%20Classical.choice-brightgreen)](#build-and-check)
[![license](https://img.shields.io/badge/license-MIT-green)](LICENSE)

**MLC**, the conjecture that the Mandelbrot set M is locally connected, is proved: on paper by Manvir Jaswal ([Zenodo](https://doi.org/10.5281/zenodo.25542974)), in Lean by
Kaarel Kurik ([mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc)). The priority is theirs. This repository proves that MLC is equivalent to a statement on the
little copies of M, and joins its own theory to the Lean proof.

**Contents:** [1. What is done here](#1-what-is-done-here) · [2. The proof graph](#2-the-proof-graph) · [3. Where we fell behind, and why](#3-where-we-fell-behind-and-why) ·
[4. The necklace statement](#4-the-necklace-statement) · [Build and check](#build-and-check)

## 1. What is done here

All of it is checked by Lean, with the three standard axioms and without `sorry`.

| Result | Lean | Uses the size estimates? |
|---|---|---|
| **The necklace statement ⇔ MLC** | [`necklace_iff_locallyConnected`](MlcUnconditional/Converse.lean) | no |
| **M is locally connected at every parameter that is not in a [hard nest](#what-is-left-of-problems-43-and-44)** | [`locallyConnectedAt_or_hard`](MlcUnconditional/Frontier.lean) | no |
| One estimate with *divergent* constants implies MLC | [`locallyConnected_of_divergentFat`](MlcUnconditional/Frontier.lean) | no |
| **Hard nests with long bounded windows shrink**, among them satellite nests with slowly growing periods and any p/q | [`shrinks_of_windows`, `exists_slow_growth`](MlcUnconditional/Windows.lean) | no |
| **Nests with fast satellite levels shrink**: infinitely many levels whose period is large with respect to the levels before; a satellite copy of the main cardioid of period q has diameter ≤ 9/q | [`shrinks_of_fast`, `diam_satellite_le`](MlcUnconditional/Fast.lean) | no |
| **The same for primitive levels**, if they are in limbs of large denominator, or in a family that does not accumulate on a nest that does not shrink; infinitely many large prime copies can accumulate only there | [`shrinks_of_den`, `accumulation`, `shrinks_of_tame`](MlcUnconditional/Primitive.lean) | no |
| **All nests with fast levels shrink**, with levels of any type: infinitely many levels whose period is large with respect to the levels before | [`shrinks_of_fast_levels`](MlcUnconditional/LargeCopies.lean) | no |
| **Only finitely many prime copies have diameter ≥ δ**, for every δ > 0. This is close to [Dudko's decoration theorem](https://arxiv.org/abs/1004.0633), with a proof [by energy](docs/plans/archive/separating_rings.md) in place of holomorphic motions | [`finite_large`, `exists_frame`](MlcUnconditional/LargeCopies.lean) | no |
| **The necklace statement is uniform**: it is equivalent to "for every δ > 0 only finitely many copies, of all levels, have diameter ≥ δ" | [`statement_iff_finite`](MlcUnconditional/Compactness.lean) | no |
| **Satellite nests shrink ⇔ one uniform estimate**: the copy of a word `w i` is small if the period of `i` is large, with one bound for all satellite words `w` | [`satellite_iff_uniform`](MlcUnconditional/Compactness.lean) | no |
| **The two links to the size estimates, apart and weakened**: the necklace statement follows from one hypothesis on nests with primitive levels and one on satellite nests, only for the nests that our theorems do not treat ([list](docs/plans/links.md)) | [`statement_of_links`](MlcUnconditional/Links.lean) | no |
| **What is left, as one statement**: for every nest of the core `κ_n · diam(K_{n+1})² ≤ area(K_n ∖ K_{n+2})` with `∑ κ_n = ∞`; it implies the necklace statement | [`statement_of_coreLink`](MlcUnconditional/Links.lean) | no |
| **NS for copies defined by rays is equivalent to MLC**: our own library only, not a line of the external project in either direction | [`rayNecklace_iff_locallyConnected`](MlcUnconditional/OwnConverse.lean) | no |
| **Copies by rays with a large gap in the periods are small**: for all `D`, `δ` there is `Q` such that a copy of period `q ≥ Q` at `c` has diameter `< δ`, if `c` has no puzzle period between `D` and `q`. `D = 1` are the prime copies, primitive and satellite. So `M` is locally connected at parameters with fast levels. Our own library only | [`small_of_gap`, `locallyConnectedAt_of_fast`](MlcUnconditional/GapCopies.lean) | no, and nothing else of the external project |
| **What is left, by rays**: `M` is locally connected if and only if at every parameter of the core (unbounded puzzle periods without fast levels) there are nested copies with `κ_n · diam(K_{n+1})² ≤ area(cl P_n ∖ cl P_{n+2})`, `∑ κ_n = ∞`. Our own library only | [`locallyConnectedSpace_iff_rayCoreLink`](MlcUnconditional/RayCore.lean) | no, and nothing else of the external project |
| **Rings around copies by rays, with moduli of divergent sum, give local connectivity**, with no theorem on rigidity; so what is left splits into the parameters of bounded type and the others ([plan](docs/plans/bounded_satellites.md)). Our own library only | [`locallyConnectedAt_of_rings`, `locallyConnectedSpace_iff_links`](MlcUnconditional/RayRings.lean) | no, and nothing else of the external project |
| **The angles of a copy of period `q` are within `2^{-(q-1)}` of one of two angles**; no hypothesis on `M`, only our own library | [`RayCopy.exists_two_centers`](MlcUnconditional/OwnConverse.lean) | no |
| **Room with one constant gives geometric decay** of the diameters | [`diam_sq_le_of_room`](MlcUnconditional/Decay.lean) | no |
| **The same without the external project**: the statement on nests of pieces in the parameter plane is equivalent to MLC; only our own library is used | [`locallyConnectedSpace_iff_detachedLink`](MlcUnconditional/Detached.lean) | no |
| **The Covering Lemma of Kahn and Lyubich** for proper holomorphic maps between domains conformal to the disc, after [Drach](https://arxiv.org/abs/2611.17326), by hyperbolic area and Hardy's inequality ([plan](docs/plans/covering_lemma.md)) | [`Covering.covering_proper`](MlcUnconditional/CoveringDomains.lean) | no, and nothing else of the external project |
| **The Quasi-Additivity Law of [Kahn and Lyubich](https://arxiv.org/abs/math/0505191)** in a domain conformal to the disc, with another proof, by hyperbolic area and Hardy's inequality; the error is linear in the number of islands | [`Covering.quasi_additivity_domain`](MlcUnconditional/CoveringDomains.lean) | no, and nothing else of the external project |
| **A bounded plane domain is covered by the disc**, holomorphically and with its deck transformations, and a loop in it gives an annular cover: a strip or a half plane with the translation by `1` | [`Waves.exists_discCov`, `exists_annular_cover`](MlcUnconditional/AnnularCover.lean) | no, and nothing else of the external project |
| **The universal cover of a ring is a strip**: for a compact connected `H` around a disc in the unit disc, with connected `𝔻 ∖ H`, the cover of `𝔻 ∖ H` by `exp (2πi z)` is conformally `0 < im w < h`, and the deck transformation is `w ↦ w + 1` | [`Waves.exists_strip`](MlcUnconditional/RingCover.lean) | no, and nothing else of the external project |
| **The Wave Lemma of [Dudko and Lyubich](https://arxiv.org/abs/2309.02107) in a strip**, one step to the bounded types: wide waves above a side of a small Julia set make its complement wide. If an iterate is a covering of degree at most `D` between the complements, the waves above every side have width at most `56 D / h + 3 h`, where `1 / h` is the width of the complement; for a tree in the whole plane `56 D + 3`. What is left is a statement on the angles of the sides ([plan](docs/plans/bounded_satellites.md)) | [`Waves.wave_lemma`](MlcUnconditional/WaveLemma.lean), [`RingSystem.width_above_le`](MlcUnconditional/WaveCovering.lean), [`width_above_le_of_plane`](MlcUnconditional/WavePlane.lean) | no, and nothing else of the external project |
| One inequality for an invariant strip at a repelling point, which contains those of Yoccoz and of Levin; the one-sided inequality for parameters off M | [`strip_inequality`](MlcUnconditional/StripInequality.lean), [`one_sided_inequality`](MlcUnconditional/BrokenRays.lean) | no, and nothing else of the external project |
| A nest shrinks if for infinitely many levels the next copy is well inside a univalent disc without the roots of the levels before, or if there are such functions of bounded energy | [`shrinks_of_charts`, `shrinks_of_energy`](MlcUnconditional/DeepLevels.lean) | no |
| Compactness alone cannot prove this estimate: a [model](docs/plans/archive/hard_nests.md#4c-compactness-what-it-gives-and-what-it-cannot-give) has all the soft properties of the tuning maps, and a nest in it does not shrink | [`exists_model`](MlcUnconditional/CompactnessModel.lean) | no |
| Every puzzle period is the period of a simple renormalization | [`renorm_of_puzzlePeriod`](MlcUnconditional/Renormalization.lean) | no |
| The necklace statement and MLC, without hypotheses | [`necklace`](MlcUnconditional/Necklace.lean), [`mandelbrotSet_locallyConnected`](MlcUnconditional.lean) | **yes** |

"Size estimates" are Jaswal's bounds for the size of the copies. The other rows are free of them, but not of all of Jaswal's work: Kurik's proofs of the classical facts that we use
contain Jaswal's results on nearly neutral cycles, and rows two to four and the row on satellite nests also use Kurik's rigidity theorem, with a counting method of Jaswal.

Papers: [the necklace statement](docs/necklace_statement.pdf) (preprint) · [toward another proof of MLC](docs/independent/main.pdf) (long preprint, every statement marked as formalized, on paper, or open) · [progress report](docs/mlc_progress.pdf) · [retrospective](docs/retrospective.pdf)

## 2. The proof graph

[![The graph of the necklace proof](docs/necklace_graph.png)](https://htmlpreview.github.io/?https://github.com/kirill-kondrashov/mlc/blob/necklace_unification/docs/necklace_graph.html)

**[Open the interactive graph](https://htmlpreview.github.io/?https://github.com/kirill-kondrashov/mlc/blob/necklace_unification/docs/necklace_graph.html)**: 195 main statements, or all 7,346 declarations behind them
([open the full graph](https://htmlpreview.github.io/?https://github.com/kirill-kondrashov/mlc/blob/necklace_unification/docs/necklace_graph.html#all)). Click a statement to see its text in Lean, what it uses and what uses it; search, zoom, show
one branch. It is made by [`scripts/necklace_graph.py`](scripts/necklace_graph.py) from the Lean proof terms, so no arrow is drawn by hand.
There is also [the proof spine of the whole library](https://kirill-kondrashov.github.io/mlc/mlc_conjecture/), with every declaration.

In short:

```mermaid
flowchart TD
    P["Jaswal: size of primitive copies"] --> F["Fat levels"]
    S["Jaswal: size of satellite copies"] --> F
    R["Kurik: rigidity for bounded periods"] --> C
    F --> C{{"Criterion: one comparison of areas"}}
    C --> NS(["Necklace statement"])
    NS <==> MLC(["M is locally connected"])
    Y["Puzzle theorem for bounded periods"] --> B["Bridge: puzzle period = renormalization"]
    B --> E["Equivalence"]
    L["Rays land continuously if M is locally connected"] --> E
    E -.-> NS
    E -.-> MLC

    classDef ext stroke-dasharray: 5 5
    class P,S,R ext
```

Dashed boxes are theorems of the external proof. Everything else is proved here.

## 3. Where we fell behind, and why

| 2026 | What happened |
|---|---|
| 30 November | We have the necklace statement, its equivalence with MLC on paper, and the area argument. |
| the same day | The roadmap rejects it: equivalent to MLC, "and no shortcut". |
| 12 December | The roadmap turns back to Problems 4.3 and 4.4 of [Dudko's survey](https://arxiv.org/abs/2512.24171). |
| 18–23 December | Jaswal's preprints appear. Our search of 19 December covers only arXiv and misses them. |
| 26 December | We have MLC except at the infinitely renormalizable parameters. The proof is already there. |

* **The mistake.** "Equivalent to MLC" was read as "not a way to prove it". But the statement is about the *size of sets*, and size can be estimated. That is how the conjecture was proved.
* **Who made it.** The roadmap was written with an AI assistant, and the verdict and the turn are in its text. The necklace was the owner's line, as the documents show.
* **What we did not have.** The estimates themselves. The first of them takes about 70 pages. We had the frame, and we turned away before we tried them.
* **Problems 4.3 and 4.4.** Our operational forms of them now follow from MLC ([`Problems.lean`](MlcUnconditional/Problems.lean)), so this branch is closed. As stated in the
  survey they ask for uniform bounds, which MLC does not give; in that form they stay open.

The full story is in the [retrospective](docs/retrospective.pdf).

## 4. The necklace statement

> **Along every nest of little copies of M the diameters tend to 0.**

Equivalently, the copies of a nest have one common point, and their centers converge to it.

**MLC ⇒ NS.** If M is locally connected, the parameter ray of angle θ lands at a point L(θ), continuous in θ. Let r be the root of a copy of period n. Every infinitely
renormalizable point x ∈ ∂M of the copy is the landing point of a ray whose angle is within 2⁻ⁿ of an angle of r. So |x − r| ≤ ω(2⁻ⁿ), where ω is the modulus of continuity of L.

**NS ⇒ MLC.** If the return times of the critical puzzle pieces are bounded, M is locally connected at c by our puzzle theorem. If not, c is in infinitely many little copies, and they shrink to c.

**Why it holds.** Call a level *fat* if the square of the diameter of the next copy is at most a constant times the area of the main components next to it. These components are disjoint, so
their areas tend to 0, and a nest with infinitely many fat levels shrinks. This comparison is in [Dudko's survey](https://arxiv.org/abs/2512.24171) (Conjecture 1.2). The estimates of Jaswal give fat levels; the nests that are left have bounded periods, and Kurik's rigidity theorem closes them.

There is no proof here of the necklace statement without these estimates, and we found none in the literature.

### What is left of Problems 4.3 and 4.4

A nest is **hard** if it has infinitely many primitive levels, or is satellite from some level on with unbounded periods. All other nests shrink without the size estimates.

| Nests | Problem of the survey | Without Jaswal's size estimates |
|---|---|---|
| satellite, bounded periods | solved | proved here, from Kurik's rigidity theorem |
| satellite, unbounded periods | 4.3 | slow growth and fast growth are proved here; the growth between them is open, and is equivalent to one uniform estimate |
| infinitely many primitive levels | 4.4, and the classes solved on paper | fast levels of every type are proved here; the rest is open; [bounded](https://arxiv.org/abs/math/0609045) and [parabolically bounded](https://arxiv.org/abs/2606.27272) types on paper |

What would finish it is weaker than a uniform bound. If the copy K(n+1) has diameter at most C(n) times the conformal radius of the main component of K(n), it is enough that **∑ 1/C(n)² = ∞**: the
constants may grow like √n.

[A picture of the gap](docs/archive/ns_gap.pdf) and [of the one statement that is left](docs/ns_links.pdf), [the inequality for nine components](docs/ns_components.pdf), [the dependencies that are left](docs/ns_dependencies.pdf) (in Russian) · [the plan](docs/plans/archive/hard_nests.md) · [explicit growth: what Levin proved, and a sketch](docs/plans/explicit_growth.md)

## Build and check

```bash
make build                    # the library Mlc
make check                    # the axioms of the old conditional root theorem
lake build MlcUnconditional   # everything of section 1; about 20 minutes on 12 threads the first time
lake env lean --run scripts/proof_size.lean MLC.Necklace.necklace_iff_locallyConnected   # what a theorem uses
```

Expected `make check` output:

```text
✅ The proof of 'MLC.mlc_conjecture' is free of 'sorry'.
All axioms used:
- propext
- Quot.sound
- Classical.choice
```

The proofs were written with AI agents and checked by Lean; no human expert has reviewed them.

**Sources.** [mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc) at `1927e00d`, [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) are dependencies. [`Ray/`](Ray) ([girving/ray](https://github.com/girving/ray), Apache 2.0) and [`Yoccoz/`](Yoccoz) are vendored.
More: [roadmap](ROADMAP.md), [scripts](scripts/README.md), [continuous integration](docs/ci.md). Released under the [MIT License](LICENSE).
