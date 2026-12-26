# Mandelbrot Local Connectivity in Lean 4

> [!IMPORTANT]
> ## Conclusion: the conjecture is proved, by others and first
>
> **[KaarelKurik/mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc) is the first Lean 4 proof that the Mandelbrot set is locally connected**: by Kaarel
> Kurik, after preprints of Manvir Jaswal, without hypotheses, registered on 25 December 2026 as
> [PALOMAR-2026-12-25-000167](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000167&version=1). The priority is theirs. This repository did not prove the
> conjecture, and their proof uses nothing of it.
>
> **Where we were.** We had local connectivity at every parameter c ∈ M *without* an infinite tower of renormalizations, and a reduction of the whole conjecture to
> two open problems of Dudko.
>
> **Where they overtook us.** At the parameters *with* an infinite tower. This is nearly the whole problem: about 97% of the declarations of their proof are needed for it.
> We looked for bounds in the dynamical plane; they estimate the size of the small copies of M in the parameter plane, and do not need the two open problems.
> We proved, without their code, that [this part is equivalent to the conjecture](Mlc/Research/MissingPart.lean): our proof closed by it is a proof of the same theorem.
>
> **What this repository is still good for.**
> - *A further check of Kurik's result.* We rebuilt the proof from source and checked its axioms; [`MlcUnconditional.lean`](MlcUnconditional.lean) derives the theorem
>   for our own, separately written definition of M; and for the parameters without an infinite tower our proof confirms the result independently.
> - *Results that stand on their own:* an independent proof for the finitely renormalizable parameters, rational rays that separate the critical point from every point
>   of its orbit, the classical theory of the quadratic family, and a certified area bound for the non-interior part of M.
>
> The details, the checks and their limits: [`docs/mlc_proved.md`](docs/mlc_proved.md). **This project was closed on 26 December 2026, and the repository will be
> archived.** Everything below describes it as it was when it was closed.

[![build](https://github.com/kirill-kondrashov/mlc/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/kirill-kondrashov/mlc/actions/workflows/lean_action_ci.yml)
[![pages](https://github.com/kirill-kondrashov/mlc/actions/workflows/graph_pages.yml/badge.svg)](https://kirill-kondrashov.github.io/mlc/mlc_conjecture/)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blue)](https://github.com/leanprover-community/mathlib4)
[![axioms](https://img.shields.io/badge/axioms-propext%20%7C%20Quot.sound%20%7C%20Classical.choice-brightgreen)](#build-and-check)
[![report](https://img.shields.io/badge/progress-PDF-orange)](docs/mlc_progress.pdf)
[![license](https://img.shields.io/badge/license-MIT-green)](LICENSE)

A Lean 4 reduction of the local connectivity of the Mandelbrot set (MLC) to operational forms of the
two open problems that Dudko states at the end of [arXiv:2512.24171](https://arxiv.org/abs/2512.24171)
(§4):

```lean
MLC.Problem43PseudoSiegelAPrioriBoundsData →
MLC.Problem44VirtualMoleculeData p43 →
LocallyConnectedSpace MLC.mandelbrotSet
```

These two inputs were the only open ones in this reduction (the theorem above does not need them), and the
proof uses only the axioms listed below. The
survey states that Problems 4.3 and 4.4, together with the arguments of §4.1–§4.4, should imply MLC,
and it does not state the problems in this form; that a solution of the problems provides the two
inputs is the reading proposed here (see [`Mlc/Dudko.lean`](Mlc/Dudko.lean)).
[`Mlc/ProgrammeRoot.lean`](Mlc/ProgrammeRoot.lean) splits the inputs into a tree of statements
(hypotheses, each with its source and an attack plan in the roadmap).

- [Progress report (PDF)](docs/mlc_progress.pdf): what is proved, the numbered and dated updates,
  the map of the certified regions
- [Interactive proof spine](https://kirill-kondrashov.github.io/mlc/mlc_conjecture/)
- [Roadmap](ROADMAP.md): the programme tree, the sources, the attack plans
- [Scripts](scripts/README.md) and [continuous integration](docs/ci.md)

## External sources

What the repository takes from elsewhere, and why.

- [Mathlib](https://github.com/leanprover-community/mathlib4) `v4.36.0`, a Lake dependency: the library every
  file builds on.
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `v4.36.0` (Apache License 2.0), a Lake dependency: an
  AI-written library downstream of Mathlib. The tag is the one of our toolchain and pins the same Mathlib
  revision, so the two are updated together. Three files import it directly:
  [`Mlc/Foundations/FCaraExtension.lean`](Mlc/Foundations/FCaraExtension.lean) (Carathéodory's continuity theorem
  from the complement), [`Mlc/Foundations/FWindJordanFull.lean`](Mlc/Foundations/FWindJordanFull.lean) (the full
  Jordan curve theorem) and [`Mlc/Research/Wave/WT1AgmGauss.lean`](Mlc/Research/Wave/WT1AgmGauss.lean) (Gauss's
  formula and the logarithmic asymptotics of the arithmetic-geometric mean). Through the first of them,
  [`Mlc/Foundations/FCaraMandelbrot.lean`](Mlc/Foundations/FCaraMandelbrot.lean) proves that $M$ is locally connected
  exactly when $\partial M$ is, exactly when $\Phi_M^{-1}$ extends continuously to the unit circle. The proof of `MLC.mlc_conjecture` does not depend on it.
- [`girving/ray`](https://github.com/girving/ray) at commit `75d38a90` (Apache License 2.0,
  [`Ray/LICENSE`](Ray/LICENSE)), vendored in [`Ray/`](Ray): the Böttcher map of $z^d + c$, the Böttcher
  isomorphism of the exterior of the Multibrot set, the connectedness of the Multibrot set and of its
  complement. It is an independent, published check of the parameter-plane foundations:
  [`Mlc/Research/RayBridge.lean`](Mlc/Research/RayBridge.lean) proves that its `multibrot 2` is our
  `MandelbrotSet` (`multibrot_two_eq`) and transports the connectedness of $M$ and of $\mathbb{C} \setminus M$
  (`isConnected_mandelbrot_via_ray`), alongside our own proof in `Mlc/Foundations/FDynMandelbrotConnected.lean`.
  It is vendored because `ray` targets an older Lean/Mathlib; the port to `v4.36.0` needed eight local fixes
  (commit `298af2cb`). Only `RayBridge` imports it; the proof of `MLC.mlc_conjecture` does not depend on it.
- [`kirill-kondrashov/yoccoz-theorem`](https://github.com/kirill-kondrashov/yoccoz-theorem), vendored in
  [`Yoccoz/`](Yoccoz): the quadratic family $f_c$, the filled Julia set, `MandelbrotSet` (bounded critical
  orbit), escape and Green function basics: the definitions the whole tree is stated in. It is vendored so
  that both evolve together during the programme, and will move back to that repository once it is done.
- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures),
  `FormalConjectures/Wikipedia/Mandelbrot.lean`, referenced and not imported: its statement `Mandelbrot.MLC`
  defines $M$ by non-escape; `mem_mandelbrot_iff_not_tendsto` in `RayBridge` shows it is our statement
  (question Q15).
- D. Dudko, [arXiv:2512.24171](https://arxiv.org/abs/2512.24171), §4: Problems 4.3 and 4.4, the two open
  inputs of the reduction ([`Mlc/Dudko.lean`](Mlc/Dudko.lean)).
- The literature (Douady–Hubbard, Yoccoz, Lyubich, Milnor and others):
  [`docs/literature/sources.json`](docs/literature/sources.json) and the bibliography of the
  [progress report](docs/mlc_progress.pdf). Each Lean file names its source in the module docstring
  ("By hand: …"); the report lists every source and the files that use it.

## Build and check

```bash
make build
make check
make graphs       # the proof spine and the progress page, in site/
make report-pdf   # docs/mlc_progress.pdf
scripts/report/build_pdf.sh   # the same without make, xelatex, inkscape or root: in Docker
```

The unconditional theorem is not a part of `make build` or of the continuous integration, because it builds about 1200 more
modules (about 20 minutes on 12 threads, 3 GB of memory for each):

```bash
lake build MlcUnconditional   # prints the axioms of MLC.mandelbrotSet_locallyConnected
```

Expected `make check` output:

```text
✅ The proof of 'MLC.mlc_conjecture' is free of 'sorry'.
All axioms used:
- propext
- Quot.sound
- Classical.choice
```

Lean 4.36.0 (`lean-toolchain`); the scripts use Python 3.12 (`pip install -r scripts/requirements.txt` for the map).

## License

The repository is released under the [MIT License](LICENSE). The vendored [`Ray/`](Ray) keeps its own
Apache License 2.0 ([`Ray/LICENSE`](Ray/LICENSE)).
