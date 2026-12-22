# Mandelbrot Local Connectivity in Lean 4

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

These two inputs are the only open ones, and the proof uses only the axioms listed below. The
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
