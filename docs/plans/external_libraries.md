# Plan: use what other Lean repositories have

**Status: chosen by the owner on 2026-12-24. The search and a first trial are done; nothing is included yet.** The rule for all the work is in [`AGENTS.md`](../../AGENTS.md); the overlaps with Tau Ceti and Mathlib are in
[`ROADMAP.md`](../../ROADMAP.md), section "Tau Ceti and Mathlib: use what exists".

## 1. Conditions for including a repository

1. **Licence** that allows it (Apache 2.0, MIT); keep the licence file, the names of the authors and the commit.
2. **Axioms.** For every theorem that we use, `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`. The text search for `sorry` and `axiom` is not enough: check the compiled theorems, and at the end the root theorem by `make check`.
   Refuse `sorryAx`, `Lean.ofReduceBool` (`native_decide`) and every new axiom, also when it is only used far below.
3. **Statements.** Read the statement and all its definitions. A theorem can be true and empty (see the warning on `Yoccoz/` in `NEXT.md`).
4. **Version.** Lean and Mathlib `v4.36.0`. A lake dependency on another Mathlib is not possible; then vendor the needed part and port it, as `Ray/`. If the version agrees, prefer a dependency with a fixed commit.
5. **Need.** Include the part that is used, not the whole repository.

## 2. What was found (GitHub search, 2026-12-24)

The search was by words in the names and descriptions; the limit of the open API cut some queries ("Riemann surface", "Jordan curve", "conformal"), so it is not complete. The theorems below are what the authors state; **not checked here** unless said.

| Repository (commit) | Lean | What it has | Decision |
| --- | --- | --- | --- |
| [`will1491/no-wandering-domains`](https://github.com/will1491/no-wandering-domains) (`0a6497b0`), Apache 2.0, [arXiv:2609.16027](https://arxiv.org/abs/2609.16027) | 4.33.0 | the **measurable Riemann mapping theorem** with holomorphic dependence, analytic = geometric quasiconformality, Montel–Carathéodory, no wandering domains; 157 000 lines; no `sorry` or `axiom` in the text (checked) | **vendor a part and port it: step L1** |
| [`fpvandoorn/carleson`](https://github.com/fpvandoorn/carleson) (tag `v4.36.0-rc1`, `3f6b9fe8`), Apache 2.0 | 4.36.0-rc1 | the singular integrals that the first one needs (46 files, 20 500 lines); **some files have `sorry`** (checked), so condition 2 matters | with L1 |
| [`will1491/RMT4`](https://github.com/will1491/RMT4) (`7e092cd5`), a fork of Beffara's RMT4 | 4.33.0 | Riemann mapping, Montel, Hurwitz | not needed for the mapping theorem; Tau Ceti has these |
| [`LR-UK/Bounded-orbit-wandering-domains`](https://github.com/LR-UK/Bounded-orbit-wandering-domains) (`6e306de`), Apache 2.0 | 4.35.0-rc2 | the uniformization of simply connected Riemann surfaces (`uniformization_trichotomy`), Schoenflies, function theory, parts of the above | read next: step L2 |
| [`girving/ray`](https://github.com/girving/ray) | – | already here in `Ray/` | look for updates |
| [`mcdoll/DynamicalSystems`](https://github.com/mcdoll/DynamicalSystems) (`6b37ab4`), Apache 2.0 | 4.37.0-rc1 | dynamical systems in general; 4 files with `sorry` | no use seen |
| [`seb488/LeanComplexAnalysis`](https://github.com/seb488/LeanComplexAnalysis) (`266c597`), [`bjbraams/lean-CA`](https://github.com/bjbraams/lean-CA) (`bf70bd0`), [`FormalFrontier/complex-analysis`](https://github.com/FormalFrontier/complex-analysis) (`c22c803`), Apache 2.0 | 4.28 to 4.36.0-rc1 | classical complex analysis; the first has an `axiom` and `sorry`, the second one `sorry` | not read; Tau Ceti first |
| [`dovvnloading/loops-research-archive`](https://github.com/dovvnloading/loops-research-archive), CC0 | 4.32.0 | another conditional reduction of MLC; its authors say that MLC stays open | not a library; compare the reductions one day |
| `omerliran/mandelbrot-area-lean`, `filman4/ComplexDynamics` | 4.35.0 | area of M; a beginning of complex dynamics | no licence: do not copy |

**Why the first one matters.** The repository has quasiconformal maps only as hypotheses. The straightening of a renormalization needs the measurable Riemann mapping theorem and a surgery; the theorem would then be there, the surgery not. The puzzle
with rays at repelling cycles (`finitely_renormalizable.md`) avoids the straightening, but its doubt (does every finitely renormalizable c have good rays?) does not arise with it. No step of the current series needs it (R8 does not).

## 3. The trial (2026-12-24)

[`external_build.py`](external_build.py) compiles a part of external repositories against our Mathlib without writing into the project. For `QC.MRMT.Uniqueness` and `QC.MRMT.AnalyticDependence` with all they import (158 files, about 122 000 lines:
46 of Carleson and 112 others), **without any port, in a run stopped at 80 s per file: 34 files compile, 14 fail, 110 wait for them.** The failing files have 1 to 13 errors each. The causes seen in Carleson: `enorm_*` is now `eNorm_*` in the classes
(13 errors in `ToMathlib/ENorm.lean`), `instSupSetPFun` is gone, `WithTop` needs an import. How many errors the 110 waiting files have is not known.

## 4. Steps

| step | content | risk |
| --- | --- | --- |
| L1a | port the 46 files of Carleson; `#print axioms` of the theorems that are used | small |
| L1b | port the other files for `mrmt_exists`, `mrmt_unique_normalized`, `mrmt_holomorphic_dependence_principal`; `#print axioms` | middle: the number of errors is unknown |
| L1c | read the statements and definitions; vendor the part (as `Ray/`: own `lean_lib`, licences, commits, a line in `README.md`); a bridge to `QcEmbedding`; the CI time | middle: about 120 000 lines; measure the build before the commit |
| L2 | read `LR-UK/Bounded-orbit-wandering-domains` (uniformization) and repeat the queries that failed | small |
| L3 | the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib (steps 1 and 2 in `ROADMAP.md`) | small |

**Stop rule.** If L1a and L1b do not compile after two sessions, stop and write down which files are left. If the vendored part makes the CI too slow, ask the owner whether it should be a repository of its own with a tag for our Mathlib.

## 5. How to start L1

```bash
W=<an empty folder outside the repository>
git clone https://github.com/will1491/no-wandering-domains $W/nwd && git -C $W/nwd checkout 0a6497b0
git clone -b v4.36.0-rc1 https://github.com/fpvandoorn/carleson $W/carleson
J=9 T=600 taskset -c 1-19 python3 docs/plans/external_build.py $W NoWanderingDomains=nwd,Carleson=carleson \
  NoWanderingDomains.QC.MRMT.Uniqueness NoWanderingDomains.QC.MRMT.AnalyticDependence
```

The messages are in `$W/logs/<module>`. Keep the port as a git branch in `$W`, on the disk and not in `/tmp`.
