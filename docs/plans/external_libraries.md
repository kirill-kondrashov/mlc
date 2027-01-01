# Plan: use what other Lean repositories have

**Status: chosen by the owner on 2026-12-24. L1a and L1b are done (2026-12-25, section 3a): the measurable Riemann mapping theorem compiles with our Lean and Mathlib. L1c: the port has its own repository with CI and the tag `v4.36.0` (section 6); the bridge to `QcEmbedding` is open. Nothing is included in this repository yet.** The rule for all the work is in [`AGENTS.md`](../../AGENTS.md); the overlaps with Tau Ceti and Mathlib are in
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

[`external_build.py`](archive/external_build.py) compiles a part of external repositories against our Mathlib without writing into the project. For `QC.MRMT.Uniqueness` and `QC.MRMT.AnalyticDependence` with all they import (158 files, about 122 000 lines:
46 of Carleson and 112 others), **without any port, in a run stopped at 80 s per file: 34 files compile, 14 fail, 110 wait for them.** The failing files have 1 to 13 errors each. The causes seen in Carleson: `enorm_*` is now `eNorm_*` in the classes
(13 errors in `ToMathlib/ENorm.lean`), `instSupSetPFun` is gone, `WithTop` needs an import. How many errors the 110 waiting files have is not known.

## 3a. The port (2026-12-25): L1a and L1b are done

* **Result.** All 158 files and one new file compile with Lean and Mathlib `v4.36.0`, also from nothing: 159 of 159, 5 min 10 s with `J=9` (1081 s if the times of the files are added; the slowest file takes 48 s), 236 MB of `.olean`.
* **Axioms.** `mrmt_exists`, `mrmt_unique_normalized` and `mrmt_holomorphic_dependence_principal` depend only on `propext`, `Classical.choice`, `Quot.sound`. The same holds for all 5836 constants of the two libraries that are loaded. The `sorry` in the
  files of Carleson are all inside comments (a control file with a real `sorry` is found by the check, also across the module system).
* **Where.** the result is in [`kirill-kondrashov/measurable-riemann-mapping`](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (section 6). The history of the port is in `/home/kir/pers/mlc-external`, only on this disk: branch `port-v4.36.0` in `nwd` (`5fea8f3`, from `0a6497b0`) and in `carleson` (`f4f119d`, from `3f6b9fe8`). The diffs are 91 files (+1074, −745) and 10 files (+35, −31).
* **What was changed.** Proofs only, with these exceptions: `noncomputable` at 6 definitions; a measurability hypothesis in 5 auxiliary lemmas (`eLpNorm_fpow_comp`, `eLpNorm_fpow_comp_le_one`, `eLpNorm_truncCompl_le`, `eLpNorm_trunc_le`,
  `cutoff_partial_l1_le`), because `eLpNorm f` is now `⊤` when `f` is not measurable; one lemma that Mathlib now has is deleted. The definitions and the three theorems have the text of the authors.
  The new file `Analysis/Helpers/PortCompat.lean` has the old form of `MemLp` and `UnifIntegrable` and a tactic `port_meas` for the new measurability goals.
* **Options.** The build needs `maxHeartbeats=1000000` (in `external_build.py`; the 400000 written in the sources are now 1600000). About 1300 warnings stay, most of them deprecated names.
* **Causes of the errors**, for the next port: `enorm` is `eNorm`; `MemLp` is no longer a pair; `MemLp.smul`, `MemLp.mul` and `eLpNorm_smul_le_mul_eLpNorm` take the factors in the other order; `{x | p x ∧ q x}` no longer unifies with `s ∩ t` (`Set.ofPred_and`);
  `DifferentiableAt.div` is about `f / g` (use `fun_div`); a predicate that Lean must guess in `QuasiMeasurePreserving.ae _` can run into the limit (give it).
* **The statement.** `mrmt_unique_normalized`: for every measurable `μ` with `‖μ‖∞ < 1` there is exactly one homeomorphism `f` in `W^{1,2}_loc` with positive Jacobian and `∂̄f = μ ∂f` almost everywhere, `f 0 = 0`, `f 1 = 1`. It is not empty.
* **The bridge is not short.** Our `QcEmbedding` (`Mlc/Research/QuasiInvariance.lean`) is `C¹` with a pointwise bound of the dilatation; the solution `f` is only in `W^{1,2}_loc`. The theorem gives a `QcEmbedding` only where `f` is `C¹`
  (smooth `μ`: `QC/MRMT/SmoothCase`), or `QcEmbedding` must be weakened.

## 4. Steps

| step | content | risk |
| --- | --- | --- |
| L1a (**done**) | port the 46 files of Carleson; `#print axioms` of the theorems that are used | small |
| L1b (**done**) | port the other files for `mrmt_exists`, `mrmt_unique_normalized`, `mrmt_holomorphic_dependence_principal`; `#print axioms` | middle: the number of errors is unknown |
| L1c | the port as a repository of its own (section 6), required here in `lakefile.lean` when a theorem uses it; a bridge to `QcEmbedding` | middle: 123 000 lines; about 5 min on 9 threads here, 13 min on GitHub |
| L2 | read `LR-UK/Bounded-orbit-wandering-domains` (uniformization) and repeat the queries that failed | small |
| L3 | the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib (steps 1 and 2 in `ROADMAP.md`) | small |

**Stop rule.** If the vendored part makes the CI too slow, ask the owner whether it should be a repository of its own with a tag for our Mathlib.

## 5. How the port is built

```bash
W=/home/kir/pers/mlc-external
# the two checkouts with the branch port-v4.36.0: $W/nwd and $W/carleson (section 3a)
J=9 T=600 taskset -c 1-19 python3 docs/plans/archive/external_build.py $W NoWanderingDomains=nwd,Carleson=carleson \
  NoWanderingDomains.QC.MRMT.Uniqueness NoWanderingDomains.QC.MRMT.AnalyticDependence
```

The messages are in `$W/logs/<module>`. Keep the port as a git branch in `$W`, on the disk and not in `/tmp`.

## 6. L1c: the repository of the port

The owner chose a repository of its own and created it on 2026-12-25: [`kirill-kondrashov/measurable-riemann-mapping`](https://github.com/kirill-kondrashov/measurable-riemann-mapping).

**Points 1 to 5 are done (2026-12-25; tag `v4.36.0`, commit `14c8d9a`), 6 waits for the owner.** CI takes 14 min 11 s from a fresh clone: `lake exe cache get` 1 min 30 s, `lake build` 12 min 37 s. Here `lake build` compiles the 159 files from nothing in 5 min 13 s with 14 threads (Mathlib ready); about 1900 warnings, no `sorry`. There is no `NOTICE` file at the top of the originals.
The file for point 4 is there: `AxiomCheck.lean`, a default target of `lake build`; it fails on a control with a `sorry`. In a clone on this computer the remote is `git@github-kir-kondr:...`, as here.

1. **Assemble it locally**, in a new folder next to `$W/nwd`: only the 158 files that are needed and `PortCompat.lean`, with the module names of the authors (`NoWanderingDomains.*`, `Carleson.*`), so that a later comparison with the originals stays easy.
   The list of the files is `$W/mods.txt`; `PortCompat.lean` is not in it if the list is older than the port, so make the list again.
2. **`lakefile.lean`**: two `lean_lib`, `NoWanderingDomains` and `Carleson`, with roots at the modules that are needed; `maxHeartbeats=1000000`, `maxSynthPendingDepth=3`, `relaxedAutoImplicit=false`; Mathlib `v4.36.0`; `lean-toolchain` `v4.36.0`.
   `lake build` was not tried: the port was built by `external_build.py`. Do this first, it is the only technical doubt.
3. **Licences.** Apache 2.0 for both: keep the two licence files, the headers of the files and the authors. `README.md` names the two repositories with their commits (`0a6497b0`, `3f6b9fe8`), says that this is a changed copy and what was changed (section 3a), and cites arXiv:2609.16027.
   Look for a `NOTICE` file in the originals.
4. **CI**: `lake exe cache get`, `lake build`, and a file with `#print axioms` of the three theorems that fails on any other axiom. Measure the time.
5. **Tag** `v4.36.0`. Require it in `lakefile.lean` here only when a theorem uses it: before that it would only make the CI slower.
6. Consider telling the author of `no-wandering-domains` about the port; the owner decides.
