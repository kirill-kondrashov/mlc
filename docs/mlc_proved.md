# The Mandelbrot set is locally connected: the first Lean 4 proof, and how far this project was from it

**The formalization that settles the question:** [KaarelKurik/mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc) by Kaarel Kurik (Apache License 2.0, about 510,000 lines),
registered on 25 December 2026 as [PALOMAR-2026-12-25-000167](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000167&version=1). Its final theorem has no hypotheses:

```lean
theorem mandelbrot_locallyConnected :
    LocallyConnectedSpace {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)}
```

**How it is linked to this repository:** it is a Lake dependency, pinned to the registered commit `1927e00d`. [`MlcUnconditional.lean`](../MlcUnconditional.lean) proves that its set is our `mandelbrotSet` (`mandelbrotSet_eq_isBounded`) and derives

```lean
theorem MLC.mandelbrotSet_locallyConnected : LocallyConnectedSpace mandelbrotSet
```

with no hypotheses.

**The priority is theirs.** Kaarel Kurik's formalization is the first Lean proof of the conjecture that we know of, and it uses nothing of our work. This project did not prove MLC: its root theorem, `MLC.mlc_conjecture`, needs two open inputs,
the operational forms of Dudko's Problems 4.3 and 4.4.

**This project is therefore closed** (26 December 2026), and the repository will be archived.

## Where the proof comes from

It adapts preprints of Manvir Jaswal, published on Zenodo on 21 to 23 December 2026:

* [The size of primitive copies of the Mandelbrot set and local connectivity](https://doi.org/10.5281/zenodo.25506930)
* [Local connectivity of the Mandelbrot set at satellite parameters with unbounded denominators](https://doi.org/10.5281/zenodo.25506943)
* [Nearly neutral cycles of unicritical polynomials](https://doi.org/10.5281/zenodo.25506946)

For satellite copies of bounded type the preprints cite a theorem of Dudko and Lyubich ([MLC at Feigenbaum points](https://arxiv.org/abs/2309.02107)). The Lean proof replaces it by an argument of its own.
By the project's own account, the proofs and the formal statements were written by AI agents, and no human expert has reviewed them.

## What we checked

All of this was done on 26 December 2026, on the registered commit.

| check | result |
|---|---|
| The formal statement | read: it is the conjecture, with Mathlib's definitions only |
| A text search of the sources for `axiom`, `sorry`, `native_decide`, `implemented_by`, metaprograms | nothing, except the two intended `sorry` in `Challenge.lean`, which states the theorems |
| Build of the whole proof from source (22,333 jobs, about 1,200 modules of the project; 19 minutes on 12 threads) | passed, no errors |
| `#print axioms` of `mandelbrot_locallyConnected` and of its second form | `propext`, `Classical.choice`, `Quot.sound` only |
| Together with our code: `lake build MlcUnconditional` | passed; `MLC.mandelbrotSet_locallyConnected` has the same three axioms |
| Two checkers that do not use Lean's kernel, run here on `MLC.mandelbrotSet_locallyConnected` with everything it depends on | both accepted it: `nanoda` 152,129 declarations, `con-ron --verified` 147,179 (they count differently). According to the registry, they also accepted the original theorem |

What we did **not** do: we did not read the proof itself, and we did not compare the inner statements with the preprints. An error in an inner definition cannot make the final theorem false; it could only mean that an inner lemma does not say what its name says.
Trusted are Lean, its exporter and the compiled Mathlib.

## How much we lacked

**The part we had.** M is locally connected at every c ∈ M without an infinite tower of renormalizations (`locallyConnectedAt_of_isEmpty_tower`). This contains the theorem of Yoccoz for the finitely renormalizable parameters.

**The part we lacked.** `MissingPart`: the same at every c ∈ M *with* an infinite tower of renormalizations, that is a sequence of quadratic-like maps, each a restriction of an iterate of the one before.

**The two proofs are equivalent up to this part, and this is a theorem** ([`MissingPart.lean`](../Mlc/Research/MissingPart.lean), [`MlcUnconditional.lean`](../MlcUnconditional.lean)):

```lean
theorem locallyConnectedSpace_iff_missingPart : LocallyConnectedSpace MandelbrotSet ↔ MissingPart   -- ours, without their code
theorem external_iff_missingPart : /- their theorem -/ ↔ Quadratic.MissingPart                      -- ours, without their proof
theorem missingPart : Quadratic.MissingPart                                                          -- from their proof
theorem mandelbrotSet_locallyConnected : LocallyConnectedSpace mandelbrotSet                         -- our part + the missing part
```

So nothing less than `MissingPart` would have been enough, and nothing more was needed. *What this does not say:* the equivalence is one of statements, not of methods, and we take `MissingPart` from their final theorem, not from the corresponding lemmas inside their proof.
Their notion of an infinitely renormalizable parameter was not compared with our towers.

**The size of the missing part.** We removed from their proof the branch for the finitely renormalizable parameters (`Bd.yoc_countable`, `Bd.off_countable`, `Yoc.core`, `Tr.ren`) and counted what the final theorem still uses:

| | declarations | modules |
|---|---|---|
| the whole proof | 35,633 | 1,043 |
| still needed without that branch | 34,704 (97%) | 1,005 |
| only for that branch, which our results cover | 929 (3%) | 38 |

The 97% contain foundations that this repository also has (external rays, puzzles, plane topology), so the new mathematics is less than that. But they also contain large parts that we did not have at all:
the tuning theorem of Douady and Hubbard, the size of the primitive copies, the satellite copies with unbounded denominators, and the rigidity of the satellite nests of bounded type.

## Where we fell behind

Twice we proved a conditional result and did not see the estimate that it needed. These estimates are the hard part, and we do not claim that we were close to them.

1. **Primitive copies.** `finite_large_of_fat_cores` and `exists_unique_limit_of_fat_cores` ([`CopyChains.lean`](../Mlc/Research/CopyChains.lean)): nested copies shrink to a point if every copy has a disjoint "fat core", of area at least a constant times the square of the diameter of the copy.
   We left this condition as a hypothesis. Jaswal proves a closely related estimate: the diameter of a primitive copy is at most an absolute constant times the diameter of its main hyperbolic component.
2. **Satellite copies with unbounded periods.** `tendsto_diam_of_frequently_fast` ([`FastSatellite.lean`](../Mlc/Research/FastSatellite.lean)): nested copies shrink if, infinitely often, the next copy is below a threshold. Our threshold came from uniform continuity and was not explicit.
   Jaswal gives an explicit estimate at the *records*, the levels whose period exceeds all earlier ones, and an unbounded sequence has infinitely many of them.

The common cause: we looked for a priori bounds in the dynamical plane (Problems 4.3 and 4.4), although our own [`ROADMAP.md`](../ROADMAP.md) says that a bound on the quadratic-like widths of every unbounded satellite tower would be false.
Jaswal estimates the size of the copies directly in the parameter plane, so this route does not need the two problems. It does not solve them either: as questions about pseudo-Siegel bounds and the virtual Molecule they stand as before.

Our literature search ran on 19 December, two days before the preprints appeared, and it covered only arXiv.

## What remains of this project

The results below are proved in Lean with the axioms `propext`, `Classical.choice`, `Quot.sound` only. They no longer matter for MLC itself, but they are independent proofs of parts of it.

* Local connectivity of M at every c ∈ M without an infinite tower of renormalizations: `locallyConnectedAt_of_isEmpty_tower`, from `nonempty_parameterRealization_of_isEmpty_tower` ([`RenormalizationTower.lean`](../Mlc/Research/RenormalizationTower.lean)). This contains the finitely renormalizable parameters, with a definition by quadratic-like maps.
* Rational rays separate the critical point from every point of its orbit: `exists_pair_of_critical` ([`CriticalSeparation.lean`](../Mlc/Research/CriticalSeparation.lean)).
* The classical theory of the quadratic family, the certified area bound for the non-interior part of M, and the reductions of MLC described in the [report](mlc_progress.pdf).
