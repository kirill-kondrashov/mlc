# Theorem 4.1 in Lean: the Mandelbrot set is locally connected

This Lean 4 project proves Theorem 4.1 of the working paper
[*Local connectivity of the Mandelbrot set by comparing two parameters, and prospective routes*](../docs/independent/main.pdf)
by the paper's two-point argument, in the formulation of Manvir Jaswal's preprint
[*The Mandelbrot set is locally connected*](https://doi.org/10.5281/zenodo.25542974):

```lean
theorem mandelbrot_locallyConnected : LocallyConnectedSpace
    {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)}
```

[Theorem41Challenge.lean](Theorem41Challenge.lean) states it with Mathlib alone;
[Theorem41Solution.lean](Theorem41Solution.lean) proves it from `MLC.Theorem41.theorem_4_1` in
[Theorem41.lean](Theorem41.lean). The only axioms are `propext`, `Classical.choice` and
`Quot.sound`.

## The two-point argument

The main contribution of the paper is formalized here and in [../palomar](../palomar/README.md),
with Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti).

| Paper | Lean |
|---|---|
| Lemma 2.3 (one pair) and criterion (3.5) | `MlcTwoPoint.tendsto_norm_sub_of_eventually_omits` ([../palomar](../palomar/MlcTwoPoint/OnePair.lean)) |
| Primitive test domains $\lbrace\lvert B_p\rvert<4^p\rbrace$ | [../palomar](../palomar/MlcTwoPoint/Criterion.lean) |
| §3.2: two boundary points of a primitive copy at bounded distance, separated by $\mathrm{diam}/m$ | `TwoPoint.tendsto_diam_primitive` ([Theorem41/Pairs.lean](Theorem41/Pairs.lean)): projection onto a diameter, a finite cover of $\partial M$, invariance of domain, recentring in the disc |
| §3.3: the ends of a diameter of a satellite copy, through the multiplier chart | `TwoPoint.tendsto_diam_satellite` (same file) |
| §3.3: the satellite test domains omit each $b\notin M$ eventually | `TwoPoint.le_norm_deriv_of_isPeriodic` ([Theorem41/Expansion.lean](Theorem41/Expansion.lean)): outside $M$ periodic orbits expand exponentially; inverse branches, Montel and Vitali |

The proof of expansion is elementary: on a disc that misses the postcritical orbit every iterate
has holomorphic inverse branches, which gives that the filled Julia set has empty interior and
that $\lvert(f^N)'\rvert\ge2$ on it for some $N$. No hyperbolic metric of a general domain is needed.

## Theorem 4.1

[Theorem41.lean](Theorem41.lean) follows [ch_conclusion.tex](../docs/independent/ch_conclusion.tex).
Fix $c\in M$.

| Step | Lean | Input |
|---|---|---|
| $c$ not infinitely renormalizable: Yoccoz | `lcAt_all` | `Bd.yoc_countable`, with a countable exceptional set removed by `Bd.lcAt_of_countable` |
| Nest of classical levels (Lemma 2.1) | `lcAt_of_infRen` | `TuningData.InfRen.exists_itin` for the tunings `Tn.TT Tn.dht` of Douady and Hubbard |
| Infinitely many primitive levels | `shrink_of_primitive` | the two-point argument, with [JasP, §8 and Corollary 9.2] |
| Unbounded satellite denominators | `shrink_of_satellite` | the two-point argument, with the comparison (3.2) |
| Bounded satellite denominators: Dudko and Lyubich | `dudkoLyubich` | `Bus.dlfib_of_wave` |
| Lemma 2.4 and the fixed prefix (Lemma 2.5) | `lcAt_of_infRen` | `Wr.shift`, `unique_of_small`, the third part of `data` |
| Closing step | `closing` | Mathlib |

## The cited inputs

[Theorem41/Inputs.lean](Theorem41/Inputs.lean) takes them from Kaarel Kurik's library
[mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc) (Apache-2.0), pinned to commit
`771506228137ae50064b4b6cfd1c060eb10723b5`:

* `data`, primitive part: domains $\Omega\subseteq\lbrace\lvert B_p\rvert\le L\rbrace$ with Riemann maps, and
  neighbourhoods of the points of $\partial M$ whose tunings stay at bounded distance in $\Omega$
  ([JasP, Corollary 9.2]);
* `data`, satellite part: at large records the multiplier chart of the parent, extended to the
  disc of radius $1+\kappa$, reaches the child copy from a small neighbourhood of a point of the
  circle (the multiplier estimates of [JasS]);
* `frontier_copy`: the boundary of a small copy lies in $\partial M$;
* the theorem of Yoccoz, the theorem of Dudko and Lyubich, the tunings and their nests.

The size bounds of that library for the copies are not used: [Audit.lean](Audit.lean) checks that
no proof behind `mandelbrot_locallyConnected` reads them. The adapted code is listed in
[NOTICE](NOTICE).

## Build

```bash
lake exe cache get          # Mathlib
lake build                  # builds Kurik's library: several CPU hours
lake env lean Audit.lean    # axioms and dependencies
```

The build is not part of the CI of this repository, because of its size.
