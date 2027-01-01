# Theorem 4.1 in Lean: the Mandelbrot set is locally connected

This Lean 4 project proves Theorem 4.1 of the working paper
[*Local connectivity of the Mandelbrot set by comparing two parameters*](../docs/independent/main.pdf)
in the formulation of Manvir Jaswal's preprint
[*The Mandelbrot set is locally connected*](https://doi.org/10.5281/zenodo.25542974):

```lean
theorem mandelbrot_locallyConnected : LocallyConnectedSpace
    {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)}
```

[Theorem41Challenge.lean](Theorem41Challenge.lean) states it with Mathlib alone; [Theorem41Solution.lean](Theorem41Solution.lean) proves it
from `MLC.Theorem41.theorem_4_1` in [Theorem41.lean](Theorem41.lean). The axioms are `propext`,
`Classical.choice` and `Quot.sound` ([Axioms.lean](Axioms.lean)).

## The proof

[Theorem41.lean](Theorem41.lean) follows the proof of Theorem 4.1 in
[ch_conclusion.tex](../docs/independent/ch_conclusion.tex). Fix $c \in M$.

| Step of Theorem 4.1 | Lean | Input |
|---|---|---|
| $c$ not infinitely renormalizable: Yoccoz [Hub93] | `yoccoz`, `lcAt_all` | `Bd.yoc_countable`, with a countable exceptional set removed by `Bd.lcAt_of_countable` |
| Nest of classical levels (Lemma 2.1) | `lcAt_of_infRen` | `TuningData.InfRen.exists_itin` for the tuning maps `Tn.TT Tn.dht` of Douady and Hubbard |
| Infinitely many primitive levels: the levels shrink | `lcAt_of_infRen` | `shrink_primitive` from [Jas26a, Theorem 1.1] |
| Finitely many primitive levels, bounded relative periods: Dudko and Lyubich | `dudkoLyubich` | `Bus.dlfib_of_wave`: rigidity of satellite nests of bounded type |
| Finitely many primitive levels, unbounded relative periods: satellite records | `lcAt_of_infRen` | `shrink_satellite` from the record bounds of [Jas26b] |
| Fixed prefix (Lemma 2.5) and the nest step | `lcAt_of_tail` | `Wr.shift`, `unique_of_small`, `Out₀.fiber` |
| Closing step | `closing` | Mathlib: `locallyConnectedSpace_iff_connected_subsets` |

The inputs come from Kaarel Kurik's Lean library
[mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc) (Apache-2.0), pinned to commit
`771506228137ae50064b4b6cfd1c060eb10723b5` in [lakefile.toml](lakefile.toml). In the paper the
shrinking in the primitive and satellite cases comes from the two-point criterion of Section 3;
in Lean it comes from the size bounds proved in that library. The two-point criterion is
formalized separately, on the unit disc, in [../palomar](../palomar/README.md).

## Build

```bash
lake exe cache get      # Mathlib
lake build              # builds Kurik's library: several CPU hours
lake env lean Axioms.lean
```
