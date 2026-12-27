# The links to the external proof

**The owner's plan (2026-12-27): prove what is missing with facts from the existing proof, weaken every link, and break it where we can.** This file is the list. "External" is [KaarelKurik/mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc) (Kurik), after the preprints of Jaswal.
`scripts/proof_size.lean` checks by name what a theorem uses; it refuses names that do not exist.

## 1. The two links of the necklace statement

`MlcUnconditional/Links.lean`: `statement_of_links : PrimitiveLink → SatelliteLink → Statement`. This implication contains no size estimate.

| Link | What the external estimate gives | What we need now | State |
|---|---|---|---|
| `PrimitiveLink` | every primitive copy is in a disc of radius `C · r(H)`, one `C` for all copies (`primitive_sizes₁`) | only for nests of the *core* with infinitely many primitive levels: `κ_n diam(K_{n+1})² ≤` area between the copies, with constants that depend on the nest, `∑ κ_n = ∞` | holds by the external estimate; open without it |
| `SatelliteLink` | at every record of the periods the next copy is in a disc of radius `C · r(H_n)`, with decay in the period (`sizeW`) | the same as above, for the satellite nests of the core with unbounded periods | holds by the external estimate; open without it |

The *core* are the nests that our own theorems do not treat: from some level on the periods are less than `B(n)` (`shrinks_of_level_bound`), and there are no long bounded windows (`shrinks_of_windows`).
Outside the core nothing is needed.

What was weakened: (1) only the core; (2) constants of the nest, which may tend to 0; (3) the area of everything between two copies in place of the area of one component; (4) the two estimates are apart, so that one of them can be replaced alone. In the external project they are one
package; `SizesApart.lean` is the text of its theorem `sizes₁`, cut in two.

## 2. Links that are broken

| Fact | Before | Now |
|---|---|---|
| inequality of the strip at a repelling point | Yoccoz's inequality for rays (ours); Proposition 3.7 of the external proof for loops | `strip_inequality`: any entire function, any strip; no external module |
| one-sided inequality for parameters off `M` | a theorem of Levin, only cited | `one_sided_inequality`, `BrokenRays.lean`; no external module |
| fast levels of every type | size estimates | `finite_large`, `shrinks_of_level_bound`; no size estimate |

**What the comparison of the two proofs shows.** Both use one inequality: a strip of width `h` that is invariant under a shift by `T` gives `h |w|² ≤ 2π T Re L` for the logarithm `L` of the multiplier. For the rays `T = n log 2`, where `n` is the period of all levels before. In the external proof the polynomial is replaced near a small Julia set
by a map of the circle, and `T` is bounded by the length of a loop around the small Julia set, which does not contain `n`. So the general part is the strip, and it is ours now. The part that carries the information is the bound of the loop, and it is not general: it needs the whole
theory of the external proof for chains of satellite components.

## 3. Links that stay, and are not estimates of size

* Tuning maps, straightening, the theorems of McMullen, fibers, one period for the rays at a point: classical facts, proved in the external project. They contain Jaswal's results on nearly neutral cycles (`prop_9_2`), also in the theorems without size estimates.
* Rigidity of the satellite nests with bounded periods (`dlfib_of_wave`): an argument of Kurik.

## 4. Next

1. `SatelliteLink` in the range `q (p/q)² ≥ C N²`: [`explicit_growth.md`](explicit_growth.md). Step 2 there is now proved on the boundary rays; steps 3 and 4 are open.
2. State the bound of the loop as a hypothesis of its own, in place of `sizeW`: the smallest statement on loops that gives `SatelliteLink`. This is the next place where the link can become weaker.
3. Find where `prop_9_2` enters the classical facts, and whether the statements that we use need it.
