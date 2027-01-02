# Plan: the hard nests without Jaswal's size estimates

**Status (2026-12-27): open.** The owner's rule: do not use Jaswal's estimates of the size of the copies. A nest is *hard* if it has infinitely many primitive levels, or is satellite from some level on with unbounded periods.
Written by an AI agent; the reading of the papers below has no human reader.

## 1. What is needed

One statement, `DivergentFat` (`MlcUnconditional/Frontier.lean`). In the dynamical plane it is a lower bound for the modulus of the annulus around the small Julia set, on enough levels.

## 2. Kahn, math/0609045: where the constant comes from

* **Theorem 1.2.** For every period `p` there is `M(p)` with: if the geodesic around the small Julia set has length `|γ_p| > M(p)`, then `|γ| ≥ ε p |γ_p|`, with an absolute `ε`. So a thin annulus was thinner before, *once it is thinner than a threshold that depends on `p`*.
* **The place where `p` enters** is Theorem 3.1, `M = M(p)`. The proof restricts the domain `8p` times, loses horizontal weight by the positive entropy of the Hubbard tree, and pushes forward by the Covering Lemma with the degrees `d = 2^8`, `D = 2^{8p}`.
  Every step loses an additive constant `C(p)`, and the threshold absorbs their sum. No uniformity in `p` is claimed.
* Primitive type is used for the entropy: the small Julia sets are disjoint.

## 3. Kahn and Lyubich, 0712.2444: where it breaks

* **Theorem 1.2 there.** For `η > 0`, `ρ < 1` there are `μ̄` and `p̲` with: if the type is `η`-away from the molecule, `p ≥ p̲` and `mod(Rf) < μ̄`, then `mod(f) < ρ mod(Rf)`. So the threshold is uniform in `p`.
* **It breaks at the molecule.** The molecule condition is the boundedness of three numbers `(r, q, n)`: the period of a dividing cycle, the number of rays at the next fixed point, and the escape time. They bound the number and the degrees of the puzzle pieces, and `μ̄` depends on them.
  When the types approach the molecule one of the three tends to infinity and nothing is left of the estimate.
* Kahn, Kapiamba and Lyubich (2606.27272) replace this for parabolic tails: `q → ∞` with the rest bounded.

## 4. What follows now: long bounded windows

A theorem for every bound gives, by compactness, a theorem for some unbounded types. **In Lean, without the size estimates** (`MlcUnconditional/Windows.lean`):

* `exists_window`: after any word `v`, enough satellite types of period `≤ b` make the copy as small as wanted. How many depends on `v`, `b` and the size.
* `shrinks_of_windows`: a nest shrinks if for every `k` it has a long enough window of this kind. The other levels are arbitrary, primitive or satellite.
* `exists_slow_growth`: there is `φ → ∞` such that satellite nests with periods `≤ φ(n)` shrink, for arbitrary `p/q`. This is a class of Problem 4.3. The function is not explicit.

On paper the same argument with Kahn's theorem gives windows of primitive types of bounded period.

**What it does not give.** Nests without long bounded windows: periods that grow faster, or infinitely many primitive levels with short gaps.

## 4a. What follows now: fast satellite levels

**In Lean, without the size estimates** (`MlcUnconditional/Fast.lean`):

* `diam_satellite_le`: a prime satellite copy of period `q` has diameter at most `9/q`. It is the inequality of Yoccoz of our own library. Off its root the copy has only parameters whose fixed point α repels, so the retraction of `M`
  onto the main cardioid has countably many values on the copy; the copy is connected, so the value is constant, a root of unity of order `q`.
* `shrinks_of_fast`: there is a function `Q(v, k)` such that a nest shrinks if for every `k` it has a satellite level with period `≥ Q(the levels before, k)`. The other levels are arbitrary, primitive or satellite.

The statement on fast words is not new here: it is N5 of the necklace (9 and 10 December, `tendsto_diam_of_frequently_fast` in `Mlc/Research/FastSatellite.lean`), with the smallness of the satellite copies as a hypothesis
taken from the literature. New is that the hypothesis is proved in Lean, with a constant, for the copies of `M` themselves.

**What is left of Problem 4.3** is between the two: the periods are unbounded, no long window is bounded, and from some `k` on every period is below `Q(the levels before, k)`. After each word only finitely many satellite types are left.

**What was looked at and not done.**

* *An explicit `Q`*, of the kind `q_m ≥ K q_1 … q_{m-1}`. It needs the inverse of the multiplier map of a satellite component on a disc of a fixed radius about the points of the unit circle. The external project has it
  (`SatFam.exists_charts`), but marks it as new in Jaswal's paper on satellite nests (Theorem 2.1 there), so it is not used. Weaker extensions of Levin may give a weaker explicit `Q`; not checked.
* *Fast primitive levels*: see the next section.

## 4b. Fast primitive levels

**In Lean, without the size estimates** (`MlcUnconditional/Primitive.lean`):

* `diam_le_den`: every prime copy, primitive or satellite, that lies in a limb of the main cardioid of denominator `q` has diameter at most `9/q`. `shrinks_of_den`: nests with infinitely many levels in limbs of large denominator with respect
  to the levels before shrink. These are primitive types near the main cardioid, so near the molecule (Problem 4.4).
* `accumulation`: if infinitely many prime copies of a family have diameter `≥ δ`, they accumulate on a nest that does not shrink: its intersection has diameter `≥ δ`, and every neighbourhood of it contains infinitely many of them.
  Proof: a connected subset of `M` that meets two prime copies contains one of the two roots; so the limit set `A` of the copies has at most one point where `M` is locally connected; the other points are infinitely renormalizable, so `A` is
  covered by one point and countably many disjoint copies; by the theorem of Sierpiński (proved there, not in Mathlib) `A` is in one copy; repeat.
* `shrinks_of_tame`: nests with fast levels from a family that does not accumulate on such a nest shrink. `tame_of_avoid`: it is enough that every prime copy has a neighbourhood that contains only finitely many copies of the family.
* `finite_large_of_statement`: NS implies that only finitely many prime copies are large. The other implication is not known to us without more levels.

* **`exists_satellite_nest`** (`MlcUnconditional/PrimitiveNests.lean`): if infinitely many primitive prime copies have diameter `≥ δ`, there is a *purely satellite* nest that does not shrink. So `shrinks_of_satellite_nests`: if the satellite nests shrink,
  only finitely many prime copies are large, and all nests with fast levels, of any type, shrink. The proof is by separating functions of bounded energy, see [`separating_rings.md`](separating_rings.md).
* **`finite_large`, `shrinks_of_fast_levels`** (`MlcUnconditional/LargeCopies.lean`): the same without the hypothesis on the satellite nests. For every `δ > 0` only finitely many prime copies have diameter `≥ δ`, and all nests
  with fast levels, of any type, shrink. This contains the statements before it, except for the bounds `9/q`.

So the class of fast levels is closed.

## 4c. Compactness: what it gives, and what it cannot give

**In Lean, without the size estimates** (`MlcUnconditional/Compactness.lean`). After every word only finitely many types give a copy of diameter `≥ δ`, so König's lemma applies to the tree of the large copies.

* `statement_iff_finite`: NS holds if and only if for every `δ > 0` only finitely many copies, of all levels, have diameter `≥ δ`.
* `shrinks_of_level_bound`: there is one function `B : ℕ → ℕ` such that a nest shrinks if the period of its `n`-th level is `≥ B(n)` for infinitely many `n`. The bound no longer depends on the types before. It is not explicit.
* `exists_extremal`: if NS fails, there is one nest for which the limit of the diameters is positive and the largest among all nests. We found no contradiction from its extremality: the tuning maps are not known to decrease distances.
* `shrinks_iff_uniform`, **`satellite_iff_uniform`**: the satellite nests shrink if and only if `Uniform` holds: for every `ε > 0` there is an `N` such that the copy of `w i` has diameter `< ε` for every satellite word `w` and every satellite type `i` of
  period `≥ N`. For all types NS is `Uniform` together with the nests of bounded periods; those with infinitely many primitive levels are Kahn's theorem on paper.

**What it cannot give** (`MlcUnconditional/CompactnessModel.lean`, `exists_model`). There are embeddings `τ_0, τ_1, …` of an interval into itself with disjoint images whose lengths tend to 0, such that every nest shrinks, except for those that end with
`k, k+1, k+2, …`; in particular all nests of bounded types shrink. So the soft facts together do not imply NS. A proof of `Uniform` has to use the geometry of the tuning maps. This closes the
approach by compactness alone.

**What the known inequality gives for `Uniform`** (by hand, not checked, not in Lean). Let `n` be the period of the satellite word `w`, and `p/q` the rotation number of `i`. On the copy of `w i` the inequality of Pommerenke, Levin and Yoccoz puts the logarithm of the
multiplier of the cycle of period `n` in a disc of radius `n log 2 / q`. This is small only for `q` much larger than `n`. For `Uniform` the factor `n` has to go. This is the place where Jaswal replaces the period by the length of a loop (section 7).

## 5. Topology and K-theory (the owner's question)

* A copy is a full continuum, so its K-theory is that of a point, for every copy. A homeomorphism of the plane that fixes the main component changes `diam/r` to any value `≥` its own, so no bound follows from the topology of the copy.
* What topology gives: along a loop around the copy the value `f_c^p(0)` turns once around `0`. This is why the copy is full and has one center.
* **The extra dimension is the height** of the annulus around the copy in the coordinate `log f_c^p(0)`. Measured on 250 primitive copies of the periods 3 to 9, the deviation of `diam/r` from its value for `M` (4.99) is at most 1.13, 0.35, 0.14, 0.01 for heights in `[1,2]`, `[2,3]`, `[3,5]`, `> 5`.
  Double precision, a crude height; evidence only. See [`../../archive/necklace_gap.pdf`](../../archive/necklace_gap.pdf), pages 5 to 7.

## 6. Rings: a second form of the open statement, not a weaker one

In Lean (`MlcUnconditional/Rings.lean`), without the size estimates:

* `shrinks_of_rings`: if a nest has nested rings around its copies whose heights have an infinite sum, it shrinks. This is the Grötzsch inequality; the sizes of the components do not occur.
* `locallyConnected_of_divergentRings`: such rings around every hard nest imply MLC.
* **`divergentRings_iff`: the converse holds too**, because round rings can be drawn around the copies of a nest that shrinks. So `DivergentRings` is NS in other words. It tells what to estimate; it does not make the problem smaller.

**A correction.** We wrote that the lower bound of the heights "is the a priori bounds". This is wrong for satellites. The rings here are in the parameter plane. In the dynamical plane the modulus around the small
Julia set tends to 0 when the satellite periods tend to infinity (Blokh, Levin, Oversteegen, Timorin, [2205.03157](https://arxiv.org/abs/2205.03157); we have this from a citation and did not check it). So for Problem 4.3 with
periods that grow fast a bound of the dynamical annuli cannot be the way, and rings in the parameter plane need another source.

## 7. Are there several ways to the size estimates? (the owner's question)

Read on 2026-12-27: the introductions and outlines of the preprints of Jaswal on primitive copies ([25506930](https://doi.org/10.5281/zenodo.25506930), 69 pages) and on satellite nests
([25506943](https://doi.org/10.5281/zenodo.25506943), 165 pages). The proofs were not read. Both state: "The AI models Claude Fable 5.2 (Anthropic) and GPT-6.3 Astra (OpenAI) were used throughout the research, checking and
writing of this work."

* **Primitive.** Jaswal keeps Kahn's method and removes the dependence of the threshold on the period: the errors are counted from one component at a time, where the degree is at most `2^8` and not `2^{8p}`. This is the place that section 2 names.
  Other approaches in the literature cover only some types: Kahn and Lyubich (away from the molecule), Kahn, Kapiamba and Lyubich (parabolic tails).
* **Satellite.** Jaswal improves the Pommerenke, Levin and Yoccoz inequality (the period is replaced by the length of a loop) and uses the ray of a sibling as a barrier. Other approaches cover only some rotation numbers: Levin; Cheraghi and
  Shishikura; Redkin (±1/q, not checked by us).
* **So** there are several methods, and each of the others is partial. We know of no second complete one.
* **A proof along these lines is not independent.** Whoever continues this plan has now seen the outline above. A proof that counts from one component, or uses the loop or the sibling ray, must cite Jaswal.

## 8. Next

The list of what the necklace statement takes from the external proof, and how weak each link is, is in [`links.md`](../links.md).

1. Done: fast levels of every type (section 4b). So for every hard nest that is left there is a number `k` such that after each word `v` the period of the next level is less than `Q(v, k)`: only finitely many types to choose from.
2. Primitive levels in general: we need less than Jaswal proves, a divergent sum and not a uniform bound. Find whether the weaker aim has a shorter proof from Kahn's theorem with an explicit `M(p)`, together with the transfer from the dynamical to the parameter plane.
3. Satellite levels with growth between slow and fast. By section 4c this is the estimate `Uniform` for the satellite types, for `q` up to a multiple of the period `n` of the word before. The fast case with an explicit bound is in [`explicit_growth.md`](../explicit_growth.md): the exponential condition is a theorem of Levin, a polynomial one, `q (p/q)² ≥ C n²`, is sketched there and not proved.
4. No route to the general case is known to us, apart from the one of Jaswal.
