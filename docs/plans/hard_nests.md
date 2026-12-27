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

**What it does not give.** Nests without long bounded windows: periods that grow fast, or infinitely many primitive levels with short gaps.

## 5. Topology and K-theory (the owner's question)

* A copy is a full continuum, so its K-theory is that of a point, for every copy. A homeomorphism of the plane that fixes the main component changes `diam/r` to any value `≥` its own, so no bound follows from the topology of the copy.
* What topology gives: along a loop around the copy the value `f_c^p(0)` turns once around `0`. This is why the copy is full and has one center.
* **The extra dimension is the height** of the annulus around the copy in the coordinate `log f_c^p(0)`. Measured on 250 primitive copies of the periods 3 to 9, the deviation of `diam/r` from its value for `M` (4.99) is at most 1.13, 0.35, 0.14, 0.01 for heights in `[1,2]`, `[2,3]`, `[3,5]`, `> 5`.
  Double precision, a crude height; evidence only. See [`../ns_gap.pdf`](../ns_gap.pdf), pages 5 to 7.

## 6. Next

1. Prove the easy half: height `≥ h₀` implies `diam K ≤ C(h₀) r`, with explicit constants (Rouché and Koebe; Douady and Hubbard). Then `DivergentFat` becomes a statement on heights only.
2. Find nests in which infinitely many levels have height `≥ h₀` for an elementary reason.
3. The general lower bound of the height is the a priori bounds. This is the open part, and no route is known to us.
