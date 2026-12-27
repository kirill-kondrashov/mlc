# Plan: separating rings for the prime primitive copies

**Status (2026-12-27): the analytic half is in Lean, the dynamical half is open.** Written by an AI agent; no human reader.

**Goal.** Only finitely many prime copies have diameter `≥ δ`, without the size estimates. Then nests with fast levels of any type shrink. This is not the whole necklace statement: hard nests without fast levels and without long bounded
windows stay open.

On paper the result is the shrinking of decorations (Dudko, *The decoration theorem*; from memory, not read). It also follows from Jaswal's bound for the size of primitive copies. The owner allowed on 2026-12-27 to use ideas of
Jaswal and Kurik; what is taken from them is to be marked.

## 1. Done in Lean (`MlcUnconditional/Separators.lean`)

* `log_le_energy`: if every circle of the annulus `a < |z - c| < b` has a point with `u = 1` and one with `u = 0`, then `∫ |∇u|² ≥ log(b/a) / 2π`.
* `accumulation_at`: infinitely many large copies come arbitrarily near every point `c` of a continuum `A` of diameter `≥ δ`, and `A` is in the intersection of a nest that does not shrink.
* `Separated S`, `finite_large_of_separated`, `shrinks_of_separated`: if near `c` the copies have functions `u = 1` on the copy, `u = 0` on the intersection, with energy `≤ C`, then only finitely many are large.

So one needs, for a prime copy `K` near `c` and outside the first copy `C` of the nest, one function with energy bounded by a constant that does not depend on `K`.

## 2. The source of the energy bound

`GraphFamily.energy_bound` (`Mlc/Research/YoccozEnergy.lean`) bounds `∫ |F_k'|²` for `F_k(x) = f_x^k(x)` over a parameter domain by a constant times the number of solutions of `Φ_M(x)^(2^k) = w` in it. No holomorphic motion is used. A function
`u(x) = φ(x, F_k(x))` then has bounded energy, if the number of solutions is bounded.

## 3. A way that does not work

Take the puzzle pieces of the rays at the root cycle of `C`, and the first time after which the orbit of `K` is in an inner piece. The number of solutions is `2^v`, where `v` counts the visits to the critical pieces. While the orbit follows `C`
these visits do not count, if the time is late enough. But after it leaves, it can come back to the critical piece at once and follow `C` again, for as long as before. Then every inner time is too early for the last of these visits, and `v` is not bounded.

## 4. The way that should work: the domain of the decoration

Let `P` be the period of `C`, let `x ∈ K`, and let `k` be the first number for which `z = f_x^{kP}(x)` leaves the sector of the renormalization of `C`; it is then in the sector `B_x` between the two rays that land at the other end.

1. Let `V` be the component of `x` in the parameters with `F(x') = f_{x'}^{kP}(x') ∈ B_{x'}`. Its boundary goes to the two rays, and `C` is not in `V`.
2. **The number of solutions in `V` is at most 1.** The pull-backs of `B_x` along the orbit do not contain the critical value before the time `k`, so `f_x^{kP}` is injective on the component of `x`; the count outside `K` (Lemma 3 of
   [`yoccoz_theorem_proof.md`](yoccoz_theorem_proof.md)) passes this to the parameters.
3. So `∫ |F'|²` is bounded near every point off the two rays. Take `φ = 0` near the rays and `1` far from them, and `u = 1` on the components of `{φ < 1}` in `V` that do not reach the boundary of `V`.
4. **What is left** is a copy with points `x'` for which `F(x')` is near the landing point of the two rays, on the side of the boundary: `K` is then near the root of its decoration. Two facts are needed: `K` is not cut by the preimages of
   the rays, because its period is large and its small Julia sets are disjoint; and the pieces at the landing point on this side shrink to it. So `K` is at one scale there, and a later time brings it to a definite distance from the rays.

To write in Lean: the family of the two rays over the wake of `C` (they are not an invariant graph, so `GraphFamily` has to be changed); step 2; the energy bound with a sequence of centers in place of one center; step 4. This is not checked in
detail; the weakest place is step 4.
