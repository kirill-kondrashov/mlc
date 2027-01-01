# Plan: an explicit growth condition for satellite nests

**Status (2026-12-27): the reduction and the one-sided inequality are in Lean; the condition itself is a sketch by hand, not proved.** Written by an AI agent; no human reader.

**Question.** Theorem `shrinks_of_level_bound` says that a nest shrinks if the periods of infinitely many levels are large, with a bound that is not explicit. Find an explicit one. Notation, at one satellite level: `N` is the period of all the levels before,
`t = p/q ∈ (-1/2, 1/2]` the rotation number of the level, `W` the main component of the copy before, `W*` its wake, `ρ` the multiplier of the cycle of period `N` that attracts in `W`, `L = log ρ`.

## 1. The condition `q ≥ C N` was too optimistic

The first idea was: the inequality of Pommerenke, Levin and Yoccoz puts the next copy in a disc of radius `2 N log 2 / q` about `2πi t`, and the inverse of `ρ` is univalent on the disc of twice this radius. The second part is wrong as a general statement. On the boundary of the wake `L`
is only known to lie in the disc `|L - R| ≤ R`, `R ≈ 2 N log 2`, tangent to the imaginary axis at 0. The disc about `2πi t` avoids it if `(2πt)²` is larger than a constant times `N · N/q`. So the condition that this argument can give is

> **`q t² ≥ C N²`**, so `q ≥ C' N²` for `t` away from 0,

and not `q ≥ C N`.

## 2. What is known: Levin

* G. Levin, *Multipliers of periodic orbits of quadratic polynomials and the parameter plane* ([math/0702011](https://arxiv.org/abs/math/0702011)), Theorem 4: the inverse of `ρ` is univalent on the set `|ρ - 1| > (B 4^N/N) log|ρ|` without the disc `|L - R| < R`,
  `R = (2 + O(2^{-N})) N log 2`. Theorem 1: the limb has diameter `≤ A 4^N/|p|`. Proposition 3: `t` is "`N`-deep" if `|p| > 2B 4^N` and `p²/q > 2N²`. The second inequality is the condition of section 1.
* G. Levin, *Rigidity and non local connectivity of Julia sets of some quadratic polynomials* ([0710.4406](https://arxiv.org/abs/0710.4406)), Theorem 1: `M` is locally connected at `c` if `limsup (log q_m)/N_m > 0` for satellite renormalizations of periods `N_m`, and if `limsup (log |p_m|)/N_m > 0` in general.
  So **every exponential condition `q ≥ e^{εN}` for infinitely many levels is a theorem of Levin** (2010).

A polynomial condition would be new with respect to these two papers. It is contained in the preprint of Jaswal on satellite nests, which has no condition. We did not search for other papers.

## 3. In Lean: what is enough

`MlcUnconditional/DeepLevels.lean`, without the size estimates. Let `r_k` be the roots of the copies of the nest.

* `shrinks_of_charts`: the nest shrinks if for infinitely many `n` there is a univalent chart `χ : D → B(ω, R)` with `|χ - ω| ≤ R/2` on `K_{n+1}` and `r_1, …, r_n ∉ D`. In particular, if infinitely many rotation numbers are deep in the sense of Levin, with the disc in the wake.
  No bound on the size of `D` is needed: two of the roots are near each other, one of them is in the copy and the other one is not in `D`, so Koebe's theorem bounds the copy.
* `shrinks_of_energy`: the same with a function `u` of bounded energy that is 1 on `K_{n+1}` and 0 off a set without holes that does not contain `r_1, …, r_n`; for example off the wake.

So an explicit condition follows if one finds, for the levels that satisfy it, functions `u_n` with support in the wake, `u_n = 1` on the copy, and one bound for the energy.

## 4. Sketch for `q t² ≥ C N²` (by hand; not checked)

Let `ℓ` be the angular width of the wake and `a(c) = G_c(0)`. Take `u = χ₁(|L - 2πi t|) χ₂(a/ℓ)`, where `χ₁` goes from 1 to 0 between the radii `2N log 2/q` and `4N log 2/q`, and `χ₂` goes from 1 to 0 between 1 and 2.

1. *On the copy* `u = 1`: there `a = 0`, and the inequality of Pommerenke, Levin and Yoccoz holds.
2. *On the boundary of the wake, for `a ≤ 2ℓ`*, `|L|² ≤ C N Re L`. The invariant ray that lands at the point of the cycle is a one-sided limit of rays, and has a sector on one side whose opening depends on `a/ℓ` only. This is the inequality for one half of the annulus: 4 in place of 2 for `a → 0`.
   So under the condition `u = 0` near this part of the boundary. In Levin's paper this is formula (19), with `2^{-N}` in the place of `ℓ`.
   **In Lean** (`MlcUnconditional/BrokenRays.lean`, `one_sided_inequality`) for every `c ∉ M` and every periodic ray with a gap on one side, so for the boundary rays. Not yet: that the point where the sector lands is on the cycle of `W`, and the same for the parameters
   of the wake that are near its boundary, where the sector does not begin at the ray.
3. *Energy where `a ≤ ℓ`*: `∫ |∇u|²` is a constant times the number of solutions of `L(c) = w` in this part of the wake. For `Re w < 0` there is one solution, in `W`. For the other `w` near `2πi t` the argument principle: the change of `arg(L - w)` along the two rays is bounded by step 2,
   and along the segment `a = ℓ` by the number of zeros of `L - w` near it, which is bounded because `L` maps to a half-plane (Schwarz and Jensen).
4. *Energy where `ℓ ≤ a ≤ 2ℓ`*: `u ≠ 0` only where `Re L ≤ 4N log 2/q`. By the lemma of Schwarz and Pick `|∇L| ≤ 2 Re L / dist`, so `|∇u| ≤ C/dist` with the distance to the boundary of the wake, and the region has the size of the distance.

**Why the cut `χ₂` is needed.** For `a ≫ ℓ` the bound of step 2 becomes `|L|² ≤ C N (a/ℓ) Re L`, and it does not keep `L` away from `2πi t`. In Levin's proof the factor `4^N` keeps `a` small. The cut costs only a bounded energy, because a box of width `ℓ` and height `ℓ` is enough.

**The weak places.** In step 2 the two points that are named there; the count in step 3; step 4 near the corners. For these we have no proof written in full.

**A numerical test of step 2** (points on the two rays, not a proof). `|L|²/(N log 2 · Re L)` for `a ≤ ℓ` is at most 2.92 for the component `1/3` of period 3 and at most 2.77 for `(1/2, 1/2)` of period 4; the bound from the opening of the sector is 13.6 at `a = ℓ`, and 4 for `a → 0`. For three more components of the periods 5, 6 and 7 the
continuation of the cycle failed, so they are not tested. For `a ≥ ℓ` the values of `|L|` in the two cases were at least 5.3.

## 5. What it would give

Growth `q_m ≥ C N_m²` at infinitely many levels, for rotation numbers away from 0, where `N_m = q_0 ⋯ q_{m-1}`. The nests with `q_m` between the function `φ` of `exists_slow_growth` and `N_m²` would stay open. For `t → 0` the condition is stronger: `q ≥ C N²/t²`.

## 6. Next

1. The rest of step 2: the landing point is on the cycle that attracts in `W`; parameters near the boundary of the wake (`broken_ray_inequality` has a sector with two sides, but it must contain the direction of the ray).
2. Steps 3 and 4 are complex analysis of one function on the wake.
