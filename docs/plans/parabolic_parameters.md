# Plan: Lemma T at the parabolic parameters: the cusp 1/4 and the satellite roots

**This plan is done.** Part A: update 182. S1, S2: update 183. S3–S6, for every period n: update 184. The primitive roots stay open.

## Result

* **Part A** (`Mlc/Research/Cusp.lean`): `cardioidMap_ne_one`, `exists_open_connected_quarter`, `nonempty_parameterRealization_quarter`; without changes against the plan.
* **Part B** (`Mlc/Research/SatelliteRoot.lean`): `nonempty_parameterRealization_of_satellite` for every exact period n and every primitive q-th root of unity, q ≥ 2; the case n = 1 in the parameter,
  `nonempty_parameterRealization_cardioid_root` (c = l/2 − l²/4); and, with question Q40, `nonempty_parameterRealization_of_multiplier_ne_one`: every parameter with an indifferent cycle whose multiplier over the
  exact period is not 1.

| step | file | main statements |
|---|---|---|
| S1 | `Mlc/Research/RayPeriod.lean` | `CycleRoot.exists_ray`: if x^q = 1, *a* ray at z is fixed by nq doublings |
| S2 | `Mlc/Foundations/FDynPetal.lean` | `parabolic_order`, `parabolic_same_cycle` |
| S3 | `Mlc/Research/SatelliteCycle.lean` | `exists_satellite` (the structure `Satellite`) |
| S4 | `Mlc/Research/SatelliteRoot.lean` | `Satellite.eventually_not_both` |
| S5 | `Mlc/Foundations/FDynOneOrbit.lean`, `Mlc/Research/CyclePortrait.lean` | `Portrait.one_orbit` (combinatorics), `rays_one_orbit` |
| S6 | `Mlc/Research/SatelliteRoot.lean`, `Mlc/Research/IndifferentCycle.lean` | `Satellite.tau`, `subset_of_openMap`, `isPreconnected_of_fibres` |

*Changed against the plan:*

* S2: the petal is the image of a half plane Re w > R under w ↦ z₀ + v w^{−1/k}, not a sector. There f^N is w ↦ w + 1 + u(w), |u| ≤ 1/8, and Cauchy's inequality gives |(g^j)′(w₀)|² ≤ Re g^j(w₀) − R, so no asymptotic formula, no thinner
  sector and no injectivity of f^i on P are needed.
* S5 is proved for every n at once, without sectors in the plane. The input is that angles at different points of the cycle are not linked, also after a half turn. The shortest gaps of two orbits need not contain a common point c:
  if none of them contains the angles at the other point, each of the two arcs opposite to the long gaps would be shorter than the other one (`Portrait.length_lt`).
* S6: the root of unity of the new cycle does not depend on its point (`CycleRoot.iterate`). The old lemma `isPreconnected_of_openMap` of update 181 is now a case of the two general lemmas (point 6 of the order of work).

**The rest of this file is the plan as it was written before the work.**

Branch `lemma_t_misiurewicz`. Rules (builds, registration, report): the **Rules** section of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md).

**Goal.** Lemma T holds

* **(A)** at c = 1/4;
* **(B)** at every c₀ with a cycle of exact period n and multiplier λ₀, a primitive q-th root of unity with **q ≥ 2**. These are the roots of the satellite components; for n = 1 the roots e^{2πip/q} of the limbs of the main cardioid.

**Not in the goal: the primitive roots** (multiplier 1 at the exact period, n ≥ 2; the first one is −7/4). There the method fails, see the next section. All these parameters are countable and the theorem is classical, so this does not close Lemma T.

## Why the primitive roots are different

In update 181 one cycle and its root of unity σ(c) were enough, because the fibre σ = λ₀ was one point. At a parabolic parameter a second cycle comes out of the parabolic point, and it has a root of unity σ′(c) too. The proof needs

> **(K)** near c₀ there is no c ∈ M, c ≠ c₀, where both cycles are repelling and both roots of unity are the limit values at c₀.

* *Satellite roots:* (K) is true, by step S4.
* *Primitive roots:* **(K) is false.** At c = −7/4 + ε, ε = 10⁻³, 10⁻⁴, 10⁻⁵, both cycles of period 3 are repelling, with the multipliers ≈ 1 ± 14i√ε ([`parabolic_check.py`](parabolic_check.py)), and these real c are in M.
  So M is on the outer side of the cusp too, and that part must be cut by ray pairs that approximate the characteristic pair (Schleicher, Lemmas 5.1 and 5.2). This is another plan; see the end.
* *The inequality of Yoccoz alone does not prove (K).* With the holomorphic index it gives (K) if and only if (as far as this estimate goes) the résidu itératif of f^q at c₀ has real part < 1/log 2 = 1.4427. For the roots p/q of the main cardioid the
  numbers are 1 (q = 1), 1.375 (q = 2), 1.773 (q = 3), and they grow with q in the computed range q ≤ 24. So only 1/4 and −3/4 can be done by estimates, and for q ≥ 3 the angles of the rays are necessary.

## Part A: the cusp

λ(c) = `mult c` = 1 − √(1 − 4c), so Re λ ≤ 1 on ℂ. σ = `cardioidMap`, continuous on M (update 180/181).

**A1.** If c ∈ M, |λ| > 1, then σ(c) ≠ 1. Let w be the turn of a ray at α over m periods of f. If λe^{−w/m} = 1, then L = w/m is a logarithm of λ with |L|² ≤ (2 log 2/m) Re L, Re L > 0. This implies Re λ = Re e^L > 1 (`one_lt_re_exp_of_yoccoz` in
the probe), a contradiction.

**A2.** So 1/4 is the only point of σ⁻¹(1), and σ⁻¹(V) is small for a small V ∋ 1. It is connected by `isPreconnected_preimage_of_retraction`. This lemma was removed in update 181; take it back from `git show 32f8d0b2:Mlc/Research/CardioidRetraction.lean`.
(`isPreconnected_of_openMap` does not apply: λ has a branch point at 1/4.)

## Part B: satellite roots

Notation: z(c), λ(c), σ(c), W = {|λ| ≤ 1} as in [`hyperbolic_components.md`](hyperbolic_components.md); z₀ = z(c₀); N = nq, so (f^N)′(z₀) = 1. T = {c ∈ M near c₀ : |λ(c)| > 1, σ(c) = λ₀}.

**S1. The period of a ray.** *If σ(c) is a primitive q-th root of unity, every periodic ray at z(c) has the exact period N.* Let the period be nm and w the turn. Then q | m, as σ^m = 1. In the coordinate log φ (φ of Koenigs) the ray is a curve C with C(s − T) = C(s) − w,
extended to all s ∈ ℝ by this rule. Since (λe^{−w/m})^q = 1, f^N acts as the translation by (q/m)w. A curve invariant under the translation by w meets each translate by rw, r real (`exists_chord` in the probe). So the rays 2^N θ and θ meet, hence are equal, and nm | N.

**S2. One parabolic cycle, with q petals.** *At c₀: (i) f^N(x) − x has a zero of order exactly q + 1 at z₀; (ii) every fixed point of f^N with multiplier 1 is on the cycle of z₀.*
In a coordinate G = f^N is x + ax^{k+1} + …. For each of the k attracting directions v (a v^k < 0) a thin truncated sector P about v is mapped into itself, and orbits in P tend to z₀.

* *The orbit of c enters P.* Otherwise let x₀ ∈ P, u_j = G^j(x₀). Step by step there is a holomorphic h on P with f^{Nj} ∘ h = id, h(u_j) = x₀: each step is a square root of h_i − c, which has no zero, because h_i(x) = c gives f^i(c) = x ∈ P. The values of h are in K, so by Cauchy
  1/|(G^j)′(x₀)| ≤ R/dist(u_j, ∂P) ≤ C/|u_j|. But (G^j)′(x₀)/u_j → 0, since G′(u)/(G(u)/u) = 1 + k a u^k + … and a u_j^k ≈ −1/(kj): a contradiction.
* The orbit of c, once in P, is in the images of P under f, …, f^{N−1}. So all attracting directions on all parabolic cycles are one orbit of f; this gives (ii). At z₀ the orbit has at most N/n = q directions, so k ≤ q; and the set of directions is invariant under λ₀, so q | k.

**S3. The new cycle.** For c near c₀ the zeros of f^N(x) − x near z₀ are z(c) and q points y (S2 and Rouché), distinct for c ≠ c₀ (`finite_multiplier` with w = 1). The exact period of y is N: if f^{nq₁}(y) = y, q₁ < q, then y = z(c), as λ₀^{q₁} ≠ 1. So the q points are on one cycle, and its
multiplier μ(c) is well defined, holomorphic off c₀, continuous at c₀ with μ(c₀) = 1, so holomorphic; it is not constant, hence open.

**S4. (K).** *Near c₀ there is no c ∈ T with |μ(c)| > 1 and σ′(c) = 1*, σ′ the root of unity of the new cycle. Suppose c_k → c₀ are such parameters. By S1 (for z with q, for y with 1) the rays at z(c_k) and at y(c_k) are fixed by 2^N; there are finitely many such angles, so for a subsequence θ
lands at z(c_k) and φ at y(c_k) for all k.

* At c₀ the ray θ lands at a fixed point of f^N. If it is repelling, the landing is stable (`lands_eventually`) and z(c_k) does not tend to z₀. So it is parabolic, on the cycle of z₀ by S2. The same for φ.
* *By S5, φ ≡ 2^j θ mod 1.* So at c_k the ray φ lands at f^j(z(c_k)), which is not y(c_k). ∎

It is *not* claimed that θ lands at z₀ itself at c₀; the landing point may jump along the cycle, and the proof does not need it.

**S5. One orbit of rays.** *At c₀ the rays with 2^N θ ≡ θ that land on the cycle of z₀ are one orbit of the doubling* (Milnor, *Periodic orbits, external rays and the Mandelbrot set*, Lemma 2.7; here only q ≥ 2).
The rays at a point z_i cut the plane into sectors. A sector of width < 1/2 is mapped to a sector of twice the width; the critical sector (width > 1/2) is mapped to a sector that contains c. In an orbit of sectors the shortest one is not the double of another, so it contains c. Suppose there are two
orbits of rays, hence of sectors, with the shortest sectors S₁ at z_i, S₂ at z_j.

* i = j: S₁ and S₂ are disjoint or equal; they contain c, so they are equal.
* i ≠ j: both widths are < 1/2, so S₁, S₂ are nested, say S₁ ⊂ S₂. Then z_i ∈ S₂, and all sectors at z_i except the one with z_j are inside S₂. The second orbit has q ≥ 2 sectors at z_i, so one of them is inside S₂ and is shorter than S₂: a contradiction.

For **n = 1** only the first case occurs, and it is simpler: an orbit of sectors without the critical one would double its widths for ever, and there is one critical sector.

**S6. The neighbourhoods.** On M near c₀ let τ(c) = μ(c) on T where |μ| ≤ 1, τ = σ′(c) on T where |μ| > 1, and τ = 1 off T.

* T is open in M, and T ∪ {c₀} is closed near c₀, because σ is continuous and locally constant off W. So τ is continuous near c₀ (at c₀: |τ − μ| → 0 on T by the inequality), and the fibre {σ = λ₀, τ = 1} is {c₀} by S4 and the isolation of c₀ in {μ = 1}.
* N = {|σ − λ₀| < δ, |τ − 1| < δ} is open and small. *N is connected.* Let A ⊂ N be open and closed in N, not empty, c₀ ∉ A.
  * A ∩ W = ∅: as in H5, λ(A ∩ W) is open and closed in {|x| ≤ 1, |x − λ₀| < δ}, so it is empty or contains λ₀.
  * A ∩ {c ∈ T : |μ| ≤ 1} = ∅: the same with μ and 1. Here |μ(c)| ≤ 1 implies c ∈ M (`mem_mandelbrot_of_norm_le`).
  * Let a ∈ A be another point. If a ∉ T, the set {c ∈ A : σ(c) = σ(a)} is open and closed in M, as σ(a) ≠ λ₀. If a ∈ T, then τ(a) ≠ 1, and {c ∈ A ∩ T : τ(c) = τ(a)} is open and closed in M: its limit points are in T ∪ {c₀}, and τ(c₀) = 1. But M is connected.

Then `nonempty_parameterRealization_of_openBasis` gives Lemma T at c₀. ∎

## Feasibility (checked 2026-12-23)

1. *In Lean* ([`parabolic_probe.lean`](parabolic_probe.lean), standard axioms, no `sorry`): `one_lt_re_exp_of_yoccoz`, the only new estimate of part A; `exists_chord`, the topological part of S1.
2. *Numerics* ([`parabolic_check.py`](parabolic_check.py), floating point): the two facts of the section on primitive roots. The zero order q + 1 of S2 was confirmed for n = 1, q ≤ 24. S4 and S6 were not tested.
3. *In the repository* (names looked up): the turns, `CycleRoot`, `cycleMap`, `lands_eventually`, `finite_multiplier`, `mem_mandelbrot_of_norm_le`, `rouche_disc`, `crossing_paths`, `exists_log_of_isSimplyConnected`; for S5 with n = 1 `critical_sector_half_circle` and
   `doubling_rotates_ranks`. *Not* in the repository: petals or any form of the theorem of Leau and Fatou, orbit portraits for n ≥ 2.
4. *Not checked:* the proof has no independent reader; S2–S6 are not in Lean.
5. *Sources.* Schleicher, *On fibers and local connectivity of Mandelbrot and Multibrot sets*, <https://arxiv.org/abs/math/9902155>, Sections 4 and 5, was read: Corollary 4.2 is part B with parameter rays and wakes, Lemma 5.2 is the primitive case. The steps S4 and S6 here are
   different, without wakes. Milnor, *Periodic orbits, external rays and the Mandelbrot set*,
   <https://arxiv.org/abs/math/9905169>: the statement of Lemma 2.7 was read ("if r > 1, then v = r …, and all of these rays belong to a single cyclic orbit"; r is our q). It is for finite sets of angles, so a purely combinatorial proof of S5 is
   possible too. The proof in S5 is not taken from there.

## Steps in Lean

| step | new file (proposed) | uses | size (guess) | risk |
|---|---|---|---|---|
| A1, A2 | `Mlc/Research/Cusp.lean` | the probe, `cardioidMap`, the removed lemma | 150 lines | low |
| S1 | `Mlc/Research/RayTurn.lean` | the probe, `exists_koenigs`, `RayTurn.eventually_log` | 150 lines | medium |
| S2, the sector P and its orbits | `Mlc/Foundations/FDynPetal.lean` | — | 300 lines | **high** (estimates in the coordinate v·t) |
| S2, the orbit of c | the same file | `exists_log_of_isSimplyConnected`, Cauchy | 200 lines | medium |
| S3 | `Mlc/Foundations/FDynSatellite.lean` | `rouche_disc`, `exists_cycle_continuation` | 250 lines | medium |
| S5, n = 1 | `Mlc/Foundations/FDynOneOrbit.lean` | `RayData`, `critical_sector_half_circle` | 150 lines | medium |
| S5, any n | the same file | `sideSet` and its lemmas | 350 lines | **high** |
| S4, S6 | `Mlc/Research/SatelliteRoot.lean` | all of the above, `IndifferentCycle.lean` as a model | 350 lines | medium |

Main statements (names proposed):

```lean
theorem nonempty_parameterRealization_quarter (b : ReturnBudget) : Nonempty (ParameterRealization MandelbrotSet (1 / 4) b)

theorem CycleRoot.period_eq (hx : IsPrimitiveRoot x q) … : (2 : ℝ) ^ (n * q) * θ = θ + j      -- S1

theorem nonempty_parameterRealization_of_satellite (hz : (fc c)^[n] z = z) (hmin : Function.minimalPeriod (fc c) z = n) (hq : 2 ≤ q)
    (hroot : IsPrimitiveRoot (deriv ((fc c)^[n]) z) q) (b : ReturnBudget) : Nonempty (ParameterRealization MandelbrotSet c b)
```

## Order of work and stop rules

1. **Part A**, and registration as update 182: question Q41 (the parabolic parameters), status `subclass`, the parameter 1/4.
2. S1, then S2. S2 is the part with new analysis, and all of S3–S6 needs it. State it for any c and any parabolic cycle; it is of interest by itself (a parabolic cycle attracts the critical orbit).
3. S3, S5 for n = 1, S4, S6. In S4 and S6 keep S5 as a hypothesis on (c₀, z₀, q), so that they are written once for all n. Registration as update 183: the roots p/q, q ≥ 2, of the limbs of the main cardioid.
4. S5 for any n; registration as update 184: all satellite roots.
5. Stop rule: if the sector P of S2 is not in Lean after one session, commit S1 and S3–S6 with (i) and (ii) of S2 as hypotheses. For a single root, for example −3/4, they are a computation with polynomials (`parabolic_four_cases`, `HalfRootRays.lean`), and give an unconditional
   theorem there. If S5 for n ≥ 2 is not done, stop after update 183. Do not add an axiom.
6. At the end one more pass: is `isPreconnected_of_openMap` a case of the lemma of S6 (T = ∅)? If so, keep only the general one.

**Fallback for S2.** (i) and (ii) follow also from "two attracting cycles are impossible" by a perturbation into {|λ| < 1}: there all other cycles near a parabolic one are repelling, and the index sum is bounded. It avoids petals, but needs a residue formula and a Schwarz lemma for a strip.

## Points to check while writing

* A1: `CycleRoot` has x = λe^{−w/m}, so x = 1 gives e^{w/m} = λ without a choice of the logarithm. Re L > 0 from |e^L| > 1.
* A2: every fibre of σ over V has exactly one point in the closed main cardioid; this is a hypothesis of the lemma, and it holds as `mult` is injective there.
* S1: the two points of `exists_chord` can be outside the range of the coordinate φ; shift both by the same number of periods.
* S2: the sector P must be convex or at least simply connected, and small enough that f^i, i < N, is injective on it. The orbit of x₀ must stay in a thinner sector, for dist(u_j, ∂P) ≥ c|u_j|.
* S2: "the orbit of c enters P" is needed for *every* attracting direction at *every* point of the cycle; two sectors of different directions are disjoint.
* S3: z(c) has multiplier λ^q for f^N, and this is ≠ 1 for c ≠ c₀ near c₀.
* S4: `lands_eventually` is for c near c₀ in M with the repelling landing point at c₀; use it for f^N and the continuation of that point.
* S4: the rays at z(c₀) are not proved to exist by S4, and this is not needed: θ comes from c_k.
* S5: c is in an open sector, not on a ray or at z_i: c ∈ K, and c = z_i would make 0 preperiodic, against S2 (the orbit of c is in the open sectors P).
* S6: μ is a function of the cycle, but σ′ is defined by one point y. Either prove that `CycleRoot` is the same for y and f(y), or choose a continuous branch y(c) near each c ≠ c₀.
* S6: a point c can have |λ| ≤ 1 and |μ| ≤ 1 a priori. It is in W, not in T, and nothing more is needed.

## What this does not give

* **The primitive roots.** On the side of the component the maps σ, σ′ can be used as here. On the outer side one needs ray pairs (θ_k, θ′_k) that tend to the characteristic pair, and the proof that they shrink to c₀. For Misiurewicz parameters this is done by cells at repelling points
  (`OneCell.lean`, `GoodParameters.lean`); at a parabolic point the inverse branch is not a contraction, and S2 would be the first tool. Schleicher uses the hyperbolic metric of the complement of the postcritical set. First case: −7/4, or a study of the pairs at −7/4 by hand.
* That the parameters of (B) are the roots of satellite components, that T ∪ {c₀} is the limb, or that σ is the rotation number.
* With this plan and the primitive roots Lemma T would hold at every parameter with an indifferent cycle and at every Misiurewicz parameter. The other finitely renormalizable parameters need the parameter puzzle, and the infinitely renormalizable ones are the open part of the conjecture.
