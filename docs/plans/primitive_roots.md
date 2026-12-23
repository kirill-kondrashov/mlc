# Plan: Lemma T at the primitive roots, first at c = −7/4

**Status: (L) is done in update 185** (`PairNest.limits_land_together` in `Mlc/Research/StripBranch.lean`), for one c ∈ M, any n and any angles, with the pairs of rays as hypotheses. P1, the data for (L) at c near −7/4 (P2b), P3–P6 are open. Question Q41, the part that is left. Branch `lemma_t_misiurewicz`. Rules (builds, registration, report): the **Rules** section of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md).
The plan before it is [`parabolic_parameters.md`](parabolic_parameters.md) (the cusp and the satellite roots, done).

**Goal.**

* **(A)** Lemma T at c₀ = −7/4, the root of the only primitive component of period 3.
* **(B)** The same for every parabolic c₀ with multiplier 1 over the exact period n ≥ 2 that has a finite set of data on angles (section "Part B").

**Not in the goal:** that every primitive root has these data. With (A) and (B) alone, "Lemma T at every parameter with an indifferent cycle" is not proved. The local connectivity of M at these parameters is classical (Schleicher).

## The idea

θ = 3/7, θ′ = 4/7 are the angles of the parameter rays at c₀, and **W** = `wake θ θ′ c₀`. M near c₀ has two parts that meet only at c₀:

* **Outer part**, M ∖ W. It is cut by the pairs θ_k = 3/7 − 1/(84·8^k), θ′_k = 1 − θ_k, k ≥ 0. The pair 0 is (5/12, 7/12), and 8θ_{k+1} ≡ θ_k. The parameter rays land together at x_k, with the wakes W_k ⊃ W. Claim: the sets (M ∩ cl W_k) ∖ W shrink to c₀.
* **Inner part**, M ∩ cl W. There the rays θ, θ′ land together at a point w(c) of one of the two cycles near the parabolic one. For the other cycle, use the map τ (its multiplier, or the root of unity of its rays), as in update 184.

This avoids the obstruction (K) of the last plan: on the outer part, where both cycles are repelling with the limit roots of unity, no root of unity is used.

**The new tool for the outer part** replaces the hyperbolic metric of Schleicher's Lemma 5.2:

> **(L)** Let c ∈ M be inside the pairs k for all k, and let θ, θ′ land at repelling points w, w′ of f³. Then w = w′.

*Proof.* Let P_k be the side of the dynamical pair k that contains c, and A = ⋃_k (P_0 ∖ cl P_k), an increasing union of connected strips. f³ has an inverse branch g : A → A that maps the pair k to the pair k + 1. The iterates g^m are locally bounded, as the
potential is divided by 8. Points of A close to the ray θ (at a fixed potential) tend to w under g^m, and points close to θ′ tend to w′. Both w and w′ are in all P_k, so they are not in A. A limit h of a subsequence (Montel) has h(x) = w ∉ A, so h ≡ w by Hurwitz, and w′ = w. ∎

(L) is in Lean, with standard axioms: `PairNest.limits_land_together`. *Changed against the plan:* the branch g is not glued from branches on the strips, and neither `ChainAngles.bij` nor a bound for the lengths of the pairs is used.
`exists_inverse_branch` (`Mlc/Foundations/FDynTwoLimits.lean`) gives g on all of A as a chain of n square roots. The winding numbers vanish because f^j is open and the points outside a strip are in connected unbounded sets
(`windingNumber_eq_zero_of_image`, `compl_sideSet`). g(A) ⊂ A as g(A) does not meet the pair 1. At the ray θ′ the branch is the expected one, because g is continuous at z_1 and g(z_1) = z_2.

The hypotheses of (L), which P2b must supply: the structure `PairNest` (angles, landing of the pairs k at z_k, z_{k+1} ≠ z_0) and f^j(c) ∉ A for 0 ≤ j < n. For j = 0 this follows from c ∈ P_k for all k.

## Steps for −7/4

**P1. The parameter rays.** *θ and θ′ land at −7/4; the pairs θ_k, θ′_k land together at x_k, and W ⊂ W_{k+1} ⊂ W_k.*

* `rayAccum_period_three_cases` gives 1/4, −7/4 or a root of 16c² + 4c + 7. The landing point is in cl W_0. The two complex roots are landing points of 1/7, 2/7 and, by conjugation, of 5/7, 6/7 (`sevenths_land_together`), so they are not in W_0. For 1/4 use the ray 0. Then θ′ by `paraRay_one_sub_tendsto`.
* The pair 0 is `exists_tipWake_two`. The step k → k + 1 is `paraRays_land_of_chain` with N = 2: the last pair of the chain is (4θ_{k+1}, 4θ′_{k+1}), of length > 1/2, and its double is the pair k. So `ChainTop` needs that the preimages of a pair that contains c land together
  (`FDynSectorPullback.lean`). The positions of the angles are checked in [`primitive_check.py`](primitive_check.py) for k = 0; for all k they follow by monotonicity.

**P2. (L).** For c ∈ M ∩ ⋂W_k the pairs k land together with c inside, except if c falls on the cycle of 1/3, 2/3 (`chain_of_wake`; its exceptional set `tailP` depends on k, so this is a *countable* set E).

* (L) itself is done, see above.
* **P2b (open): `PairNest` for these c, with n = 3.** The landing of the pairs is `chain_of_wake`; z_{k+1} ≠ z_0, as z_0 falls on the cycle of 1/3, 2/3 and is not periodic. f(c), f²(c) ∉ P_0 ⊃ A: f^j maps P_1 onto the side of the pair (2^j θ_1, 2^j θ′_1), j = 1, 2 (`ChainAngles.bij`), and the angles of this pair are outside (θ_0, θ′_0).

**P3. If θ, θ′ land together at a repelling point, c is inside the pair.** The pair (4θ, 4θ′) = (5/7, 9/7) mod 1 has length 4/7 > 1/2. By the symmetry z ↦ −z the point 0 is between this pair and its image under −1. This region is mapped onto the side (θ, θ′).

**P4. The outer part is one point:** I := ⋂_k (M ∩ cl W_k) ∖ W = {c₀}.

* Let A₀ be the set of c ∈ M ∩ (W_0 ∖ cl W) where θ, θ′ land together at a repelling point and c is inside the pair. **A₀ is open in ℂ**: near such c, a point c′ ∉ M would be on a parameter ray with an angle in (θ, θ′) (`sideOn_eventually_of_mem`), and these rays are in W.
  The boundary of A₀ is finite: it is contained in {c₀, x_0} and the finite set F of the parabolic parameters of period 3 (`finite_parabolic`). A non-empty bounded open set in ℂ has an infinite boundary, so A₀ = ∅.
* By P2 and P3, I ⊂ {c₀} ∪ F ∪ E ∪ {x_k}, so I is countable. I is a decreasing intersection of continua (`isPreconnected_diff_of_frontier`), so it is connected, hence one point.
* *Do not use* `not_side_of_not_mem_wake` here: its hypothesis `SideData` already contains that the rays land together.

**P5. The inner part.** Q := M ∩ cl W is connected (`isPreconnected_mandelbrot_inter_closure_wake`), and Q ∖ {c₀} = M ∩ W is open in M. For c ∈ Q ∖ {c₀}:

* *θ, θ′ land together at w(c).* Off E by (L). At a point of E both are stable, so if they did not land together, M near this point would be in the countable set E; but M is connected.
* *w(c) has the exact period 3.* If it were fixed, all six rays j/7 would land there; the gap (6/7, 8/7) would be doubled to a gap (12/7, 16/7), which contains the ray 13/7.
* *For c near c₀ the points of period 3 are near the parabolic cycle*, two near each of its points. The only other fixed points of f_{c₀}³ are α and β, both repelling: (f³ − z)/(f − z) is the square of a cubic, see the check script. The number two is `parabolic_order` with q = 1 and Rouché, as in `exists_newPt`.
* So there is exactly one point y(c) near z₀ that is not on the cycle of w(c). It is locally holomorphic, and its multiplier ρ(c) is continuous at c₀ with ρ(c₀) = 1, and ρ ≠ 1 off c₀.
* **(K′)** *y(c) is not repelling with the root of unity 1.* Otherwise a ray of period 3 lands at y(c) (`CycleRoot.exists_ray`), and its angle is j/7. These six angles are the orbits of θ and of θ′, so y(c) is on the cycle of w(c). No study of c₀ is needed here.
* τ := ρ where |ρ| ≤ 1, and the root of unity of the rays at y(c) elsewhere, τ(c₀) = 1. Then N′ = {c ∈ Q : |τ − 1| < δ, |c − c₀| < ε} is connected for suitable δ. Two changes to update 184:
  `isPreconnected_of_fibres` for a closed connected set Q instead of M; `subset_of_openMap` with the open map only near each point ≠ c₀, because ρ is not a function of c on a full neighbourhood of c₀ (it is of the type 1 + a√(c − c₀)).

**P6. The neighbourhood.** N = ((M ∩ cl W_k) ∖ W) ∪ N′ is connected (both contain c₀), and small by P4. It is a neighbourhood in M of each of its points except x_k. The x_k are good parameters (`RayAtValue.goodParam`), so `exists_open_connected_of_class` with the class {c₀} ∪ {good} applies. ∎

## Part B: other primitive roots

Data at c₀, of the exact period n:

1. angles θ < θ′ of period n whose parameter rays land at c₀;
2. every angle of period dividing n that lands on the parabolic cycle at c₀ is in the orbit of θ or of θ′ (this replaces the list j/7 in (K′));
3. a pair θ_0 < θ < θ′ < θ′_0 that lands together at a Misiurewicz parameter, such that the pull-backs along the orbit of θ, θ′ give pairs θ_k ↗ θ, θ′_k ↘ θ′, and the angles of the steps 1, …, n − 1 are outside [θ_0, θ′_0].

* P2–P4, P6 use only 1 and 3. For P5 it is not clear yet how to show in general that w(c) is near the parabolic cycle; for −7/4 this used the list of the fixed points of f³. This is the main question of part B.
* Point 2 is Milnor's Lemma 2.7 for r = 1 (at most two rays at each point). A proof like the one of `Portrait.one_orbit` seems possible, with three orbits of gaps instead of two. *Not worked out in detail.*
* Points 1 and 3 for *every* primitive root need the theorem that characteristic pairs are limits of Misiurewicz pairs (Schleicher, Lemma 5.1). There is no plan for it here.
* First test after −7/4: the real primitive root of period 4 and its pair, where conjugation gives θ′ = 1 − θ.

## Feasibility (checked 2026-12-23)

1. *In Lean:* (L), since update 185. Nothing else of this plan is in Lean.
2. *Numerics* (floating point, [`primitive_check.py`](primitive_check.py)): the parameter rays θ_0, …, θ_5 end on the real axis within 10⁻⁷, at the distances 0.206, 0.052, 0.022, 0.012, 0.0075, 0.0052 from −7/4. For real c = −7/4 + 10⁻², + 10⁻³ the rays 3/7, 4/7 end at two conjugate
   repelling points, for c = −7/4 − 10⁻², − 10⁻³ at one. This agrees with (L) and P5. Non-real c were not tested.
3. *Exact:* the angles of P1 and the factorization in P5.
4. *Names looked up in the repository:* all names in code style above, except the proposed ones. The exact hypotheses of `exists_repelling_branch`, `isPreconnected_diff_of_frontier` and of the lemmas of `FDynSectorPullback.lean` were not compared with their use here.
5. *Not checked:* the proof has no independent reader. The argument (L) was not taken from a source, and no search for it in the literature was made. Schleicher's text was read for the last plan: <https://arxiv.org/abs/math/9902155>, Section 5.

## Steps in Lean

| step | new file (proposed) | uses | size (guess) | risk |
|---|---|---|---|---|
| P1 | `Mlc/Research/AirplanePairs.lean` | `RayChain`, `TipWakes`, `CuspRays` | 300 lines | medium |
| P2, `no_two_limits` and the inverse branch | `Mlc/Foundations/FDynTwoLimits.lean` | the probe | 135 lines | **done** |
| P2, (L) | `Mlc/Research/StripBranch.lean` | `isPreconnected_strip`, `exists_repelling_branch` | 520 lines | **done** |
| P2b, the data at c | with P1 | `chain_of_wake`, `ChainAngles.bij` | 150 lines | medium |
| P3, P4 | `Mlc/Research/OuterFibre.lean` | `FDynSideClopen`, `PlaneRegions` | 300 lines | medium |
| P5, connectedness for Q | `Mlc/Research/IndifferentCycle.lean` | the two lemmas of update 184 | 50 lines | low |
| P5 | `Mlc/Research/InnerCycle.lean` | `SatelliteCycle`, `SatelliteRoot` as models | 450 lines | **high** (y(c) and ρ at the branch point c₀) |
| P6 | `Mlc/Research/Airplane.lean` | all of the above, `OpenBasis` | 120 lines | low |

Main statement:

```lean
theorem nonempty_parameterRealization_neg_seven_quarters (b : ReturnBudget) : Nonempty (ParameterRealization MandelbrotSet (-7 / 4) b)
```

## Order of work and stop rules

1. *Done (update 185).* **P2 first**, as a statement on one c ∈ M with the pairs as hypotheses, for any n and any angles. It is the new idea; if it is wrong, the plan is wrong. *Stop rule:* if the branch g is not in Lean after one session, or a gap in (L) is found, stop and write down where.
2. P1, P2b, P3, P4. Registration: the outer fibre at −7/4 is one point (this is of interest by itself).
3. P5, P6. Registration: Lemma T at −7/4; the subclass of Q41 gets this parameter. *Stop rule:* if P5 fails at the branch point c₀, use the parameter c = c₀ + s² near c₀, where the two cycles are holomorphic in s; then N′ is the image of a set in the s-plane.
4. State P1–P6 with the data of part B as a structure, −7/4 as its first case. Do this only after step 3; but write P2–P4 for general n from the start.
5. Decide about part B after that: point 2 (Milnor's lemma), then the place of w(c), then a second example. Do not add an axiom.

## Points to check while writing

* P2: c is on none of the rays and is not a landing point z_k: that is the set E. w ≠ z_k, as z_k falls on the cycle of 1/3, 2/3, and w has the period 3 or 1.
* P2: P_0 ∖ cl P_k is connected, but the union must contain points near both rays θ and θ′ on their *outer* sides, at one potential. The angles between θ_k and θ are in it only for a potential > 0; this is enough.
* P2: g(A) ⊂ A: the image of the strip (0, k) is the strip (1, k + 1). The branches on the strips agree on the smaller ones, as they agree near the ray θ_1.
* P4: `finite_parabolic` for f³ contains c₀ itself; the boundary points of A₀ on the parameter rays of the graphs are not in M, and A₀ ⊂ M with M closed.
* P4: x_k ∉ I, as x_k ∉ cl W_{k+1}.
* P5: z₀ is the point of the parabolic cycle that is chosen for y(c); w(c) itself may be near another point of the cycle, so compare *cycles*, not points.
* P5: ρ ≠ 1 near c₀ by `finite_parabolic`; also the two points near z₀ are different for c ≠ c₀.
* P6: c₀ must be in the interior of N relative to M: a point of M near c₀ is outside W, and then in W_k, or in W, and then in N′ by the continuity of τ.
