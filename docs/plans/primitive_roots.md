# Plan: Lemma T at the primitive roots, first at c = −7/4

**Status: done (update 196). Lemma T holds at every primitive root (`nonempty_parameterRealization_of_primitive`), and so at every parameter with an indifferent cycle (`nonempty_parameterRealization_of_indifferent_cycle`, `Mlc/Research/CycleSeparation.lean`); question Q41 is answered.** History: part (A) is done. (L) in update 185 (`Mlc/Research/StripBranch.lean`), P1 and P2b in update 186 (`Mlc/Research/WakePullback.lean` for any n, `Mlc/Research/AirplanePairs.lean`), P3 and P4 in update 187 (`Mlc/Research/OuterFibre.lean`), **P5 and P6 in update 188** (`Mlc/Research/InnerCycle.lean`, `Mlc/Research/Airplane.lean`). Part (B): the place of w(c) in update 189 (`Mlc/Research/PrimitiveCycle.lean`); **the theorem for any n and infinitely many real primitive roots in update 190** (`Mlc/Research/PrimitiveNhd.lean`, `Mlc/Research/RealPrimitive.lean`); **the common landing point at c₀ and infinitely many roots that are not real in update 191** (`Mlc/Research/ComplexPrimitive.lean`). **Lemma T from angles alone, for any winding, in update 194** (`Mlc/Research/OddNest.lean`). **From a separated cycle with a ray at it, in update 195** (`Mlc/Research/SeparatedCycle.lean`). **Every primitive root in update 196**; the proof is in [`primitive_roots_proof.md`](primitive_roots_proof.md). Branch `lemma_t_misiurewicz`. Rules (builds, registration, report): the **Rules** section of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md).
The plan before it is [`parabolic_parameters.md`](parabolic_parameters.md) (the cusp and the satellite roots, done).

**Goal.**

* **(A)** Lemma T at c₀ = −7/4, the root of the only primitive component of period 3. **Done** (`nonempty_parameterRealization_neg_seven_quarters`, standard axioms).
* **(B)** The same for every parabolic c₀ with multiplier 1 over the exact period n ≥ 2 that has a finite set of data on angles (section "Part B").

**Not in the goal at first, but done in update 196:** every primitive root has these data. The local connectivity of M at these parameters is classical (Schleicher).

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

**P1. The parameter rays: done** (`airplane_rays`, `exists_airplane_nest`). θ and θ′ land at −7/4; the pairs θ_k, θ′_k (`airA`, `airB`) land together at x_k, and W ⊂ W_{k+1} ⊂ W_k, −7/4 ∈ W_k. The result is the structure `WakeNest`:
the landing, x_{k+1} ≠ x_k, the nested wakes, and for every c ∈ M ∩ W_k: c is inside the pair k (`side`), `SideData` (`data`), and the chain from the pair k + 1 to the pair k lands together (`chain`). Also `WakeNest.root_not_mem_closure`: x_k ∉ cl W_{k+1}.

* The step k → k + 1 is general: `PairPull.exists_wakeNest`, for any n, with m′ = m + 1 in 2ⁿa_{k+1} = a_k + m, 2ⁿb_{k+1} = b_k + m′. The rest of the data (`PairPull`) are finitely many conditions on the angles of the pairs 0 and 1.

**P2. (L): done.** For c ∈ M ∩ ⋂W_k the rays θ, θ′ land together if they land at repelling points (`exists_airplane_nest`, last part; for any n `WakeNest.periodic_land_together`).

* *Changed against the plan:* **there is no exceptional set E.** If an image of z_k were c, the ray of an angle φ = 2^jθ_k or 2^jθ′_k would land at c, and c falls on a repelling cycle, so the parameter ray φ would land at c (`lands_of_dynRay`). But φ ∉ (θ_k, θ′_k), so c ∉ W_k.
  This is `chain_of_wake_of_off`; its condition on the angles is `OffSector`.

**P3: done** (`sideIn_of_lands_together`, for any n). *If θ, θ′ land together at a repelling point w, c is inside the pair.* Otherwise the rays θ/2, θ′/2 land together at a point v (`exists_land_together_of_double`), and their opposite rays at −v.
As m′ = m + 1, the point f^{n−1}(w) is the landing point of one ray of each pair, so it is v = −v = 0; but 0 is not on a repelling cycle.

**P4. The outer part is one point: done** (`WakeNest.outer_fibre` for any n, `airplane_outer_fibre` for −7/4): I := ⋂_k (M ∩ cl W_k) ∖ W = {c₀}. For P6: `WakeNest.outer_shrink`, for every ε some (M ∩ cl W_k) ∖ W is in the ball B(c₀, ε).

* *Changed against the plan:* W_0 is not necessary, so x_0 is not in the frontier. Let A₀ be the set of c ∈ M ∖ cl W, c ∉ F, where θ, θ′ land together (`not_lands_together_off_wake`). **A₀ is open in ℂ**: near such c, a point c′ ∉ M would be on a parameter ray with an angle in (θ, θ′) (`sideOn_eventually_of_mem`), and these rays are in W.
  The boundary of A₀ is finite: it is contained in {c₀} and the finite set F of the parabolic parameters of period 3 (`finite_parabolic`). A non-empty bounded open set in ℂ has an infinite boundary, so A₀ = ∅.
* By P2 and P3, I ⊂ {c₀} ∪ F, so I is finite (x_k ∉ I by `WakeNest.root_not_mem_closure`). I is a decreasing intersection of continua (`isPreconnected_diff_of_frontier`), so it is connected, hence one point.
* *Do not use* `not_side_of_not_mem_wake` here: its hypothesis `SideData` already contains that the rays land together.

**P5. The inner part: done** (`airplane_inner_nhd`, `Mlc/Research/InnerCycle.lean`). Q := M ∩ cl W, and Q ∖ {c₀} = M ∩ W is open in M. For c ∈ M ∩ W near c₀:

* θ, θ′ land together at w(c) (`exists_innerPt`), and w(c) has the exact period 3. *Changed against the plan:* the six rays are not used for this. A fixed point is the landing point of the ray 0 or of the rays 1/3, 2/3, and a ray of period 3 cannot land there too, by the root of unity of the rays (`ThirdsAt.not_sevenths_fixed`).
* *Changed against the plan:* **no Rouché, no point z₀, no branch point.** There are only two cycles of period 3, one for each root s of s² + s + c + 2 = 0, where s is the sum of the points (`Mlc/Research/PeriodThree.lean`). The other cycle is the one with the other sum (`OtherPt`), and its multiplier is 8(1 + c + cs).
* (K′): the other cycle is not repelling with the root of unity 1 (`InnerPt.not_cycleRoot_one`).
* τ (`innerMap`) is defined on M, with τ = 1 off W, and it is continuous. Its set {|τ − 1| < δ} in Q is connected by `isPreconnected_of_localOpen`: the open map ρ is used only near each point ≠ c₀, and Q itself need not be connected. So the parameter s with c = c₀ + s² was not necessary.

**P6. The neighbourhood: done** (`airplane_nhd`, `Mlc/Research/Airplane.lean`). N = ((M ∩ cl W_k) ∖ W) ∪ N′ is connected (both contain c₀), and small by P4. It is a neighbourhood in M of each of its points except x_k. The x_k are good parameters (`airplane_root_good`), so `exists_open_connected_of_class` with the class {c₀} ∪ {good} applies. ∎

## Part B: other primitive roots

Data at c₀, of the exact period n:

1. angles θ < θ′ of period n whose parameter rays land at c₀. *Changed (update 190):* this follows from 3 (`PullBase.limitRays_land_together`);
2. the dynamical rays θ, θ′ land at the same point of the parabolic cycle of c₀. *Changed (update 191):* this follows from 3 (`PullBase.exists_primRoot`).
   *Changed (update 189):* the old point 2, that all rays of period n at the parabolic cycle are in the orbits of θ and θ′, is now the theorem `parabolic_rays`;
3. a pair θ_0 < θ < θ′ < θ′_0 that lands together at a Misiurewicz parameter, such that the pull-backs along the orbit of θ, θ′ give pairs θ_k ↗ θ, θ′_k ↘ θ′, and the angles of the steps 1, …, n − 1 are outside [θ_0, θ′_0].

* P2–P4, P6 use only 1 and 3.
* **The place of w(c): done** (`eventually_near_cycle`, for any n). If θ, θ′ land together at w(c), c ∈ M near c₀, then w(c) is near the parabolic cycle. Proof: otherwise w(c_k) → p off this cycle. The multiplier of p has modulus > 1: θ has the exact period n, so by the Yoccoz
  inequality the multiplier of w(c) is near 1 if its modulus is near 1, and there is one parabolic cycle. A periodic ray φ lands at p and is stable, so θ, θ′, φ land together; φ has the period n too (`period_of_lands`). By `three_rays` φ is in the orbit of θ or equal to θ′, and this is false at c₀.
* **Milnor's Lemma 2.7: done** (`GapPortrait.two_orbits`, `RayPortrait.two_angles`, `Mlc/Foundations/FDynThreeOrbits.lean`). Take the shortest gaps S₁, S₂, S₃ of three orbits, the images of the long gaps at v₁, v₂, v₃, and let the short arc at v₁ be the longest. Then S₂ and S₃ contain the angles at f(v₁),
  so the gaps there that start at the orbits 2 and 3 contain the complements of S₂, S₃ and are longer than 1/2. So they are equal.
* **(K′) for any n: done** (`eventually_not_cycleRoot_one`).
* **The two points near z₀: done** (`exists_two_fixed`): `exists_disc_count` (taken out of `exists_newPt`) with q = 1. The other point y(c) is `OtherFix`; it is unique, so no orbit argument is necessary.
* **P5 for any n: done** (`PrimRoot.inner_nhd`). **P6 for any n: done** (`PrimRoot.nonempty_parameterRealization`), with the data `PullBase` (pair 0), `PairPull` (angles), `PullLimit` (θ, θ′), `PrimRoot` (c₀).
* **The parameter rays θ, θ′ land together: done** (`PullBase.limitRays_land_together`). Let them land at y ≠ y′. Then ℂ without the two rays, y, y′ and the finite set F of parabolic parameters is connected (`isPreconnected_diff_two_paraRays`). It is the union of two disjoint open sets: the c ∈ M where
  the dynamical rays θ, θ′ land together, with the sector (θ, θ′) of ℂ ∖ M; and the rest. The second one is open: a limit c ∈ M of points of the sector is in all W_k, and there the rays land together by (L).
* **The exact period: done** (`minimalPeriod_of_two_rays`). If θ has the exact period n and θ′ is not in its orbit, the common landing point has the exact period n. Otherwise no ray at the cycle is fixed by the first return (`RayPortrait.fixed_of_fixed`), so all rays are one orbit.
* **The family: done** (`nonempty_parameterRealization_real_primitive`). The pull-backs of the *one* pair (5/12, 7/12) by n doublings converge to θ_n = (2ⁿ⁻¹ − 1)/(2ⁿ − 1), 1 − θ_n, for every n ≥ 3. So the "second example" (period 4: 7/15, 8/15) needed no new pair.
* Points 1 and 3 for *every* primitive root need the theorem that characteristic pairs are limits of Misiurewicz pairs (Schleicher, Lemma 5.1). A proof on paper is in [`primitive_roots_proof.md`](primitive_roots_proof.md).

### The common landing point at c₀: done (update 191)

`PullBase.exists_primRoot` has no hypothesis on the landing points any more: c₀ is in all W_k (`WakeNest.mem_wake`), and (L) holds at c₀ (`PullBase.land_together`).

* *Changed against the plan:* **no petals.** (L) used that w, w′ are repelling only for gᵐ(x) → w at points x near the ray θ. This is true for every landing ray (`tendsto_extRay_scaled`, `Mlc/Foundations/FDynRayLimit.lean`):
  F_j(ζ) = ψ(exp(τ_j ζ + 2πiθ)) is locally bounded on Re ζ > 0 and tends to w at the real points, so F_j → w by Montel and the identity theorem. `hrep` is now removed from (L), `periodic_land_together` and all lemmas after it.
* **From angles to Lemma T:** `PullBase.nonempty_parameterRealization` needs `PullBase`, `PairPull`, `PullLimit`, the exact period of θ, and that θ′ is not in the orbit of θ.
* **Roots that are not real: done** (`Mlc/Research/ComplexPrimitive.lean`). The pair (11/56, 15/56) at the branch point x₁ is a `PullBase` with r = q = 3 (`x1_pullBase`). For n ≥ 4 it gives the angles (2ⁿ⁻² − 1)/(2ⁿ − 1), 2ⁿ⁻²/(2ⁿ − 1);
  n = 4 is 1/5, 4/15.

### Every primitive root: done (updates 192–196)

The proof is in [`primitive_roots_proof.md`](primitive_roots_proof.md) (2026-12-24). It has no independent reader. In Lean: characteristic pairs (`Mlc/Research/CharacteristicPair.lean`; Lemma 1 was wrong on paper and is corrected) and "a parabolic landing point gives a parameter ray" (`Mlc/Foundations/FDynRayParam.lean`). Result of the session on paper:

* **Step 3 (`PullBase` over the wake) has a proof without an induction over the wakes.** The set of the parameters where a pair of rays lands together with c inside is clopen off finitely many points; outside M this is `landing_eq_of_itineraries`. So a pair of f_{c₀} alone gives the data over its whole wake (Lemma 4).
* **Step 1 is a consequence of step 2**: two periodic rays appear as the limits of the pull-backs.
* **Step 2** is a statement on f_{c₀} only: rational pairs separate the Fatou components of the parabolic cycle (section 4). It is the hardest part.
* **Done (update 193):** Lemma 4 (`Mlc/Research/PairTransfer.lean`) and the pull-backs for any winding (`Mlc/Research/OddPull.lean`).
* **Done (update 194):** Lemma T from angles alone, for any winding (`OddPull.nonempty_parameterRealization_of_angles`, `Mlc/Research/OddNest.lean`); the first example with the winding 5 is 13/31, 18/31.
* **Done (update 195):** the outer pair from the map f_{c₀} alone (`nonempty_parameterRealization_of_separated`, `Mlc/Research/SeparatedCycle.lean`), under two hypotheses: (S) repelling pairs separate the points of the parabolic cycle,
  (R) a ray fixed by n doublings lands at it.
* **Done (update 196):** (S) and (R) for every primitive root; see "(R) and (S)" in section 4 of the proof.
* **Correction:** `PairPull` and `PullLimit` are too narrow. The condition m′ = m + 1 is false for many primitive roots, for example 13/31, 18/31. The general case needs any m′ > m.
* Schleicher's Lemma 5.1 is proved there with Hubbard trees; this proof does not use them.

## Feasibility (checked 2026-12-23)

1. *In Lean:* (L) and P1–P6, updates 185–188. Of part B: P1–P6 for any n, the parameter rays, the exact period, and the real family (updates 189, 190).
2. *Numerics* (floating point, [`primitive_check.py`](primitive_check.py)): the parameter rays θ_0, …, θ_5 end on the real axis within 10⁻⁷, at the distances 0.206, 0.052, 0.022, 0.012, 0.0075, 0.0052 from −7/4. For real c = −7/4 + 10⁻², + 10⁻³ the rays 3/7, 4/7 end at two conjugate
   repelling points, for c = −7/4 − 10⁻², − 10⁻³ at one. This agrees with (L) and P5. Non-real c were not tested.
3. *Exact:* the angles of P1 and the factorization in P5.
4. *Names looked up in the repository:* all names in code style above, except the proposed ones. The exact hypotheses of `exists_repelling_branch`, `isPreconnected_diff_of_frontier` and of the lemmas of `FDynSectorPullback.lean` were not compared with their use here.
5. *Not checked:* the proof has no independent reader. The argument (L) was not taken from a source, and no search for it in the literature was made. Schleicher's text was read for the last plan: <https://arxiv.org/abs/math/9902155>, Section 5.

## Steps in Lean

| step | new file (proposed) | uses | size (guess) | risk |
|---|---|---|---|---|
| P1 | `Mlc/Research/WakePullback.lean`, `Mlc/Research/AirplanePairs.lean` | `RayChain`, `TipWakes`, `CuspRays` | 440 + 230 lines | **done** |
| P2, `no_two_limits` and the inverse branch | `Mlc/Foundations/FDynTwoLimits.lean` | the probe | 135 lines | **done** |
| P2, (L) | `Mlc/Research/StripBranch.lean` | `isPreconnected_strip`, `exists_repelling_branch` | 520 lines | **done** |
| P2b, the data at c | with P1 | `chain_of_wake_of_off`, `ChainAngles.bij` | with P1 | **done** |
| P3, P4 | `Mlc/Research/OuterFibre.lean` | `FDynSideClopen`, `PlaneRegions` | 220 lines | **done** |
| P5, the cycles of period 3 | `Mlc/Research/PeriodThree.lean` | – | 137 lines | **done** |
| P5 | `Mlc/Research/InnerCycle.lean` | `CycleRoot`, `cycleMap`, `ray_period_of_pow_eq_one` | 521 lines | **done** |
| P6 | `Mlc/Research/Airplane.lean` | all of the above, `OpenBasis` | 111 lines | **done** |

Main statement:

```lean
theorem nonempty_parameterRealization_neg_seven_quarters (b : ReturnBudget) : Nonempty (ParameterRealization MandelbrotSet (-7 / 4) b)
```

## Order of work and stop rules

1. *Done (update 185).* **P2 first**, as a statement on one c ∈ M with the pairs as hypotheses, for any n and any angles. It is the new idea; if it is wrong, the plan is wrong. *Stop rule:* if the branch g is not in Lean after one session, or a gap in (L) is found, stop and write down where.
2. *Done.* P1, P2b (update 186), P3, P4 (update 187). Registration: the outer fibre at −7/4 is one point (this is of interest by itself).
3. *Done (update 188).* P5, P6. Registration: Lemma T at −7/4; the subclass of Q41 has this parameter.
4. *Done (update 190).* P1–P6 with the data of part B as structures; −7/4 is the case n = 3 of the family.
5. *Done (update 189): part B is possible;* Milnor's lemma, the place of w(c), (K′). *Done (update 190):* the inner neighbourhood and P6 for any n, and infinitely many examples. *Done (update 191):* the common landing point at c₀, and infinitely many roots that are not real. *Done (update 196):* every primitive root.
