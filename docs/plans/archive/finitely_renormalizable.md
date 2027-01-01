# Plan: Lemma T at parameters that are finitely many times renormalizable

**Status: done in update 206 (2026-12-25); chosen by the owner on 2026-12-24. The theorem (B) is in Lean (update 204, `nonempty_parameterRealization_of_rays` in `Mlc/Research/RaySystemTheorem.lean`), and so is a first renormalizable example (R7, update 205, `Mlc/Research/RealThreeCycle.lean`). So are uncountably many renormalizable examples with an infinite critical orbit (R8, update 206, `Mlc/Research/RealThreeOrbit.lean`). Not proved: that every finitely renormalizable c has good rays (section 3). The proof has no human reader; a second reading by an AI agent is in [`yoccoz_reading.md`](yoccoz_reading.md).** This is part (B) of [`yoccoz_theorem.md`](yoccoz_theorem.md). The theorem is classical (Yoccoz; Hubbard). Rules (builds, registration, report): the **Rules** section of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md).

## 1. The idea: no straightening, another puzzle

The usual proof straightens the last renormalization and moves the result to the parameter plane by the tuning map. Both tools are missing here. *Corrected 2026-12-25:* Hubbard (1993, sections 11 and 14.3) sketches a proof that also keeps f and changes the graph. **Proposal: keep f, and change the graph.** In update 199 the graph Γ is the star of the rays at the fixed point α.
Its proof uses that α is fixed in few places. So let Γ be the union of the rays at **finitely many repelling cycles**, with at least two rays at every point. If c is renormalizable, take for example the cycle of the α-fixed point of the last renormalization.

**Theorem (B), the goal.** Let c ∈ M, and let Γ be such a graph. In the puzzle of Γ let

1. 0 be in all the domains;
2. no z_j = f^j(0), j ≥ 1, be in all the pieces P_n(0);
3. infinitely many critical rings P_n(0) ∖ P_{n+1}(0) be genuine annuli.

Then Lemma T holds at c.

This has the same form as (A). **That every finitely renormalizable c (all cycles repelling, the critical orbit not on Γ) has such a Γ is a separate statement, and it is not proved, also not on paper.** See section 3.

## 2. What changes in the proof of update 199

* **The rays (`YoccozStar`):** the index of a ray is in a finite set I with a map σ; the points A_i are not fixed. One step of f need not expand at A_i; with the weights w(x) = Σ_{j<p} 1/|(f^j)′(x)| every step expands. **Done: `RaySystem.stable`.**
* **The pattern:** which A_i are equal must not change with the parameter. Different points stay different by stability. Equal points stay equal, because near a repelling point f^p has one fixed point. **Done: `RaySystem.stable_pattern`.**
* **The wake (`YoccozStarOut`, `YoccozStarWake`):** every cycle of Γ has a wake that contains c. The domain 𝒲 of the parameters is a component of their intersection. Outside M the branch of the inverse of f depends on i. **Done: `exists_domain_of_raySystem`.**
* **The pieces of depth 0 (`YoccozDepth`, `YoccozJoint`):** Γ is not connected. Two points are in one piece exactly when no single star separates them. So a piece is given by several intervals of angles, not by one sector. **Done: `RaySystem.mem_piece_iff`.**
* **The count and the energy (`YoccozCount`, `YoccozEnergy`):** they use only the pieces and the angles. No change of the idea.
* **"Inner stays inner" (`YoccozInner`):** `Star.touch_unique` needs that Γ is connected. Replace Γ by one star S and −Γ by f^{−1}(Γ) ∖ S: in one component of ℂ ∖ S at most one piece of depth 1 touches S. The proof is the same.
* **The sum (`YoccozSum`):** it is for every `PuzzleBase`, nothing changes.
* **The end (`YoccozCut`, `YoccozMean`, `YoccozPoint`, `YoccozTheorem`):** 𝒲 has finitely many roots, not one (section 3a); on the frontier of a parameter piece the critical orbit falls on a repelling cycle, so the parameter is good.

## 3. The doubt: condition 3

For one cycle condition 3 is not automatic. A point z behind −α_p (α_p the fixed point of the last renormalization) can have a piece of depth 1 that touches the rays at **another** point of the cycle. Then the ring degenerates, although the renormalized map is not renormalizable. Remedies: other cycles, or several cycles; or a graph with preperiodic rays, which (B) does not allow yet. **On paper since 2026-12-25:** [`preperiodic_rays.md`](preperiodic_rays.md) has the theorem for such graphs and a graph for every finitely renormalizable c.

**Numerical test** ([`renormalizable_gap_check.py`](renormalizable_gap_check.py); floating point, real c only; it proves nothing). For random c in the period-3 window (primitive) and in the period-2 copy (satellite), 12 of each, all unions of one or two short real cycles were tried:

* 20 of 24 parameters have a good union, and 18 of them have a good single cycle;
* the other 4 are renormalizable again, with the total periods 6, 6, 12, 18 (the last one with a cycle that attracts, or nearly), and the list had only cycles of period ≤ 10. They were not tried with longer cycles.

So the hypotheses of (B) seem to hold widely, also in the satellite case. A tableau for the renormalized map f^p on a thickened piece is the alternative, if (B) turns out to be too weak.

**This doubt is not touched by R2 and R3**: they prove that the puzzle exists and moves with the parameter, not that condition 3 holds.

## 3a. What R2 and R3 changed against the sketch (update 202)

* **Depth 0.** `RaySystem.mem_piece_iff`: two rays off the graph are in one piece exactly when no `Cut` by two rays with A_i = A_j. The stars are added one after the other; each one is taken together with the level curve {G = ρ},
  so that the intersection in Janiszewski's theorem is this curve, which is connected. `RaySystem.mem_piece_congr`: so the pieces depend only on the angles and the pattern. This is the statement that replaces `sector_dichotomy` in R4.
* **No smallest wake.** Nested wakes are not needed. 𝒲 is a component of the intersection of the wakes, one for every ray (`exists_domain_of_raySystem`). So 𝒲 has **finitely many roots** Y, not one: M ∩ cl 𝒲 ⊆ 𝒲 ∪ Y. In R6 the cut-off
  near the root must be made for every point of Y (a finite product); c₀ ∉ Y, because c₀ ∈ 𝒲 and 𝒲 is open and in the wakes.
* **A gap in the old tools, closed:** `exists_charPair` says only that the images of the two ends are off the sector. At a primitive cycle the angles at hand can be other orbits. `exists_charPair_off` has it for them too.
* **Outside M** no fixed point of a branch is used. A composition of n branches of the inverse on {G < G(c)} has a derivative ≤ B qⁿ (`Comp.deriv_bound`: make each map steeper by 1 + ε along the orbit, then use the estimate of Cauchy). So all the
  itineraries are treated at once.

## 3b. No second copy (update 203)

`GraphFamily W Γ Θ` has the properties of the graphs that the proofs of `YoccozJoint`, `YoccozCount` and `YoccozEnergy` use. The proofs are now stated for it, and both the star at α (`starFamily`) and the rays at
finitely many cycles (`raySystemFamily`) are examples. The count also needs that W is a union of whole parameter rays off M (`RayClosed`).

**Update 204, the same way for R5 and R6.** `InnerFamily` (`GraphFamilyInner.lean`) has four more properties: f^{−1}(Γ) ⊆ Γ ∪ −Γ, Γ ∩ −Γ = ∅, Γ moves with the parameter, and `near`: a piece of depth 1 of a ray that
touches Γ is the piece of a ray next to Γ. Only `near` needs a separation theorem; for a system it is proved with one star at a time (`RaySystem.near`, `component_unique_of_touch`). `YoccozCut`, `YoccozPoint` and
`InnerFamily.nonempty_parameterRealization` are now for every `InnerFamily` over a W that finitely many points bound in M (`exists_log_cutoff_finite` is the cut-off about finitely many points). The rules of the tableau
are now for every `PuzzleBase` in which f is injective on the pieces off the critical value (`PuzzleBase.tableau_rules`). (A) follows from the general theorem.

## 3c. The first example for R7 (done in update 205; this was the sketch, with floating-point numbers)

**The parameter:** c = −1.7903274920…, the tip of the period-3 copy, the real root near −1.79 of f⁹(0) = f⁶(0) with f⁶(0) ≠ f³(0). So c is renormalizable with the period 3, and f⁶(0) = −0.21174 has the period 3.
The orbit of 0: −1.79033, 1.41495, 0.21174, then the cycle −0.21174, −1.74549, 1.25642.

**The rays:** I has 6 elements, θ = k/9 for k = 1, 2, 4, 8, 7, 5, σ is doubling, p = 6. They land in pairs at one repelling cycle of period 3 (the α-fixed point of the renormalization), at real points:

| rays | 4/9, 5/9 | 1/9, 8/9 | 2/9, 7/9 |
|---|---|---|---|
| landing point | q₁ = −1.77951 | q₂ = 1.37634 | q₃ = 0.10399 |

The angles come from tuning on paper; the landing was checked by tracing the rays numerically. In Lean, a proof of the landing at this c is needed. A start: the angles of a pair are conjugate, and 8 · 4/9 = 5/9 mod 1, so f³ exchanges the two rays of a pair.

**Why the hypotheses should hold.** The points of Γ and −Γ on ℝ are, in order, q₁, −q₂, −q₃, q₃, q₂, −q₁.

1. The critical orbit does not meet Γ: none of its points is q₁, q₂, q₃.
2. No f^j(0), j ≥ 1, is in (−q₃, q₃). So, if two real points on two sides of a point of Γ ∪ −Γ are in different pieces of depth 1, no f^j(0) is in P₁(0). The depth 1 is enough.
3. −0.21174 is in (−q₂, −q₃), and both ends are in −Γ. So the closure of its piece of depth 1 should miss Γ, as for the letter B in `YoccozReal.lean`. The orbit is at this point at the times 6, 9, 12, …, so infinitely many rings are genuine.

**Tools:** the pattern of `YoccozReal.lean`: `real_separation`, `piece_one_component`, `closure_piece_disjoint`, `yoccozParam_of_letters`. They are for the rays 1/3, 2/3; each conjugate pair here separates ℝ in the same way.

**Do not start with the satellite copy of period 2.** At its tip c = −1.5436890127 the critical orbit falls on α itself, and the numerical test found no good cycle, and no good pair of cycles, of periods ≤ 9.

**After it:** real c in the period-3 window with an infinite critical orbit, with the same rays. Then the rays k/9 must land in the same pattern on an interval of c, and the letters are the intervals above.

## 3d. What R7 changed against the sketch (update 205)

* **The landing is easier than expected.** Every repelling point has a periodic ray (update 179). If the ray φ lands at a real q ≠ 0, then f keeps the side of ℝ on which the ray is for q > 0 and changes it for q < 0
  (`Lands.im_sign`). For a cycle q₁ < 0 < q₂, q₃ this gives: if u ∈ (0, 1/2) is an angle at q₃, then 2 − 8u ∈ (0, 1/2) is one too. This map expands, so u is its fixed point 2/9 (`ThreeCycle.lands`). No numerical ray is used,
  and the parameter is not used: **the rays k/9 land in this pattern at every real x ∈ M that has a repelling cycle with these signs** (`ThreeCycle.realSystem`).
* **The order on the line suffices** (`RealSystem.parameterRealization_and_repelling`): for every system with real landing points the three hypotheses follow from the places of the z_n between the points ±a_i.
* **(B) says more than (A):** at this x the point f³(0) is in all the critical pieces of every puzzle at a fixed point (`ThreeTip.not_yoccozParam`).
* "Renormalizable" is proved on the real line only: three disjoint intervals that f permutes (`ThreeTip.renormalization`). The quadratic-like map is not constructed.

## 3e. What R8 found (update 206)

* **The parameters:** x ∈ [−1.7899, −1.7880], just inside the tip −1.79033. At −1.7899 the margin of the renormalization, f³(0) + f⁶(0) ≥ 0, is about 0.005 (`three_bounds`, with bounds that are linear in x).
* **The orientation:** f³ near 0 is turned over (0 is a maximum). So the letters are those of −z_{3k}, with respect to ±a(x), a(x) = q₃. With this sign they are A B B, then the blocks C A and C A B, exactly as in update 200.
* **No second copy:** the nested intervals, the infinite orbit and the uncountability are now for every `BlockFamily` (`Mlc/Research/BlockItinerary.lean`); `YoccozExample.lean` uses it for f, `RealThreeOrbit.lean` for f³.
  The proof that the rays at a fixed point do not suffice is now for every x with three permuted intervals (`ThreeIntervals.not_yoccozParam`).
* **The letter of z₉** is not B on the whole interval: the parameters of the family are those where it is (`Vx`), up to the first point where z₉ = −a(x). At this point z₁₂ = a(x), and the block C starts there.
* **Libraries searched:** Mathlib and Tau Ceti have no lemma that the zero of a function that is monotone in t and continuous in the parameter is continuous in the parameter (search by name: "continuous … root / zero / implicit / closed graph").
  Mathlib has `continuous_of_isClosed_graph` for a compact target; the direct proof from the order (`continuousOn_tripFix`) is as short.
* **Proved in update 207:** all cycles of these x are repelling (`Mlc/Research/CyclesRepelling.lean`). **Not proved:** that f³ has a quadratic-like restriction.

## 4. Steps

| step | content | from | size (guess) | risk |
|---|---|---|---|---|
| R1 | systems of rays: uniqueness, stability, existence for c ∈ M: **done, update 201** (`Mlc/Research/RaySystem.lean`) | `YoccozStar` | 550 lines | – |
| R2 | the pattern A_i = A_j is locally constant: **done, update 201**; the graph is closed and invariant; the pieces of depth 0: **done, update 202** (`RaySystemDepth.lean`) | `YoccozDepth` | 470 lines | – |
| R3 | the domain 𝒲 of the parameters; the system over it, inside M and outside: **done, update 202** (`RaySystemOut.lean`, `RaySystemWake.lean`) | `YoccozStarOut`, `YoccozStarWake` | 800 lines | – |
| R4 | pieces stay equal or different; the count; the energy: **done, update 203** (`GraphFamily.lean`, `RaySystemFamily.lean`; section 3b) | `YoccozJoint`, `YoccozCount`, `YoccozEnergy` | 450 new lines | – |
| R5 | inner stays inner, with one star at a time: **done, update 204** (`GraphFamilyInner.lean`, `RaySystemInner.lean`) | `YoccozInner` | 640 lines | – |
| R6 | the cut-offs, E = {c}, Lemma T: (B): **done, update 204** (`RaySystemTheorem.lean`) | `YoccozCut`, `YoccozPoint`, `YoccozTheorem` | 110 new lines | – |
| R7 | an example: a real c that is renormalizable and satisfies the hypotheses: **done, update 205** (`RealRaySystem.lean`, `RealThreeCycle.lean`) | `YoccozReal`, `YoccozExample` | 750 lines | – |
| R8 | uncountably many renormalizable real c with an infinite critical orbit and the hypotheses: **done, update 206** (`BlockItinerary.lean`, `RealThreeOrbit.lean`; section 3e) | `YoccozExample`, `RealThreeCycle` | 380 new lines | – |

**Next:** nothing here; the next step of the work is in [`NEXT.md`](../NEXT.md).

**Stop rules.**

* Do not add an axiom. Do not state (B) with a hypothesis on the parameter plane.
* (B) is in Lean after three sessions of four, so this rule is met; so is the rule for R7 (one session of two). R8 took one session of two.

## 5. Not checked

The sizes are guesses. The literature search was made on 2026-12-25: [`yoccoz_reading.md`](yoccoz_reading.md).
