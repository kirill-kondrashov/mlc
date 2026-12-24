# Plan: Lemma T at parameters that are finitely many times renormalizable

**Status: active, chosen by the owner on 2026-12-24. The theorem (B) is in Lean (update 204, `nonempty_parameterRealization_of_rays` in `Mlc/Research/RaySystemTheorem.lean`). The example R7 is open: no renormalizable parameter with the hypotheses is known in Lean. The proof has no independent reader.** This is part (B) of [`yoccoz_theorem.md`](yoccoz_theorem.md). The theorem is classical (Yoccoz; Hubbard). Rules (builds, registration, report): the **Rules** section of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md).

## 1. The idea: no straightening, another puzzle

The usual proof straightens the last renormalization and moves the result to the parameter plane by the tuning map. Both tools are missing here. **Proposal: keep f, and change the graph.** In update 199 the graph Γ is the star of the rays at the fixed point α.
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

For one cycle condition 3 is not automatic. A point z behind −α_p (α_p the fixed point of the last renormalization) can have a piece of depth 1 that touches the rays at **another** point of the cycle. Then the ring degenerates, although the renormalized map is not renormalizable. Remedies: other cycles, or several cycles.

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

## 4. Steps

| step | content | from | size (guess) | risk |
|---|---|---|---|---|
| R1 | systems of rays: uniqueness, stability, existence for c ∈ M: **done, update 201** (`Mlc/Research/RaySystem.lean`) | `YoccozStar` | 550 lines | – |
| R2 | the pattern A_i = A_j is locally constant: **done, update 201**; the graph is closed and invariant; the pieces of depth 0: **done, update 202** (`RaySystemDepth.lean`) | `YoccozDepth` | 470 lines | – |
| R3 | the domain 𝒲 of the parameters; the system over it, inside M and outside: **done, update 202** (`RaySystemOut.lean`, `RaySystemWake.lean`) | `YoccozStarOut`, `YoccozStarWake` | 800 lines | – |
| R4 | pieces stay equal or different; the count; the energy: **done, update 203** (`GraphFamily.lean`, `RaySystemFamily.lean`; section 3b) | `YoccozJoint`, `YoccozCount`, `YoccozEnergy` | 450 new lines | – |
| R5 | inner stays inner, with one star at a time: **done, update 204** (`GraphFamilyInner.lean`, `RaySystemInner.lean`) | `YoccozInner` | 640 lines | – |
| R6 | the cut-offs, E = {c}, Lemma T: (B): **done, update 204** (`RaySystemTheorem.lean`) | `YoccozCut`, `YoccozPoint`, `YoccozTheorem` | 110 new lines | – |
| R7 | an example: a real c that is renormalizable once and satisfies the hypotheses | `YoccozReal`, `YoccozExample` | 700 lines | middle |

**Next:** R7; all the other steps are done. R7 is needed: without it (B) can be vacuous beyond (A).

**Stop rules.**

* Do not add an axiom. Do not state (B) with a hypothesis on the parameter plane.
* (B) is in Lean after three sessions of four, so this rule is met. For R7: if there is no example after two sessions, stop and ask the owner.

## 5. Not checked

The sizes are guesses. No literature search for a proof without straightening was made.
