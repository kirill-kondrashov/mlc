# Plan: Lemma T at parameters that are finitely many times renormalizable

**Status: active, chosen by the owner on 2026-12-24. R1 is in Lean (update 201). The rest is a sketch on paper, without an independent reader.** This is part (B) of [`yoccoz_theorem.md`](yoccoz_theorem.md). The theorem is classical (Yoccoz; Hubbard). Rules (builds, registration, report): the **Rules** section of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md).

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
* **The wake (`YoccozStarOut`, `YoccozStarWake`):** every cycle of Γ has a wake of its characteristic pair that contains c (`exists_wake_of_landing_pair`). Two such wakes are nested, as both contain c; so the smallest one is the domain 𝒲 of the parameters, and it has one root. Outside M the present proof uses one branch of the inverse of f; now the branch depends on i, by the itinerary.
* **The pieces of depth 0 (`YoccozDepth`, `YoccozJoint`):** Γ is not connected. Two points are in one piece exactly when no single star separates them (Janiszewski's theorem, for disjoint stars together with the ring of potentials). So a piece is given by several intervals of angles, not by one sector.
* **The count and the energy (`YoccozCount`, `YoccozEnergy`):** they use only the pieces and the angles. No change of the idea.
* **"Inner stays inner" (`YoccozInner`):** `Star.touch_unique` needs that Γ is connected. Replace Γ by one star S and −Γ by f^{−1}(Γ) ∖ S: in one component of ℂ ∖ S at most one piece of depth 1 touches S. The proof is the same.
* **The sum (`YoccozSum`):** it is for every `PuzzleBase`, nothing changes.
* **The end (`YoccozCut`, `YoccozMean`, `YoccozPoint`, `YoccozTheorem`):** the root of 𝒲 is one point, as before; on the frontier of a parameter piece the critical orbit falls on a repelling cycle, so the parameter is good.

## 3. The doubt: condition 3

For one cycle condition 3 is not automatic. A point z behind −α_p (α_p the fixed point of the last renormalization) can have a piece of depth 1 that touches the rays at **another** point of the cycle. Then the ring degenerates, although the renormalized map is not renormalizable. Remedies: other cycles, or several cycles.

**Numerical test** ([`renormalizable_gap_check.py`](renormalizable_gap_check.py); floating point, real c only; it proves nothing). For random c in the period-3 window (primitive) and in the period-2 copy (satellite), 12 of each, all unions of one or two short real cycles were tried:

* 20 of 24 parameters have a good union, and 18 of them have a good single cycle;
* the other 4 are renormalizable again, with the total periods 6, 6, 12, 18 (the last one with a cycle that attracts, or nearly), and the list had only cycles of period ≤ 10. They were not tried with longer cycles.

So the hypotheses of (B) seem to hold widely, also in the satellite case. A tableau for the renormalized map f^p on a thickened piece is the alternative, if (B) turns out to be too weak.

## 4. Steps

| step | content | from | size (guess) | risk |
|---|---|---|---|---|
| R1 | systems of rays: uniqueness, stability, existence for c ∈ M: **done, update 201** (`Mlc/Research/RaySystem.lean`) | `YoccozStar` | 550 lines | – |
| R2 | the pattern A_i = A_j is locally constant: **done, update 201**; the graph is closed and invariant; the pieces of depth 0 | `YoccozDepth` | 500 lines | **middle** (not connected) |
| R3 | the smallest wake; the system over the whole wake, inside M and outside | `YoccozStarOut`, `YoccozStarWake` | 600 lines | **middle** |
| R4 | pieces stay equal or different; the count; the energy | `YoccozJoint`, `YoccozCount`, `YoccozEnergy` | 1100 lines | low |
| R5 | inner stays inner, with one star at a time | `YoccozInner` | 550 lines | middle |
| R6 | the cut-offs, E = {c}, Lemma T: (B) | `YoccozCut`, `YoccozPoint`, `YoccozTheorem` | 750 lines | low |
| R7 | an example: a real c that is renormalizable once and satisfies the hypotheses | `YoccozReal`, `YoccozExample` | 700 lines | middle |

**Order:** R2, R3 (the two places where the idea can fail), then the rest. R7 is needed: without it (B) can be vacuous beyond (A).

**Stop rules.**

* If the proof of R2 or R3 fails, write it here and ask the owner.
* Do not add an axiom. Do not state (B) with a hypothesis on the parameter plane.
* If (B) is not in Lean after four sessions, stop and ask the owner.

## 5. Not checked

That two wakes with a common point are nested is not looked up in the repository (tools to look at: `wake_subset_wake`, `Mlc/Research/TipWakes.lean`). The sizes are guesses. No literature search for a proof without straightening was made.
