# Plan: parameters that satisfy the hypotheses of the theorem of Yoccoz

**Status: finished in update 200, (G1) and (G2); read section 6, "Result". Sections 2–5 are the plan as it was written before the Lean proof.** Rules (builds, registration, report): the **Rules** section of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md).

## 1. The goal

`nonempty_parameterRealization_of_yoccoz` (`Mlc/Research/YoccozTheorem.lean`, update 199) has hypotheses on the puzzle at α. No c that satisfies them is known in Lean.

* **(G1)** c = −2 satisfies them. So the theorem is not vacuous. Lemma T at −2 is known (update 168), so this gives no new parameter.
* **(G2)** There is a real c with an **infinite** critical orbit that satisfies them; better, infinitely many such c. Then Lemma T holds at a c that is neither a Misiurewicz parameter nor a parameter with an indifferent cycle.

The hypotheses: `hc`; a datum `d : RayData c (psiU c)` with `d.Θ = cycleAngles q p` and at least two angles; `1 < ‖2 * d.α‖`; `hy` (0 is in all the domains); `hfin` (no z_j = f^j(0), j ≥ 1, is in all the pieces P_n(0)); `¬ CriticalTrapped`.

## 2. The real puzzle

Let c be real in the closed wake of the rays 5/12, 7/12, so near −2. Then q = 1/3, p = 2, Θ = {1/3, 2/3}, and α = (1 − √(1 − 4c))/2 < 0. Three parts of the real line:

* A: x < α; C: α < x < −α; B: x > −α.

f(±α) = α and f(0) = c. So f(A) and f(B) are above α, f(C) is in [c, α), that is, in A.

**Two facts on the complex pieces are needed (R1, R2).** Γ and −Γ meet the real line only at α and −α (`dynRay_im_ne_zero`).

* (R1) Real points of the domain of depth 1 in different parts A, B, C are in different pieces of depth 1. It is enough that Γ separates A from C ∪ B, and −Γ separates A ∪ C from B. Tool: `Star.not_mem_piece_of_between` or `continued_curves_noPath`, and symmetry under conjugation.
* (R2) The closure of the piece of depth 1 of a point of B does not meet Γ. −Γ separates the piece from Γ, and Γ ∩ −Γ = ∅ (`Star.neg_not_mem`).

**From the letters to the hypotheses.** Let z_1 = c, z_2, … have the letters

A B^k C, then infinitely many blocks AC or ABC, with infinitely many ABC, and k ≥ 2.  (∗)

* `hy`: no z_j is ±α.
* `¬ CriticalTrapped`: z_j is in B infinitely often, and (R2).
* `hfin`: if z_j, j ≥ 1, is in all the P_n(0), then z_{j+i} and z_i are in one piece of depth 1 for every i ≥ 1. So z_{j+1}, z_{j+2}, z_{j+3} have the letters A, B, B. By (∗) this occurs only for j = 0.

**c = −2:** z_1 = −2, z_j = 2 for j ≥ 2, α = −1. The letters are A B B B …. So `hy` and `¬ CriticalTrapped` hold, and `hfin` holds because z_j is in A or B for all j ≥ 1, but 0 is in C.

## 3. A parameter with the letters (∗), without kneading theory

This replaces the citation of Milnor and Thurston in section 8 of [`yoccoz_theorem_proof.md`](yoccoz_theorem_proof.md). Put F_n(c) = f_c^n(0), a polynomial in c. Nested closed intervals I_0 ⊇ I_1 ⊇ … of parameters are built with the intermediate value theorem, for the functions F_n and F_n ± α.

* **State:** an interval I and an n such that F_n goes on I from 0 at one end to α or −α at the other end.
* Then F_{n+1} goes on I from c to α: it covers A. So F_{n+2} goes from f_c(c) = z_2 to α, with z_2 > −α: it covers C, and the part [−α, z_2] of B.
* **Block AC:** choose J ⊆ I where F_{n+2} goes from 0 to α. This is the state again, with n + 2.
* **Block ABC:** choose J ⊆ I where F_{n+2} goes from z_2 to −α and stays ≥ −α. Then F_{n+3} goes from z_3 > −α to α; choose J′ ⊆ J where it goes from 0 to α. This is the state again, with n + 3.
* **Start:** an interval in the wake, near −2, with F_1 < α and F_2, …, F_{k+1} > −α, where F_{k+2} goes from 0 to ±α, k ≥ 2. At c = −2 all F_j, j ≥ 2, are 2; for c > −2 near −2 the orbit stays near 2 for a long time and then leaves B. *To write out in full.*

A point c of the intersection has the letters in the **closed** parts. *The ends:*

* If z_j = ±α for some j, all later points are α. But α is not in the closed part B, and ABC occurs infinitely often. So this is impossible.
* If z_j = 0 for some j ≥ 1, then z_{j+2} and z_{j+3} are > −α. But at the end of a block the closed letters that follow C are A, C or A, B, C. So this is impossible.

**Infinite orbit:** choose the sequence of the blocks not periodic in the end. If the critical orbit were finite, the letters would be periodic in the end. (The letters are determined, since no z_j is ±α.) Different sequences give different c, so there are infinitely many such c.

## 4. Steps

| step | content | size (guess) | risk |
|---|---|---|---|
| X0 | read sections 2 and 3 against the Lean statements; write out the start of section 3; look for errors | – | low |
| X1 | the datum: for real c near −2 the rays 1/3, 2/3 land at α, `d.Θ = cycleAngles (1/3) 2`, α is repelling | 150 lines | low |
| X2 | (R1), (R2) and the passage from the letters (∗) to the hypotheses | 300 lines | **middle** |
| X3 | (G1): the hypotheses hold at c = −2. Register X1–X3 as one update | 80 lines | low |
| X4 | the nested intervals | 350 lines | middle |
| X5 | the ends, the infinite orbit; (G2) and Lemma T there; registration | 200 lines | low |

**Tools to look at first:** `exists_third_rays_data_second_wake`, `neg_two_mem_closure_wake` (`Mlc/Research/ThirdRaysInWake.lean`); `dynRay_neg`, `dynRay_im_ne_zero` (`Mlc/Foundations/FDynConj.lean`); `mem_mandelbrot_of_real`, `orbit_real` (`Mlc/Research/RealSlice.lean`); `RayData.ofPeriodicLanding` (`Mlc/Foundations/FDynRayDatum.lean`); `Star.neg_not_mem`, `Star.mem_or_neg_mem`, `Star.mem_domain_one_iff` (`Mlc/Research/YoccozInner.lean`); `rayData_graph_eq` (`Mlc/Research/YoccozTheorem.lean`).

**Stop rules.**

* If (G2) is not in Lean after two sessions, register (G1) alone.
* If a step of the sketch fails, write it here and ask the owner. Do not add an axiom, and do not take the theorem of Milnor and Thurston as a hypothesis.

## 5. Not checked

The tools of section 4 were found by their names and statements; they were not tried on this problem. The sizes are guesses.

## 6. Result

Standard axioms; `Mlc/Research/YoccozReal.lean` (X1–X3) and `Mlc/Research/YoccozExample.lean` (X4, X5).

* `YoccozParam c`: c satisfies the hypotheses of `nonempty_parameterRealization_of_yoccoz`, for some datum.
* **(G1)** `yoccozParam_neg_two`: c = −2 satisfies them.
* **(G2)** `not_countable_yoccozParam`: uncountably many real c ∈ [−2, −1.92] with an infinite critical orbit satisfy them. `not_countable_real_parameterRealization`: Lemma T holds at them.
* `real_separation` (R1), `closure_piece_disjoint` (R2) and `yoccozParam_of_letters` hold for every real c ∈ [−2, −3/4), not only near −2.

**Changes to the sketch.** No step failed.

* The datum exists on all of [−2, −3/4): `third_rays_land_at_fixed_point_real`. No wake is needed.
* The start of section 3 is explicit: k = 2 and the interval [−2, −1.92], where F_1 < α, F_2, F_3 > −α, F_4(−2) = 2 and F_4(−1.92) < 0.
* The state is stronger: F_n goes from 0 to −α **and stays in [0, −α]**. Without a bound of this kind the letters at the time n and n + 1 are not controlled; the sketch did not say this.
* The case z_j = 0 needs no separate argument. If z_j = α, then all later points are α < 0, but z_n ≥ 0 at the start of every block.
* The infinite orbit: infinitely many blocks ABC, and arbitrarily long runs of AC. The letters determine the sequence of the blocks (`BlockFamily.Itin.unique` since update 206), so the set is uncountable.

**In Lean since update 207:** all cycles of these c are repelling (`YoccozParam.allCyclesRepelling`). **Not in Lean:** that they are not renormalizable in the usual sense.
