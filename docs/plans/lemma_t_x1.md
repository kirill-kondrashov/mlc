# Plan: Lemma T at the branch point x_1, then at every Misiurewicz parameter (question Q39)

**Part 1 is done (update 177): Lemma T holds at x_1, `nonempty_parameterRealization_x1` (`Mlc/Research/RootNotTip.lean`), without hypotheses.** Part 2: B1 is in Lean, B2 is a paper
proof (not reviewed), [`misiurewicz_good.md`](misiurewicz_good.md); it is not in Lean. What changed against the plan is in the section "Result" at the end; the text between is the plan as it was.

Branch `lemma_t_misiurewicz`, after update 176. Rules (builds, registration, report): the **Rules** section of
[`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md). Nothing in the steps below is in Lean unless it is named as such.

## What update 176 gives

`GoodParam.nonempty_parameterRealization` (`Mlc/Research/GoodParameters.lean`): Lemma T holds at c if c is **good**. This is a condition on the single map f_c:

* finitely many marked points Z_i, the landing points of rays η_i of one period p, repelling (`Marked`; for a Misiurewicz c repelling is automatic,
  `exists_landing_repelling_of_preperiodic`);
* `TrivialFibre c p n η i` for each i: for every ε there is a finite set of pairs of rays, one in each sector at Z_i (`PairData`, `Cell`), such that K_c outside their sides is in
  B(Z_i, ε); each pair falls on a marked point, noncritically;
* f_c^k(c) is a marked point.

No parameter other than c, no condition on the number of rays, no inner pairs. So the parameter plane is finished: what is left is dynamics of one map.
Example: `BranchPoints.lean` (three rays; one marked point α, cells = the star).

## Part 1: x_1

x_1 = −0.1010964 + 0.9562865i (or its conjugate), the landing point of the parameter rays 9/56, 11/56, 15/56 (`exists_wake_C0`, `exists_sixthNest` with n = 1). It is the tip of the satellite copy of period 3:
f²(x_1) = −α, and f³ on the arc [−α, α] is the full Chebyshev map. All preimages of the pairs at α are precritical, so `trivialFibre_alpha` does not apply.

**Marked points:** α (ray 1/7) and q (ray 10/63), p = 6. The pair Q = (10/63, 17/63) contains [9/56, 15/56] strictly; 8·10 ≡ 17, 8·17 ≡ 10 modulo 63.

* **X1. x_1 is not the root r₀ of the 1/3-limb.** The risk of Part 1. Suppose that the parameter ray 9/56 lands at r₀. Then V = wake(1/7, 9/56, r₀) contains the ray 10/63 and not 17/63.
  The status "the dynamical rays 10/63, 17/63 land together" is locally constant in V off the ray 10/63, its landing point and finitely many parabolic parameters, also through exterior
  parameters (continued rays: `eventually_exists_continued`, `exists_extended_pair`). This set is connected (`isPreconnected_diff_two_paraRays` with an auxiliary dyadic ray). For c = R_ξ(r) outside M:
  * ξ ∈ (10/63, 17/63): the two orbits {10, 20, 40, 17, 34, 5}/63 have the same itinerary with respect to ξ/2, ξ/2 + 1/2, so the rays land together;
  * ξ ∈ (9/63, 10/63): 5/63 > ξ/2, the itineraries of 10 and 17 differ, so they do not.
  Both occur in V: contradiction. New lemma: **same itinerary ⇔ same landing point** for c ∉ M; for ⇒ see the proof of `fc_eq_self_of_exterior` (one branch of the square root on a connected set, Schwarz).
  Check first: the case where 10/63 itself lands at r₀ (compare the periods 3 and 6 of rays at one fixed point, `dynRay_periodic_landing_period`; another parabolic cycle at r₀ has to be excluded).
  Fallback: prove X2–X5 with the hypothesis x_1 ≠ r₀.
* **X2. The rays 10/63, 17/63 of f_{x_1} land together.** With e_{j+1} = −e_j/8 let D_j = (10/63 + e_j, 17/63 − e_j), e_1 = 1/504: D_1 = (9/56, 15/56) lands at x_1, D_2 = (71/448, 121/448). f³ maps the pair D_{j+1} to the opposite of D_j.
  * D_2: 4·D_2 = (71/112, 121/112), and all six rays 9/112, 11/112, 15/112 (+1/2) land at 0. D_3, D_4 by `exists_land_together_of_double`; x_1 is inside D_2, D_3, … since its ray 9/56 is.
  * U = side(D_2) ∩ opposite(D_1), S = side(D_4) ∩ opposite(D_3): U is connected by **`isPreconnected_strip`** (update 176); f⁶ : S → U is a bijection, since f³ is injective on side(D_j) (4·(17 − 10)/63 < 1/2).
  * Both landing points q, q' are fixed by f⁶ and lie in S; `eq_fixed_of_orbit_mem` with L = {q'} gives q' = q. Repelling: `exists_landing_repelling_of_preperiodic`.
* **X3. `TrivialFibre` at q.** Use pairs that fall on q, not on 0: T_0 = (647/4032, 1081/4032), e_0 = 1/576, same recursion; T_0 falls on (17/63, 10/63) after 6 doublings and still contains [9/56, 15/56]. Two sectors: (10/63, 17/63) with the
  pairs T_{2i}, (17/63, 10/63 + 1) with the opposite of T_{2i+1}. The same strip argument as in X2 shows that only q is left; then compactness as in `trivialFibre_alpha`.
* **X4. `TrivialFibre` at α.** The star with e_l = 1/(63·8^l) in place of 1/(56·8^l): C_0 = Q, B_0 = (20/63, 34/63), A_0 = (40/63, 68/63); they fall on q after 0, 2, 1 steps. Generalize `StarData` (`FDynStar.lean`) to a first gap e_0; `u_zero : u 0 = −α` is used only to
  separate landing points. The pull-back C_l → A_{l+1} needs x_1 inside C_l: true.
* **X5.** `GoodParam` with n = 2, p = 6, k = 3; then Lemma T at x_1. Non-precritical: the orbit of x_1 is x_1, f(x_1), −α, α.

Checked numerically (double precision, 2026-12-23): at x_1 the dynamical rays 9/56, 11/56, 15/56 approach x_1; 10/63 and 17/63 approach one point (−0.1437 + 0.8830i, spread 8·10⁻⁵); so do the two rays of T_0 and of T_1.
The angles of D_j, T_j and their images under multiplication by 8 are exact (rational arithmetic).

## Part 2: every Misiurewicz parameter is good

Now a statement on one map with a finite, not periodic critical orbit. All cycles are repelling (in Lean). Missing: `TrivialFibre` at each marked point.

* **B1.** Reduction, in Lean soon: it is enough to find **one** cell whose region is in a neighbourhood where f^p has an expanding inverse branch; `Marked.family` with k = 0 gives all smaller ones (see `TrivialFibre.eventually`).
* **B2.** Write a paper proof before any Lean. Candidate: let the fibre of ζ be the set of x ∈ K not separated from ζ by a pair of rational, non-precritical rays. Show that a nontrivial periodic fibre Y contains a periodic point that cuts it. At least two rays land there, and
  periodic points are never precritical here: contradiction. Open points: a nontrivial fibre can be taken periodic (finitely many fibres of large diameter?); the cutting periodic point (for the satellite and primitive copies it is the α fixed point of the renormalization: q above is an example).
* **B3.** Test the argument on x_1 (q must come out) and on a tip of a primitive copy.

## Order of work

1. X2–X4 (dynamics at x_1, low risk), with x_1 ≠ r₀ as a hypothesis; then X5 conditionally.
2. X1. Stop rule: if the exterior itinerary lemma is not in Lean after one update, keep the conditional theorem and write down what is missing.
3. B1 in Lean, B2 on paper. No Lean for B2 without a written proof.

Lean traps met in update 176: `e ▸ h` on statements with `Lands` or `Tendsto` runs into a timeout, use `rw … at h`; `h.lp_eq` fails for `h : Tendsto …`, write `Lands.lp_eq h`; pipe the output of `lake env lean` through `head`, one failed field lookup prints hundreds of lines.

## Result (update 177)

* **B1 first.** `TrivialFibre.of_cell` (`OneCell.lean`): one cell with its region in the domain of an inverse branch of an iterate is enough. So the recursions over the levels in X2–X4 (D_3, D_4, T_2, …,
  `StarData` with a gap e_0) are not needed.
* **X2** (`BranchPointX1.lean`, `TipX1.cycle`). U = strip between D_1 and D_2, V = {x ∈ side(D_2) | f³(x) ∈ side(D_2)}, f³ : V → U bijective; q and q' = f³(q) are in V and fixed by f⁶, so q' = q (`eq_of_fixed_of_branch`).
* **X3** (`trivialFibre_q`): the same U, one cell with the pairs T_0 and the opposite of T_1.
* **X4** (`trivialFibre_alpha`): the pairs C_0, B_0, A_0 at the cycle of q; U is the domain of the old star (`StarData.star_domain`, `exists_star`), whose pair A_1 lands at 0.
* **X1** (`RootNotTip.lean`, `x1_ne_root`). The rays 5/63, 40/63 instead of 10/63, 17/63: on the exterior side ξ < 10/63 they are on different sides of the critical rays, so no itinerary is needed there. "Same itinerary ⇒ same landing point" is
  `landing_eq_of_itinerary` (`ExteriorItinerary.lean`).
* **The case where 10/63 lands at r₀** needed that α is the only parabolic point of period dividing 6 of f_{r₀}. Fatou's theorem is not in the repository; `eq_alpha_of_parabolic` (`RootThirdCycle.lean`) proves it by a computation modulo 31.

**Next:** have the proof in `misiurewicz_good.md` checked, then decide on a formalization; it needs the local connectivity of J and the Hubbard tree of a Misiurewicz map, which are not in the repository.
