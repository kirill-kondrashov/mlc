# Lemma T at c = i (question Q38): closed in update 174

For the next agent or contributor. The first closed case is c = −2, [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md): its **Rules** section (builds,
registration of an update, report, Lean tips) applies here unchanged. Read this file and that section first.

**Goal.** `Nonempty (ParameterRealization MandelbrotSet I b)` for every budget b, by `nonempty_parameterRealization_of_openBasis`: arbitrarily small open
U ∋ i with U ∩ M connected. Weak form first (`locallyConnectedAt_of_shrinking_wakes`).

**Why i.** It is the simplest boundary parameter off the real line: i ↦ −1 + i ↦ −i ↦ −1 + i. The pairs of rays are not symmetric and the landing points are not real,
so the proof has to drop what was special to −2 (pairs (a, 1 − a), conjugation, the fixed point z of the rays 1/3, 2/3). The general lemmas of E1 are those
that other Misiurewicz parameters need too. Alternatives not taken: the Yoccoz inequality (Q36, needs the puzzle), all the tips f^k(c) = β at once (no uniform nest of
wakes is written down yet).

## State (2026-12-22)

Branch `lemma_t_misiurewicz` (called `lemma_t_at_i` before update 171), started from `main` at `2ceeb74a` (updates up to 168): updates 169 (E1), 170–171 (E2), 172 (E3, E4) and
173 (E5) and 174 (E6) are done. **Lemma T holds at i and at −i** (`nonempty_parameterRealization_I`, `nonempty_parameterRealization_neg_I`).
Q38 has the status `subclass` (two parameters of ∂M; the lemma T of the programme stays open). The branch waits for the owner's pull request.

* **In Lean already:** `sevenths_land_together` (the parameter rays 1/7, 2/7 land together at a root r of 16c² + 4c + 7, `HalfRootRays.lean`);
  `rayAccum_sixth_cases'` (the ray 1/6 lands at −2, i or −i); `parabolic_three_cases`; and, for arbitrary pairs of angles, `side_clopen`, `sideIn_of_wake`,
  `paraRays_land_together`, `wake_subset_wake`, `SideData`, `PtSide.mono`, `PtSide.neg`, `eq_fixed_of_orbit_mem`, `exists_joinedOff_not_mem_of_countable`,
  `isPreconnected_inter_of_countable`, `isPreconnected_mandelbrot_inter_closure_wake`.
* **Update 169 (E1 done)**, for every pair, in `FDynPointSide` and `FDynSectorPullback`: `image_fc_ptSide`, `injOn_fc_ptSide`, `PtSide.map_fc`,
  `PtSide.not_neg_of_lt`, `path_opposite` (b < a + 1/2; only `image_fc_ptSide` also asks for a < b); the pull-back `rays_land_together_of_double` and, for
  preperiodic angles, `exists_land_together_of_double` (hypothesis: `SideIn (2b) (2a+1) (2b) (2a+1) c`). Symmetric versions: `image_fc_ptSide_symm`,
  `rays_land_together_of_sector`, `PtSide.neg_fc`. The results at −2 build unchanged.
* **Update 170 (E2, step 1 done; route A works)**, `Mlc/Foundations/FDynExteriorLanding.lean`: **`fc_eq_self_of_exterior`** (c = R_ξ(r) ∉ M, continued
  rays E_j of angles θ_j ∈ (ξ/2, ξ/2 + 1/2) landing at a cycle z_j, repelling at z_0, give f(z_0) = z_0). Also `isPreconnected_sublevel_green`
  ({G_c < a}, a > G_c(0)), `exists_sqrt_sub`, `dynRay_eq`, `exists_dynRay_eq`, and `tendsto_iterate_of_attracting` (`FDynInverseBranch`).
* **Update 171 (E2 closed)**: **`sevenths_land_at_fixed_point`** (`Mlc/Research/SeventhsInWake.lean`): for c ∈ M ∩ W_0 the rays 1/7, 2/7, 4/7 land at one α,
  f(α) = α, |2α| > 1, |(f^3)'(α)| > 1. Also `not_parabolic_three_of_mem_wake`, `tendsto_dynRay_double`; for other cycles
  `Mlc/Foundations/FDynExteriorLimit.lean`: `eventually_exists_continued`, `eventually_not_exterior`. `exists_extended_pair` now also gives f^{k+p}(w) = f^k(w).
* **Update 172 (E3, E4 done)**: `Mlc/Research/SixthPairs.lean`: `sixthL`, `sixthR`, `SeventhsAt`, `SideIn.mono`, `SideIn.add_int`,
  **`sixth_pairs_land_of_mem_wake`**, `sideData_sixth`, `sideIn_sevenths_of_mem_wake`. `Mlc/Research/SixthWakes.lean`: `false_of_ray_in_domain`,
  `wake_subset_wake_of_le` (sectors with a common ray and one root), **`exists_sixthNest`**, `SixthNest.sideIn`, `SixthNest.exists_mem_wake`.
* **Update 173 (E5 done)**: `Mlc/Research/SixthShrink.lean`: **`locallyConnectedAt_I`, `locallyConnectedAt_neg_I`** (weak form), `SixthNest.shrink`,
  `eq_landing_third`, `image_two_side`, `injOn_two_side`, `ptSide_two_iterate`, `locallyConnectedAt_conj`.
* **Update 174 (E6 done)**: `Mlc/Foundations/FDynStar.lean`: `rayGraph_opposite`, `ptSide_or_opposite`, `not_ptSide_opposite`, `opposite_of_not_side` (the two
  sides of a general pair), `isPreconnected_of_rays` (general), `StarData`, **`StarData.eq_of_star`**. `Mlc/Research/SixthInner.lean`: `innerL`, `innerR`, `Falls`
  (angles that fall on 1/7, 2/7, 4/7), `PtSide.mono_left`, `star_land`, `inner_pairs_land`, `sideData_inner`, **`false_of_not_inner`**.
  `Mlc/Research/SixthOpen.lean`: `SixthNest.inner_paraRays_land`, `SixthNest.isPreconnected_inter_wake`, `exists_open_connected_I_and_neg`.
  `not_side_of_not_mem_wake` (`TipOpen`) is now for every pair.
* **Not proved, and not needed:** x_n ≠ r for every n ≥ 1 (proved for large n only), which of i, −i is in W_0.

## Notation

* Q_n = (1/3 − 1/(21·4^n), 1/3 + 5/(21·4^n)): Q_0 = (2/7, 4/7), Q_1 = (9/28, 11/28); it contains 1/3, and 4θ − 1 maps Q_{n+1} onto Q_n.
* (L_n, R_n) = Q_n/2: (1/7, 2/7), (9/56, 11/56), (37/224, 39/224), …; it contains 1/6. W_n = wake(L_n, R_n, x_n), x_0 = r.
* α = the common landing point of the dynamical rays 1/7, 2/7, 4/7, a fixed point; z = the landing point of the dynamical ray 1/3, of period 2.
* a_k = 4/7 + 1/(14·8^k), b_k = 8/7 − 1/(14·8^k): a_k ↓ 4/7, b_k ↑ 8/7; (a_0, b_0) = (9/14, 15/14) lands at −α.

## Steps

* **E1 (done, update 169; general pairs; `FDynPointSide`, `FDynSectorPullback`).** For a < b < a + 1/2, with rays a, b landing at u, f maps the side (a, b) bijectively onto the side
  (2a, 2b) of f(u): the condition b − a < 1/2 puts a + 1/2, b + 1/2 in the opposite sector (b, a + 1), which is all that `path_opposite`, `PtSide.not_neg_of_lt`,
  `injOn_fc_ptSide`, `image_fc_ptSide` use. Likewise the pull-back: if 2a, 2b land together and c is on the side (2b, 2a + 1), then a, b land together.
  Generalize in place and derive the symmetric statements. Beware of b − a = 1/2 (the critical graph) and b − a > 1/2 (the side then contains 0).
* **E2 (done, updates 170–171; the base, the main risk).** For c ∈ M ∩ W_0 the rays 1/7, 2/7, 4/7 land together at a repelling fixed point α. At −2 the seed was explicit (Chebyshev);
  here there is none. Route A:
  1. **Done (update 170).** For c ∉ M on a parameter ray ξ ∈ (1/7, 2/7), if the continued rays 1/7, 2/7, 4/7 land at a repelling cycle, the cycle is
     a fixed point. The proof needs no separation by the critical rays: one branch Q of √(z − c), off the ray ξ from c to infinity, inverts f on the
     connected set of the three rays and the sector (ξ/2, ξ/2 + 1/2); Q^3 on {G < G(c)} has one fixed point.
  2. The set N of c ∈ M ∩ W_0 where 1/7, 2/7 do not land together is relatively clopen in M ∩ W_0 (`landing_together_dichotomy`; no parabolic parameter of
     period 1 or 3 in W_0). The continued rays (`FDynRayExtension`) carry "not together" to nearby c ∉ M, against 1., so N is open in ℂ. It is closed in W_0,
     and W_0 is connected and not inside M: N = ∅.
     **Done (update 171)**, in this form.

  Route B, if 1. is too long: at c = i the rays 1/12, 7/12 land at 0 and 1/7, 2/7, 4/7 are on one side; this needs the inverse branch off the closed rays
  1/6, 1/3, 2/3, and that M ∩ W_0 is connected at the root r, which is not proved.
* **E3 (done, update 172).** c is on the side (1/7, 2/7) (`sideIn_of_wake`, no exceptional set). From −w_n, the landing point of the rays L_n + 1/2, R_n + 1/2, two
  pull-backs give the pairs Q_{n+1} and (L_{n+1}, R_{n+1}); c + 1 turn is inside both required sectors (`SideIn.mono`). The images of L_n, R_n under
  2n + 1 doublings land at the fixed point α, so the finite set is the old `misiurewiczTail (2n + 1)`; no tail of period 3 is needed.
* **E4 (done, update 172).** The feared step, that L_n, R_n do not land at the parabolic root r, is avoided: if both landing points are in W_0, use
  `paraRays_land_together`; if exactly one is r, a smaller wake contains one ray of the pair and both of its sides (`false_of_ray_in_domain`, with the
  auxiliary ray 1/6); if both are r, they are equal.
* **E5 (done, update 173).** As planned, with S = the side Q_1, U = the side Q_0, h = f², g = √G. The conclusion f³(c) = f(c) puts c in
  `misiurewiczTail 1`, so there is no equation to solve. The roots x_n are countably many, so M ∩ cl W_{n+1} ⊆ W_n is not needed either.
* **E6 (done, update 174).** With e_k = 1/(56·8^k): C_k = (1/7 + e_k, 2/7 − e_k), B_k = 2C_k, A_k = 2B_k = (a_k, b_k), 2A_{k+1} ≡ C_k. The pull-back C_k → A_{k+1} uses the
  complementary pair (b_{k+1} − 1, a_{k+1}), shorter than 1/2, and needs c inside C_k ⊇ C_0 = (9/56, 15/56) ⊇ (L_1, R_1) (common ray 9/56: `PtSide.mono_left`).
  Rigidity: U = the common outer side of A_0, B_0, C_0; S = {x outside A_1, f(x) ∈ U}, so that f(S) = U needs no separate computation. The inner pairs of level n are
  L_n + e_k/4^n, R_n − e_k/4^n. The roots: x_n ≠ r for large n, since the wakes shrink to ±i ≠ r.

## Next session

1. Done: the branch is on GitHub, Q38 is in `docs/programme/questions.json`, update 169 (E1).
2. Lean trap met in E1: `congr 1` on `extRay ψ (2a + 1) s = extRay ψ (2a + ((1 : ℤ) : ℝ)) s` runs into a timeout; use `extRay_add_one` (`FDynRaySep`).
3. `test_typology.py` and `test_problems.py`: split the tests by node id over 12 processes on disjoint cores (about 40 s in all).
   A milestone whose text does not start with "Foundations" also needs its first words in `MILESTONE_OBJECTS` (`scripts/typology.py`).
4. Lean trap met in E3 and E4: `rwa [sixthL_zero]` inside an anonymous constructor runs into a timeout; rewrite the goal first, then `exact`.
5. No step of this plan is left. A next series is the owner's choice. A candidate: the same scheme for a general Misiurewicz parameter; still special to i are the base
   (E2: the rays at α from the parameters outside M), the explicit angles, and the star with three rays (`StarData`).
6. At the end: update State here, rebuild the PDF on the branch, push to the branch only. **No merge into `main` after each update**: every push to `main`
   rebuilds the published dependency graph. The owner opens one PR for the whole chain of lemmas. Build the graph locally only
   (`generate_dependency_graph_site.py --output` to a directory outside the repository); do not name the branch `ci/**`, which starts CI.

Pitfall of the last merge: on `main` the pre-commit hook refuses a commit while `docs/mlc_progress_ref.tex` points to a branch. Run `git merge --squash`, then
`python3 scripts/repo_ref.py --ref main`, rebuild the PDF, stage both, and only then make the single commit; check that it succeeded before the push.
