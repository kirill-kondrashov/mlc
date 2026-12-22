# Plan: close Lemma T at the tip c = −2 (question Q37)

For the next agent or contributor. The earlier session plans (kept outside the repository) are merged here.
Lemma T at c = −2 is the local connectivity of M at c, `realization_sandwich` (`Mlc/Research/TransferTight.lean`): it needs an
open U ∋ c, U ⊆ ball c ε, with U ∩ M connected (`nonempty_parameterRealization_of_openBasis`). Lean/Mathlib v4.36.0.

## State (update 164)

Series branch `lemma_t_tip_neg_two_series` (updates 155–161, merged into `main`); the series continues on the branch
`lemma_t_tip_neg_two_g2` (update 164; 162–163 are on other subjects). All without `sorry`, on the three standard axioms:

* 155–156: the dynamical half of the Douady–Hubbard matching: `FDynLocalInverse`, `FDynRayExtension` (`exists_extended_pair`),
  `FDynCurveSep`, `FDynExtNorm`, `FDynSideStable` (`side_stable`), `FDynSectorJoin`, `FDynAngleMatch`
  (`side_locally_constant_of_ne`: the local step of the clopen argument).
* 157 `FDynSideClopen` (`side_clopen`); 158 `FDynWakeConnected`, `FDynWakeRays` (`isPreconnected_diff_two_paraRays`);
  159 `FDynWakeClopen` (`paraRays_land_together`: the parameter rays θ_n, 1 − θ_n land together, given `SideData` at every
  parameter of M in the wake off a finite set and exterior parameters on both sides).
* 160 `FDynSqrtLift`, `FDynSectorPullback` (the pull-back step F8: `rays_land_together_of_side`, `exists_land_together_of_sideIn`).
* 161 `Mlc/Research/ThirdRaysInWake.lean`, `WakeInduction.lean` (G1: `third_rays_repelling_of_mem_closure_wake`,
  `exists_third_rays_data_second_wake`, `finite_misiurewiczTail`, `ne_and_deriv_ne_of_fixed_image`, **`sideData_of_sideIn`**).
* 164 `Mlc/Research/TipWakes.lean` (G1′–G3 and the real x_n of G4): **`exists_tipWakes`**: x : ℕ → ℂ with, for n ≥ 2, `TipWake W_2 n (x n)`
  (`land₁`, `land₂`, `sub : W_n ⊆ W_2`, `side`: SideIn θ_n (1 − θ_n) at every c ∈ M ∩ W_n off Z_n; `conj_eq`: x_n real), W_{n+1} ⊆ W_n, and
  `∃ z, ThirdsAt c z` (rays 1/3, 2/3 at a repelling fixed point) for c ∈ M ∩ cl W_2. Reusable: `sideIn_of_wake`, `wake_subset_wake`,
  `landing_succ_ne`, `TipWake.mem_closure`, `exists_paraRay_not_mem_finite`.
* Earlier: `HalfLimb`, `CuspRays`, `HalfRootRays`, `SecondWakeRoot` (`five_twelfths_lands_real`: W_2 = wake(5/12, 7/12, x_2),
  x_2 ≈ −1.5437), `ChebyshevJulia` (`dynRay_neg_two_lands`).

## Notation

θ_n = 1/2 − 1/(3·2^n) (`thetaN`), 3/8 < θ_n < 1/2 for n ≥ 2, 2θ_n − 1/2 = θ_{n−1}, 3/2 − 2θ_n = 1 − θ_{n−1}
(`thetaN_bounds`, `two_mul_thetaN_sub`). Pair P_n = (θ_n, 1 − θ_n), preperiod k = n, period p = 2, the images are 2/3, 1/3 mod 1.
W_n = wake(θ_n, 1 − θ_n, x_n) ∋ −2. Z_n = `misiurewiczTail n` = {c : ∃ k ≤ n, f_c^{k+2}(c) = f_c^k(c)} (finite). The only parabolic
parameters of period dividing 2 are 1/4 and −3/4, both outside cl W_n for n ≥ 2.

## Remaining: Step D

The induction is closed; the points of Z_n were removed at every level (Z_n ⊆ Z_{n+1}) and their side is never needed.

* **D1 (−2 ∈ W_n, K).** −2 ∈ cl W_n (`neg_two_mem_closure_wake`); M ∩ cl W_{n+1} ⊆ W_{n+1} ∪ {x_{n+1}} ⊆ W_n (`frontier_wake_subset`,
  `mem_wake_of_tendsto` with x_{n+1} ≠ x_n: extract this from the proof of `TipWake.succ`). So K = ⋂ M ∩ cl W_n is compact, connected (nested,
  `isPreconnected_mandelbrot_inter_closure_wake`), contains −2 and lies in every W_n.
* **D2 (K ⊆ {−2} ∪ ⋃ Z_n).** Let c ∈ K ∖ ⋃ Z_n: SideIn at all levels n ≥ 2, and at level 1 (the pair 1/3, 2/3: inside the proof of
  `exists_tipWake_two`, to be extracted as a lemma). Let z be the fixed point of `ThirdsAt`, P_n the side of 1/2 of the pair θ_n, h(w) = −f(w). Then
  h maps P_{n+1} into P_n, so h^k(c) = −f^k(c) ∈ P_1 for k ≥ 1: the points f^k(c), k ≥ 1, stay in Q = −P_1, the piece of the ray 0 bounded by the
  rays 1/6, 5/6 at −z. Claim: then f(c) = β (landing point of the ray 0), so c = −β (c = β is excluded: c would be fixed, c ∈ Z_0) and
  c² + 2c = 0, c = −2 (0 ∉ cl W_2). Two routes for the claim:
  (a) `puzzle_shrinks_of_nonrecurrent` (`FDynPuzzleShrink`) for y = f(c), m = 1, with the ray datum 1/3, 2/3: its `hint` should hold, since the
  depth-1 piece Q has closure off the rays 1/3, 2/3 (to be checked in Lean, as is `y ∈ domain N`); the conclusion is about connected subsets of
  ⋂ P_j(y), so a connected set containing f(c) and β is needed (nested closures of the pieces);
  (b) by hand: f is injective on Q and cl Q ∩ K(f) ⊆ f(Q), the inverse branch G : f(Q) → Q lowers the potential, so its iterates are bounded on a
  sublevel set, `montel_of_bounded` and the attracting fixed point β of G give G^k → β uniformly on the compact set cl Q ∩ K(f).
* **D3.** K ∖ {−2} is countable, a countable preconnected subset of ℂ is a point, so K = {−2}; by compactness M ∩ cl W_n ⊆ ball (−2) ε for some n,
  and `locallyConnectedAt_of_shrinking_wakes` gives local connectivity of M at −2 (closed form).
* **D4 (open form, for `nonempty_parameterRealization_of_openBasis`).** U = W_n ∩ ball must have U ∩ M connected: show M ∩ W_n connected, that is, x_n
  does not cut M ∩ cl W_n (only two rays land at x_n from outside; the sector (θ_n, 1 − θ_n) is connected). Not designed in detail yet.
  M ∩ W_n ⊆ ball ε suffices together with U = W_n ∩ ball (−2) ε, since then U ∩ M = W_n ∩ M.

Order: D1 + D2 in one or two updates, D3 with them, D4 last.

## Rules

* One branch per series of lemmas; merging into `main` only when
  the owner says so. Replies to reviews are untracked drafts in the repository root (listed in `.git/info/exclude`): one line per
  paragraph, never `_*` in inline math.
* Builds: `LEAN_NUM_THREADS=10 taskset -c 1-10 nice lake build Mlc.Foundations.FDynAngleMatch` (one module; core 0 stays free); axioms: `#print axioms`
  in a scratch file run with `lake env lean`. New foundations go in a new `Mlc/Foundations/FDyn*.lean` imported in `Mlc/Foundations.lean`
  (declarations there are roots of the dependency graph automatically). A new `Mlc/Research/*.lean` needs: `Mlc.lean`, its unused
  results in the root lists of `scripts/programme.py` (`NEST_ROOTS`), and the `Obj` list of `scripts/typology.py`.
* Before a commit: `lake build Mlc`; `taskset -c 1-10 nice python3 scripts/generate_dependency_graph_site.py --output /tmp/mlc_site`;
  `taskset -c 11-12 nice python3 -m pytest -q scripts/test_typology.py scripts/test_programme_questions.py scripts/test_progress_ledger.py
  scripts/test_problems.py` (`git add` the new files first; about 2 minutes).
* Registration of an update (a commit with Lean sources must add a milestone, else the hook refuses): the regex of the theorem and the
  milestone tuple in `scripts/progress_report.py` (`FOUNDATION_THEOREMS`: plain `theorem name`, one regex per milestone); the Q37 "done:"
  bullet, the "missing:" bullet and the `lean` list in `docs/programme/questions.json`; the paragraph before "Missing:" in
  `docs/mlc_progress.tex`. Then `PROGRESS_TITLE=… PROGRESS_NOTE=… taskset -c 1-10 nice python3 scripts/check_progress.py`, `git commit`, `git push`.
* The PDF after an update: `PYTHONPATH=scripts python3 scripts/progress_report.py --output /tmp/pr`; copy
  `progress_{commits,routes,types,necklace_claims,necklace_towers,subsets}.tex` to `docs/mlc_progress_*.tex` (keep `progress_problems.tex`);
  `programme_questions.py --diagram docs/mlc_progress_programme_diagram.tex --table docs/mlc_progress_questions.tex`;
  `bibliography.py --tex docs/mlc_progress_bibliography.tex --counts-tex docs/mlc_progress_bibliography_counts.tex`;
  `literature_scan.py --no-fetch --tex docs/mlc_progress_literature.tex`; `python3 scripts/repo_ref.py --ref main` (on a series branch without `--ref`: the
  links then point to the commit HEAD; push first so links do not 404); `xelatex` three times on cores 11–12; `git add docs/mlc_progress.pdf docs/mlc_progress_ref.tex`; commit "Rebuild the report with update N".
* Lean tips: `JoinedIn F x y` is `∃ γ : Path x y, ∀ t, γ t ∈ F` (`obtain ⟨γ, hγ⟩`); implicit binders stay implicit after `have h := @thm …`,
  so call the theorem inline; `extRay_add_int ψ θ k s` and `dynRay_add_int` exist; `MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff` and
  `iterate_eq_of_critical` are in the `Form` namespace.
