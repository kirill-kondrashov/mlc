# Plan: close Lemma T at the tip c = −2 (question Q37)

For the next agent or contributor. The earlier session plans (kept outside the repository) are merged here.
Lemma T at c = −2 is the local connectivity of M at c, `realization_sandwich` (`Mlc/Research/TransferTight.lean`): it needs an
open U ∋ c, U ⊆ ball c ε, with U ∩ M connected (`nonempty_parameterRealization_of_openBasis`). Lean/Mathlib v4.36.0.

## State (update 161)

Series branch `lemma_t_tip_neg_two_series` (merged into `main`). Updates 155–161, all without `sorry`, on the three standard axioms:

* 155–156: the dynamical half of the Douady–Hubbard matching: `FDynLocalInverse`, `FDynRayExtension` (`exists_extended_pair`),
  `FDynCurveSep`, `FDynExtNorm`, `FDynSideStable` (`side_stable`), `FDynSectorJoin`, `FDynAngleMatch`
  (`side_locally_constant_of_ne`: the local step of the clopen argument).
* 157 `FDynSideClopen` (`side_clopen`); 158 `FDynWakeConnected`, `FDynWakeRays` (`isPreconnected_diff_two_paraRays`);
  159 `FDynWakeClopen` (`paraRays_land_together`: the parameter rays θ_n, 1 − θ_n land together, given `SideData` at every
  parameter of M in the wake off a finite set and exterior parameters on both sides).
* 160 `FDynSqrtLift`, `FDynSectorPullback` (the pull-back step F8: `rays_land_together_of_side`, `exists_land_together_of_sideIn`).
* 161 `Mlc/Research/ThirdRaysInWake.lean`, `WakeInduction.lean` (G1: `third_rays_repelling_of_mem_closure_wake`,
  `exists_third_rays_data_second_wake`, `finite_misiurewiczTail`, `ne_and_deriv_ne_of_fixed_image`, **`sideData_of_sideIn`**).
* Earlier: `HalfLimb`, `CuspRays`, `HalfRootRays`, `SecondWakeRoot` (`five_twelfths_lands_real`: W_2 = wake(5/12, 7/12, x_2),
  x_2 ≈ −1.5437), `ChebyshevJulia` (`dynRay_neg_two_lands`).

## Notation

θ_n = 1/2 − 1/(3·2^n) (`thetaN`), 3/8 < θ_n < 1/2 for n ≥ 2, 2θ_n − 1/2 = θ_{n−1}, 3/2 − 2θ_n = 1 − θ_{n−1}
(`thetaN_bounds`, `two_mul_thetaN_sub`). Pair P_n = (θ_n, 1 − θ_n), preperiod k = n, period p = 2, the images are 2/3, 1/3 mod 1.
W_n = wake(θ_n, 1 − θ_n, x_n) ∋ −2. Z_n = `misiurewiczTail n` = {c : ∃ k ≤ n, f_c^{k+2}(c) = f_c^k(c)} (finite). The only parabolic
parameters of period dividing 2 are 1/4 and −3/4, both outside cl W_n for n ≥ 2.

## Remaining: the induction (G2–G4)

* **G1′ (third rays on all of M ∩ cl W_{n−1}).** `third_rays_repelling_of_mem_closure_wake` needs −2 ∈ cl W, 1/4, −3/4 ∉ cl W.
  Prove W_{n−1} ⊆ W_2 (nesting; the rays and landing points of P_{n−1} lie in W_2) so that cl W_{n−1} ⊆ cl W_2, and apply
  `exists_third_rays_data_second_wake`.
* **G2 (the side of c ∈ M ∩ W_n).** `paraRays_land_together` at level n gives x_n. Then on V = W_n ∖ (Z_n-points) apply `side_clopen`
  (`SideData` from `sideData_of_sideIn` needs `SideIn P_{n−1}` at c: this is the induction hypothesis). V is preconnected
  (`isPreconnected_diff_two_paraRays`-style or `IsPreconnected.diff_finite_of_isOpen`); the exterior parameter ray φ ∈ (θ_n, 1 − θ_n)
  fixes the side ⇒ `SideIn θ_n (1 − θ_n) θ_n (1 − θ_n) c` for c ∈ M ∩ W_n off Z_n. Z_n ⊆ Z_{n+1}, so no crossing of Z is needed.
* **G3 (position).** The rays θ_n, 1 − θ_n and their landing points lie in W_{n−1}; exterior parameters in both sectors of W_{n−1}
  (paraRay φ 2 with φ ∈ (θ_{n−1}, θ_n) and φ ∈ (θ_n, 1 − θ_n)). Base case n = 2: `five_twelfths_lands_real`, with the side of
  M ∩ W_2 from G2 at n = 2 (`SideData_2` from the third rays, Together_2 from the rays 5/12, 7/12, or Chebyshev at c = −2).
* **G4.** x_n real (conjugate parameter rays are the mirror angles, `FDynConj`), W_{n+1} ⊆ W_n, ⋂ W_n ∩ M = {−2}, then **Step D**
  (shrinking, open form: `locallyConnectedAt_of_shrinking_wakes`, connectedness of M ∩ W_n: `isPreconnected_mandelbrot_inter_closure_wake`).
* The open problem at Z: the sides of c ∈ Z_n are not covered by `side_stable` (it needs `hd`); the plan avoids it (Z is put into the
  finite exceptional set at every level), but the pull-back at level n + 1 needs the side at all c ∈ M ∩ W_{n+1}.

## Rules

* Commits: **no `Co-authored-by` trailer** (the owner's standing rule). One branch per series of lemmas; merging into `main` only when
  the owner says so. Replies to reviews are untracked drafts in the repository root (listed in `.git/info/exclude`): one line per
  paragraph, never `_*` in inline math.
* Builds: `LEAN_NUM_THREADS=10 taskset -c 0-9 nice lake build Mlc.Foundations.FDynAngleMatch` (one module); axioms: `#print axioms`
  in a scratch file run with `lake env lean`. New foundations go in a new `Mlc/Foundations/FDyn*.lean` imported in `Mlc/Foundations.lean`
  (declarations there are roots of the dependency graph automatically). A new `Mlc/Research/*.lean` needs: `Mlc.lean`, its unused
  results in the root lists of `scripts/programme.py` (`NEST_ROOTS`), and the `Obj` list of `scripts/typology.py`.
* Before a commit: `lake build Mlc`; `taskset -c 0-9 nice python3 scripts/generate_dependency_graph_site.py --output /tmp/mlc_site`;
  `taskset -c 10-11 nice python3 -m pytest -q scripts/test_typology.py scripts/test_programme_questions.py scripts/test_progress_ledger.py
  scripts/test_problems.py` (`git add` the new files first; about 2 minutes).
* Registration of an update (a commit with Lean sources must add a milestone, else the hook refuses): the regex of the theorem and the
  milestone tuple in `scripts/progress_report.py` (`FOUNDATION_THEOREMS`: plain `theorem name`, one regex per milestone); the Q37 "done:"
  bullet, the "missing:" bullet and the `lean` list in `docs/programme/questions.json`; the paragraph before "Missing:" in
  `docs/mlc_progress.tex`. Then `PROGRESS_TITLE=… PROGRESS_NOTE=… taskset -c 0-10 nice python3 scripts/check_progress.py`, `git commit`, `git push`.
* The PDF after an update: `PYTHONPATH=scripts python3 scripts/progress_report.py --output /tmp/pr`; copy
  `progress_{commits,routes,types,necklace_claims,necklace_towers,subsets}.tex` to `docs/mlc_progress_*.tex` (keep `progress_problems.tex`);
  `programme_questions.py --diagram docs/mlc_progress_programme_diagram.tex --table docs/mlc_progress_questions.tex`;
  `bibliography.py --tex docs/mlc_progress_bibliography.tex --counts-tex docs/mlc_progress_bibliography_counts.tex`;
  `literature_scan.py --no-fetch --tex docs/mlc_progress_literature.tex`; `python3 scripts/repo_ref.py --ref main` (push first so links do not
  404); `xelatex` three times on cores 10–11; `git add docs/mlc_progress.pdf docs/mlc_progress_ref.tex`; commit "Rebuild the report with update N".
* Lean tips: `JoinedIn F x y` is `∃ γ : Path x y, ∀ t, γ t ∈ F` (`obtain ⟨γ, hγ⟩`); implicit binders stay implicit after `have h := @thm …`,
  so call the theorem inline; `extRay_add_int ψ θ k s` and `dynRay_add_int` exist; `MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff` and
  `iterate_eq_of_critical` are in the `Form` namespace.
