import MlcUnconditional.RayCore
import MlcUnconditional.CoveringHardy
import Mlc.Foundations.FDynEnergyPoint

/-!
# Rings around the copies by rays, and the bounded types apart

* `RayRings c`: nested parameter pieces `P_0 ⊇ P_1 ⊇ ⋯` of copies by rays at `c`, and functions `u_n ≥ 0`, `1` on `cl P_{n+1}` and `0` off `P_n`, of energy at most `E_n`, with `∑ 1/E_n = ∞`. In the language of moduli: the rings between the pieces have moduli with a divergent sum.
* **`locallyConnectedAt_of_rings`**: then `M` is locally connected at `c`. So a bound for the energies that does not depend on the level is enough, and no theorem on rigidity is needed after it.
* `locallyConnectedAt_of_nested`: the same for any nested open sets that contain copies.
* `RayBoundedType c`: the puzzle periods of `c` have no bound, and the quotients of consecutive periods have one.
* `BoundedLink`, `UnboundedLink`: rings at the parameters of bounded type, and at the other parameters of the core. **`locallyConnectedSpace_iff_links`**: together they are equivalent to the local connectivity of `M`.

`BoundedLink` contains what is needed in place of the rigidity theorem for satellite nests of bounded periods (Dudko and Lyubich on paper, Kurik in Lean). These proofs first bound the widths in the dynamical plane (a priori bounds), and then show that a parameter is determined by its copies. The second step is not needed, if the bounds are
known for the parameter plane. The bounds themselves are not proved here.

Nothing of the external project is imported.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.Necklace

open Quadratic

noncomputable section

/-- **Rings around copies at `c`**, by functions of finite energy. -/
def RayRings (c : ℂ) : Prop :=
  ∃ (q : ℕ → ℕ) (C : ∀ n, RayCopy c (q n)) (m : ℕ → ℕ) (u : ℕ → ℂ → ℝ) (E : ℕ → ℝ), (∀ n, closure ((C (n + 1)).para (m (n + 1))) ⊆ (C n).para (m n)) ∧
    (∀ n, ContDiff ℝ 1 (u n) ∧ (∀ z, 0 ≤ u n z) ∧ (∀ z ∈ closure ((C (n + 1)).para (m (n + 1))), u n z = 1) ∧ (∀ z ∉ (C n).para (m n), u n z = 0) ∧ 0 < E n ∧ ∫ z, ‖fderiv ℝ (u n) z‖ ^ 2 ≤ E n) ∧ ¬ Summable fun n => 1 / E n

/-- **The parallel rule for functions.** Functions `u n`, `n < N`, whose gradients live on disjoint sets, have a mean of small energy. -/
lemma exists_mean {u : ℕ → ℂ → ℝ} {E : ℕ → ℝ} (hu : ∀ n, ContDiff ℝ 1 (u n)) (hc : ∀ n, HasCompactSupport (u n)) (hE : ∀ n, 0 < E n) (hen : ∀ n, ∫ z, ‖fderiv ℝ (u n) z‖ ^ 2 ≤ E n)
    (hdis : ∀ z n k, n < k → fderiv ℝ (u k) z ≠ 0 → fderiv ℝ (u n) z = 0) {N : ℕ} (hN : 0 < N) :
    ∃ a : ℕ → ℝ, (∑ n ∈ Finset.range N, a n = 1) ∧ ∫ z, ‖fderiv ℝ (fun z => ∑ n ∈ Finset.range N, a n * u n z) z‖ ^ 2 ≤ 1 / ∑ n ∈ Finset.range N, 1 / E n := by
  set S := ∑ n ∈ Finset.range N, 1 / E n with hS
  have hS0 : 0 < S := Finset.sum_pos (fun n _ => one_div_pos.2 (hE n)) ⟨0, Finset.mem_range.2 hN⟩
  refine ⟨fun n => 1 / E n / S, by rw [← Finset.sum_div, div_self hS0.ne'], ?_⟩
  have hd : ∀ z, fderiv ℝ (fun z => ∑ n ∈ Finset.range N, 1 / E n / S * u n z) z = ∑ n ∈ Finset.range N, (1 / E n / S) • fderiv ℝ (u n) z := fun z => by
    rw [fderiv_fun_sum fun n _ => ((hu n).differentiable one_ne_zero z).const_mul _]
    exact Finset.sum_congr rfl fun n _ => fderiv_const_mul ((hu n).differentiable one_ne_zero z) _
  -- at most one gradient is not `0`
  have hp : ∀ z, ‖fderiv ℝ (fun z => ∑ n ∈ Finset.range N, 1 / E n / S * u n z) z‖ ^ 2 ≤ ∑ n ∈ Finset.range N, (1 / E n / S) ^ 2 * ‖fderiv ℝ (u n) z‖ ^ 2 := fun z => by
    rw [hd]
    have hnn : ∀ n ∈ Finset.range N, 0 ≤ (1 / E n / S) ^ 2 * ‖fderiv ℝ (u n) z‖ ^ 2 := fun n _ => by positivity
    by_cases h0 : ∃ k ∈ Finset.range N, fderiv ℝ (u k) z ≠ 0
    · obtain ⟨k, hk, hk0⟩ := h0
      rw [Finset.sum_eq_single_of_mem k hk fun n _ hnk => by
        rcases lt_or_gt_of_ne hnk with h | h
        · rw [hdis z n k h hk0, smul_zero]
        · have : fderiv ℝ (u n) z = 0 := by_contra fun h' => hk0 (hdis z k n h h')
          rw [this, smul_zero]]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact Finset.single_le_sum hnn hk
    · push Not at h0
      rw [Finset.sum_eq_zero fun n hn => by rw [h0 n hn, smul_zero], norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg hnn
  have hi := fun n => Covering.integrable_energy (hu n) (hc n)
  calc _ ≤ ∫ z, ∑ n ∈ Finset.range N, (1 / E n / S) ^ 2 * ‖fderiv ℝ (u n) z‖ ^ 2 :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) (integrable_finsetSum _ fun n _ => (hi n).const_mul _) (Eventually.of_forall hp)
    _ = ∑ n ∈ Finset.range N, (1 / E n / S) ^ 2 * ∫ z, ‖fderiv ℝ (u n) z‖ ^ 2 := by
        rw [integral_finsetSum _ fun n _ => (hi n).const_mul _]
        exact Finset.sum_congr rfl fun n _ => integral_const_mul _ _
    _ ≤ ∑ n ∈ Finset.range N, 1 / E n / S ^ 2 := Finset.sum_le_sum fun n _ => by
        refine (mul_le_mul_of_nonneg_left (hen n) (by positivity)).trans (le_of_eq ?_)
        have := (hE n).ne'; field_simp
    _ = 1 / S := by rw [← Finset.sum_div, ← hS]; field_simp

/-- **Nested open sets with rings of divergent moduli shrink to a point.** -/
theorem subsingleton_of_nested {P : ℕ → Set ℂ} (hPo : ∀ n, IsOpen (P n)) (hPc : ∀ n, IsCompact (closure (P n))) (hPp : ∀ n, IsPreconnected (P n)) (hnest : ∀ n, closure (P (n + 1)) ⊆ P n) {u : ℕ → ℂ → ℝ} {E : ℕ → ℝ}
    (hu : ∀ n, ContDiff ℝ 1 (u n) ∧ (∀ z, 0 ≤ u n z) ∧ (∀ z ∈ closure (P (n + 1)), u n z = 1) ∧ (∀ z ∉ P n, u n z = 0) ∧ 0 < E n ∧ ∫ z, ‖fderiv ℝ (u n) z‖ ^ 2 ≤ E n) (hdiv : ¬ Summable fun n => 1 / E n) :
    (⋂ n, closure (P n)).Subsingleton := by
  have hanti : Antitone fun n => closure (P n) := antitone_nat_of_succ_le fun n => (hnest n).trans subset_closure
  have hsub : ∀ n k, n < k → P k ⊆ closure (P (n + 1)) := fun n k hnk => subset_closure.trans (hanti hnk)
  have hcs : ∀ n, HasCompactSupport (u n) := fun n => HasCompactSupport.of_support_subset_isCompact (hPc n) fun z hz => subset_closure (by_contra fun h => hz ((hu n).2.2.2.1 z h))
  have hfc : ∀ n, Continuous (fderiv ℝ (u n)) := fun n => (hu n).1.continuous_fderiv one_ne_zero
  -- the gradient of `u n` is `0` on `cl P (n+1)` and off `P n`
  have h1 : ∀ n, ∀ z ∈ closure (P (n + 1)), fderiv ℝ (u n) z = 0 := fun n z hz => by
    refine closure_minimal (fun y hy => ?_) (isClosed_eq (hfc n) continuous_const) hz
    have h2 : u n =ᶠ[𝓝 y] fun _ => 1 := by filter_upwards [(hPo (n + 1)).mem_nhds hy] with w hw using (hu n).2.2.1 w (subset_closure hw)
    show fderiv ℝ (u n) y = 0
    rw [h2.fderiv_eq, fderiv_const_apply]
  have h2 : ∀ n, ∀ z ∉ P n, fderiv ℝ (u n) z = 0 := fun n z hz => by
    refine IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [(hu n).2.2.2.1 z hz]; exact (hu n).2.1 y
  have hdis : ∀ z n k, n < k → fderiv ℝ (u k) z ≠ 0 → fderiv ℝ (u n) z = 0 := fun z n k hnk hk => h1 n z (hsub n k hnk (by_contra fun h => hk (h2 k z h)))
  obtain ⟨R, hR⟩ := (hPc 0).isBounded.subset_closedBall 0
  have hsum := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => (one_div_pos.2 (hu n).2.2.2.2.1).le).1 hdiv
  refine subsingleton_of_small_energy (r := max R 1) (lt_max_of_lt_right one_pos) (isPreconnected_iInter_antitone hanti hPc fun n => (hPp n).closure) fun ε hε => ?_
  obtain ⟨N, hN, hN0⟩ := ((hsum.eventually_ge_atTop (1 / ε)).and (eventually_gt_atTop 0)).exists
  obtain ⟨a, ha, hae⟩ := exists_mean (fun n => (hu n).1) hcs (fun n => (hu n).2.2.2.2.1) (fun n => (hu n).2.2.2.2.2) hdis hN0
  refine ⟨_, ContDiff.sum fun n _ => contDiff_const.mul (hu n).1, fun z hz => ?_, fun z hz => ?_, hae.trans ?_⟩
  · refine Finset.sum_eq_zero fun n _ => ?_
    rw [(hu n).2.2.2.1 z fun h => ?_, mul_zero]
    have h3 := mem_closedBall_zero_iff.1 (hR (hanti (Nat.zero_le n) (subset_closure h)))
    linarith [le_max_left R 1]
  · rw [← ha]
    exact Finset.sum_congr rfl fun n _ => by rw [(hu n).2.2.1 z (mem_iInter.1 hz (n + 1)), mul_one]
  · rw [one_div_le (lt_of_lt_of_le (by positivity) hN) hε]; exact hN

/-- **Rings around sets that contain copies at `c` give local connectivity.** The sets need not be parameter pieces. -/
theorem locallyConnectedAt_of_nested {c : ℂ} (hc : c ∈ MandelbrotSet) {P : ℕ → Set ℂ} (hPo : ∀ n, IsOpen (P n)) (hPc : ∀ n, IsCompact (closure (P n))) (hPp : ∀ n, IsPreconnected (P n)) (hnest : ∀ n, closure (P (n + 1)) ⊆ P n)
    (hcP : ∀ n, c ∈ P n) (hcopy : ∀ n, ∃ (q : ℕ) (C : RayCopy c q), C.carrier ⊆ closure (P n)) {u : ℕ → ℂ → ℝ} {E : ℕ → ℝ}
    (hu : ∀ n, ContDiff ℝ 1 (u n) ∧ (∀ z, 0 ≤ u n z) ∧ (∀ z ∈ closure (P (n + 1)), u n z = 1) ∧ (∀ z ∉ P n, u n z = 0) ∧ 0 < E n ∧ ∫ z, ‖fderiv ℝ (u n) z‖ ^ 2 ≤ E n) (hdiv : ¬ Summable fun n => 1 / E n) :
    Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ := by
  have hpt := subsingleton_of_nested hPo hPc hPp hnest hu hdiv
  have hanti : Antitone fun n => closure (P n) := antitone_nat_of_succ_le fun n => (hnest n).trans subset_closure
  refine locallyConnectedAt_of_small hc fun ε hε => ?_
  have hcm : ∀ n, c ∈ closure (P n) := fun n => subset_closure (hcP n)
  obtain ⟨n, hn⟩ : ∃ n, closure (P n) ⊆ ball c (ε / 4) := exists_subset_nhds_of_isCompact hanti.directed_ge hPc (isOpen_ball.mem_nhdsSet.2 fun z hz => by
    rw [hpt hz (mem_iInter.2 hcm)]; exact mem_ball_self (by positivity))
  obtain ⟨q, C, hC⟩ := hcopy n
  refine ⟨q, C, ?_⟩
  have h4 := (diam_mono (hC.trans hn) isBounded_ball).trans (diam_ball (by positivity))
  linarith

/-- **Rings with moduli of divergent sum give local connectivity.** -/
theorem locallyConnectedAt_of_rings {c : ℂ} (hc : c ∈ MandelbrotSet) (h : RayRings c) : Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ := by
  obtain ⟨q, C, m, u, E, hnest, hu, hdiv⟩ := h
  exact locallyConnectedAt_of_nested hc (fun n => (C n).isOpen_para (m n)) (fun n => (C n).fam.isCompact_closure_famParaPiece (C n).pos (m n)) (fun n => isPreconnected_connectedComponentIn) hnest
    (fun n => (C n).self_mem_para _) (fun n => ⟨_, C n, iInter_subset _ (m n)⟩) hu hdiv

/-- A bump function at every scale, with one energy. -/
lemma exists_scaled_bump : ∃ E > 0, ∀ (c : ℂ) (r : ℝ), 0 < r → ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ (∀ z, 0 ≤ u z) ∧ (∀ z ∈ closedBall c (r / 8), u z = 1) ∧ (∀ z ∉ ball c (r / 2), u z = 0) ∧ ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ E := by
  let B : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨(∫ z, ‖fderiv ℝ B z‖ ^ 2) + 1, add_pos_of_nonneg_of_pos (integral_nonneg fun _ => sq_nonneg _) one_pos, fun c r hr => ?_⟩
  have hB : ContDiff ℝ 1 B := B.contDiff (n := 1)
  have hn : ∀ z, ‖r⁻¹ • (z - c)‖ = dist z c / r := fun z => by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← dist_eq_norm]; field_simp
  refine ⟨fun z => B (r⁻¹ • (z - c)), hB.comp ((contDiff_id.sub contDiff_const).const_smul _), fun z => B.nonneg, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · refine B.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    rw [hn, div_le_iff₀ hr]
    have := mem_closedBall.1 hz
    show dist z c ≤ 1 / 4 * r; linarith
  · refine B.zero_of_le_dist ?_
    rw [dist_zero_right, hn, le_div_iff₀ hr]
    have : r / 2 ≤ dist z c := not_lt.1 fun h => hz (mem_ball.2 h)
    show 1 / 2 * r ≤ dist z c; linarith
  · have hfd : ∀ z, fderiv ℝ (fun z => B (r⁻¹ • (z - c))) z = r⁻¹ • fderiv ℝ B (r⁻¹ • (z - c)) := fun z => by
      have h1 : HasFDerivAt (fun z : ℂ => r⁻¹ • (z - c)) (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) z := HasFDerivAt.fun_const_smul ((hasFDerivAt_id z).sub_const c) r⁻¹
      have h2 : HasFDerivAt B (fderiv ℝ B (r⁻¹ • (z - c))) (r⁻¹ • (z - c)) := (hB.differentiable one_ne_zero _).hasFDerivAt
      rw [show (fun z => B (r⁻¹ • (z - c))) = B ∘ fun z : ℂ => r⁻¹ • (z - c) from rfl, (h2.comp z h1).fderiv]
      ext <;> simp
    have e : ∀ z, ‖fderiv ℝ (fun z => B (r⁻¹ • (z - c))) z‖ ^ 2 = (r⁻¹) ^ 2 * (fun w => ‖fderiv ℝ B (r⁻¹ • w)‖ ^ 2) (z - c) := fun z => by
      rw [hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), mul_pow]
    simp_rw [e]
    rw [integral_const_mul, integral_sub_right_eq_self (fun w => ‖fderiv ℝ B (r⁻¹ • w)‖ ^ 2) c, Measure.integral_comp_inv_smul volume (fun w => ‖fderiv ℝ B w‖ ^ 2) r, Complex.finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_mul]
    linarith

/-- If `M` is locally connected, there are rings at every parameter with unbounded puzzle periods. -/
theorem rayRings_of_locallyConnectedSpace (h : LocallyConnectedSpace MandelbrotSet) {c : ℂ} (hc : c ∈ MandelbrotSet) (hunb : ∀ D, ∃ q, D < q ∧ PuzzlePeriod c q) : RayRings c := by
  obtain ⟨q, C, m, r, -, hr⟩ := exists_sparse h hc hunb
  obtain ⟨E, hE, hu⟩ := exists_scaled_bump
  choose u h1 h2 h3 h4 h5 using fun n => hu c (r n) (hr n).1
  refine ⟨q, C, m, u, fun _ => E, fun n => ?_, fun n => ⟨h1 n, h2 n, fun z hz => h3 n z (ball_subset_closedBall ((hr n).2.2 hz)), fun z hz => h4 n z fun h => hz ((hr n).2.1 (ball_subset_ball (by have := (hr n).1; linarith) h)), hE, h5 n⟩, fun hs => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hr n
    exact a3.trans ((ball_subset_ball (by linarith)).trans a2)
  · exact (one_div_pos.2 hE).ne' ((summable_const_iff _).1 hs)

/-- **Bounded type, by rays**: unbounded puzzle periods, with bounded quotients of consecutive ones. -/
def RayBoundedType (c : ℂ) : Prop :=
  (∀ D, ∃ q, D < q ∧ PuzzlePeriod c q) ∧ ∃ b, ∀ p q, PuzzlePeriod c p → PuzzlePeriod c q → p < q → (∀ q', PuzzlePeriod c q' → q' ≤ p ∨ q ≤ q') → q ≤ b * p

/-- **The first link by rays**: rings at the parameters of bounded type. -/
def BoundedLink : Prop := ∀ c ∈ MandelbrotSet, RayBoundedType c → RayRings c

/-- **The second link by rays**: rings at the other parameters of the core. -/
def UnboundedLink : Prop := ∀ c ∈ MandelbrotSet, RayCore c → ¬ RayBoundedType c → RayRings c

/-- **What is left, in two parts**, together equivalent to the local connectivity of `M`. The proof uses nothing of the external project. -/
theorem locallyConnectedSpace_iff_links : LocallyConnectedSpace MandelbrotSet ↔ BoundedLink ∧ UnboundedLink := by
  refine ⟨fun h => ⟨fun c hc hb => rayRings_of_locallyConnectedSpace h hc hb.1, fun c hc hcore _ => rayRings_of_locallyConnectedSpace h hc hcore.1⟩, fun ⟨h1, h2⟩ => ?_⟩
  rw [Research.locallyConnectedSpace_iff_pointwise]
  rintro ⟨c, hc⟩
  by_cases hb : RayBoundedType c
  · exact locallyConnectedAt_of_rings hc (h1 c hc hb)
  by_cases hcore : RayCore c
  · exact locallyConnectedAt_of_rings hc (h2 c hc hcore hb)
  · exact locallyConnectedAt_of_not_core hc hcore

end

end MLC.Necklace
