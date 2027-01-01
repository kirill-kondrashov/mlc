import MlcUnconditional.OuterRing
import MlcUnconditional.DiscDomains

/-!
# The outer boundary of the unit disc as a hole

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 11, "Setting", for quadratic-like maps. No code of Kurik, no result of Jaswal.

A quadratic-like map can be written in a coordinate in which its range is the unit disc. Here the outer boundary is the unit circle.

* `exists_ringCov_circle`: the annular covering of the disc without finitely many continua at the unit circle.
* **`exists_outerSystem_disc`**: the covering by the half plane with infinity over the unit circle.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles

noncomputable section

variable {k : ℕ} {K : Fin k → Set ℂ}

/-- The surface in the unit disc. -/
def discSurface (K : Fin k → Set ℂ) : Set ℂ := ball 0 1 \ ⋃ i, K i

/-- The holes with the unit circle, which has the number `0`. -/
def withCircle (K : Fin k → Set ℂ) : Fin (k + 1) → Set ℂ := Fin.cons (sphere 0 1) K

lemma isOpen_discSurface (hK : ∀ i, IsCompact (K i)) : IsOpen (discSurface K) := isOpen_ball.sdiff (isCompact_iUnion hK).isClosed

/-- **The annular covering at the unit circle.** -/
theorem exists_ringCov_circle (h1 : 1 ≤ k) (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nontrivial) (hKD : ∀ i, K i ⊆ ball 0 1) : ∃ Q, RingCov (discSurface K) (sphere 0 1) Q := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set i₁ : Fin k := ⟨0, by omega⟩
  -- the bushes are in a smaller disc
  obtain ⟨ρ, hρ0, hρ1, hKρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ i, K i ⊆ closedBall 0 ρ := by
    have hU : IsCompact (⋃ i, K i) := isCompact_iUnion hK
    have hUn : (⋃ i, K i).Nonempty := (hKn i₁).nonempty.mono (subset_iUnion K i₁)
    obtain ⟨x, hx, hmax⟩ := hU.exists_isMaxOn hUn continuous_norm.continuousOn
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 (hKD i hi)
    refine ⟨max ‖x‖ (1 / 2), lt_max_of_lt_right (by norm_num), max_lt hx1 (by norm_num), fun j z hz => mem_closedBall_zero_iff.2 ?_⟩
    exact (hmax (mem_iUnion.2 ⟨j, hz⟩)).trans (le_max_left _ _)
  set a := -Real.log ρ / (2 * Real.pi) with ha
  have ha0 : 0 < a := div_pos (neg_pos.2 (Real.log_neg hρ0 hρ1)) h2pi
  set P : ℂ → ℂ := fun w => exp (2 * Real.pi * I * w) with hP
  have hPd : Differentiable ℂ P := by fun_prop
  have hPn : ∀ w, ‖P w‖ = Real.exp (-(2 * Real.pi * w.im)) := fun w => by
    simp only [hP, norm_exp]; congr 1; simp [mul_re, mul_im]
  have hP1 : ∀ w, P (w + 1) = P w := fun w => by simp only [hP]; rw [mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
  have hPρ : ∀ w ∈ strip a, ρ < ‖P w‖ ∧ ‖P w‖ < 1 := fun w hw => by
    have h0 : 0 < w.im := hw.1
    have h3 := (lt_div_iff₀ h2pi).1 (show w.im < -Real.log ρ / (2 * Real.pi) from hw.2)
    rw [hPn]
    refine ⟨?_, Real.exp_lt_one_iff.2 (by nlinarith)⟩
    rw [← Real.log_lt_iff_lt_exp hρ0]; linarith
  have hPY : MapsTo P (strip a) (discSurface K) := fun w hw => by
    obtain ⟨h3, h4⟩ := hPρ w hw
    refine ⟨mem_ball_zero_iff.2 h4, fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    linarith [mem_closedBall_zero_iff.1 (hKρ i hi)]
  have hsn : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  -- the distance to the circle
  have hdist : ∀ y : ℂ, ‖y‖ < 1 → infDist y (sphere 0 1) ≤ 1 - ‖y‖ ∧ 1 - ‖y‖ ≤ infDist y (sphere 0 1) := fun y hy => by
    constructor
    · by_cases h0 : y = 0
      · rw [h0, norm_zero, sub_zero]
        exact (infDist_le_dist_of_mem (show (1 : ℂ) ∈ sphere (0 : ℂ) 1 by simp)).trans (by simp)
      · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 h0
        have hm : ((‖y‖⁻¹ : ℝ) : ℂ) * y ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]
        refine (infDist_le_dist_of_mem hm).trans (le_of_eq ?_)
        have e : y - ((‖y‖⁻¹ : ℝ) : ℂ) * y = ((1 - ‖y‖⁻¹ : ℝ) : ℂ) * y := by push_cast; ring
        have h1 : 1 ≤ ‖y‖⁻¹ := (one_le_inv₀ (norm_pos_iff.2 h0)).2 hy.le
        rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith), neg_sub, sub_mul, inv_mul_cancel₀ hn, one_mul]
    · refine (le_infDist hsn).2 fun z hz => ?_
      have h2 := norm_sub_norm_le z y
      rw [mem_sphere_zero_iff_norm.1 hz] at h2
      rw [dist_comm, dist_eq_norm]; exact h2
  refine exists_ringCov_of_ring (isOpen_discSurface hK) (isBounded_ball.subset sdiff_subset) (isCompact_sphere 0 1) hsn (disjoint_left.2 fun z hz h => ?_) (hKn i₁) (disjoint_left.2 fun z hz h => h.2 (mem_iUnion.2 ⟨i₁, hz⟩)) ha0 hPd.differentiableOn hPY (fun w _ => hP1 w) (fun w _ v _ e => ?_) (fun ε hε => ?_) (fun η hη => ?_) one_ne_zero fun z₁ hz₁ => ?_
  · have h3 := mem_ball_zero_iff.1 h.1
    rw [mem_sphere_zero_iff_norm.1 hz] at h3; exact lt_irrefl _ h3
  · obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e.symm
    refine ⟨n, mul_left_cancel₀ two_pi_I_ne_zero ?_⟩
    linear_combination hn
  · -- points of small height are near the circle
    refine ⟨ε / (2 * Real.pi), by positivity, fun w hw hwi => ?_⟩
    have h3 := (hdist _ (hPρ w hw).2).1
    have h4 := Real.add_one_le_exp (-(2 * Real.pi * w.im))
    rw [← hPn] at h4
    have h5 := (lt_div_iff₀ h2pi).1 hwi
    linarith
  · -- points near the circle are covered
    set m := max ρ (Real.exp (-(2 * Real.pi * η))) with hm
    have hm1 : m < 1 := max_lt hρ1 (Real.exp_lt_one_iff.2 (by nlinarith))
    refine ⟨1 - m, by linarith, fun y hy hlt => ?_⟩
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy.1
    have h3 : m < ‖y‖ := by linarith [(hdist y hy1).2]
    have hy0 : 0 < ‖y‖ := (hρ0.trans_le (le_max_left _ _)).trans h3
    have hyn : y ≠ 0 := norm_pos_iff.1 hy0
    have hPw : P (log y / (2 * Real.pi * I)) = y := by simp only [hP]; rw [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hyn]
    have h4 := hPn (log y / (2 * Real.pi * I))
    rw [hPw] at h4
    generalize log y / (2 * Real.pi * I) = w at hPw h4
    have h5 : Real.log ‖y‖ = -(2 * Real.pi * w.im) := by rw [h4, Real.log_exp]
    have h6 : Real.log ‖y‖ < 0 := Real.log_neg hy0 hy1
    have h7 : Real.log ρ < Real.log ‖y‖ := Real.log_lt_log hρ0 ((le_max_left _ _).trans_lt h3)
    have h8 : -(2 * Real.pi * η) < Real.log ‖y‖ := (Real.lt_log_iff_exp_lt hy0).2 ((le_max_right _ _).trans_lt h3)
    refine ⟨w, ⟨by nlinarith, (lt_div_iff₀ h2pi).2 (by linarith)⟩, by nlinarith, hPw⟩
  · -- the ring goes once around the points of a bush
    have hz₁ρ : ‖z₁‖ ≤ ρ := mem_closedBall_zero_iff.1 (hKρ i₁ hz₁)
    have hP0 : ∀ w, P w ≠ 0 := fun w => exp_ne_zero _
    have hslit : ∀ w ∈ strip a, 1 - z₁ / P w ∈ slitPlane := fun w hw => by
      left
      have h3 : ‖z₁ / P w‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.2 (hP0 w))]; exact hz₁ρ.trans_lt (hPρ w hw).1
      have h4 := (re_le_norm (z₁ / P w)).trans_lt h3
      rw [sub_re, one_re]; linarith
    refine ⟨fun w => 2 * Real.pi * I * w + log (1 - z₁ / P w), ?_, fun w hw => ?_, fun w hw => ?_⟩
    · refine (by fun_prop : Continuous fun w : ℂ => 2 * (Real.pi : ℂ) * I * w).continuousOn.add (ContinuousOn.clog ?_ hslit)
      exact continuousOn_const.sub (continuousOn_const.div hPd.continuous.continuousOn fun w _ => hP0 w)
    · rw [exp_add, exp_log (slitPlane_ne_zero (hslit w hw))]
      show P w * (1 - z₁ / P w) = P w - z₁
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (hP0 w)]
    · dsimp only
      rw [hP1]; push_cast; ring

/-- **The covering with infinity over the unit circle.** -/
theorem exists_outerSystem_disc (h2 : 2 ≤ k) (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hKD : ∀ i, K i ⊆ ball 0 1)
    (hconn : IsPreconnected (discSurface K)) {Pa : Fin k → ℂ → ℂ} (hR : ∀ i, RingCov (discSurface K) (K i) (Pa i)) :
    ∃ (P₁ P₀ : ℂ → ℂ) (l : Fin (k + 1) → ℝ), HoleSystem (discSurface K) (withCircle K) (Fin.cons P₁ Pa) l 0 P₀ := by
  obtain ⟨P₁, hP₁⟩ := exists_ringCov_circle (by omega) hK hKn hKD
  have hcov : ∀ i : Fin (k + 1), RingCov (discSurface K) (withCircle K i) ((Fin.cons P₁ Pa : Fin (k + 1) → ℂ → ℂ) i) := Fin.cases hP₁ hR
  choose l hl using fun i => (hcov i).ring
  have hsn : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  have hbs : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z ∉ ball (0 : ℂ) 1 := fun {z} h h' => by
    rw [mem_sphere_zero_iff_norm] at h; rw [mem_ball_zero_iff, h] at h'; exact lt_irrefl _ h'
  have hd0 : ∀ i, Disjoint (sphere (0 : ℂ) 1) (K i) := fun i => disjoint_left.2 fun z hz h => hbs hz (hKD i h)
  have hdisj : ∀ i j : Fin (k + 1), i ≠ j → Disjoint (withCircle K i) (withCircle K j) := by
    refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ => hd0 j) fun i => Fin.cases (fun _ => (hd0 i).symm) fun j h => hKd i j fun e => h (e ▸ rfl)
  have hoff : ∀ i : Fin (k + 1), Disjoint (withCircle K i) (discSurface K) :=
    Fin.cases (disjoint_left.2 fun z hz h' => hbs hz h'.1) fun i => disjoint_left.2 fun z hz h => h.2 (mem_iUnion.2 ⟨i, hz⟩)
  obtain ⟨P₀, h⟩ := exists_holeSystem (K := withCircle K) (P := Fin.cons P₁ Pa) (isOpen_discSurface hK) hconn (Fin.cases (isCompact_sphere 0 1) hK) (Fin.cases hsn fun i => (hKn i).nonempty) hoff hdisj (fun i => (hcov i).cov) hl 0
    ⟨(⟨0, by omega⟩ : Fin k).succ, (⟨1, by omega⟩ : Fin k).succ, Fin.succ_ne_zero _, Fin.succ_ne_zero _, fun e => by have := Fin.succ_injective _ e; simp at this⟩
  exact ⟨P₁, P₀, l, h⟩

end

end MLC.Waves
