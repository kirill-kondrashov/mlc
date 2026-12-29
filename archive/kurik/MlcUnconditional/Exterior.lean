import Mlc.Foundations.FCaraMandelbrot
import Mlc.Research.HalfLimb
import MLC.TrG
import MlcUnconditional.Dictionary

/-!
# The exterior maps of `M` agree

Both projects have the conformal map of the exterior of the disc onto the exterior of `M` of Douady and Hubbard: `psiM` here, `Btt.Phi` in the external proof. The quotient of
the inverse maps has modulus `1`, because both have the escape potential as the logarithm of the modulus, so it is constant; its square is `1` at `∞`; and it is not `-1`,
because the parameter ray `0` lands at `1/4` and the ray `1/2` at `-2`.

* **`psiM_eq`**: the two maps are equal.
* **`pLands_iff`**: so the parameter rays and their landing points are the same.
-/

open Set Filter Topology Metric Complex Bornology
open scoped Real

namespace MLC.Dictionary

open Quadratic

lemma green_eq (c z : ℂ) : FinOrb.Gr c z = green_function c z := by
  unfold FinOrb.Gr green_function
  congr 1
  funext n
  rw [potential_seq, orbit_eq_iterate_fc_aux, FinOrb.Lp, one_div, div_eq_inv_mul]
  rfl

lemma norm_eq {c : ℂ} (hc : c ∉ MandelbrotSet) : ‖PhiMExt c‖ = ‖Btt.Wm c‖ := by
  have hc' : c ∉ M := by rwa [M_eq]
  have h1 := log_norm_phiMExt hc
  have h2 := Btt.Wm_log hc'
  have h3 : greenM c = 2 * FinOrb.Gr c 0 := by
    rw [green_eq]
    have := PuzzleBase.green_fc (c := c) 0
    rw [fc_zero_eq] at this
    exact this
  have p1 : 0 < ‖PhiMExt c‖ := one_pos.trans (one_lt_norm_phiMExt hc)
  have p2 : 0 < ‖Btt.Wm c‖ := one_pos.trans (Btt.Wm_spec hc').1
  exact Real.log_injOn_pos p1 p2 (by rw [h2, ← h3]; exact h1)

/-- The quotient of the two Böttcher coordinates of the critical value is a constant. -/
theorem exists_quotient : ∃ l : ℂ, ∀ c, c ∉ MandelbrotSet → PhiMExt c = l * Btt.Wm c := by
  have hW : ∀ c ∈ (MandelbrotSetᶜ : Set ℂ), Btt.Wm c ≠ 0 := fun c hc => norm_pos_iff.1 (one_pos.trans (Btt.Wm_spec (by rw [M_eq]; exact hc)).1)
  have hd : DifferentiableOn ℂ (fun c => PhiMExt c / Btt.Wm c) (MandelbrotSetᶜ : Set ℂ) := phiMExt_differentiableOn.div (by have := Btt.Wm_diff; rwa [M_eq] at this) hW
  have hn : ∀ c ∈ (MandelbrotSetᶜ : Set ℂ), ‖PhiMExt c / Btt.Wm c‖ = 1 := fun c hc => by
    rw [norm_div, norm_eq hc, div_self (norm_ne_zero_iff.2 (hW c hc))]
  have h3 : (3 : ℂ) ∈ (MandelbrotSetᶜ : Set ℂ) := fun h => by
    have := Btt.M_bdd (M_eq ▸ h); norm_num at this
  have hconn : IsPreconnected (MandelbrotSetᶜ : Set ℂ) := by have := Tn.compl_M_conn; rwa [M_eq] at this
  have key := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn isClosed_mandelbrot.isOpen_compl hd h3 fun c hc => by
    show ‖PhiMExt c / Btt.Wm c‖ ≤ ‖PhiMExt 3 / Btt.Wm 3‖
    rw [hn c hc, hn 3 h3]
  exact ⟨PhiMExt 3 / Btt.Wm 3, fun c hc => by
    have h := key hc
    simp only [Function.const_apply] at h
    rw [← h, div_mul_cancel₀ _ (hW c hc)]⟩

theorem quotient_sq {l : ℂ} (hl : ∀ c, c ∉ MandelbrotSet → PhiMExt c = l * Btt.Wm c) : l ^ 2 = 1 := by
  obtain ⟨ε, hε, hΦ⟩ := phiMExt_eq_sign_phiM
  -- the quotient `ψ_M(w) / w` along the exterior
  have h1 : Tendsto (fun w : ℂ => psiM w / w) (cobounded ℂ) (𝓝 ε) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨R, hR⟩ := psiM_asymp hε hΦ hδ
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with w hw
    rw [dist_eq_norm]; exact hR w hw
  have h2 : Tendsto (fun w : ℂ => (psiM w / w) ^ 2) (cobounded ℂ) (𝓝 1) := hε ▸ h1.pow 2
  have h3 : Tendsto (fun w : ℂ => (psiM w)⁻¹) (cobounded ℂ) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv₀_cobounded.comp tendsto_psiM_cobounded, ?_⟩
    filter_upwards [tendsto_psiM_cobounded.eventually (eventually_ne_cobounded 0)] with w hw using inv_ne_zero hw
  have h4 := Btt.Hm_sq.comp h3
  have h5 : (fun w : ℂ => l ^ 2 * (psiM w / w) ^ 2) =ᶠ[cobounded ℂ] (fun t => (Btt.Hm t / t) ^ 2) ∘ fun w : ℂ => (psiM w)⁻¹ := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with w hw
    have hw : 1 < ‖w‖ := hw
    obtain ⟨m1, m2⟩ := psiM_mem hw
    have h6 := hl _ m1
    rw [m2] at h6
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    have hW : Btt.Wm (psiM w) ≠ 0 := fun h => hw0 (by rw [h6, h, mul_zero])
    have hl0 : l ≠ 0 := fun h => hw0 (by rw [h6, h, zero_mul])
    simp only [Function.comp_apply, Btt.Hm, inv_inv]
    have h8 : psiM w / w = psiM w / (l * Btt.Wm (psiM w)) := congrArg (psiM w / ·) h6
    rw [h8]
    generalize psiM w = p at *
    field_simp
  have h7 := tendsto_nhds_unique ((h2.const_mul (l ^ 2)).congr' h5) h4
  simpa using h7

lemma rayG_eq (θ : ℝ) {t : ℝ} : Crossing.rayG Btt.Phi θ t = Btt.Phi (paraRayPt θ (Real.exp t)) := by
  unfold Crossing.rayG paraRayPt
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma tendsto_exp_one : Tendsto Real.exp (𝓝[>] 0) (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht using Real.one_lt_exp_iff.2 ht

/-- **The exterior maps of `M` agree.** -/
theorem psiM_eq {w : ℂ} (hw : 1 < ‖w‖) : psiM w = Btt.Phi w := by
  obtain ⟨l, hl⟩ := exists_quotient
  have key : ∀ {w : ℂ}, 1 < ‖w‖ → ∀ {k : ℂ}, l * k = 1 → psiM w = Btt.Phi (k * w) := fun {w} hw {k} hk => by
    obtain ⟨m1, m2⟩ := psiM_mem hw
    have h1 : k * w = Btt.Wm (psiM w) := by
      have := hl _ m1
      rw [m2] at this
      calc k * w = k * (l * Btt.Wm (psiM w)) := by rw [← this]
        _ = Btt.Wm (psiM w) := by rw [← mul_assoc, mul_comm k l, hk, one_mul]
    have h2 : 1 < ‖k * w‖ := by rw [h1]; exact (Btt.Wm_spec (by rw [M_eq]; exact m1)).1
    obtain ⟨n1, n2⟩ := Btt.Phi_mem h2
    exact Btt.Wm_bij.injOn (by rw [M_eq]; exact m1) n1 (by rw [n2, h1])
  rcases sq_eq_one_iff.1 (quotient_sq hl) with rfl | rfl
  · simpa using key hw (one_mul 1)
  · -- the ray `1/2` of one map is the ray `0` of the other
    exfalso
    have h1 : Tendsto (Crossing.rayG Btt.Phi 0) (𝓝[>] 0) (𝓝 (-2)) := by
      refine (paraRay_half_lands.comp tendsto_exp_one).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
      rw [Function.comp_apply, paraRay, key (one_lt_norm_paraRayPt ht) (k := -1) (by norm_num), rayG_eq]
      congr 1
      unfold paraRayPt
      have : ((2 * π * (1 / 2) : ℝ) : ℂ) * I = π * I := by push_cast; ring
      rw [this, Complex.exp_pi_mul_I]; simp
    have h2 := tendsto_nhds_unique h1 Tr.quarter_land
    norm_num at h2

/-- **The parameter rays agree.** -/
theorem paraRay_exp (θ : ℝ) {t : ℝ} (ht : 0 < t) : paraRay θ (Real.exp t) = Crossing.rayG Btt.Phi θ t := by
  rw [paraRay, psiM_eq (one_lt_norm_paraRayPt (Real.one_lt_exp_iff.2 ht)), rayG_eq]

/-- **Landing of parameter rays agrees**: from this repository to the external proof. -/
theorem pLands_of_tendsto {θ : ℝ} {v : ℂ} (h : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 v)) : Fib.PLands Btt.Phi θ v := by
  refine (h.comp tendsto_exp_one).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using paraRay_exp θ ht

end MLC.Dictionary
