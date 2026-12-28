import MlcUnconditional.Straightening
import Mlc.Foundations.FDynGreenUniform
import Mlc.Foundations.FDynRayExtension
import NoWanderingDomains.QC.Regularity.Quasisymmetry

/-!
# The size of the domain of the straightening

For stage 9 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

* `exists_far`: quasiconformal maps with bounded dilatation and two bounded anchors take far points to far points, uniformly (from the equicontinuity in `NoWanderingDomains`).
* **`exists_level`**: the straightening map takes the domain of the conjugacy to a set that contains `{G_c < t₀}`, and `t₀` depends only on the modulus. Points outside the domain escape in a bounded number of steps to a place where the Green function is at least `log 2`.
-/

open Set Filter Topology Metric NoWanderingDomains MeasureTheory
open MLC.Quadratic

namespace MLC.Qc

/-- The norm of a coefficient from a bound at every point. -/
theorem normInf_le_of_forall {b : BeltramiCoeff} {k : ℝ} (hk : ∀ z, ‖b.μ z‖ ≤ k) : b.normInf ≤ k := by
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hk 0)
  exact ENNReal.toReal_le_of_le_ofReal hk0 (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hk))

/-- The inverse of a quasiconformal map, with the bound of the dilatation. -/
theorem geometric_inverse_of_le {F g : ℂ → ℂ} {b : BeltramiCoeff} (h : IsQCAnalytic F b) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hk : ∀ z, ‖b.μ z‖ ≤ k) (hg : ∀ w, F (g w) = w) : IsQCGeometric g ((1 + k) / (1 - k)) := by
  have hK1 : 1 ≤ (1 + k) / (1 - k) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hK2 : ((1 + k) / (1 - k) - 1) / ((1 + k) / (1 - k) + 1) = k := by
    have : 1 - k ≠ 0 := by linarith
    field_simp; ring
  have h' : IsQCGeometric F ((1 + k) / (1 - k)) := isQCGeometric_of_isQCAnalytic hK1 (by rw [hK2]; exact normInf_le_of_forall hk) h
  have eg : ⇑(h'.2.1.isHomeomorph.homeomorph F).symm = g := by
    funext w
    apply h.1.1.injective
    rw [hg, ← IsHomeomorph.homeomorph_apply F h'.2.1.isHomeomorph, Homeomorph.apply_symm_apply]
  exact eg ▸ isQCGeometric_inv_of_isQCGeometric h'

/-- **Quasiconformal maps with two bounded anchors take far points to far points**, uniformly. -/
theorem exists_far {k : ℝ} (hk1 : k < 1) (ρ T : ℝ) : ∃ C : ℝ, ∀ (W : ℂ → ℂ) (b : BeltramiCoeff) (x₀ x₁ : ℂ), IsQCAnalytic W b → (∀ z, ‖b.μ z‖ ≤ k) → ‖x₀‖ ≤ ρ → ‖x₁‖ ≤ ρ → W x₀ = 0 → 1 / 2 ≤ ‖W x₁‖ → ∀ y, C < ‖y‖ → T < ‖W y‖ := by
  -- the family of the inverses
  set ι := {p : (ℂ → ℂ) × (ℂ → ℂ) × ℂ × ℂ × BeltramiCoeff // IsQCAnalytic p.1 p.2.2.2.2 ∧ (∀ z, ‖p.2.2.2.2.μ z‖ ≤ k) ∧ (∀ w, p.1 (p.2.1 w) = w) ∧ ‖p.2.2.1‖ ≤ ρ ∧ ‖p.2.2.2.1‖ ≤ ρ ∧ p.1 p.2.2.1 = 0 ∧ p.1 p.2.2.2.1 = 1}
  by_cases hk0 : 0 ≤ k
  swap
  · exact ⟨0, fun W b x₀ x₁ hW hb => absurd ((norm_nonneg _).trans (hb 0)) hk0⟩
  have hqc : ∀ i : ι, IsQCGeometric i.1.2.1 ((1 + k) / (1 - k)) := fun i => geometric_inverse_of_le i.2.1 hk0 hk1 i.2.2.1 i.2.2.2.1
  have hanch : ∀ i : ι, i.1.2.1 0 = i.1.2.2.1 ∧ i.1.2.1 1 = i.1.2.2.2.1 := fun i => by
    obtain ⟨⟨F, g, x₀, x₁, b⟩, h1, h2, h3, h4, h5, h6, h7⟩ := i
    exact ⟨h1.1.1.injective ((h3 0).trans h6.symm), h1.1.1.injective ((h3 1).trans h7.symm)⟩
  obtain ⟨C, hC⟩ := exists_uniform_image_bound (f := fun i : ι => i.1.2.1) hqc (isCompact_closedBall (0 : ℂ) (max 1 (2 * T))) (p := 0) (q := 1) (by simp) (by simp) zero_ne_one (M := 2 * ρ) fun i => by
    rw [(hanch i).1, (hanch i).2, dist_eq_norm]
    linarith [norm_sub_le i.1.2.2.1 i.1.2.2.2.1, i.2.2.2.2.1, i.2.2.2.2.2.1]
  refine ⟨ρ + C, fun W b x₀ x₁ hW hb h0 h1 hW0 hW1 y hy => ?_⟩
  set β := W x₁ with hβ
  have hβ0 : β ≠ 0 := norm_pos_iff.mp (by linarith)
  have hF : IsQCAnalytic (fun z => β⁻¹ * W z + 0) b := isQCAnalytic_affine hW (inv_ne_zero hβ0) 0
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, ∀ w, β⁻¹ * W (g w) + 0 = w := ⟨_, fun w => (hF.1.1.surjective w).choose_spec⟩
  set i : ι := ⟨(fun z => β⁻¹ * W z + 0, g, x₀, x₁, b), hF, hb, hg, h0, h1, by simp [hW0], by simp [← hβ, hβ0]⟩ with hi
  by_contra hT
  have hw : ‖β⁻¹ * W y + 0‖ ≤ 2 * T := by
    rw [add_zero, norm_mul, norm_inv, inv_mul_le_iff₀ (by linarith)]
    have : 0 ≤ T := (norm_nonneg _).trans (not_lt.mp hT)
    nlinarith [not_lt.mp hT]
  have h2 := hC i 0 (by simp) (β⁻¹ * W y + 0) (mem_closedBall_zero_iff.mpr (hw.trans (le_max_right _ _)))
  have h3 : g (β⁻¹ * W y + 0) = y := hF.1.1.injective (hg _)
  have h4 : dist (i.1.2.1 0) (g (β⁻¹ * W y + 0)) ≤ C := h2
  rw [(hanch i).1, h3, dist_eq_norm] at h4
  have h5 : ‖x₀ - y‖ ≤ C := h4
  linarith [norm_sub_norm_le y x₀, norm_sub_rev x₀ y]

/-- A fixed point of `z² + c` that is not small. -/
theorem exists_fixed (c : ℂ) : ∃ β : ℂ, 1 / 2 ≤ ‖β‖ ∧ β ^ 2 + c = β := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * c) two_pos
  have h1 : ((1 + r) / 2) ^ 2 + c = (1 + r) / 2 := by linear_combination hr / 4
  have h2 : ((1 - r) / 2) ^ 2 + c = (1 - r) / 2 := by linear_combination hr / 4
  by_contra h
  push Not at h
  have h3 : ‖(1 + r) / 2‖ < 1 / 2 := by_contra fun h' => h _ (not_lt.mp h') h1
  have h4 : ‖(1 - r) / 2‖ < 1 / 2 := by_contra fun h' => h _ (not_lt.mp h') h2
  have h5 := norm_add_le ((1 + r) / 2) ((1 - r) / 2)
  have e : (1 + r) / 2 + (1 - r) / 2 = 1 := by ring
  rw [e, norm_one] at h5
  linarith

/-- **The domain of the conjugacy contains `{G_c < t₀}`**, with `t₀` that depends only on the modulus. -/
theorem exists_level {ρ s k : ℝ} (hρ : 0 < ρ) (hρs : ρ < s ^ 2) (hk1 : k < 1) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (S : Set ℂ) (W Q : ℂ → ℂ) (b : BeltramiCoeff) (c x₀ : ℂ), c ∈ MandelbrotSet → IsQCAnalytic W b → (∀ z, ‖b.μ z‖ ≤ k) → ‖x₀‖ ≤ ρ → W x₀ = 0 →
    (∀ z, W (Q z) = W z ^ 2 + c) → (∀ z ∉ S, ∀ j, (s ^ 2 / ρ) ^ j * ρ ≤ ‖Q^[j + 1] z‖) → (∀ z, (∃ B, ∀ n, ‖(fun w => w ^ 2 + c)^[n] (W z)‖ ≤ B) → ‖z‖ ≤ ρ) → ∀ w, green_function c w < t₀ → w ∈ W '' S := by
  obtain ⟨C, hC⟩ := exists_far hk1 ρ 4
  have hone : 1 < s ^ 2 / ρ := (one_lt_div hρ).mpr hρs
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C / ρ) hone
  rw [div_lt_iff₀ hρ] at hN
  refine ⟨Real.log 2 / 2 ^ (N + 1), by positivity, fun S W Q b c x₀ hc hW hb h0 hW0 hQ hesc hK w hw => ?_⟩
  obtain ⟨z, rfl⟩ := hW.1.1.surjective w
  by_contra hz
  have hzS : z ∉ S := fun h => hz (mem_image_of_mem W h)
  obtain ⟨β, hβ1, hβ2⟩ := exists_fixed c
  obtain ⟨x₁, hx₁⟩ := hW.1.1.surjective β
  have hfix : ∀ n, (fun w => w ^ 2 + c)^[n] β = β := fun n => Function.iterate_fixed hβ2 n
  have h1 : ‖x₁‖ ≤ ρ := hK x₁ ⟨‖β‖, fun n => by rw [hx₁, hfix]⟩
  have h2 : 4 < ‖W (Q^[N + 1] z)‖ := hC W b x₀ x₁ hW hb h0 h1 hW0 (by rw [hx₁]; exact hβ1) _ (hN.trans_le (hesc z hzS N))
  have h3 : W (Q^[N + 1] z) = (fc c)^[N + 1] (W z) := (show Function.Semiconj W Q (fc c) from hQ).iterate_right (N + 1) z
  have hc2 : ‖c‖ ≤ 2 := mem_closedBall_zero_iff.mp (mandelbrot_subset_closedBall hc)
  have h4 : R c < ‖W (Q^[N + 1] z)‖ := by
    refine lt_of_le_of_lt (max_le (by norm_num) ?_) h2
    linarith
  have h5 := green_ge_log_of_norm h4
  have h6 : (2 : ℝ) ≤ ‖W (Q^[N + 1] z)‖ - 3 * ‖c‖ / ‖W (Q^[N + 1] z)‖ := by
    have : 3 * ‖c‖ / ‖W (Q^[N + 1] z)‖ ≤ 3 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have h7 := (Real.log_le_log two_pos h6).trans h5
  rw [h3, green_iterate] at h7
  rw [lt_div_iff₀ (by positivity)] at hw
  linarith

end MLC.Qc
