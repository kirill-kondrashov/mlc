import MlcUnconditional.QcConj

/-!
# The solution with a symmetric periodic coefficient keeps the axis

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the joining of two conjugacies. No code of Kurik, no result of Jaswal.

* **`exists_symmetric_solution`**: let `F` be quasiconformal and commute with the translation by `2π`, and let `h` be real. There is a quasiconformal map `Ψ` with the same bound that commutes with this translation, keeps the line `{Im = h}` and the half planes on its two sides, and has the coefficient of `F` below the line.
-/

open Set Filter Topology MeasureTheory NoWanderingDomains
open scoped ComplexConjugate ENNReal Real

namespace MLC.Qc

noncomputable section

/-- The reflection in the line `{Im = h}`. -/
def refl (h : ℝ) (v : ℂ) : ℂ := conj v + 2 * h * Complex.I

lemma refl_im (h : ℝ) (v : ℂ) : (refl h v).im = 2 * h - v.im := by simp [refl]; ring

lemma refl_re (h : ℝ) (v : ℂ) : (refl h v).re = v.re := by simp [refl]

lemma refl_refl (h : ℝ) (v : ℂ) : refl h (refl h v) = v := Complex.ext (by rw [refl_re, refl_re]) (by rw [refl_im, refl_im]; ring)

lemma refl_add (h : ℝ) (v : ℂ) (t : ℝ) : refl h (v + t) = refl h v + t := by simp [refl]; ring

lemma ae_refl {P : ℂ → Prop} (hP : ∀ᵐ w, P w) (h : ℝ) : ∀ᵐ w, P (refl h w) := ae_conj (P := fun w => P (w + 2 * h * Complex.I)) (ae_translate hP _)

lemma ae_im_ne (h : ℝ) : ∀ᵐ w : ℂ, w.im ≠ h := by
  have h1 : volume (Complex.im ⁻¹' {h}) = 0 := by
    have h2 := Complex.volume_preserving_equiv_real_prod.measure_preimage (s := (univ : Set ℝ) ×ˢ {h}) (MeasurableSet.univ.prod (measurableSet_singleton h)).nullMeasurableSet
    have h3 : Complex.im ⁻¹' {h} = Complex.measurableEquivRealProd ⁻¹' ((univ : Set ℝ) ×ˢ {h}) := by ext z; simp [Complex.measurableEquivRealProd]
    rw [h3, h2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with w hw using hw

/-- The coefficient of a map that commutes with a translation is periodic. -/
lemma ae_coeff_periodic {F : ℂ → ℂ} {β : BeltramiCoeff} (hF : IsQCAnalytic F β) {c c' : ℂ} (hadd : ∀ w, F (w + c) = F w + c') : ∀ᵐ w, β.μ (w + c) = β.μ w := by
  filter_upwards [hF.2.2, ae_translate (P := fun z => dzbar F z = β.μ z * dz F z) hF.2.2 c, hF.1.2] with w a4 a5 a6
  have h2 : fderiv ℝ F (w + c) = fderiv ℝ F w := by
    have h1 : (fun w => F (w + c)) = fun w => F w + c' := funext hadd
    have h2 := congrArg (fun G => fderiv ℝ G w) h1
    simp only [fderiv_comp_add_right, fderiv_add_const] at h2
    exact h2
  have e1 : dz F (w + c) = dz F w := by rw [dz, dz, h2]
  have e2 : dzbar F (w + c) = dzbar F w := by rw [dzbar, dzbar, h2]
  have hne : dz F w ≠ 0 := by
    intro h0; rw [det_fderiv_eq_wirtinger, h0, norm_zero] at a6
    nlinarith [sq_nonneg ‖dzbar F w‖]
  rw [e1, e2, a4] at a5
  exact (mul_right_cancel₀ hne a5).symm

/-- The symmetric coefficient. -/
lemma exists_symmetric_coeff (β : BeltramiCoeff) {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hβ : β.normInf ≤ k) (h : ℝ) : ∃ b : BeltramiCoeff, b.normInf ≤ k ∧ (∀ v : ℂ, v.im ≤ h → b.μ v = β.μ v) ∧ ∀ v : ℂ, h < v.im → b.μ v = conj (β.μ (refl h v)) := by
  classical
  have m1 : Measurable fun v : ℂ => conj (β.μ (refl h v)) := by
    have hr : Continuous (refl h) := by unfold refl; fun_prop
    exact Complex.continuous_conj.measurable.comp (β.measurable.comp hr.measurable)
  have hS : MeasurableSet {v : ℂ | v.im ≤ h} := (isClosed_le Complex.continuous_im continuous_const).measurableSet
  have hbk := ae_norm_le hk0 hβ
  obtain ⟨b, hb, hbμ⟩ := exists_coeff (μ := {v : ℂ | v.im ≤ h}.piecewise β.μ fun v => conj (β.μ (refl h v))) (β.measurable.piecewise hS m1) hk0 hk (by
    filter_upwards [hbk, ae_refl hbk h] with v a1 a2
    by_cases hv : v ∈ {v : ℂ | v.im ≤ h}
    · rw [piecewise_eq_of_mem _ _ _ hv]; exact a1
    · rw [piecewise_eq_of_notMem _ _ _ hv, RCLike.norm_conj]; exact a2)
  exact ⟨b, hb, fun v hv => by rw [hbμ, piecewise_eq_of_mem _ _ _ (show v ∈ {v : ℂ | v.im ≤ h} from hv)], fun v hv => by rw [hbμ, piecewise_eq_of_notMem _ _ _ (show v ∉ {v : ℂ | v.im ≤ h} from not_le.2 hv)]⟩

/-- **A solution with a periodic coefficient commutes with the translation** after a scaling. -/
lemma exists_periodic_solution {b : BeltramiCoeff} {c : ℂ} (hc : c ≠ 0) (hper : ∀ᵐ w, b.μ (w + c) = b.μ w) : ∃ Ψ : ℂ → ℂ, IsQCAnalytic Ψ b ∧ ∀ w, Ψ (w + c) = Ψ w + c := by
  obtain ⟨Φ, ⟨hΦ, Φ0, -⟩, -⟩ := mrmt_unique_normalized b
  obtain ⟨t1, t2, t3, t4⟩ := isQCAnalytic_translate hΦ c
  have hT : IsQCAnalytic (fun z => Φ (z + c)) b := ⟨⟨t1, t2⟩, t3, by filter_upwards [t4, hper] with z a1 a2; rw [a1, a2]⟩
  have hT' := isQCAnalytic_affine hT one_ne_zero (-Φ c)
  obtain ⟨a, -, ha⟩ := eq_mul_of_same hT' hΦ (by simp) Φ0
  have ha' : ∀ z, Φ (z + c) = a * Φ z + Φ c := fun z => by have := ha z; linear_combination this
  -- the factor is `1`, because the translation has no fixed point
  have ha1 : a = 1 := by
    by_contra hne
    have h1 : 1 - a ≠ 0 := sub_ne_zero.2 fun h => hne h.symm
    obtain ⟨z, hz⟩ := hΦ.1.1.surjective (Φ c / (1 - a))
    have h2 : Φ (z + c) = Φ z := by rw [ha', hz]; field_simp; ring
    have h3 := hΦ.1.1.injective h2
    exact hc (by simpa using h3)
  have hΦc : Φ c ≠ 0 := fun h => hc (hΦ.1.1.injective (h.trans Φ0.symm))
  refine ⟨fun z => c / Φ c * Φ z + 0, isQCAnalytic_affine hΦ (div_ne_zero hc hΦc) 0, fun w => ?_⟩
  simp only [add_zero]
  rw [ha', ha1]; field_simp

/-- **The solution with a symmetric coefficient.** -/
theorem exists_symmetric_solution {F : ℂ → ℂ} {β : BeltramiCoeff} (hF : IsQCAnalytic F β) {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hβ : β.normInf ≤ k) (hadd : ∀ w, F (w + 2 * π) = F w + 2 * π) (h : ℝ) :
    ∃ (Ψ : ℂ → ℂ) (b : BeltramiCoeff), IsQCAnalytic Ψ b ∧ b.normInf ≤ k ∧ (∀ w, Ψ (w + 2 * π) = Ψ w + 2 * π) ∧ (∀ v : ℂ, v.im ≤ h → b.μ v = β.μ v) ∧ ∀ v : ℂ, (Ψ v).im = h ↔ v.im = h := by
  obtain ⟨b, hb, b1, b2⟩ := exists_symmetric_coeff β hk0 hk hβ h
  have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have him : ∀ v : ℂ, (v + 2 * π).im = v.im := fun v => by simp
  have hrp : ∀ v : ℂ, refl h (v + 2 * π) = refl h v + 2 * π := fun v => by have := refl_add h v (2 * π); push_cast at this; exact this
  have p1 := ae_coeff_periodic hF hadd
  have hper : ∀ᵐ w, b.μ (w + 2 * π) = b.μ w := by
    filter_upwards [p1, ae_refl p1 h] with w a1 a2
    rcases le_or_gt w.im h with hw | hw
    · rw [b1 w hw, b1 _ (by rw [him]; exact hw), a1]
    · rw [b2 w hw, b2 _ (by rw [him]; exact hw), hrp, a2]
  obtain ⟨Ψ, hΨ, hΨa⟩ := exists_periodic_solution hpi hper
  -- the reflected map
  obtain ⟨t1, t2, t3, t4⟩ := isQCAnalytic_translate hΨ (2 * h * Complex.I)
  -- first the translation as a quasiconformal map with its own coefficient
  have hq := isQCGeometric_affine_affine (geometric hΨ) one_ne_zero one_ne_zero (2 * h * Complex.I) 0
  have eq0 : (fun z => 1 * Ψ (1 * z + 2 * h * Complex.I) + 0) = fun z => Ψ (z + 2 * h * Complex.I) := funext fun z => by rw [one_mul, one_mul, add_zero]
  rw [eq0] at hq
  obtain ⟨b', -, hq'⟩ := isQCAnalytic_of_isQCGeometric hq.1 hq
  obtain ⟨s1, s2, s3, -⟩ := isQCAnalytic_conj hq'
  set S : ℂ → ℂ := fun z => conj (Ψ (conj z + 2 * h * Complex.I)) with hS
  have hSb : ∀ᵐ z, dzbar S z = b.μ z * dz S z := by
    filter_upwards [ae_conj t4, ae_conj (IsQCAnalytic.ae_differentiableAt hq'), ae_im_ne h] with z a1 a2 a3
    obtain ⟨-, e1, e2⟩ := dz_conj_conj a2
    have h1 : conj (b.μ (refl h z)) = b.μ z := by
      rcases lt_or_gt_of_ne a3 with h2 | h2
      · rw [b1 z h2.le, b2 _ (by rw [refl_im]; linarith), refl_refl, Complex.conj_conj]
      · rw [b2 z h2, b1 _ (by rw [refl_im]; linarith)]
    show dzbar (fun w => conj ((fun z => Ψ (z + 2 * h * Complex.I)) (conj w))) z = b.μ z * dz (fun w => conj ((fun z => Ψ (z + 2 * h * Complex.I)) (conj w))) z
    rw [e1, e2, a1, map_mul, ← h1]; rfl
  have hSq : IsQCAnalytic S b := ⟨⟨s1, s2⟩, s3, hSb⟩
  have hSa : ∀ w, S (w + 2 * π) = S w + 2 * π := fun w => by
    have h0 : ∀ z : ℂ, conj (z + 2 * π) = conj z + 2 * π := fun z => by rw [map_add, map_mul, map_ofNat, Complex.conj_ofReal]
    have h1 : conj (w + 2 * π) + 2 * h * Complex.I = (conj w + 2 * h * Complex.I) + 2 * π := by rw [h0]; ring
    simp only [hS]; rw [h1, hΨa, h0]
  -- the two solutions differ by a translation
  obtain ⟨a, -, ha⟩ := eq_mul_of_same (isQCAnalytic_affine hSq one_ne_zero (-S 0)) (isQCAnalytic_affine hΨ one_ne_zero (-Ψ 0)) (by ring) (by ring)
  have hSΨ : ∀ z, S z = Ψ z + (S 0 - Ψ 0) := by
    have h1 := ha (0 + 2 * π)
    simp only [one_mul] at h1
    rw [hSa, hΨa] at h1
    have h2 : (2 * π : ℂ) * (a - 1) = 0 := by linear_combination -h1
    have h3 : a = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hpi)
    intro z
    have h4 := ha z
    simp only [one_mul, h3] at h4; linear_combination h4
  -- on the axis
  set c := S 0 - Ψ 0 with hc
  have hrefl : ∀ v, conj (Ψ (refl h v)) = Ψ v + c := hSΨ
  set t : ℝ := -c.im / 2 with ht
  have hcre : c.re = 0 := by
    have e1 := hrefl (h * Complex.I)
    have e2 : refl h (h * Complex.I) = h * Complex.I := by simp [refl]; ring
    rw [e2] at e1
    have := congrArg Complex.re e1
    simp at this; exact this
  refine ⟨fun v => 1 * Ψ v + ((h - t : ℝ) : ℂ) * Complex.I, b, isQCAnalytic_affine hΨ one_ne_zero _, hb, fun w => ?_, b1, fun v => ?_⟩
  · simp only [one_mul]; rw [hΨa]; ring
  · have key : ∀ v, (Ψ (refl h v)).im = 2 * t - (Ψ v).im ∧ (Ψ (refl h v)).re = (Ψ v).re := fun v => by
      have e1 := hrefl v
      have e2 := congrArg Complex.im e1
      have e3 := congrArg Complex.re e1
      simp only [Complex.conj_im, Complex.conj_re, Complex.add_im, Complex.add_re, hcre, add_zero] at e2 e3
      exact ⟨by rw [ht]; linarith, e3⟩
    have hval : (1 * Ψ v + ((h - t : ℝ) : ℂ) * Complex.I).im = (Ψ v).im + (h - t) := by simp
    rw [hval]
    constructor
    · intro e
      have h1 : Ψ (refl h v) = Ψ v := Complex.ext (key v).2 (by rw [(key v).1]; linarith)
      have h2 := congrArg Complex.im (hΨ.1.1.injective h1)
      rw [refl_im] at h2; linarith
    · intro e
      have h1 : refl h v = v := Complex.ext (refl_re h v) (by rw [refl_im, e]; ring)
      have h2 := (key v).1
      rw [h1] at h2; linarith

end

end MLC.Qc
