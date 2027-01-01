import MlcUnconditional.SymmetricSolution
import MlcUnconditional.StripMap

/-!
# Tools for the joining of two conjugacies on a ring

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the proposition on the joining. No code of Kurik, no result of Jaswal.

* `exists_join_radius`: for the `Q`-quasiconformal maps of the plane that are the identity on the unit disc, a definite neighbourhood of this disc is not reached from `{|ζ| ≥ R}`, and the image of `{|ζ| ≤ R}` is in one disc.
* `ex v = exp (-i v)`; `exists_ex_lift`, `exists_ex_push`: the lifts in the coordinate in which circles are horizontal lines.
* `coeff_eq_of_lifts`: if two lifts have the same coefficient on a half plane, the maps have the same coefficient on the disc.
-/

open Set Filter Topology MeasureTheory NoWanderingDomains
open scoped ComplexConjugate ENNReal Real

namespace MLC.Qc

noncomputable section

lemma tendsto_of_tendstoLocallyUniformly {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (h : TendstoLocallyUniformly f g atTop) (hg : Continuous g) {z : ℕ → ℂ} {a : ℂ} (hz : Tendsto z atTop (𝓝 a)) : Tendsto (fun n => f n (z n)) atTop (𝓝 (g a)) :=
  h.tendsto_comp hg.continuousAt hz

/-- **The uniform radius.** -/
theorem exists_join_radius (Q R : ℝ) (hR : 1 < R) : ∃ δ C : ℝ, 0 < δ ∧ 1 + 2 * δ < R ∧ 0 < C ∧ ∀ Φ : ℂ → ℂ, IsQCGeometric Φ Q → (∀ z : ℂ, ‖z‖ ≤ 1 → Φ z = z) → (∀ z, R ≤ ‖z‖ → 1 + 2 * δ ≤ ‖Φ z‖) ∧ ∀ z, ‖z‖ ≤ R → ‖Φ z‖ < C := by
  have norm01 : ‖(0 : ℂ)‖ ≤ 1 ∧ ‖(1 : ℂ)‖ ≤ 1 := by simp
  -- the upper bound
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ Φ : ℂ → ℂ, IsQCGeometric Φ Q → (∀ z : ℂ, ‖z‖ ≤ 1 → Φ z = z) → ∀ z, ‖z‖ ≤ R → ‖Φ z‖ < C := by
    by_contra hno
    push Not at hno
    choose Φ h1 h2 z h3 h4 using fun n : ℕ => hno (n + 1) (by positivity)
    obtain ⟨φ, g, hφ, hg, hlim⟩ := exists_subseq_tendstoLocallyUniformly_isQCGeometric h1 zero_ne_one zero_ne_one (fun n => h2 n 0 norm01.1) (fun n => h2 n 1 norm01.2)
    obtain ⟨a, -, χ, hχ, ha⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq (x := z ∘ φ) fun n => mem_closedBall_zero_iff.2 (h3 _)
    have hl2 : TendstoLocallyUniformly (fun n => Φ (φ (χ n))) g atTop := fun u hu x => by
      obtain ⟨t, ht, h5⟩ := hlim u hu x
      exact ⟨t, ht, hχ.tendsto_atTop.eventually h5⟩
    have h5 := (tendsto_of_tendstoLocallyUniformly hl2 hg.2.1.isHomeomorph.continuous ha).norm
    have h6 : Tendsto (fun n => ‖Φ (φ (χ n)) (z (φ (χ n)))‖) atTop atTop := by
      refine tendsto_atTop_mono (fun n => h4 _) ?_
      exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (hφ.comp hχ).tendsto_atTop)
    exact not_tendsto_nhds_of_tendsto_atTop h6 _ h5
  -- the lower bound, for the inverse maps
  obtain ⟨δ, hδ0, hδR, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 1 + 2 * δ < R ∧ ∀ Φ : ℂ → ℂ, IsQCGeometric Φ Q → (∀ z : ℂ, ‖z‖ ≤ 1 → Φ z = z) → ∀ z, R ≤ ‖z‖ → 1 + 2 * δ ≤ ‖Φ z‖ := by
    by_contra hno
    push Not at hno
    set c : ℝ := (R - 1) / 3 with hc
    have hc0 : 0 < c := by rw [hc]; linarith
    have hcn : ∀ n : ℕ, 0 < c / (n + 1) ∧ 1 + 2 * (c / (n + 1)) < R := fun n => by
      have h1 : c / (n + 1) ≤ c := div_le_self hc0.le (by linarith [n.cast_nonneg (α := ℝ)])
      exact ⟨by positivity, by rw [hc] at h1 ⊢; linarith⟩
    choose Φ h1 h2 z h3 h4 using fun n : ℕ => hno (c / (n + 1)) (hcn n).1 (hcn n).2
    set Θ : ℕ → ℂ → ℂ := fun n => ⇑((h1 n).2.1.isHomeomorph.homeomorph (Φ n)).symm with hΘ
    have q1 : ∀ n, IsQCGeometric (Θ n) Q := fun n => isQCGeometric_inv_of_isQCGeometric (h1 n)
    have e1 : ∀ n w, Θ n (Φ n w) = w := fun n w => ((h1 n).2.1.isHomeomorph.homeomorph (Φ n)).symm_apply_apply w
    have q2 : ∀ n, ∀ w : ℂ, ‖w‖ ≤ 1 → Θ n w = w := fun n w hw => by conv_lhs => rw [← h2 n w hw, e1]
    obtain ⟨φ, g, hφ, hg, hlim⟩ := exists_subseq_tendstoLocallyUniformly_isQCGeometric q1 zero_ne_one zero_ne_one (fun n => q2 n 0 norm01.1) (fun n => q2 n 1 norm01.2)
    have hb : ∀ n, ‖Φ n (z n)‖ ≤ R := fun n => ((h4 n).trans (hcn n).2).le
    obtain ⟨a, -, χ, hχ, ha⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq (x := fun n => Φ (φ n) (z (φ n))) fun n => mem_closedBall_zero_iff.2 (hb _)
    have hl2 : TendstoLocallyUniformly (fun n => Θ (φ (χ n))) g atTop := fun u hu x => by
      obtain ⟨t, ht, h5⟩ := hlim u hu x
      exact ⟨t, ht, hχ.tendsto_atTop.eventually h5⟩
    have hgc := hg.2.1.isHomeomorph.continuous
    have h5 := (tendsto_of_tendstoLocallyUniformly hl2 hgc ha).norm
    have ha1 : ‖a‖ ≤ 1 := by
      have t0 : Tendsto (fun n : ℕ => 1 + 2 * (c / ((φ (χ n) : ℕ) + 1 : ℝ))) atTop (𝓝 (1 + 2 * 0)) := by
        have t1 : Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        exact ((t1.comp (hφ.comp hχ).tendsto_atTop).const_mul 2).const_add 1
      have := le_of_tendsto_of_tendsto' ha.norm t0 fun n => (h4 _).le
      simpa using this
    have hga : g a = a := by
      have t1 : Tendsto (fun n => Θ (φ (χ n)) a) atTop (𝓝 (g a)) := (tendstoLocallyUniformlyOn_univ.2 hl2).tendsto_at (mem_univ a)
      exact tendsto_nhds_unique t1 (tendsto_const_nhds.congr fun n => (q2 _ a ha1).symm)
    have h6 : R ≤ ‖g a‖ := ge_of_tendsto' h5 fun n => by
      show R ≤ ‖Θ (φ (χ n)) (Φ (φ (χ n)) (z (φ (χ n))))‖
      rw [e1]; exact h3 _
    rw [hga] at h6; linarith
  exact ⟨δ, C, hδ0, hδR, hC0, fun Φ h1 h2 => ⟨hδ Φ h1 h2, hC Φ h1 h2⟩⟩

/-- The covering of the punctured plane in which circles around `0` are horizontal lines. -/
def ex (v : ℂ) : ℂ := Complex.exp (-Complex.I * v)

lemma norm_ex (v : ℂ) : ‖ex v‖ = Real.exp v.im := by rw [ex, Complex.norm_exp]; simp

lemma ex_ne_zero (v : ℂ) : ex v ≠ 0 := Complex.exp_ne_zero _

lemma ex_add (v w : ℂ) : ex (v + w) = ex v * ex w := by rw [ex, ex, ex, ← Complex.exp_add]; congr 1; ring

lemma ex_period (v : ℂ) : ex (v + 2 * π) = ex v := by
  rw [ex, show -Complex.I * (v + 2 * π) = -Complex.I * v - 2 * π * Complex.I by ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, ex]

lemma ex_surj {z : ℂ} (hz : z ≠ 0) : ex (Complex.I * Complex.log z) = z := by
  rw [ex, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, Complex.exp_log hz]

lemma bound_eq {k : ℝ} (hk : k < 1) : ((1 + k) / (1 - k) - 1) / ((1 + k) / (1 - k) + 1) = k := by
  have h1 : 1 - k ≠ 0 := by linarith
  have h2 : (1 + k) / (1 - k) - 1 = 2 * k / (1 - k) := by field_simp; ring
  have h3 : (1 + k) / (1 - k) + 1 = 2 / (1 - k) := by field_simp; ring
  rw [h2, h3]; field_simp

/-- **The lift in the horizontal coordinate.** -/
theorem exists_ex_lift {f : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) (h0 : f 0 = 0) {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hb : b.normInf ≤ k) :
    ∃ (F : ℂ → ℂ) (β : BeltramiCoeff), IsQCAnalytic F β ∧ β.normInf ≤ k ∧ (∀ v, ex (F v) = f (ex v)) ∧ ∀ v, F (v + 2 * π) = F v + 2 * π := by
  obtain ⟨L, hL, hLf⟩ := exists_exp_lift hf.1.1.continuous fun z hz h => hz (hf.1.1.injective (h.trans h0.symm))
  obtain ⟨β, hβ, hβk⟩ := exp_lift_qc hf h0 hk0 hk hb hL hLf
  have hadd := exp_lift_add (geometric hf).2.1 h0 hL hLf
  have g := isQCGeometric_affine_affine (geometric_of_normInf hk0 hk hβ hβk) (neg_ne_zero.2 Complex.I_ne_zero) Complex.I_ne_zero 0 0
  obtain ⟨β', hβ', hF⟩ := isQCAnalytic_of_isQCGeometric g.1 g
  rw [bound_eq hk] at hβ'
  refine ⟨_, β', hF, hβ', fun v => ?_, fun v => ?_⟩
  · simp only [add_zero]
    rw [ex, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, hLf]; rfl
  · simp only [add_zero]
    have h1 := hadd (-Complex.I * (v + 2 * π))
    rw [show -Complex.I * (v + 2 * π) + 2 * π * Complex.I = -Complex.I * v by ring] at h1
    rw [h1]; linear_combination (-(2 * π) : ℂ) * Complex.I_sq

/-- **From the cover down.** -/
theorem exists_ex_push {F : ℂ → ℂ} {β : BeltramiCoeff} (hF : IsQCAnalytic F β) {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hβ : β.normInf ≤ k) (hadd : ∀ v, F (v + 2 * π) = F v + 2 * π) :
    ∃ (f : ℂ → ℂ) (b : BeltramiCoeff), IsQCAnalytic f b ∧ b.normInf ≤ k ∧ f 0 = 0 ∧ ∀ v, f (ex v) = ex (F v) := by
  have g := isQCGeometric_affine_affine (geometric_of_normInf hk0 hk hF hβ) Complex.I_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) 0 0
  obtain ⟨β', hβ', hL⟩ := isQCAnalytic_of_isQCGeometric g.1 g
  rw [bound_eq hk] at hβ'
  obtain ⟨f, b, h1, h2, h3, h4⟩ := exists_exp_push hL hk0 hk hβ' fun w => by
    simp only [add_zero]
    have h1 : F (Complex.I * (w + 2 * π * Complex.I)) + 2 * π = F (Complex.I * w) := by
      rw [← hadd]; congr 1; linear_combination (2 * π : ℂ) * Complex.I_sq
    rw [← h1]; ring
  refine ⟨f, b, h1, h2, h3, fun v => ?_⟩
  rw [ex, h4]
  simp only [add_zero]
  rw [ex, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

lemma ae_mul_I {P : ℂ → Prop} (hP : ∀ᵐ v, P v) : ∀ᵐ w, P (Complex.I * w) := by
  have h1 : MeasurePreserving (fun w : ℂ => Complex.I * w) volume volume := (rotation ⟨Complex.I, by simp [Submonoid.unitSphere]⟩).measurePreserving
  exact h1.quasiMeasurePreserving.ae (p := P) hP

/-- The coefficient of a lift in the horizontal coordinate. -/
lemma coeff_ex_lift {f F : ℂ → ℂ} {b β : BeltramiCoeff} (hf : IsQCAnalytic f b) (hF : IsQCAnalytic F β) (h : ∀ v, ex (F v) = f (ex v)) : ∀ᵐ z, b.μ z = -β.μ (Complex.I * Complex.log z) * (z / conj z) := by
  -- the vertical lift
  have hae : ∀ᵐ w, b.μ (Complex.exp w) = -β.μ (Complex.I * w) * (Complex.exp w / conj (Complex.exp w)) := by
    filter_upwards [ae_exp ((IsQCAnalytic.ae_differentiableAt hf).and (hf.2.2.and hf.1.2)), ae_mul_I ((IsQCAnalytic.ae_differentiableAt hF).and hF.2.2)] with w ⟨a1, a2, a3⟩ ⟨a4, a5⟩
    set L : ℂ → ℂ := fun w => -Complex.I * F (Complex.I * w) with hL
    have hLf : ∀ w, Complex.exp (L w) = f (Complex.exp w) := fun w => by
      have h1 := h (Complex.I * w)
      rw [ex, ex, show -Complex.I * (Complex.I * w) = w by linear_combination (-w) * Complex.I_sq] at h1
      exact h1
    -- its derivatives
    have hm : HasFDerivAt (fun w : ℂ => Complex.I * w) ((ContinuousLinearMap.mul ℝ ℂ) Complex.I) w := ((ContinuousLinearMap.mul ℝ ℂ) Complex.I).hasFDerivAt
    have h2 : HasFDerivAt L ((-Complex.I) • ((fderiv ℝ F (Complex.I * w)).comp ((ContinuousLinearMap.mul ℝ ℂ) Complex.I))) w := (HasFDerivAt.comp (g := F) (f := fun w : ℂ => Complex.I * w) w a4.hasFDerivAt hm).const_mul (-Complex.I)
    obtain ⟨e1, e2⟩ := dz_of_hasFDerivAt (a := dz F (Complex.I * w)) (b := -dzbar F (Complex.I * w)) h2 fun v => by
      show -Complex.I * fderiv ℝ F (Complex.I * w) (Complex.I * v) = _
      rw [fderiv_apply_eq, map_mul, Complex.conj_I]
      linear_combination (-dz F (Complex.I * w) * v + dzbar F (Complex.I * w) * conj v) * Complex.I_sq
    obtain ⟨c1, c2⟩ := exp_lift_derivs hLf h2.differentiableAt a1
    rw [e1] at c1
    rw [e2, a5, a2] at c2
    have hz := Complex.exp_ne_zero w
    have hzc : conj (Complex.exp w) ≠ 0 := (map_ne_zero _).2 hz
    have hne : dz f (Complex.exp w) ≠ 0 := by
      intro h0; rw [det_fderiv_eq_wirtinger, h0, norm_zero] at a3
      nlinarith [sq_nonneg ‖dzbar f (Complex.exp w)‖]
    have h3 : dz f (Complex.exp w) * (-β.μ (Complex.I * w) * Complex.exp w) = dz f (Complex.exp w) * (b.μ (Complex.exp w) * conj (Complex.exp w)) := by linear_combination -β.μ (Complex.I * w) * (-c1) + c2
    have h4 := mul_left_cancel₀ hne h3
    rw [← mul_div_assoc, h4, mul_div_cancel_right₀ _ hzc]
  have h1 : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_log hae, h1] with z hz hz0
  rwa [Complex.exp_log hz0] at hz

/-- **Equal coefficients of the lifts** below a line give equal coefficients on the disc. -/
theorem coeff_eq_of_lifts {f₁ f₂ F₁ F₂ : ℂ → ℂ} {b₁ b₂ β₁ β₂ : BeltramiCoeff} (hf₁ : IsQCAnalytic f₁ b₁) (hf₂ : IsQCAnalytic f₂ b₂) (hF₁ : IsQCAnalytic F₁ β₁) (hF₂ : IsQCAnalytic F₂ β₂) (h₁ : ∀ v, ex (F₁ v) = f₁ (ex v)) (h₂ : ∀ v, ex (F₂ v) = f₂ (ex v)) {h : ℝ} (heq : ∀ v : ℂ, v.im ≤ h → β₁.μ v = β₂.μ v) :
    ∀ᵐ z, z ∈ Metric.ball (0 : ℂ) (Real.exp h) → b₁.μ z = b₂.μ z := by
  have h1 : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  filter_upwards [coeff_ex_lift hf₁ hF₁ h₁, coeff_ex_lift hf₂ hF₂ h₂, h1] with z a1 a2 hz0 hz
  rw [a1, a2, heq _ ?_]
  have h2 : (Complex.I * Complex.log z).im = Real.log ‖z‖ := by simp [Complex.log_re]
  rw [h2, ← Real.log_exp h]
  exact Real.log_le_log (norm_pos_iff.2 hz0) (mem_ball_zero_iff.1 hz).le

end

end MLC.Qc
