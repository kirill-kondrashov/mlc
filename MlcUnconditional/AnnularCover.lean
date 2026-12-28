import MlcUnconditional.DiscCovering
import MlcUnconditional.DiscTranslation
import MlcUnconditional.RingEnds

/-!
# Annular covers of bounded plane domains

For `docs/plans/bounded_satellites.md`: the width of a level is the width of the annular cover of a disc without the bushes at the bush of `0`. Nothing of the external project is imported.

* `exists_discCov_at`: a bounded plane domain is covered by the disc, with a given point as the image of `0`.
* **`exists_annular_cover`**: let `γ` be a loop in a bounded domain `Y` that goes around a point outside `Y`. Then there is a covering `p` of `Y` by a strip `0 < im w < h` or by the upper half plane, with `p (w + 1) = p w`, in which `γ` lifts to a path from a point `w` to `w ± 1`. The quotient by the translations is the annular cover for `γ`.
* **`mul_height_le`**: a holomorphic map between strips with `f (w + 1) = f w + n` has `n h' ≤ h`. So a ring in `Y` around the same loop has at most the modulus of the annular cover.
-/

open Set Filter Topology Complex Metric
open scoped Real

namespace MLC.Waves

open MLC.Foundations

noncomputable section

/-- A conformal map onto its image is a covering for maps of the disc. -/
lemma isDiscCov_of_bijOn {f : ℂ → ℂ} {V W : Set ℂ} (hV : IsOpen V) (hf : DifferentiableOn ℂ f V) (hb : BijOn f V W) : IsDiscCov f V W := by
  refine ⟨hV, hf, hb.mapsTo, fun z hz => TauCeti.deriv_ne_zero_of_injOn hf hV hb.injOn hz, fun k hk hm a ha b hb' e => ?_⟩
  have hinv := hf.invFunOn hV hb.injOn
  rw [hb.image_eq] at hinv
  refine ⟨Function.invFunOn f V ∘ k, hinv.comp hk hm, fun z hz => Function.invFunOn_mem (hb.surjOn (hm hz)), fun z hz => Function.invFunOn_eq (hb.surjOn (hm hz)), ?_⟩
  rw [Function.comp_apply, ← e]
  exact hb.injOn.leftInvOn_invFunOn hb'

/-- **A bounded domain is covered by the disc**, with a given base point. -/
theorem exists_discCov_at {Y : Set ℂ} (hY : IsOpen Y) (hYb : Bornology.IsBounded Y) {y : ℂ} (hy : y ∈ Y) : ∃ P : ℂ → ℂ, IsDiscCov P (ball 0 1) Y ∧ P 0 = y := by
  obtain ⟨R, hR0, hR⟩ := hYb.subset_ball_lt 0 y
  have hRc : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR0.ne'
  set A : ℂ → ℂ := fun z => y + R * z with hA
  have hAc : Continuous A := by fun_prop
  have hAinj : Function.Injective A := fun a b h => mul_left_cancel₀ hRc (add_left_cancel h)
  set Y' : Set ℂ := A ⁻¹' Y with hY'
  have h1 : Y' ⊆ ball 0 1 := fun z hz => by
    have h2 := mem_ball_iff_norm.1 (hR hz)
    rw [hA] at h2
    simp only [add_sub_cancel_left] at h2
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hR0] at h2
    rw [mem_ball_zero_iff]
    by_contra h3
    nlinarith [not_lt.1 h3]
  obtain ⟨P, hP, hP0⟩ := exists_discCov (hY.preimage hAc) h1 (by rw [mem_preimage]; simpa [hA] using hy)
  have hAY : BijOn A Y' Y := ⟨fun z hz => hz, hAinj.injOn, fun w hw => ⟨(w - y) / R, by rw [hY', mem_preimage, hA]; simp only; rw [mul_div_cancel₀ _ hRc, add_sub_cancel]; exact hw, by simp only [hA]; rw [mul_div_cancel₀ _ hRc, add_sub_cancel]⟩⟩
  refine ⟨A ∘ P, (isDiscCov_of_bijOn (hY.preimage hAc) (by fun_prop) hAY).comp hP, ?_⟩
  rw [Function.comp_apply, hP0]
  simp [hA]

/-- **The annular cover for a loop.** -/
theorem exists_annular_cover {Y : Set ℂ} (hY : IsOpen Y) (hYb : Bornology.IsBounded Y) (γ : C(unitInterval, ℂ)) (hγ : ∀ t, γ t ∈ Y) (hloop : γ 0 = γ 1) {c : ℂ} (hc : c ∉ Y) (hwind : Wind.windingNumber γ c ≠ 0) :
    ∃ (S : Set ℂ) (p : ℂ → ℂ), ((∃ h : ℝ, 0 < h ∧ S = strip h) ∨ S = upper) ∧ IsDiscCov p S Y ∧ (∀ w ∈ S, p (w + 1) = p w) ∧
      ∃ σ : C(unitInterval, ℂ), (∀ t, σ t ∈ S) ∧ (∀ t, p (σ t) = γ t) ∧ (σ 1 = σ 0 + 1 ∨ σ 1 = σ 0 - 1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨P, hP, hP0⟩ := exists_discCov_at hY hYb (hγ 0)
  have hcov := hP.isCoveringMap hY
  -- the lift of the loop
  set γ' : C(unitInterval, Y) := ⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩ with hγ'
  have hbase : γ' 0 = hP.maps.restrict P _ _ ⟨0, h0⟩ := Subtype.ext hP0.symm
  set Γ := hcov.liftPath γ' ⟨0, h0⟩ hbase with hΓ
  have hΓ0 : Γ 0 = ⟨0, h0⟩ := hcov.liftPath_zero γ' _ hbase
  have hΓP : ∀ t, P (Γ t) = γ t := fun t => congrArg Subtype.val (congrFun (hcov.liftPath_lifts γ' _ hbase) t)
  -- it does not close, because of the winding number
  have hne : (0 : ℂ) ≠ Γ 1 := fun h1 => hwind (by
    obtain ⟨L, hL, hLe⟩ := Riem.exists_log_of_isSimplyConnected isOpen_ball (Riem.isSimplyConnected_of_convex (convex_ball (0 : ℂ) 1) ⟨0, h0⟩) (hP.holo.sub_const c) (fun z hz h2 => hc (by rw [← sub_eq_zero.1 h2]; exact hP.maps hz))
    have hcont : Continuous fun t => L (Γ t) := hL.continuousOn.comp_continuous (continuous_subtype_val.comp Γ.continuous) fun t => (Γ t).2
    have := Wind.windingNumber_eq_of_lift γ c hcont (fun t => by rw [hLe _ (Γ t).2, hΓP]) 0 (by rw [← h1, hΓ0]; simp)
    simpa using this)
  obtain ⟨g, hg, hgP, hg0, hgfix⟩ := hP.exists_deck h0 (Γ 1).2 (by rw [hΓP, hP0, hloop])
  -- the coordinate in which `g` is a translation
  have finish : ∀ (S : Set ℂ) (Φ : ℂ → ℂ), IsOpen S → DifferentiableOn ℂ Φ (ball 0 1) → BijOn Φ (ball 0 1) S → ((∀ z ∈ ball (0 : ℂ) 1, Φ (g z) = Φ z + 1) ∨ ∀ z ∈ ball (0 : ℂ) 1, Φ (g z) = Φ z - 1) →
      ∃ p : ℂ → ℂ, IsDiscCov p S Y ∧ (∀ w ∈ S, p (w + 1) = p w) ∧ ∃ σ : C(unitInterval, ℂ), (∀ t, σ t ∈ S) ∧ (∀ t, p (σ t) = γ t) ∧ (σ 1 = σ 0 + 1 ∨ σ 1 = σ 0 - 1) := by
    intro S Φ hS hΦ hΦb hΦg
    set Ψ := Function.invFunOn Φ (ball (0 : ℂ) 1) with hΨ
    have hΨm : ∀ w ∈ S, Ψ w ∈ ball (0 : ℂ) 1 := fun w hw => Function.invFunOn_mem (hΦb.surjOn hw)
    have hΦΨ : ∀ w ∈ S, Φ (Ψ w) = w := fun w hw => Function.invFunOn_eq (hΦb.surjOn hw)
    have hΨΦ : ∀ z ∈ ball (0 : ℂ) 1, Ψ (Φ z) = z := fun z hz => hΦb.injOn.leftInvOn_invFunOn hz
    have hΨd : DifferentiableOn ℂ Ψ S := by
      have := hΦ.invFunOn isOpen_ball hΦb.injOn
      rwa [hΦb.image_eq] at this
    have hΨb : BijOn Ψ S (ball 0 1) := ⟨hΨm, fun a ha b hb e => by rw [← hΦΨ a ha, e, hΦΨ b hb], fun z hz => ⟨Φ z, hΦb.mapsTo hz, hΨΦ z hz⟩⟩
    have hsub : ∀ w ∈ S, P (Ψ (w + 1)) = P (Ψ w) := fun w hw => by
      rcases hΦg with h1 | h1
      · have h2 := h1 _ (hΨm w hw)
        rw [hΦΨ w hw] at h2
        rw [← h2, hΨΦ _ (hg.mapsTo (hΨm w hw)), hgP _ (hΨm w hw)]
      · obtain ⟨z, hz, hzw⟩ := hg.bijOn.surjOn (hΨm w hw)
        have h2 := h1 z hz
        rw [hzw, hΦΨ w hw] at h2
        have h3 : w + 1 = Φ z := by rw [h2]; ring
        rw [h3, hΨΦ z hz, ← hzw, hgP z hz]
    refine ⟨P ∘ Ψ, hP.comp (isDiscCov_of_bijOn hS hΨd hΨb), hsub, ⟨fun t => Φ (Γ t), hΦ.continuousOn.comp_continuous (continuous_subtype_val.comp Γ.continuous) fun t => (Γ t).2⟩, fun t => hΦb.mapsTo (Γ t).2, fun t => ?_, ?_⟩
    · change P (Ψ (Φ (Γ t))) = γ t
      rw [hΨΦ _ (Γ t).2, hΓP]
    · change Φ (Γ 1) = Φ (Γ 0) + 1 ∨ Φ (Γ 1) = Φ (Γ 0) - 1
      rw [hΓ0, ← hg0]
      exact hΦg.imp (fun h1 => h1 0 h0) fun h1 => h1 0 h0
  rcases exists_translation hg (hgfix hne) with ⟨h, hh, Φ, hΦ, hΦb, hΦg⟩ | ⟨Φ, hΦ, hΦb, hΦg⟩
  · obtain ⟨p, h1, h2, h3⟩ := finish (strip h) Φ (isOpen_strip h) hΦ hΦb (.inl hΦg)
    exact ⟨strip h, p, .inl ⟨h, hh, rfl⟩, h1, h2, h3⟩
  · obtain ⟨p, h1, h2, h3⟩ := finish upper Φ isOpen_upper hΦ hΦb hΦg
    exact ⟨upper, p, .inr rfl, h1, h2, h3⟩

/-- **Comparison of heights.** A holomorphic map of the strip of height `h'` into the strip of height `h` with `f (w + 1) = f w + n` has `n h' ≤ h`. For `n = 1`: a ring that lies in `Y` around the same loop has a modulus of at most the height of the annular cover, since its cover maps to it. The proof is the slope of the mean height; injectivity is not needed. -/
theorem mul_height_le {f : ℂ → ℂ} {h h' n : ℝ} (hf : DifferentiableOn ℂ f (strip h')) (hm : MapsTo f (strip h') (strip h)) (hn : ∀ w ∈ strip h', f (w + 1) = f w + n) (hh' : 0 < h') : n * h' ≤ h := by
  have hslope := fun {y₁ y₂ : ℝ} (a1 : 0 < y₁) (a2 : y₁ ≤ y₂) (a3 : y₂ < h') => integral_im_sub (F := f) (η := h') hf (fun z hz1 hz2 => hn z ⟨hz1, hz2⟩) a1 a2 a3
  -- the mean height is between `0` and `h`
  have hmean : ∀ y : ℝ, 0 < y → y < h' → 0 ≤ (∫ x in (0 : ℝ)..1, (f (x + y * I)).im) ∧ (∫ x in (0 : ℝ)..1, (f (x + y * I)).im) ≤ h := fun y a1 a2 => by
    have hin : ∀ x : ℝ, (x : ℂ) + y * I ∈ strip h' := fun x => by
      have : ((x : ℂ) + y * I).im = y := by simp
      exact ⟨by rw [this]; exact a1, by rw [this]; exact a2⟩
    have hc : Continuous fun x : ℝ => (f (x + y * I)).im := Complex.continuous_im.comp (hf.continuousOn.comp_continuous (by fun_prop) hin)
    refine ⟨intervalIntegral.integral_nonneg zero_le_one fun x _ => (hm (hin x)).1.le, ?_⟩
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) zero_le_one (hc.intervalIntegrable _ _) (intervalIntegrable_const (c := h)) fun x _ => (hm (hin x)).2.le
    simpa using this
  have hbound : ∀ y₁ y₂ : ℝ, 0 < y₁ → y₁ ≤ y₂ → y₂ < h' → n * (y₂ - y₁) ≤ h := fun y₁ y₂ a1 a2 a3 => by
    rw [← hslope a1 a2 a3]
    linarith [(hmean y₂ (a1.trans_le a2) a3).2, (hmean y₁ a1 (a2.trans_lt a3)).1]
  -- let the two levels tend to the ends
  have hlim : Tendsto (fun e : ℝ => n * ((h' - e) - e)) (𝓝[>] 0) (𝓝 (n * h')) := by
    have : Continuous fun e : ℝ => n * ((h' - e) - e) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hh')] with e he
  exact hbound e (h' - e) he.1 (by linarith [he.2]) (by linarith [he.1])

end

end MLC.Waves
