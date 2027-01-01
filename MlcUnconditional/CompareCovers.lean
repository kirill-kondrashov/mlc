import MlcUnconditional.AnnularTheorem
import MlcUnconditional.OwnLift

/-!
# Comparison of annular coverings

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Comparison of annular covers". No code of Kurik, no result of Jaswal.

* `multiplier_le`: let `J` map the half plane into itself, points of small argument to points of small argument, and let `J (λ z) = μ J z`. Then `1 < μ ≤ λ`. The proof integrates `arg J` over the arc from `z` to `λ z` in the logarithmic coordinate and uses Cauchy's theorem in a rectangle.
* **`gen_le`**: let `S` map the half plane into `Y`, near `(0, ∞)` to points near the hole `K`, and let `S (λ z) = S z`. Then the generator of the dilations of the annular covering at `K` is at most `λ`.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles

noncomputable section

section Multiplier

variable {J : ℂ → ℂ} {lam mu : ℝ}

lemma exp_mem_upper {ζ : ℂ} (h : ζ.im ∈ Ioo 0 Real.pi) : exp ζ ∈ upper := by
  show 0 < (exp ζ).im
  rw [exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)

lemma arg_exp_strip {ζ : ℂ} (h : ζ.im ∈ Ioo 0 Real.pi) : arg (exp ζ) = ζ.im := by
  rw [← log_im, log_exp (by linarith [h.1, Real.pi_pos]) h.2.le]

/-- The point of the strip with the coordinates `x`, `y`. -/
def stripPt (y x : ℝ) : ℂ := x + y * I

lemma stripPt_im (y x : ℝ) : (stripPt y x).im = y := by simp [stripPt]

lemma continuous_stripPt (y : ℝ) : Continuous (stripPt y) := by unfold stripPt; fun_prop

lemma diffOn_logCoord (hJ : DifferentiableOn ℂ J upper) (hm : MapsTo J upper upper) : DifferentiableOn ℂ (fun ζ => log (J (exp ζ))) {ζ | ζ.im ∈ Ioo 0 Real.pi} := fun ζ hζ => by
  have h1 := exp_mem_upper hζ
  have h2 : DifferentiableAt ℂ J (exp ζ) := hJ.differentiableAt (isOpen_upper.mem_nhds h1)
  exact ((h2.comp ζ differentiableAt_exp).clog (upper_subset_slit (hm h1))).differentiableWithinAt

/-- The integral of the argument over the segment at the height `y`. -/
def argInt (J : ℂ → ℂ) (Λ y : ℝ) : ℝ := ∫ x in (0 : ℝ)..Λ, arg (J (exp (stripPt y x)))

lemma continuous_argSeg (hJ : DifferentiableOn ℂ J upper) (hm : MapsTo J upper upper) {y : ℝ} (hy : y ∈ Ioo 0 Real.pi) : Continuous fun x => log (J (exp (stripPt y x))) :=
  (diffOn_logCoord hJ hm).continuousOn.comp_continuous (continuous_stripPt y) fun x => by show (stripPt y x).im ∈ Ioo 0 Real.pi; rw [stripPt_im]; exact hy

/-- **Cauchy's theorem in the rectangle.** -/
lemma argInt_sub (hJ : DifferentiableOn ℂ J upper) (hm : MapsTo J upper upper) (hlam : 1 < lam) (hmu : 0 < mu) (he : ∀ z ∈ upper, J (lam * z) = mu * J z) {y₁ y₂ : ℝ} (h0 : 0 < y₁) (h12 : y₁ ≤ y₂) (h2 : y₂ < Real.pi) :
    argInt J (Real.log lam) y₂ - argInt J (Real.log lam) y₁ = (y₂ - y₁) * Real.log mu := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  set Λ := Real.log lam with hΛ
  have hΛ0 : 0 < Λ := Real.log_pos hlam
  set H : ℂ → ℂ := fun ζ => log (J (exp ζ)) with hH
  have hHd := diffOn_logCoord hJ hm
  have m1 : y₁ ∈ Ioo 0 Real.pi := ⟨h0, h12.trans_lt h2⟩
  have m2 : y₂ ∈ Ioo 0 Real.pi := ⟨h0.trans_le h12, h2⟩
  have hper : ∀ ζ : ℂ, ζ.im ∈ Ioo 0 Real.pi → H (Λ + ζ) = Real.log mu + H ζ := fun ζ hζ => by
    have h1 := exp_mem_upper hζ
    show log (J (exp (Λ + ζ))) = _
    rw [exp_add, ← ofReal_exp, hΛ, Real.exp_log hlam0, he _ h1, log_ofReal_mul hmu (slitPlane_ne_zero (upper_subset_slit (hm h1)))]
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn H (stripPt y₁ 0) (stripPt y₂ Λ) (hHd.mono fun ζ hζ => by
    have h3 := hζ.2
    rw [mem_preimage, stripPt_im, stripPt_im, uIcc_of_le h12] at h3
    exact ⟨h0.trans_le h3.1, h3.2.trans_lt h2⟩)
  have r1 : (stripPt y₁ 0).re = 0 := by simp [stripPt]
  have r2 : (stripPt y₂ Λ).re = Λ := by simp [stripPt]
  rw [r1, r2, stripPt_im, stripPt_im] at hrect
  have hvc : ContinuousOn (fun y : ℝ => H ((0 : ℝ) + y * I)) (uIcc y₁ y₂) := by
    refine hHd.continuousOn.comp (by fun_prop) fun y hy => ?_
    rw [uIcc_of_le h12] at hy
    show ((((0 : ℝ) : ℂ) + y * I)).im ∈ Ioo 0 Real.pi
    simp only [ofReal_zero, zero_add, im_ofReal_mul, I_im, mul_one]
    exact ⟨h0.trans_le hy.1, hy.2.trans_lt h2⟩
  have hside : ∫ y in y₁..y₂, H ((Λ : ℂ) + y * I) = (y₂ - y₁ : ℝ) * (Real.log mu : ℂ) + ∫ y in y₁..y₂, H ((0 : ℝ) + y * I) := by
    have e1 : ∫ y in y₁..y₂, H ((Λ : ℂ) + y * I) = ∫ y in y₁..y₂, ((Real.log mu : ℂ) + H ((0 : ℝ) + y * I)) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le h12] at hy
      have h3 := hper ((0 : ℝ) + y * I) (by simp only [ofReal_zero, zero_add, im_ofReal_mul, I_im, mul_one]; exact ⟨h0.trans_le hy.1, hy.2.trans_lt h2⟩)
      rw [← h3]; congr 1; push_cast; ring
    rw [e1, intervalIntegral.integral_add intervalIntegrable_const hvc.intervalIntegrable, intervalIntegral.integral_const, real_smul]
  rw [hside] at hrect
  have him : ∀ {y : ℝ}, y ∈ Ioo 0 Real.pi → (∫ x in (0 : ℝ)..Λ, H (x + y * I)).im = argInt J Λ y := fun {y} hy => by
    have h3 := imCLM.intervalIntegral_comp_comm ((continuous_argSeg hJ hm hy).intervalIntegrable 0 Λ (μ := volume))
    rw [argInt]
    refine Eq.trans h3.symm (intervalIntegral.integral_congr fun x _ => ?_)
    show (log (J (exp (stripPt y x)))).im = _
    rw [log_im]
  have h4 := congrArg im hrect
  simp only [smul_eq_mul, add_im, sub_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_im] at h4
  rw [him m1, him m2] at h4
  linarith

/-- **The multiplier.** -/
theorem multiplier_le (hJ : DifferentiableOn ℂ J upper) (hm : MapsTo J upper upper) (hc : ∀ θ > 0, ∃ θ' > 0, ∀ z ∈ upper, arg z < θ' → arg (J z) < θ) (hlam : 1 < lam) (hmu : 0 < mu) (he : ∀ z ∈ upper, J (lam * z) = mu * J z) : 1 < mu ∧ mu ≤ lam := by
  have hpi := Real.pi_pos
  have hlam0 : 0 < lam := one_pos.trans hlam
  set Λ := Real.log lam with hΛ
  have hΛ0 : 0 < Λ := Real.log_pos hlam
  have hmem : ∀ {y : ℝ}, y ∈ Ioo 0 Real.pi → ∀ x : ℝ, exp (stripPt y x) ∈ upper := fun {y} hy x => exp_mem_upper (by rw [stripPt_im]; exact hy)
  have hcont : ∀ {y : ℝ}, y ∈ Ioo 0 Real.pi → Continuous fun x => arg (J (exp (stripPt y x))) := fun {y} hy => by
    have := continuous_im.comp (continuous_argSeg hJ hm hy)
    exact this.congr fun x => log_im _
  have hpos : ∀ {y : ℝ}, y ∈ Ioo 0 Real.pi → 0 < argInt J Λ y := fun {y} hy =>
    intervalIntegral.intervalIntegral_pos_of_pos_on ((hcont hy).intervalIntegrable _ _) (fun x _ => (arg_mem (hm (hmem hy x))).1) hΛ0
  have hle : ∀ {y b : ℝ}, y ∈ Ioo 0 Real.pi → (∀ x, arg (J (exp (stripPt y x))) ≤ b) → argInt J Λ y ≤ Λ * b := fun {y b} hy hb => by
    have h1 := intervalIntegral.integral_mono_on hΛ0.le ((hcont hy).intervalIntegrable (μ := volume) 0 Λ) (intervalIntegrable_const (c := b)) fun x _ => hb x
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1; exact h1
  have hsub := fun {y₁ y₂ : ℝ} (h0 : 0 < y₁) (h12 : y₁ ≤ y₂) (h2 : y₂ < Real.pi) => argInt_sub hJ hm hlam hmu he h0 h12 h2
  -- the multiplier is larger than `1`
  have h1 : 0 < Real.log mu := by
    by_contra hno
    have hhalf : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith⟩
    have h2 := hpos hhalf
    obtain ⟨θ', hθ', h3⟩ := hc (argInt J Λ (Real.pi / 2) / (2 * Λ)) (by positivity)
    set y := min (θ' / 2) (Real.pi / 2) with hy
    have hy0 : 0 < y := lt_min (by positivity) (by positivity)
    have hyI : y ∈ Ioo 0 Real.pi := ⟨hy0, (min_le_right _ _).trans_lt (by linarith)⟩
    have h4 := hle hyI (b := argInt J Λ (Real.pi / 2) / (2 * Λ)) fun x => (h3 _ (hmem hyI x) (by
      rw [arg_exp_strip (by rw [stripPt_im]; exact hyI), stripPt_im]; exact (min_le_left _ _).trans_lt (by linarith))).le
    have h5 : Λ * (argInt J Λ (Real.pi / 2) / (2 * Λ)) = argInt J Λ (Real.pi / 2) / 2 := by field_simp
    have h6 := hsub hy0 (min_le_right _ _) hhalf.2
    have h7 : (Real.pi / 2 - y) * Real.log mu ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (min_le_right _ _)) (not_lt.1 hno)
    linarith
  refine ⟨(Real.log_pos_iff hmu.le).1 h1, ?_⟩
  -- it is at most `lam`
  rw [← Real.log_le_log_iff hmu hlam0]
  by_contra hno
  rw [not_le] at hno
  set m := Real.log mu with hmdef
  set δ := (Real.pi - Real.pi * Λ / m) / 4 with hδ
  have h2 : Real.pi * Λ / m < Real.pi := by rw [div_lt_iff₀ h1]; exact mul_lt_mul_of_pos_left hno hpi
  have h2' : 0 < Real.pi * Λ / m := by positivity
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have h3 := hsub hδ0 (show δ ≤ Real.pi - δ by rw [hδ]; linarith) (by linarith)
  have hI : Real.pi - δ ∈ Ioo 0 Real.pi := ⟨by rw [hδ]; linarith, by linarith⟩
  have h4 := hle hI (b := Real.pi) fun x => (arg_mem (hm (hmem hI x))).2.le
  have h5 := hpos (y := δ) ⟨hδ0, by rw [hδ]; linarith⟩
  have h6 : Real.pi * Λ / m * m = Real.pi * Λ := div_mul_cancel₀ _ h1.ne'
  have h7 : 0 < (Real.pi - Real.pi * Λ / m) * m := mul_pos (by linarith) h1
  have h8 : (Real.pi - δ - δ) * m = (Real.pi * m + Real.pi * Λ) / 2 := by rw [hδ]; linear_combination h6 / 2
  rw [h8] at h3
  rw [sub_mul, h6] at h7
  linarith

end Multiplier

/-- **The lift to the annular covering.** -/
theorem exists_collar_lift {P₁ S : ℂ → ℂ} {Y K : Set ℂ} {l lam : ℝ} (hP : IsDiscCov P₁ (ball 0 1) Y) (hY : IsOpen Y) (hYc : IsPreconnected Y) (hl : RingEnd (P₁ ∘ uncayley) Y K l) (hgen : IsGen (P₁ ∘ uncayley) l) (hS : DifferentiableOn ℂ S upper) (hSm : MapsTo S upper Y) (hlam : 1 < lam) (hSl : ∀ z ∈ upper, S (lam * z) = S z)
    (hnear : ∀ ε > 0, ∃ θ > 0, ∀ z ∈ upper, arg z < θ → infDist (S z) K < ε) :
    ∃ J : ℂ → ℂ, DifferentiableOn ℂ J upper ∧ MapsTo J upper upper ∧ (∀ z ∈ upper, (P₁ ∘ uncayley) (J z) = S z) ∧ (∀ θ > 0, ∃ θ' > 0, ∀ z ∈ upper, arg z < θ' → arg (J z) < θ) ∧ ∃ n : ℤ, ∀ z ∈ upper, J (lam * z) = ((l ^ n : ℝ) : ℂ) * J z := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  -- a lift of `S`
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  have hCd := differentiableOn_cayley (ζ₁ := 1) norm_one
  have hund : DifferentiableOn ℂ uncayley upper := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (2 * I * w + 1) / (2 * I * w - 1)) z := by fun_prop (disch := exact uncayley_den hz)
    exact h1.differentiableWithinAt
  obtain ⟨w, hw, hwe⟩ := hP.surjOn hY hYc ⟨0, h0⟩ (hSm (hC.mapsTo h0))
  obtain ⟨F, F1, F2, F3, -⟩ := hP.lift (S ∘ cayley 1) (hS.comp hCd hC.mapsTo) (hSm.comp hC.mapsTo) 0 h0 w hw hwe
  set J₀ : ℂ → ℂ := cayley 1 ∘ F ∘ uncayley with hJ₀
  have j1 : DifferentiableOn ℂ J₀ upper := hCd.comp (F1.comp hund fun z hz => uncayley_mem hz) fun z hz => F2 (uncayley_mem hz)
  have j2 : MapsTo J₀ upper upper := fun z hz => hC.mapsTo (F2 (uncayley_mem hz))
  have j3 : ∀ z ∈ upper, (P₁ ∘ uncayley) (J₀ z) = S z := fun z hz => by
    show P₁ (uncayley (cayley 1 (F (uncayley z)))) = S z
    rw [uncayley_cayley (F2 (uncayley_mem hz)), F3 _ (uncayley_mem hz), Function.comp_apply, cayley_uncayley hz]
  -- small sectors go to one collar
  obtain ⟨θ₂, hθ₂, hsep⟩ := hl.sep
  obtain ⟨θ₃, hθ₃, hsec⟩ := exists_sector hP hP hY hYc hl
  obtain ⟨ε, hε, h1⟩ := hsec (min θ₂ θ₃) ⟨lt_min hθ₂ hθ₃, min_le_right _ _⟩
  obtain ⟨θ', hθ', h2⟩ := hnear ε hε
  have hone : sector (dilation (one_pos : (0 : ℝ) < 1)) θ' = {z | z ∈ upper ∧ arg z < θ'} := by
    have e : (dilation (one_pos : (0 : ℝ) < 1)).onPlane = fun z => z := funext fun z => by rw [dilation_onPlane, ofReal_one, one_mul]
    rw [sector, e]; exact image_id' _
  have hlowc : IsPreconnected {z | z ∈ upper ∧ arg z < θ'} := hone ▸ isPreconnected_sector _ _
  have hlown : {z | z ∈ upper ∧ arg z < θ'}.Nonempty := hone ▸ sector_nonempty _ hθ'
  obtain ⟨m, hm, h3, -⟩ := h1 (J₀ '' {z | z ∈ upper ∧ arg z < θ'}) (by rintro _ ⟨z, hz, rfl⟩; exact j2 hz.1) (hlowc.image _ (j1.continuousOn.mono fun z hz => hz.1)) (hlown.image _) (by
    rintro _ ⟨z, hz, rfl⟩; rw [j3 z hz.1]; exact h2 z hz.1 hz.2)
  -- the lift in the coordinate of this collar
  set J : ℂ → ℂ := m.inv.onPlane ∘ J₀ with hJdef
  have hinv : ∀ z ∈ upper, m.onPlane (m.inv.onPlane z) = z := fun z hz => by
    have := Moebius.onPlane_inv (g := m.inv) (z := z) hz; rwa [Moebius.inv_inv] at this
  have i1 : DifferentiableOn ℂ J upper := DifferentiableOn.comp (Branch.onPlane_diff m.inv) j1 j2
  have i2 : MapsTo J upper upper := fun z hz => Moebius.onPlane_im (j2 hz)
  have i3 : ∀ z ∈ upper, (P₁ ∘ uncayley) (J z) = S z := fun z hz => by
    rw [← hm _ (i2 hz)]
    show (P₁ ∘ uncayley) (m.onPlane (m.inv.onPlane (J₀ z))) = _
    rw [hinv _ (j2 hz)]; exact j3 z hz
  have i4 : ∀ z ∈ upper, arg z < θ' → arg (J z) < θ₂ := fun z hz hza => by
    obtain ⟨w, ⟨hw, hwa⟩, e⟩ := h3 ⟨z, ⟨hz, hza⟩, rfl⟩
    show arg (m.inv.onPlane (J₀ z)) < θ₂
    rw [← e, Moebius.onPlane_inv hw]; exact hwa.trans_le (min_le_left _ _)
  have i5 : ∀ θ > 0, ∃ θ' > 0, ∀ z ∈ upper, arg z < θ' → arg (J z) < θ := fun θ hθ => by
    obtain ⟨ε', hε', n1⟩ := hl.near (min θ θ₂) (lt_min hθ hθ₂)
    obtain ⟨θ₄, hθ₄, n2⟩ := hnear ε' hε'
    refine ⟨min θ' θ₄, lt_min hθ' hθ₄, fun z hz hza => ?_⟩
    obtain ⟨w, hw, hwa, hwe⟩ := n1 (S z) (hSm hz) (n2 z hz (hza.trans_le (min_le_right _ _)))
    have h4 := hsep _ (i2 hz) w hw (i4 z hz (hza.trans_le (min_le_left _ _))) (hwa.trans_le (min_le_right _ _)) (by rw [i3 z hz]; exact hwe.symm)
    rw [h4]; exact hwa.trans_le (min_le_left _ _)
  -- the multiplier
  obtain ⟨θs, hθs, hcol⟩ := collar_inj hP hl
  obtain ⟨θ₅, hθ₅, h5⟩ := i5 θs hθs
  obtain ⟨z₁, hz₁⟩ : ∃ z : ℂ, z ∈ upper ∧ arg z < θ₅ := by
    obtain ⟨_, ⟨z, hz, -⟩⟩ := sector_nonempty (dilation (one_pos : (0 : ℝ) < 1)) hθ₅
    exact ⟨z, hz⟩
  have hdm : ∀ {c : ℝ}, 0 < c → ∀ {y : ℂ}, y ∈ upper → (c : ℂ) * y ∈ upper := fun {c} hc {y} hy => dil_mem hc hy
  obtain ⟨mu, hmu, e1, e2⟩ := hcol (J z₁) (i2 hz₁.1) (J (lam * z₁)) (i2 (hdm hlam0 hz₁.1)) (h5 _ hz₁.1 hz₁.2) (h5 _ (hdm hlam0 hz₁.1) (by rw [arg_real_mul _ hlam0]; exact hz₁.2)) (by rw [i3 _ hz₁.1, i3 _ (hdm hlam0 hz₁.1), hSl _ hz₁.1])
  have he : ∀ z ∈ upper, J (lam * z) = mu * J z := by
    have g1 : DifferentiableOn ℂ (fun z => J (lam * z)) upper := i1.comp (by fun_prop) fun z hz => hdm hlam0 hz
    have g2 : DifferentiableOn ℂ (fun z => (mu : ℂ) * J z) upper := i1.const_mul _
    have hstr := (((hP.halfPlane.1).analyticOnNhd isOpen_upper) (J (lam * z₁)) (i2 (hdm hlam0 hz₁.1))).hasStrictDerivAt.eventually_left_inverse (hP.halfPlane.2.2.1 _ (i2 (hdm hlam0 hz₁.1)))
    have c1 : Tendsto (fun z => J (lam * z)) (𝓝 z₁) (𝓝 (J (lam * z₁))) := (g1.differentiableAt (isOpen_upper.mem_nhds hz₁.1)).continuousAt
    have c2 : Tendsto (fun z => (mu : ℂ) * J z) (𝓝 z₁) (𝓝 (J (lam * z₁))) := by rw [e1]; exact (g2.differentiableAt (isOpen_upper.mem_nhds hz₁.1)).continuousAt
    refine (g1.analyticOnNhd isOpen_upper).eqOn_of_preconnected_of_eventuallyEq (g2.analyticOnNhd isOpen_upper) (convex_halfSpace_im_gt 0).isPreconnected hz₁.1 ?_
    filter_upwards [c1.eventually hstr, c2.eventually hstr, isOpen_upper.mem_nhds hz₁.1] with z k1 k2 hz
    rw [← k1, ← k2, i3 _ (hdm hlam0 hz), hSl z hz, e2 _ (i2 hz), i3 z hz]
  obtain ⟨n, rfl⟩ := hgen mu hmu e2
  exact ⟨J, i1, i2, i3, i5, n, he⟩

/-- **Comparison of annular coverings.** -/
theorem gen_le {P₁ S : ℂ → ℂ} {Y K : Set ℂ} {l lam : ℝ} (hP : IsDiscCov P₁ (ball 0 1) Y) (hY : IsOpen Y) (hYc : IsPreconnected Y) (hl : RingEnd (P₁ ∘ uncayley) Y K l) (hgen : IsGen (P₁ ∘ uncayley) l) (hS : DifferentiableOn ℂ S upper) (hSm : MapsTo S upper Y) (hlam : 1 < lam) (hSl : ∀ z ∈ upper, S (lam * z) = S z)
    (hnear : ∀ ε > 0, ∃ θ > 0, ∀ z ∈ upper, arg z < θ → infDist (S z) K < ε) : l ≤ lam := by
  obtain ⟨J, i1, i2, -, i5, n, he⟩ := exists_collar_lift hP hY hYc hl hgen hS hSm hlam hSl hnear
  obtain ⟨h6, h7⟩ := multiplier_le i1 i2 i5 hlam (zpow_pos (one_pos.trans hl.one_lt) n) he
  have hn : 1 ≤ n := by
    by_contra hn
    have := zpow_le_one_of_nonpos₀ hl.one_lt.le (show n ≤ 0 by omega)
    linarith
  calc l = l ^ (1 : ℤ) := (zpow_one l).symm
    _ ≤ l ^ n := zpow_le_zpow_right₀ hl.one_lt.le hn
    _ ≤ lam := h7

/-- `g` is the generator of the dilations of the annular covering of `Y` at the hole `K`; the annular width is `log g / π`. -/
def AnnGen (Y K : Set ℂ) (g : ℝ) : Prop := ∃ P₁ : ℂ → ℂ, IsDiscCov P₁ (ball 0 1) Y ∧ RingEnd (P₁ ∘ uncayley) Y K g ∧ IsGen (P₁ ∘ uncayley) g

lemma AnnGen.one_lt {Y K : Set ℂ} {g : ℝ} (h : AnnGen Y K g) : 1 < g := by obtain ⟨P, -, h, -⟩ := h; exact h.one_lt

/-- An annular covering of a subdomain at the same hole has a larger generator. -/
lemma AnnGen.le_of_map {Y K : Set ℂ} {g lam : ℝ} (h : AnnGen Y K g) (hY : IsOpen Y) (hYc : IsPreconnected Y) {S : ℂ → ℂ} (hS : DifferentiableOn ℂ S upper) (hSm : MapsTo S upper Y) (hlam : 1 < lam) (hSl : ∀ z ∈ upper, S (lam * z) = S z) (hnear : ∀ ε > 0, ∃ θ > 0, ∀ z ∈ upper, arg z < θ → infDist (S z) K < ε) : g ≤ lam := by
  obtain ⟨P, h1, h2, h3⟩ := h
  exact gen_le h1 hY hYc h2 h3 hS hSm hlam hSl hnear

/-- **The generator does not depend on the covering.** -/
lemma AnnGen.unique {Y K : Set ℂ} {g g' : ℝ} (h : AnnGen Y K g) (h' : AnnGen Y K g') (hY : IsOpen Y) (hYc : IsPreconnected Y) : g = g' := by
  have key : ∀ {g g' : ℝ}, AnnGen Y K g → AnnGen Y K g' → g ≤ g' := fun h h' => by
    obtain ⟨P, h1, h2, -⟩ := h'
    exact h.le_of_map hY hYc h1.halfPlane.1 h1.halfPlane.2.1 h2.one_lt h2.dil fun ε hε => exists_low_near h2 hε
  exact le_antisymm (key h h') (key h' h)

end

end MLC.Waves
