import MlcUnconditional.AnnularWidth

/-!
# The width of the annular covering: the bound by an area

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Width of the annular cover". No code of Kurik, no result of Jaswal.

* `eq_of_dil`: a fundamental domain of the dilations.
* `polar_area`: the area of the image of a set in polar coordinates.
* **`log_le_area`**: `log l ≤ 16 π ∫ ρ₁ ^ 2`, where `l` generates the dilations of the annular covering, and `ρ₁` is the averaged metric plus a constant.
-/

open Set Filter Topology Metric Complex MeasureTheory intervalIntegral
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles

noncomputable section

lemma add_sq_le_two (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (one_le_two : (1 : ℝ) ≤ 2)
  have e : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 := fun x => by rw [← ENNReal.rpow_natCast]; norm_num
  rw [e, e, e, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, mul_add] at h
  exact h

/-- **A fundamental domain of the dilations.** -/
lemma eq_of_dil {R : ℂ → ℂ} {l : ℝ} (hl1 : 1 < l) (hgen : ∀ c : ℝ, 0 < c → (∀ y ∈ upper, R (c * y) = R y) → ∃ n : ℤ, c = l ^ n) {z w : ℂ} {c : ℝ} (hzn : ‖z‖ ∈ Ico 1 l) (hwn : ‖w‖ ∈ Ico 1 l) (hc : 0 < c) (he : z = c * w) (hinv : ∀ y ∈ upper, R (c * y) = R y) : z = w := by
  have hl0 : 0 < l := one_pos.trans hl1
  obtain ⟨n, rfl⟩ := hgen c hc hinv
  have h1 : ‖z‖ = l ^ n * ‖w‖ := by rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have h2 : n = 0 := by
    rcases lt_trichotomy n 0 with h | h | h
    · exfalso
      have h3 : l ^ n ≤ l⁻¹ := by
        rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ hl1.le (by omega)
      have h4 : l⁻¹ * ‖w‖ < 1 := by rw [inv_mul_lt_iff₀ hl0, mul_one]; exact hwn.2
      have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg w)
      linarith [hzn.1]
    · exact h
    · exfalso
      have h3 : l ≤ l ^ n := by
        have := zpow_le_zpow_right₀ hl1.le (show (1 : ℤ) ≤ n by omega); rwa [zpow_one] at this
      have h5 : l * 1 ≤ l ^ n * ‖w‖ := mul_le_mul h3 hwn.1 zero_le_one hc.le
      linarith [hzn.2]
  rw [he, h2]; simp

/-- The set of the half plane with the polar coordinates in `W`. -/
def polarSet (W : Set (ℝ × ℝ)) : Set ℂ := {z : ℂ | z ∈ upper ∧ (‖z‖, arg z) ∈ W}

/-- **The area of the image of a set in polar coordinates.** -/
lemma polar_area {ρ : ℂ → ℝ≥0∞} {Y : Set ℂ} {lam : ℝ} {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R upper) {f : ℝ → ℝ → ℝ≥0∞} (hfe : ∀ x > 0, ∀ θ ∈ Ioo 0 Real.pi, f x θ = rayLen ρ Y lam R x θ) {W : Set (ℝ × ℝ)} (hW : MeasurableSet W) (hW1 : W ⊆ Ioi 0 ×ˢ Ioo 0 Real.pi) (hi : InjOn R (polarSet W)) :
    ∫⁻ p in W, f p.1 p.2 ^ 2 * (ENNReal.ofReal p.1)⁻¹ ≤ ∫⁻ w in R '' polarSet W, (avg ρ Y w + ENNReal.ofReal lam) ^ 2 := by
  have hSm : MeasurableSet (polarSet W) := isOpen_upper.measurableSet.inter ((measurable_norm.prodMk measurable_arg) hW)
  have hpolar : ∀ p ∈ W, f p.1 p.2 ^ 2 * (ENNReal.ofReal p.1)⁻¹ = ENNReal.ofReal p.1 * (ENNReal.ofReal (‖deriv R (rayPt p.1 p.2)‖ ^ 2) * (avg ρ Y (R (rayPt p.1 p.2)) + ENNReal.ofReal lam) ^ 2) := fun p hp => by
    obtain ⟨x, θ⟩ := p
    have hx : 0 < x := (hW1 hp).1
    have hx' : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx).ne'
    show f x θ ^ 2 * (ENNReal.ofReal x)⁻¹ = ENNReal.ofReal x * (ENNReal.ofReal (‖deriv R (rayPt x θ)‖ ^ 2) * (avg ρ Y (R (rayPt x θ)) + ENNReal.ofReal lam) ^ 2)
    rw [hfe x hx θ (hW1 hp).2, rayLen, raySpeed, ENNReal.ofReal_mul hx.le, ENNReal.ofReal_pow (norm_nonneg _)]
    generalize avg ρ Y (R (rayPt x θ)) + ENNReal.ofReal lam = a
    generalize ENNReal.ofReal ‖deriv R (rayPt x θ)‖ = b
    calc (a * (ENNReal.ofReal x * b)) ^ 2 * (ENNReal.ofReal x)⁻¹ = (b ^ 2 * a ^ 2) * ENNReal.ofReal x * (ENNReal.ofReal x * (ENNReal.ofReal x)⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hx' ENNReal.ofReal_ne_top]; ring
  calc ∫⁻ p in W, f p.1 p.2 ^ 2 * (ENNReal.ofReal p.1)⁻¹ = ∫⁻ p in W, ENNReal.ofReal p.1 * (ENNReal.ofReal (‖deriv R (rayPt p.1 p.2)‖ ^ 2) * (avg ρ Y (R (rayPt p.1 p.2)) + ENNReal.ofReal lam) ^ 2) := setLIntegral_congr_fun hW hpolar
    _ ≤ ∫⁻ z in polarSet W, ENNReal.ofReal (‖deriv R z‖ ^ 2) * (avg ρ Y (R z) + ENNReal.ofReal lam) ^ 2 := lintegral_polar_le hW hW1 fun z => ENNReal.ofReal (‖deriv R z‖ ^ 2) * (avg ρ Y (R z) + ENNReal.ofReal lam) ^ 2
    _ = _ := lintegral_area isOpen_upper hR hSm (fun z hz => hz.1) hi fun w => (avg ρ Y w + ENNReal.ofReal lam) ^ 2

/-- The length elements are bounded on compact arcs. -/
lemma rayLen_finite {ρ : ℂ → ℝ≥0∞} {Y : Set ℂ} (hY : IsOpen Y) (hYn : Yᶜ.Nonempty) (hρ : Measurable ρ) (hA : ∫⁻ y, ρ y ^ 2 ≠ ⊤) {lam : ℝ} {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R upper) (hRm : MapsTo R upper Y) {x : ℝ} (hx : 0 < x) {a b : ℝ} (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi) :
    ∫⁻ τ in Icc a b, rayLen ρ Y lam R x τ ≠ ⊤ := by
  have hsub : Icc a b ⊆ Ioo 0 Real.pi := fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  have hc : IsCompact ((fun θ => R (rayPt x θ)) '' Icc a b) := isCompact_Icc.image_of_continuousOn ((continuousOn_halfCircle hR hx).mono hsub)
  obtain ⟨M, hM, hM'⟩ := avg_bounded hY hYn hρ hA hc (by rintro _ ⟨t, ht, rfl⟩; exact hRm (rayPt_mem hx (hsub ht)))
  obtain ⟨N, hN⟩ := (isCompact_Icc.bddAbove_image ((continuousOn_raySpeed hR hx).mono hsub) : BddAbove (raySpeed R x '' Icc a b))
  have h1 : ∫⁻ τ in Icc a b, rayLen ρ Y lam R x τ ≤ ∫⁻ _ in Icc a b, (M + ENNReal.ofReal lam) * ENNReal.ofReal N := by
    refine setLIntegral_mono measurable_const fun τ hτ => ?_
    have h2 : raySpeed R x τ ≤ N := hN ⟨τ, hτ, rfl⟩
    have h3 := hM' _ ⟨τ, hτ, rfl⟩
    rw [rayLen]
    exact mul_le_mul' (add_le_add h3 le_rfl) (ENNReal.ofReal_le_ofReal h2)
  refine ne_top_of_le_ne_top ?_ h1
  rw [setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hM, ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

/-- The end of a short arc is near the bush. -/
lemma short_near {P₁ : ℂ → ℂ} {ρ : ℂ → ℝ≥0∞} {Y K : Set ℂ} {l : ℝ} (hl : RingEnd (P₁ ∘ uncayley) Y K l) (hR : DifferentiableOn ℂ (P₁ ∘ uncayley) upper) {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : 0 < x) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (h : ∫⁻ τ in Ioc 0 θ, rayLen ρ Y lam (P₁ ∘ uncayley) x τ < ENNReal.ofReal (1 / 4)) :
    infDist ((P₁ ∘ uncayley) (rayPt x θ)) K ≤ 1 / (4 * lam) := by
  obtain ⟨i1, w1⟩ := speed_lt hR hlam hx hθ h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨τ, h1, h2⟩ := ((ray_start hl hx hε).and (Ioo_mem_nhdsGT hθ.1)).exists
  have hτ : τ ∈ Ioo 0 Real.pi := ⟨h2.1, h2.2.trans hθ.2⟩
  have h3 := (ray_dist hR hx hτ hθ h2.2.le).trans (integral_mono_interval h2.1.le h2.2.le le_rfl (.of_forall (raySpeed_nonneg hx)) i1)
  have h4 := infDist_le_infDist_add_dist (s := K) (x := (P₁ ∘ uncayley) (rayPt x θ)) (y := (P₁ ∘ uncayley) (rayPt x τ))
  rw [dist_comm] at h4
  linarith

variable {k : ℕ} {Y E₀ : Set ℂ} {K : Fin k → Set ℂ} {z₀ : ℂ} {Pa : Fin k → ℂ → ℂ} {P : ℂ → ℂ} {i : Fin k} {ρ : ℂ → ℝ≥0∞} {lam l : ℝ} {f : ℝ → ℝ → ℝ≥0∞}

/-- **Almost all half circles have initial arcs of finite length.** -/
lemma ae_initial (H : HoledDomain Y E₀ K z₀ Pa) (hρ : Measurable ρ) (hA : ∫⁻ y, ρ y ^ 2 ≠ ⊤) (hl : RingEnd (Pa i ∘ uncayley) Y (K i) l) (hgen : ∀ c : ℝ, 0 < c → (∀ y ∈ upper, (Pa i ∘ uncayley) (c * y) = (Pa i ∘ uncayley) y) → ∃ n : ℤ, c = l ^ n)
    (hfm : Measurable (Function.uncurry f)) (hfe : ∀ x > 0, ∀ θ ∈ Ioo 0 Real.pi, f x θ = rayLen ρ Y lam (Pa i ∘ uncayley) x θ) :
    ∀ᵐ x ∂volume.restrict (Ico 1 l), ∀ b ∈ Ioo 0 Real.pi, ∫⁻ τ in Ioc 0 b, f x τ ≠ ⊤ := by
  have hpi := Real.pi_pos
  have hcov := (H.ringCov i).cov
  have hRd : DifferentiableOn ℂ (Pa i ∘ uncayley) upper := hcov.halfPlane.1
  have hRm : MapsTo (Pa i ∘ uncayley) upper Y := hcov.halfPlane.2.1
  have hYn : Yᶜ.Nonempty := by
    obtain ⟨y, hy⟩ := H.nonempty i
    exact ⟨y, fun h => disjoint_left.1 (H.off i) hy h⟩
  have hYv : volume Y ≠ ⊤ := H.pieces.bounded.measure_lt_top.ne
  have hGY : ∫⁻ z in Y, (avg ρ Y z + ENNReal.ofReal lam) ^ 2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun z => add_sq_le_two (avg ρ Y z) (ENNReal.ofReal lam))
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, lintegral_const_mul' _ _ (by norm_num)]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top ?_ (area_avg_le H.isOpen hYn hρ)), ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hYv⟩
    exact ENNReal.mul_ne_top (by norm_num) hA
  obtain ⟨θs, hθs, hcol⟩ := collar_inj hcov hl
  have hθc : min θs (Real.pi / 2) ∈ Ioo 0 Real.pi := ⟨lt_min hθs (by positivity), (min_le_right _ _).trans_lt (by linarith)⟩
  have hW1 : Ico 1 l ×ˢ Ioo 0 (min θs (Real.pi / 2)) ⊆ Ioi (0 : ℝ) ×ˢ Ioo 0 Real.pi := fun p hp => ⟨one_pos.trans_le hp.1.1, hp.2.1, hp.2.2.trans hθc.2⟩
  refine ae_finite_length hfm hθc (ne_top_of_le_ne_top hGY ?_) fun x hx a ha b hb => ?_
  · refine (polar_area hRd hfe (measurableSet_Ico.prod measurableSet_Ioo) hW1 ?_).trans (lintegral_mono_set ?_)
    · intro z hz w hw he
      obtain ⟨c, hc, h1, h2⟩ := hcol w hw.1 z hz.1 (hw.2.2.2.trans_le (min_le_left _ _)) (hz.2.2.2.trans_le (min_le_left _ _)) he.symm
      exact eq_of_dil hl.one_lt hgen hz.2.1 hw.2.1 hc h1 h2
    · rintro _ ⟨z, hz, rfl⟩; exact hRm hz.1
  · have hx0 : 0 < x := one_pos.trans_le hx.1
    have h1 : ∫⁻ τ in Icc a b, f x τ = ∫⁻ τ in Icc a b, rayLen ρ Y lam (Pa i ∘ uncayley) x τ := setLIntegral_congr_fun measurableSet_Icc fun τ hτ => hfe x hx0 τ ⟨ha.1.trans_le hτ.1, hτ.2.trans_lt hb.2⟩
    rw [h1]; exact rayLen_finite H.isOpen hYn hρ hA hRd hRm hx0 ha hb

/-- **Length and area in the annular covering.** `l` generates the dilations under which the covering is invariant. -/
theorem log_le_area (H : HoledDomain Y E₀ K z₀ Pa) (hE₀ : IsClosed E₀) (hP : Dom Y P) (hnt : (K i).Nontrivial)
    (hloop : ∀ (T : Set ℂ) (j : Fin k), IsCompact T → Disjoint (K j) (K i ∪ T) → Disjoint (K j) (Tiles.outer (K i ∪ T)) → diam (K i) ≤ k * diam T) (hρ : Measurable ρ) (hA : ∫⁻ y, ρ y ^ 2 ≠ ⊤) (hlam : 0 < lam) (hlam' : (k : ℝ) < 2 * lam * diam (K i))
    (hadm : ∀ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) → γ 0 ∈ K i → MapsTo γ (Ioo 0 1) Y → (γ 1 ∈ E₀ ∨ ∃ j ≠ i, γ 1 ∈ K j) → IsArc (γ '' Icc 0 1) → 1 ≤ ∫⁻ z in γ '' Icc 0 1, ρ z ∂μH[1])
    (hl : RingEnd (Pa i ∘ uncayley) Y (K i) l) (hgen : ∀ c : ℝ, 0 < c → (∀ y ∈ upper, (Pa i ∘ uncayley) (c * y) = (Pa i ∘ uncayley) y) → ∃ n : ℤ, c = l ^ n) :
    ENNReal.ofReal (Real.log l) ≤ ENNReal.ofReal (16 * Real.pi) * ∫⁻ z in {z | z ∈ Y ∧ infDist z (K i) ≤ 1 / (4 * lam)}, (avg ρ Y z + ENNReal.ofReal lam) ^ 2 := by
  have hpi := Real.pi_pos
  have hcov := (H.ringCov i).cov
  have hRd : DifferentiableOn ℂ (Pa i ∘ uncayley) upper := hcov.halfPlane.1
  have hRm : MapsTo (Pa i ∘ uncayley) upper Y := hcov.halfPlane.2.1
  obtain ⟨f, hfm, hfe⟩ := measurable_rayLen (lam := lam) (Y := Y) hρ hRd
  have hinit := ae_initial H hρ hA hl hgen hfm hfe
  have hW1 : shortSet f l ⊆ Ioi 0 ×ˢ Ioo 0 Real.pi := fun p hp => ⟨one_pos.trans_le hp.1.1, hp.2.1⟩
  have hWf : ∀ p ∈ shortSet f l, ∫⁻ τ in Ioc 0 p.2, rayLen ρ Y lam (Pa i ∘ uncayley) p.1 τ < ENNReal.ofReal (1 / 4) := fun p hp => by
    refine lt_of_le_of_lt (le_of_eq ?_) hp.2.2
    exact setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => (hfe p.1 (hW1 hp).1 τ ⟨hτ.1, hτ.2.trans_lt hp.2.1.2⟩).symm
  refine log_le_of_long hl.one_lt hfm (measurableSet_shortSet hfm) (fun p hp => ⟨hp.1, hp.2.1⟩) ?_ ((polar_area hRd hfe (measurableSet_shortSet hfm) hW1 ?_).trans (lintegral_mono_set ?_))
  · filter_upwards [hinit, ae_restrict_mem measurableSet_Ico] with x hx hxI
    have hx0 : 0 < x := one_pos.trans_le hxI.1
    have h1 := ray_long H hE₀ hP hnt hloop hρ hlam (by nlinarith [diam_nonneg (s := K i)]) hadm hx0
    have h2 : ∫⁻ θ in Ioo 0 Real.pi, f x θ = ∫⁻ θ in Ioo 0 Real.pi, rayLen ρ Y lam (Pa i ∘ uncayley) x θ := setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => hfe x hx0 θ hθ
    rw [← h2] at h1
    have h3 := exists_quarter (by norm_num : (0 : ℝ) < 1 / 4) (hfm.comp measurable_prodMk_left : Measurable (f x)) hx h1
    refine h3.trans (lintegral_mono_set fun θ hθ => ⟨hxI, hθ.1, hθ.2⟩)
  · intro z hz w hw he
    obtain ⟨c, hc, h1, h2⟩ := ray_inj H hE₀ hP hnt hloop hlam hlam' (hW1 hz.2).1 (hW1 hw.2).1 (hW1 hz.2).2 (hW1 hw.2).2 (hWf _ hz.2) (hWf _ hw.2) (((congrArg _ (rayPt_norm_arg z)).trans he).trans (congrArg _ (rayPt_norm_arg w)).symm)
    have h1 := ((rayPt_norm_arg z).symm.trans h1).trans (congrArg _ (rayPt_norm_arg w))
    exact eq_of_dil hl.one_lt hgen hz.2.1 hw.2.1 hc h1 h2
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨hRm hz.1, ?_⟩
    have h1 := short_near hl hRd hlam (hW1 hz.2).1 (hW1 hz.2).2 (hWf _ hz.2)
    exact (congrArg (fun y => infDist ((Pa i ∘ uncayley) y) (K i)) (rayPt_norm_arg z)).symm.trans_le h1

end

end MLC.Waves
