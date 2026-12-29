import MlcUnconditional.RayInjective
import MlcUnconditional.CoveringLemma

/-!
# The width of the annular covering

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Width of the annular cover". No code of Kurik, no result of Jaswal.

* `collar_inj`: near the bush the annular covering is injective modulo dilations.
* `exists_quarter`: if the length of the initial arcs is finite, the initial arcs of length less than `1 / 4` have together length at least `1 / 4`.
* **`log_le_area`**: `log l ≤ 16 π ∫ ρ₁ ^ 2`, where `l` generates the dilations of the annular covering, and `ρ₁` is the averaged metric plus a constant.
-/

open Set Filter Topology Metric Complex MeasureTheory intervalIntegral
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles

noncomputable section

/-- **Near the bush the covering is injective modulo dilations.** -/
theorem collar_inj {P₁ : ℂ → ℂ} {Y K : Set ℂ} {l : ℝ} (hP : IsDiscCov P₁ (ball 0 1) Y) (hl : RingEnd (P₁ ∘ uncayley) Y K l) : ∃ θs > 0, ∀ z ∈ upper, ∀ w ∈ upper, arg z < θs → arg w < θs → (P₁ ∘ uncayley) z = (P₁ ∘ uncayley) w → ∃ c : ℝ, 0 < c ∧ w = c * z ∧ ∀ y ∈ upper, (P₁ ∘ uncayley) (c * y) = (P₁ ∘ uncayley) y := by
  obtain ⟨θs, hθs, hsep⟩ := hl.sep
  refine ⟨θs, hθs, fun z hz w hw hza hwa he => ?_⟩
  obtain ⟨g, g1, g2, -⟩ := hP.halfPlane.2.2.2 z hz w hw he
  set O : Set ℂ := {y | y ∈ upper ∧ arg y < θs ∧ arg (g.onPlane y) < θs} with hO
  have hOo : IsOpen O := by
    have ha : ContinuousOn arg upper := fun z hz => (continuousAt_arg (.inr (ne_of_gt hz))).continuousWithinAt
    have e : O = (upper ∩ arg ⁻¹' Iio θs) ∩ (upper ∩ (fun z => arg (g.onPlane z)) ⁻¹' Iio θs) := by
      ext z; simp only [hO, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio]; tauto
    rw [e]
    exact (ha.isOpen_inter_preimage isOpen_upper isOpen_Iio).inter ((ha.comp (Branch.onPlane_diff g).continuousOn fun z hz => Moebius.onPlane_im hz).isOpen_inter_preimage isOpen_upper isOpen_Iio)
  obtain ⟨e1, e2, e3⟩ := moebius_of_arg hOo (fun z hz => hz.1) ⟨z, hz, hza, by rw [g1]; exact hwa⟩ fun y hy => hsep _ (Moebius.onPlane_im hy.1) _ hy.1 hy.2.2 hy.2.1 (g2 y hy.1)
  have hs0 : g.s ≠ 0 := right_ne_zero_of_mul (e3.symm ▸ one_ne_zero)
  have hp0 : g.p ≠ 0 := left_ne_zero_of_mul (e3.symm ▸ one_ne_zero)
  have hdil : ∀ z, g.onPlane z = ((g.p ^ 2 : ℝ) : ℂ) * z := fun z => by
    rw [Moebius.onPlane, e1, e2]
    have h4 : (g.s : ℂ) ≠ 0 := by exact_mod_cast hs0
    have h5 : (g.p : ℂ) * g.s = 1 := by exact_mod_cast e3
    rw [ofReal_zero, add_zero, zero_mul, zero_add, div_eq_iff h4]
    push_cast; linear_combination (-(g.p : ℂ) * z) * h5
  exact ⟨g.p ^ 2, by positivity, by rw [← hdil, g1], fun y hy => by rw [← hdil]; exact g2 y hy⟩

/-- **Initial arcs of length less than `1 / 4`.** -/
theorem exists_quarter {f : ℝ → ℝ≥0∞} {T : ℝ} {s : ℝ} (hs : 0 < s) (hf : Measurable f) (hfin : ∀ b ∈ Ioo 0 T, ∫⁻ t in Ioc 0 b, f t ≠ ⊤) (htot : ENNReal.ofReal s ≤ ∫⁻ t in Ioo 0 T, f t) : ENNReal.ofReal s ≤ ∫⁻ t in {t | t ∈ Ioo 0 T ∧ ∫⁻ r in Ioc 0 t, f r < ENNReal.ofReal s}, f t := by
  classical
  by_cases hall : ∀ b ∈ Ioo 0 T, ∫⁻ t in Ioc 0 b, f t < ENNReal.ofReal s
  · have : {t | t ∈ Ioo 0 T ∧ ∫⁻ r in Ioc 0 t, f r < ENNReal.ofReal s} = Ioo 0 T := by ext t; exact ⟨fun h => h.1, fun h => ⟨h, hall t h⟩⟩
    rw [this]; exact htot
  push Not at hall
  obtain ⟨b, hb, hbs⟩ := hall
  -- the primitive as a real function
  set g : ℝ → ℝ := fun t => (f t).toReal with hg
  have hgm : Measurable g := hf.ennreal_toReal
  have hae : ∀ᵐ t ∂volume.restrict (Ioc 0 b), f t < ⊤ := ae_lt_top hf (hfin b hb)
  have hgi : IntegrableOn g (Ioc 0 b) := integrable_toReal_of_lintegral_ne_top hf.aemeasurable (hfin b hb)
  have hgi' : IntervalIntegrable g volume 0 b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).2 hgi
  set F : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, g r with hF
  have hFe : ∀ t ∈ Icc 0 b, ∫⁻ r in Ioc 0 t, f r = ENNReal.ofReal (F t) := fun t ht => by
    have hsub : Ioc 0 t ⊆ Ioc 0 b := Ioc_subset_Ioc le_rfl ht.2
    rw [hF]
    show _ = ENNReal.ofReal (∫ r in (0 : ℝ)..t, g r)
    rw [integral_of_le ht.1, integral_toReal hf.aemeasurable (ae_mono (Measure.restrict_mono hsub le_rfl) hae), ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top (hfin b hb) (lintegral_mono_set hsub)
  have hFc : ContinuousOn F (Icc 0 b) := by
    have := continuousOn_primitive_interval' hgi' (a := 0) (by rw [uIcc_of_le hb.1.le]; exact ⟨le_rfl, hb.1.le⟩)
    rwa [uIcc_of_le hb.1.le] at this
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hFb : s ≤ F b := by
    rw [hFe b ⟨hb.1.le, le_rfl⟩] at hbs
    by_contra h
    have h1 := (ENNReal.ofReal_le_ofReal_iff' .. ).1 hbs
    rcases h1 with h1 | h1
    · exact h h1
    · linarith
  -- the first time at which the length is `s`
  set A : Set ℝ := {t | t ∈ Icc 0 b ∧ s ≤ F t} with hA
  have hAc : IsClosed A := isClosed_Icc.isClosed_le continuousOn_const hFc
  have hAn : A.Nonempty := ⟨b, ⟨hb.1.le, le_rfl⟩, hFb⟩
  have hAb : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  set t₀ := sInf A with ht₀
  have ht₀A : t₀ ∈ A := hAc.csInf_mem hAn hAb
  have hsub : Ioo 0 t₀ ⊆ {t | t ∈ Ioo 0 T ∧ ∫⁻ r in Ioc 0 t, f r < ENNReal.ofReal s} := fun t ht => by
    have ht1 : t ∈ Icc 0 b := ⟨ht.1.le, ht.2.le.trans ht₀A.1.2⟩
    refine ⟨⟨ht.1, ht1.2.trans_lt hb.2⟩, ?_⟩
    rw [hFe t ht1, ENNReal.ofReal_lt_ofReal_iff hs]
    by_contra h
    exact absurd (csInf_le hAb (show t ∈ A from ⟨ht1, not_lt.1 h⟩)) (not_le.2 ht.2)
  refine le_trans ?_ (lintegral_mono_set hsub)
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, hFe t₀ ht₀A.1]
  exact ENNReal.ofReal_le_ofReal ht₀A.2

/-! ### Length and area -/

/-- Cauchy and Schwarz. -/
lemma sq_lintegral_mul_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) : (∫⁻ y, f y * g y ∂μ) ^ 2 ≤ (∫⁻ y, f y ^ 2 ∂μ) * ∫⁻ y, g y ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply] at h
  have h2 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc (∫⁻ y, f y * g y ∂μ) ^ 2 ≤ ((∫⁻ y, f y ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ y, g y ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, h2, h2]; congr 1 <;> exact lintegral_congr fun y => by norm_cast

/-- The area formula for an injective holomorphic map. -/
lemma lintegral_area {f : ℂ → ℂ} {V S : Set ℂ} (hV : IsOpen V) (hf : DifferentiableOn ℂ f V) (hS : MeasurableSet S) (hSV : S ⊆ V) (hi : InjOn f S) (G : ℂ → ℝ≥0∞) : ∫⁻ z in S, ENNReal.ofReal (‖deriv f z‖ ^ 2) * G (f z) = ∫⁻ w in f '' S, G w := by
  have hdet : ∀ d : ℂ, |((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).det| = ‖d‖ ^ 2 := fun d => by
    have : ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).det = normSq d := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, normSq_apply]
    rw [this, abs_of_nonneg (normSq_nonneg d), normSq_eq_norm_sq]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ) (fun z hz => ?_) hi]
  · simp only [hdet]
  · exact ((hf.differentiableAt (hV.mem_nhds (hSV hz))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

/-- The averaged metric is bounded on compact subsets. -/
lemma avg_bounded {Y : Set ℂ} {ρ : ℂ → ℝ≥0∞} (hY : IsOpen Y) (hYn : Yᶜ.Nonempty) (hρ : Measurable ρ) (hA : ∫⁻ y, ρ y ^ 2 ≠ ⊤) {C : Set ℂ} (hC : IsCompact C) (hCY : C ⊆ Y) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ z ∈ C, avg ρ Y z ≤ M := by
  rcases C.eq_empty_or_nonempty with h0 | h0
  · exact ⟨0, ENNReal.zero_ne_top, fun z hz => by rw [h0] at hz; exact absurd hz (notMem_empty z)⟩
  obtain ⟨a, ha, hmin⟩ := hC.exists_isMinOn h0 (continuous_rad (Y := Y)).continuousOn
  have hr := rad_pos hY hYn (hCY ha)
  have hv : volume (ball a (rad Y a)) ≠ 0 := (measure_ball_pos volume a hr).ne'
  set N := (∫⁻ y, ρ y ^ 2) / volume (ball a (rad Y a)) with hN
  have hNt : N ≠ ⊤ := ENNReal.div_ne_top hA hv
  refine ⟨N ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hNt, fun z hz => ?_⟩
  have h1 : rad Y a ≤ rad Y z := hmin hz
  have h2 : avg ρ Y z ^ 2 ≤ N := by
    refine (avg_sq_le hρ (hr.trans_le h1)).trans (ENNReal.div_le_div (setLIntegral_le_lintegral _ _) ?_)
    rw [volume_ball_scale a hr.le, volume_ball_scale z (hr.trans_le h1).le]
    gcongr
  have h3 : avg ρ Y z = (avg ρ Y z ^ 2) ^ (1 / 2 : ℝ) := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [h3]; exact ENNReal.rpow_le_rpow h2 (by norm_num)

/-! ### Polar coordinates -/

lemma norm_rayPt {x : ℝ} (hx : 0 < x) (θ : ℝ) : ‖rayPt x θ‖ = x := by
  rw [rayPt, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.le]

lemma rayPt_norm_arg (z : ℂ) : rayPt ‖z‖ (arg z) = z := norm_mul_exp_arg_mul_I z

lemma polar_eq (p : ℝ × ℝ) : Complex.polarCoord.symm p = rayPt p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, rayPt, exp_mul_I]; push_cast; ring

/-- The points of the half plane in polar coordinates. -/
lemma lintegral_polar_le {W : Set (ℝ × ℝ)} (hW : MeasurableSet W) (hW1 : W ⊆ Ioi 0 ×ˢ Ioo 0 Real.pi) (F : ℂ → ℝ≥0∞) : ∫⁻ p in W, ENNReal.ofReal p.1 * F (rayPt p.1 p.2) ≤ ∫⁻ z in {z : ℂ | z ∈ upper ∧ (‖z‖, arg z) ∈ W}, F z := by
  have hSm : MeasurableSet {z : ℂ | z ∈ upper ∧ (‖z‖, arg z) ∈ W} := isOpen_upper.measurableSet.inter ((measurable_norm.prodMk measurable_arg) hW)
  rw [← lintegral_indicator hSm, ← Complex.lintegral_comp_polarCoord_symm]
  have hsub : W ⊆ polarCoord.target := fun p hp => by
    have h := hW1 hp
    rw [polarCoord_target]; exact ⟨h.1, by linarith [h.2.1, Real.pi_pos], h.2.2⟩
  refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
  refine setLIntegral_congr_fun hW fun p hp => ?_
  have h := hW1 hp
  have h1 : (0 : ℝ) < p.1 := h.1
  show _ = ENNReal.ofReal p.1 • _
  rw [polar_eq, indicator_of_mem, smul_eq_mul]
  exact ⟨rayPt_mem h1 h.2, by rw [norm_rayPt h1, arg_rayPt h1 h.2]; exact hp⟩

/-- The length elements are measurable. -/
lemma measurable_rayLen {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) {Y : Set ℂ} {lam : ℝ} {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R upper) : ∃ f : ℝ → ℝ → ℝ≥0∞, Measurable (Function.uncurry f) ∧ ∀ x > 0, ∀ θ ∈ Ioo 0 Real.pi, f x θ = rayLen ρ Y lam R x θ := by
  classical
  -- a measurable extension of the covering map
  set R' : ℂ → ℂ := upper.piecewise R fun _ => 0 with hR'
  have hR'm : Measurable R' := hR.continuousOn.measurable_piecewise continuousOn_const isOpen_upper.measurableSet
  have hpt : Measurable fun p : ℝ × ℝ => rayPt p.1 p.2 := by unfold rayPt; fun_prop
  have hravg : Measurable (avg ρ Y) := by
    have h1 : Measurable fun q : ℂ × ℂ => ρ (q.1 + rad Y q.1 * q.2) := hρ.comp (by
      have := continuous_rad (Y := Y)
      fun_prop)
    exact (h1.lintegral_prod_right' (ν := volume.restrict (ball (0 : ℂ) 1))).div_const _
  refine ⟨fun x θ => (avg ρ Y (R' (rayPt x θ)) + ENNReal.ofReal lam) * ENNReal.ofReal (x * ‖deriv R (rayPt x θ)‖), ?_, fun x hx θ hθ => ?_⟩
  · exact ((hravg.comp (hR'm.comp hpt)).add_const _).mul ((measurable_fst.mul ((measurable_deriv R).comp hpt).norm).ennreal_ofReal)
  · show (avg ρ Y (R' (rayPt x θ)) + _) * _ = _
    rw [hR', piecewise_eq_of_mem _ _ _ (rayPt_mem hx hθ)]; rfl

/-! ### The analysis in the coordinates `x`, `θ` -/

variable {f : ℝ → ℝ → ℝ≥0∞} {l : ℝ}

/-- The short initial arcs. -/
def shortSet (f : ℝ → ℝ → ℝ≥0∞) (l : ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ Ico 1 l ∧ p.2 ∈ Ioo 0 Real.pi ∧ ∫⁻ τ in Ioc 0 p.2, f p.1 τ < ENNReal.ofReal (1 / 4)}

lemma measurableSet_shortSet (hf : Measurable (Function.uncurry f)) : MeasurableSet (shortSet f l) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × ℝ => {q : (ℝ × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.2}.indicator (fun q => f q.1.1 q.2) q := by
    refine Measurable.indicator (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) ?_
    have a1 : MeasurableSet {q : (ℝ × ℝ) × ℝ | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
    have a2 : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.2} := measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)
    exact a1.inter a2
  have h2 : Measurable fun p : ℝ × ℝ => ∫⁻ τ in Ioc 0 p.2, f p.1 τ := by
    have h3 := h1.lintegral_prod_right' (ν := volume)
    refine (congrArg Measurable (funext fun p => ?_)).mp h3
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun τ => ?_
    by_cases h : τ ∈ Ioc 0 p.2
    · rw [indicator_of_mem h, indicator_of_mem (show (p, τ) ∈ {q : (ℝ × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.2} from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show (p, τ) ∉ {q : (ℝ × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.2} from h)]
  exact (measurable_fst measurableSet_Ico).inter ((measurable_snd measurableSet_Ioo).inter (h2 measurableSet_Iio))

lemma lintegral_inv_Ico (hl : 1 < l) : ∫⁻ x in Ico 1 l, (ENNReal.ofReal x)⁻¹ = ENNReal.ofReal (Real.log l) := by
  have h1 : ∫⁻ x in Ico 1 l, (ENNReal.ofReal x)⁻¹ = ∫⁻ x in Ioc 1 l, ENNReal.ofReal x⁻¹ := by
    rw [setLIntegral_congr Ico_ae_eq_Ioc]
    exact setLIntegral_congr_fun measurableSet_Ioc fun x hx => (ENNReal.ofReal_inv_of_pos (one_pos.trans hx.1)).symm
  have h2 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 1 l := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hl.le]
    exact continuousOn_inv₀.mono fun x hx => (one_pos.trans_le hx.1).ne'
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal h2.1 ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun x hx => inv_nonneg.2 (one_pos.trans hx.1).le)), ← integral_of_le hl.le, integral_inv_of_pos one_pos (one_pos.trans hl), div_one]

/-- **Length and area.** -/
theorem log_le_of_long (hl : 1 < l) (hf : Measurable (Function.uncurry f)) {W : Set (ℝ × ℝ)} (hW : MeasurableSet W) (hW1 : W ⊆ Ico 1 l ×ˢ Ioo 0 Real.pi) (hlong : ∀ᵐ x ∂volume.restrict (Ico 1 l), ENNReal.ofReal (1 / 4) ≤ ∫⁻ θ in {θ | (x, θ) ∈ W}, f x θ) {A : ℝ≥0∞} (hA : ∫⁻ p in W, f p.1 p.2 ^ 2 * (ENNReal.ofReal p.1)⁻¹ ≤ A) :
    ENNReal.ofReal (Real.log l) ≤ ENNReal.ofReal (16 * Real.pi) * A := by
  have hpi := Real.pi_pos
  have hf' : Measurable fun p : ℝ × ℝ => f p.1 p.2 := hf
  have hinv : Measurable fun p : ℝ × ℝ => (ENNReal.ofReal p.1)⁻¹ := measurable_fst.ennreal_ofReal.inv
  have hsec : ∀ x, MeasurableSet {θ | (x, θ) ∈ W} := fun x => measurable_prodMk_left hW
  -- integrals over `W` as iterated integrals
  have hiter : ∀ {h : ℝ × ℝ → ℝ≥0∞}, Measurable h → ∫⁻ p in W, h p = ∫⁻ x, ∫⁻ θ in {θ | (x, θ) ∈ W}, h (x, θ) := fun {h} hh => by
    rw [← lintegral_indicator hW, Measure.volume_eq_prod, lintegral_prod _ (hh.indicator hW).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_indicator (hsec x)]; rfl
  set J := ENNReal.ofReal (Real.log l) with hJ
  have hJi : ∫⁻ x in Ico 1 l, (ENNReal.ofReal x)⁻¹ = J := lintegral_inv_Ico hl
  have hJ0 : J ≠ 0 := (ENNReal.ofReal_pos.2 (Real.log_pos hl)).ne'
  have hJt : J ≠ ⊤ := ENNReal.ofReal_ne_top
  -- the lengths
  have h1 : ENNReal.ofReal (1 / 4) * J ≤ ∫⁻ p in W, f p.1 p.2 * (ENNReal.ofReal p.1)⁻¹ := by
    have e := hiter (h := fun p => f p.1 p.2 * (ENNReal.ofReal p.1)⁻¹) (hf'.mul hinv)
    rw [e, ← hJi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral (Ico 1 l) _)
    filter_upwards [hlong, ae_restrict_mem measurableSet_Ico] with x hx hxI
    have hx0 : (ENNReal.ofReal x)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (one_pos.trans_le hxI.1)).ne'
    show ENNReal.ofReal (1 / 4) * (ENNReal.ofReal x)⁻¹ ≤ ∫⁻ θ in {θ | (x, θ) ∈ W}, f x θ * (ENNReal.ofReal x)⁻¹
    rw [lintegral_mul_const' _ _ hx0]; gcongr
  -- the measure of `W`
  have h2 : ∫⁻ p in W, (ENNReal.ofReal p.1)⁻¹ ≤ ENNReal.ofReal Real.pi * J := by
    refine (lintegral_mono_set hW1).trans (le_of_eq ?_)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hinv.aemeasurable]
    simp only [setLIntegral_const, Real.volume_Ioo, sub_zero]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hJi, mul_comm]
  -- Cauchy and Schwarz with the weight `1 / x`
  have h3 : (∫⁻ p in W, f p.1 p.2 * (ENNReal.ofReal p.1)⁻¹) ^ 2 ≤ A * (ENNReal.ofReal Real.pi * J) := by
    have h4 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    set u : ℝ × ℝ → ℝ≥0∞ := fun p => ((ENNReal.ofReal p.1)⁻¹) ^ (1 / 2 : ℝ) with hu
    have hum : Measurable u := hinv.pow_const _
    have h5 := sq_lintegral_mul_le (volume.restrict W) (f := fun p => f p.1 p.2 * u p) (g := u) (hf'.mul hum).aemeasurable hum.aemeasurable
    have h6 : ∀ p : ℝ × ℝ, f p.1 p.2 * u p * u p = f p.1 p.2 * (ENNReal.ofReal p.1)⁻¹ := fun p => by rw [mul_assoc, ← pow_two, hu]; dsimp only; rw [h4]
    have h7 : ∀ p : ℝ × ℝ, (f p.1 p.2 * u p) ^ 2 = f p.1 p.2 ^ 2 * (ENNReal.ofReal p.1)⁻¹ := fun p => by rw [mul_pow, hu]; dsimp only; rw [h4]
    have h8 : ∀ p : ℝ × ℝ, u p ^ 2 = (ENNReal.ofReal p.1)⁻¹ := fun p => h4 _
    simp only [h6, h7, h8] at h5
    exact h5.trans (mul_le_mul' hA h2)
  have h4 : (ENNReal.ofReal (1 / 4) * J) ^ 2 ≤ A * (ENNReal.ofReal Real.pi * J) := (by gcongr : (ENNReal.ofReal (1 / 4) * J) ^ 2 ≤ _).trans h3
  have h5 : ENNReal.ofReal (1 / 16) * J * J ≤ A * ENNReal.ofReal Real.pi * J := by
    calc ENNReal.ofReal (1 / 16) * J * J = (ENNReal.ofReal (1 / 4) * J) ^ 2 := by
          rw [mul_pow, ← ENNReal.ofReal_pow (by norm_num)]; norm_num; ring
      _ ≤ _ := h4
      _ = _ := by ring
  have h6 : ENNReal.ofReal (1 / 16) * J ≤ A * ENNReal.ofReal Real.pi := (ENNReal.mul_le_mul_iff_left hJ0 hJt).1 h5
  calc J = ENNReal.ofReal 16 * (ENNReal.ofReal (1 / 16) * J) := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ ENNReal.ofReal 16 * (A * ENNReal.ofReal Real.pi) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; ring

/-- **Almost all initial arcs have finite length**, if the area near the bush is finite. -/
theorem ae_finite_length (hf : Measurable (Function.uncurry f)) {θc : ℝ} (hθc : θc ∈ Ioo 0 Real.pi) (hcol : ∫⁻ p in Ico 1 l ×ˢ Ioo 0 θc, f p.1 p.2 ^ 2 * (ENNReal.ofReal p.1)⁻¹ ≠ ⊤) (hloc : ∀ x ∈ Ico 1 l, ∀ a ∈ Ioo 0 Real.pi, ∀ b ∈ Ioo 0 Real.pi, ∫⁻ τ in Icc a b, f x τ ≠ ⊤) :
    ∀ᵐ x ∂volume.restrict (Ico 1 l), ∀ b ∈ Ioo 0 Real.pi, ∫⁻ τ in Ioc 0 b, f x τ ≠ ⊤ := by
  have hf' : Measurable fun p : ℝ × ℝ => f p.1 p.2 := hf
  have hinv : Measurable fun p : ℝ × ℝ => (ENNReal.ofReal p.1)⁻¹ := measurable_fst.ennreal_ofReal.inv
  have hm : Measurable fun p : ℝ × ℝ => f p.1 p.2 ^ 2 * (ENNReal.ofReal p.1)⁻¹ := (hf'.pow_const 2).mul hinv
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable] at hcol
  have h1 := ae_lt_top (hm.lintegral_prod_right' (ν := volume.restrict (Ioo 0 θc))) hcol
  filter_upwards [h1, ae_restrict_mem measurableSet_Ico] with x hx hxI b hb
  have hx0 : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 (one_pos.trans_le hxI.1)).ne'
  have hfx : Measurable (f x) := hf.comp measurable_prodMk_left
  have h2 : ∫⁻ θ in Ioo 0 θc, f x θ ^ 2 ≠ ⊤ := by
    have h3 : (∫⁻ θ in Ioo 0 θc, f x θ ^ 2) * (ENNReal.ofReal x)⁻¹ < ⊤ := by
      rw [← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hx0)]; exact hx
    intro h4
    rw [h4, ENNReal.top_mul (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)] at h3
    exact lt_irrefl _ h3
  have h3 : ∫⁻ θ in Ioo 0 θc, f x θ ≠ ⊤ := by
    have h4 := sq_lintegral_mul_le (volume.restrict (Ioo 0 θc)) hfx.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [mul_one, one_pow, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo] at h4
    intro h5
    rw [h5, ENNReal.top_pow two_ne_zero, top_le_iff] at h4
    exact ENNReal.mul_ne_top h2 ENNReal.ofReal_ne_top h4
  have h4 : Ioc 0 b ⊆ Ioo 0 θc ∪ Icc (θc / 2) b := fun t ht => by
    rcases lt_or_ge t θc with h | h
    · exact .inl ⟨ht.1, h⟩
    · exact .inr ⟨by linarith [hθc.1], ht.2⟩
  refine ne_top_of_le_ne_top ?_ ((lintegral_mono_set h4).trans (lintegral_union_le _ _ _))
  exact ENNReal.add_ne_top.2 ⟨h3, hloc x hxI _ ⟨by linarith [hθc.1], by linarith [hθc.1, hθc.2]⟩ _ hb⟩

end

end MLC.Waves
