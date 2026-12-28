import MlcUnconditional.WaveStrip
import Mathlib.Analysis.Complex.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Reflection when only the height tends to zero

For the statement on angles in stage 3 of `docs/plans/bounded_satellites.md`. Nothing of the external project is imported. Tau Ceti has the reflection principle for functions that are continuous up to the line (`Conformal/Reflection/Principle.lean`); here only the imaginary part is known to have a limit.

* **`exists_reflection`**: a holomorphic function on the upper half of a disc about a real point, whose imaginary part tends to `0` at the real points of the disc, extends holomorphically to the disc, with real values at the real points. The odd reflection of the imaginary part is continuous and has the mean value property, so it is harmonic.
* **`injOn_reflection`**, `deriv_reflection_pos`: if the function is injective with positive imaginary part, the extension is injective, and its derivative at the real points is positive.
-/

open Set Filter Topology Complex Metric MeasureTheory InnerProductSpace
open scoped ComplexConjugate

namespace MLC.Waves

noncomputable section

/-- The odd reflection of the imaginary part. -/
def oddIm (F : ℂ → ℂ) (z : ℂ) : ℝ := if 0 < z.im then (F z).im else if z.im < 0 then -(F (conj z)).im else 0

lemma oddIm_conj (F : ℂ → ℂ) (z : ℂ) : oddIm F (conj z) = -oddIm F z := by
  unfold oddIm
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 : ¬ 0 < z.im := not_lt.2 h.le
    have h2 : 0 < (conj z).im := by rw [conj_im]; linarith
    simp [h1, h]
  · simp [h]
  · have h1 : ¬ 0 < (conj z).im := by rw [conj_im]; linarith
    have h2 : (conj z).im < 0 := by rw [conj_im]; linarith
    simp only [h1, h2, h, ite_true, ite_false, conj_conj]

variable {F : ℂ → ℂ} {x r : ℝ}

lemma conj_mem_ball {z : ℂ} : conj z ∈ ball (x : ℂ) r ↔ z ∈ ball (x : ℂ) r := by
  have h : conj z - (x : ℂ) = conj (z - x) := by rw [map_sub, conj_ofReal]
  rw [mem_ball_iff_norm, mem_ball_iff_norm, h, norm_conj]

lemma continuousOn_oddIm (hF : DifferentiableOn ℂ F (ball (x : ℂ) r ∩ upper)) (h0 : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → Tendsto (fun z => (F z).im) (𝓝[upper] (t : ℂ)) (𝓝 0)) : ContinuousOn (oddIm F) (ball (x : ℂ) r) := by
  have hO : IsOpen (ball (x : ℂ) r ∩ upper) := isOpen_ball.inter isOpen_upper
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 : conj z ∈ ball (x : ℂ) r ∩ upper := ⟨conj_mem_ball.2 hz, by change 0 < (conj z).im; rw [conj_im]; linarith⟩
    have h2 : ContinuousAt (fun w => -(F (conj w)).im) z := (Complex.continuous_im.continuousAt.comp ((hF.differentiableAt (hO.mem_nhds h1)).continuousAt.comp (f := fun w => conj w) continuous_conj.continuousAt)).neg
    refine h2.congr ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with w hw
    have hw' : w.im < 0 := hw
    simp [oddIm, hw', not_lt.2 hw'.le]
  · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h)
    have h1 := h0 z.re (hzr ▸ hz)
    rw [← hzr] at h1
    have h2 : oddIm F z = 0 := by simp [oddIm, h]
    rw [ContinuousAt, h2, Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendsto_nhds] at h1
    have h3 := eventually_nhdsWithin_iff.1 (h1 ε hε)
    have h4 : ∀ᶠ w in 𝓝 z, conj w ∈ upper → dist (F (conj w)).im 0 < ε := by
      have : Tendsto (fun w : ℂ => conj w) (𝓝 z) (𝓝 z) := by
        have := (continuous_conj.tendsto z)
        rwa [conj_eq_iff_im.2 h] at this
      exact this.eventually h3
    filter_upwards [h3, h4] with w h5 h6
    unfold oddIm
    split_ifs with h7 h8
    · exact h5 h7
    · have := h6 (by change 0 < (conj w).im; rw [conj_im]; linarith)
      rwa [dist_zero_right, norm_neg, ← dist_zero_right]
    · simpa using hε
  · have h1 : z ∈ ball (x : ℂ) r ∩ upper := ⟨hz, h⟩
    have h2 : ContinuousAt (fun w => (F w).im) z := Complex.continuous_im.continuousAt.comp (hF.differentiableAt (hO.mem_nhds h1)).continuousAt
    refine h2.congr ?_
    filter_upwards [isOpen_upper.mem_nhds h] with w hw
    have hw' : 0 < w.im := hw
    simp [oddIm, hw']

/-- The mean values over conjugate discs are opposite. -/
lemma setIntegral_oddIm (F : ℂ → ℂ) (z : ℂ) (ρ : ℝ) : ∫ w in ball (conj z) ρ, oddIm F w = -∫ w in ball z ρ, oddIm F w := by
  have h1 : MeasurePreserving (fun w : ℂ => conj w) := conjLIE.measurePreserving
  have h2 : MeasurableEmbedding (fun w : ℂ => conj w) := conjLIE.toHomeomorph.measurableEmbedding
  have h3 : (fun w : ℂ => conj w) ⁻¹' ball (conj z) ρ = ball z ρ := by
    ext w
    rw [mem_preimage, mem_ball_iff_norm, mem_ball_iff_norm, ← map_sub, norm_conj]
  rw [← h1.setIntegral_preimage_emb h2, h3, ← integral_neg]
  exact setIntegral_congr_fun measurableSet_ball fun w _ => oddIm_conj F w

lemma harmonicOnNhd_oddIm (hF : DifferentiableOn ℂ F (ball (x : ℂ) r ∩ upper)) (h0 : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → Tendsto (fun z => (F z).im) (𝓝[upper] (t : ℂ)) (𝓝 0)) : HarmonicOnNhd (oddIm F) (ball (x : ℂ) r) := by
  have hO : IsOpen (ball (x : ℂ) r ∩ upper) := isOpen_ball.inter isOpen_upper
  -- the mean values at the points above the line
  have hup : ∀ z ∈ ball (x : ℂ) r ∩ upper, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ⨍ w in ball z ρ, oddIm F w = oddIm F z := fun z hz => by
    obtain ⟨R, hR, hRs⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hz)
    filter_upwards [Ioo_mem_nhdsGT hR] with ρ hρ
    have h1 : HarmonicOnNhd (fun w => (F w).im) (closedBall z ρ) := fun w hw => (hF.analyticAt (hO.mem_nhds (hRs (closedBall_subset_closedBall hρ.2.le hw)))).harmonicAt_im
    have h2 : ∀ w ∈ closedBall z ρ, oddIm F w = (F w).im := fun w hw => by
      have : 0 < w.im := (hRs (closedBall_subset_closedBall hρ.2.le hw)).2
      simp [oddIm, this]
    rw [h2 z (mem_closedBall_self hρ.1.le), ← h1.setAverage_ball_eq (μ := volume) hρ.1]
    exact setAverage_congr_fun measurableSet_ball (.of_forall fun w hw => h2 w (ball_subset_closedBall hw))
  refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := volume) isOpen_ball (continuousOn_oddIm hF h0) fun z hz => Eventually.frequently ?_
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 : conj z ∈ ball (x : ℂ) r ∩ upper := ⟨conj_mem_ball.2 hz, by change 0 < (conj z).im; rw [conj_im]; linarith⟩
    filter_upwards [hup _ h1] with ρ hρ
    have h2 : volume.real (ball (conj z) ρ) = volume.real (ball z ρ) := by simp [measureReal_def, Complex.volume_ball]
    rw [setAverage_eq, setIntegral_oddIm, h2, oddIm_conj, smul_neg] at hρ
    rw [setAverage_eq]
    exact neg_injective hρ
  · refine .of_forall fun ρ => ?_
    have h1 := setIntegral_oddIm F z ρ
    rw [conj_eq_iff_im.2 h] at h1
    have h2 : ∫ w in ball z ρ, oddIm F w = 0 := by linarith
    rw [setAverage_eq, h2, smul_zero]
    simp [oddIm, h]
  · exact hup z ⟨hz, h⟩

/-- **Reflection when the height tends to zero.** -/
theorem exists_reflection (hr : 0 < r) (hF : DifferentiableOn ℂ F (ball (x : ℂ) r ∩ upper)) (h0 : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → Tendsto (fun z => (F z).im) (𝓝[upper] (t : ℂ)) (𝓝 0)) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball (x : ℂ) r) ∧ EqOn Φ F (ball (x : ℂ) r ∩ upper) ∧ ∀ z ∈ ball (x : ℂ) r, (Φ z).im = oddIm F z := by
  have hO : IsOpen (ball (x : ℂ) r ∩ upper) := isOpen_ball.inter isOpen_upper
  obtain ⟨Φ₀, h1, h2⟩ := (harmonicOnNhd_oddIm hF h0).exists_analyticOnNhd_ball_re_eq
  -- the difference with `F` is a real constant
  have hd : DifferentiableOn ℂ (fun z => F z - I * Φ₀ z) (ball (x : ℂ) r ∩ upper) := hF.sub ((h1.differentiableOn.mono inter_subset_left).const_mul I)
  have him : ∀ z ∈ ball (x : ℂ) r ∩ upper, (F z - I * Φ₀ z).im = 0 := fun z hz => by
    have h3 : (Φ₀ z).re = oddIm F z := h2 hz.1
    have h4 : 0 < z.im := hz.2
    rw [sub_im, I_mul_im, h3]
    simp [oddIm, h4]
  have hconv : Convex ℝ (ball (x : ℂ) r ∩ upper) := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hz₀ : (x : ℂ) + ((r / 2 : ℝ) : ℂ) * I ∈ ball (x : ℂ) r ∩ upper := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · change 0 < ((x : ℂ) + ((r / 2 : ℝ) : ℂ) * I).im
      simpa using hr
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ z ∈ ball (x : ℂ) r ∩ upper, F z - I * Φ₀ z = c := by
    have hana : AnalyticOnNhd ℂ (fun z => F z - I * Φ₀ z) (ball (x : ℂ) r ∩ upper) := hd.analyticOnNhd hO
    rcases hana.is_constant_or_isOpen hconv.isPreconnected with ⟨c, hc⟩ | hopen
    · exact ⟨c, hc⟩
    · exfalso
      have h3 := hopen _ subset_rfl hO
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h3 _ ⟨_, hz₀, rfl⟩
      obtain ⟨z, hz, e⟩ := hball (show (fun z => F z - I * Φ₀ z) ((x : ℂ) + ((r / 2 : ℝ) : ℂ) * I) + ((ε / 2 : ℝ) : ℂ) * I ∈ _ by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        exact half_lt_self hε)
      have h4 := congrArg im e
      simp only [add_im, him z hz, him _ hz₀] at h4
      simp at h4
      linarith
  have hcim : c.im = 0 := by rw [← hc _ hz₀]; exact him _ hz₀
  refine ⟨fun z => I * Φ₀ z + c, (h1.differentiableOn.const_mul I).add_const c, fun z hz => ?_, fun z hz => ?_⟩
  · simp only
    rw [← hc z hz]
    ring
  · rw [add_im, I_mul_im, hcim, add_zero]
    exact h2 hz

lemma tendsto_vertical (y : ℂ) : Tendsto (fun s : ℝ => y + (s : ℂ) * I) (𝓝[>] 0) (𝓝 y) := by
  have : Continuous fun s : ℝ => y + (s : ℂ) * I := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

section Extension

variable {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ (ball (x : ℂ) r))

include hΦ in
/-- The extension commutes with the conjugation. -/
lemma reflection_conj (hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (Φ z).im = 0) : ∀ z ∈ ball (x : ℂ) r, Φ (conj z) = conj (Φ z) := by
  have hana := hΦ.analyticOnNhd isOpen_ball
  intro z hz
  have hx : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self (pos_of_mem_ball hz)
  have h1 : DifferentiableOn ℂ (fun w => conj (Φ (conj w))) (ball (x : ℂ) r) := fun w hw =>
    (differentiableAt_conj_conj_iff.2 (hΦ.differentiableAt (isOpen_ball.mem_nhds (conj_mem_ball.2 hw)))).differentiableWithinAt
  have h2 : EqOn (fun w => conj (Φ (conj w))) Φ (ball (x : ℂ) r) := by
    refine (h1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq hana (convex_ball _ _).isPreconnected hx ?_
    have h3 : Tendsto (fun s : ℝ => (x : ℂ) + s) (𝓝[≠] 0) (𝓝[≠] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun s : ℝ => (x : ℂ) + s := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs h
        exact hs (by simpa using h)
    refine h3.frequently (Eventually.frequently ?_)
    have h4 : ∀ᶠ s : ℝ in 𝓝[≠] 0, (x : ℂ) + s ∈ ball (x : ℂ) r := (h3.mono_right nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds hx)
    filter_upwards [h4] with s hs
    have h5 : conj ((x : ℂ) + s) = (x : ℂ) + s := by rw [map_add, conj_ofReal, conj_ofReal]
    rw [h5, conj_eq_iff_im]
    exact hreal _ hs (by simp)
  have h3 := h2 (conj_mem_ball.2 hz)
  simp only [conj_conj] at h3
  exact h3.symm

include hΦ in
/-- The extension is open at the real points. -/
lemma nhds_le_map_reflection (hup : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < (Φ z).im) (hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (Φ z).im = 0) {y : ℂ} (hy : y ∈ ball (x : ℂ) r) (hy0 : y.im = 0) : 𝓝 (Φ y) ≤ map Φ (𝓝 y) := by
  have hana := hΦ.analyticOnNhd isOpen_ball
  refine (hana y hy).eventually_constant_or_nhds_le_map_nhds.resolve_left fun hconst => ?_
  have h3 : Tendsto (fun s : ℝ => y + (s : ℂ) * I) (𝓝[>] 0) (𝓝 y) := tendsto_vertical y
  obtain ⟨s, ⟨h4, h5⟩, h6⟩ := (((h3.eventually hconst).and (h3.eventually (isOpen_ball.mem_nhds hy))).and self_mem_nhdsWithin).exists
  have h7 := hup _ h5 (by simpa [hy0] using h6)
  rw [h4, hreal y hy hy0] at h7
  exact lt_irrefl _ h7

/-- **The extension of an injective function with positive height** is injective, and its derivative at the real points is a positive number. -/
theorem injOn_reflection (hi : InjOn F (ball (x : ℂ) r ∩ upper)) (hpos : ∀ z ∈ ball (x : ℂ) r ∩ upper, 0 < (F z).im)
    (hΦ : DifferentiableOn ℂ Φ (ball (x : ℂ) r)) (hΦF : EqOn Φ F (ball (x : ℂ) r ∩ upper)) (hΦim : ∀ z ∈ ball (x : ℂ) r, (Φ z).im = oddIm F z) : InjOn Φ (ball (x : ℂ) r) := by
  have hup : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < (Φ z).im := fun z hz h => by rw [hΦF ⟨hz, h⟩]; exact hpos z ⟨hz, h⟩
  have hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (Φ z).im = 0 := fun z hz h => by rw [hΦim z hz]; simp [oddIm, h]
  have hdown : ∀ z ∈ ball (x : ℂ) r, z.im < 0 → (Φ z).im < 0 := fun z hz h => by
    rw [hΦim z hz]
    have h1 := hpos (conj z) ⟨conj_mem_ball.2 hz, by change 0 < (conj z).im; rw [conj_im]; linarith⟩
    simp only [oddIm, not_lt.2 h.le, h, ite_true, ite_false]
    linarith
  have hsym := reflection_conj hΦ hreal
  intro a ha b hb e
  rcases lt_trichotomy a.im 0 with h | h | h
  · have h1 : b.im < 0 := by
      by_contra h2
      rcases (not_lt.1 h2).eq_or_lt with h3 | h3
      · have := hreal b hb h3.symm; have := hdown a ha h; rw [e] at this; linarith
      · have := hup b hb h3; have := hdown a ha h; rw [e] at this; linarith
    have h4 : Φ (conj a) = Φ (conj b) := by rw [hsym a ha, hsym b hb, e]
    have ha' : conj a ∈ ball (x : ℂ) r ∩ upper := ⟨conj_mem_ball.2 ha, by change 0 < (conj a).im; rw [conj_im]; linarith⟩
    have hb' : conj b ∈ ball (x : ℂ) r ∩ upper := ⟨conj_mem_ball.2 hb, by change 0 < (conj b).im; rw [conj_im]; linarith⟩
    rw [hΦF ha', hΦF hb'] at h4
    exact (starRingEnd ℂ).injective (hi ha' hb' h4)
  · have h1 : b.im = 0 := by
      have h2 := hreal a ha h
      rw [e] at h2
      rcases lt_trichotomy b.im 0 with h3 | h3 | h3
      · linarith [hdown b hb h3]
      · exact h3
      · linarith [hup b hb h3]
    by_contra hab
    -- near two real points the values above the line are taken twice
    have hopen := fun y hy hy0 => nhds_le_map_reflection hΦ hup hreal (y := y) hy hy0
    obtain ⟨A, B, hA, hB, haA, hbB, hAB⟩ := t2_separation hab
    have hA' : Φ '' (A ∩ ball (x : ℂ) r) ∈ 𝓝 (Φ a) := hopen a ha h (image_mem_map ((hA.inter isOpen_ball).mem_nhds ⟨haA, ha⟩))
    have hB' : Φ '' (B ∩ ball (x : ℂ) r) ∈ 𝓝 (Φ a) := by
      have := hopen b hb h1 (image_mem_map ((hB.inter isOpen_ball).mem_nhds ⟨hbB, hb⟩))
      rwa [← e] at this
    have h3 : Tendsto (fun s : ℝ => Φ a + (s : ℂ) * I) (𝓝[>] 0) (𝓝 (Φ a)) := tendsto_vertical _
    obtain ⟨s, h4, h6⟩ := ((h3.eventually (inter_mem hA' hB')).and self_mem_nhdsWithin).exists
    obtain ⟨⟨a', ha', ea⟩, b', hb', eb⟩ := h4
    have h7 : 0 < (Φ a + (s : ℂ) * I).im := by simpa [hreal a ha h] using h6
    have side : ∀ y ∈ ball (x : ℂ) r, 0 < (Φ y).im → 0 < y.im := fun y hy hyp => by
      by_contra h8
      rcases (not_lt.1 h8).lt_or_eq with h9 | h9
      · linarith [hdown y hy h9]
      · linarith [hreal y hy h9]
    have ha'' : a' ∈ ball (x : ℂ) r ∩ upper := ⟨ha'.2, side _ ha'.2 (by rw [ea]; exact h7)⟩
    have hb'' : b' ∈ ball (x : ℂ) r ∩ upper := ⟨hb'.2, side _ hb'.2 (by rw [eb]; exact h7)⟩
    have h8 := hi ha'' hb'' (by rw [← hΦF ha'', ← hΦF hb'', ea, eb])
    exact disjoint_left.1 hAB ha'.1 (h8 ▸ hb'.1)
  · have h1 : 0 < b.im := by
      by_contra h2
      rcases (not_lt.1 h2).lt_or_eq with h3 | h3
      · have := hdown b hb h3; have := hup a ha h; rw [e] at this; linarith
      · have := hreal b hb h3; have := hup a ha h; rw [e] at this; linarith
    exact hi ⟨ha, h⟩ ⟨hb, h1⟩ (by rw [← hΦF ⟨ha, h⟩, ← hΦF ⟨hb, h1⟩, e])

include hΦ in
theorem deriv_reflection_pos (hinj : InjOn Φ (ball (x : ℂ) r)) (hup : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < (Φ z).im) (hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (Φ z).im = 0) {t : ℝ} (ht : (t : ℂ) ∈ ball (x : ℂ) r) : 0 < (deriv Φ t).re ∧ (deriv Φ t).im = 0 := by
  have hne := TauCeti.deriv_ne_zero_of_injOn hΦ isOpen_ball hinj ht
  have hder := (hΦ.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
  -- along the line the values are real
  have him : (deriv Φ t).im = 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (Φ (s : ℂ)).im) (deriv Φ t).im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hder.comp_ofReal
    have h2 : (fun s : ℝ => (Φ (s : ℂ)).im) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(continuous_ofReal.tendsto t).eventually (isOpen_ball.mem_nhds ht)] with s hs using hreal _ hs (ofReal_im s)
    exact h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h2)
  refine ⟨lt_of_le_of_ne ?_ fun h => hne (Complex.ext h.symm him), him⟩
  -- above the line the height is positive
  have h1 : HasDerivAt (fun s : ℝ => (Φ ((t : ℂ) + (s : ℂ) * I)).im) (deriv Φ t).re 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (t : ℂ) + (s : ℂ) * I) I 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add (t : ℂ)
      simpa using this
    have h3 : HasDerivAt Φ (deriv Φ t) ((t : ℂ) + ((0 : ℝ) : ℂ) * I) := by simpa using hder
    have h4 : HasDerivAt (fun s : ℝ => (Φ ((t : ℂ) + (s : ℂ) * I)).im) (deriv Φ t * I).im 0 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h3.comp (0 : ℝ) h2)
    rwa [mul_I_im] at h4
  have h5 := (hasDerivAt_iff_tendsto_slope.1 h1).mono_left (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun s hs => (show (0 : ℝ) < s from hs).ne'))
  refine ge_of_tendsto h5 ?_
  have h6 : Tendsto (fun s : ℝ => (t : ℂ) + (s : ℂ) * I) (𝓝[>] 0) (𝓝 (t : ℂ)) := tendsto_vertical _
  filter_upwards [h6.eventually (isOpen_ball.mem_nhds ht), self_mem_nhdsWithin] with s hs hs0
  have hs0' : 0 < s := hs0
  rw [slope_def_field]
  have h7 := hup _ hs (by simpa using hs0')
  have h8 : (Φ ((t : ℂ) + ((0 : ℝ) : ℂ) * I)).im = 0 := by simpa using hreal _ ht (ofReal_im t)
  rw [h8, sub_zero, sub_zero]
  exact div_nonneg h7.le hs0'.le

end Extension

end

end MLC.Waves
