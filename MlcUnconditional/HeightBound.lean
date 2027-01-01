import MlcUnconditional.QcQuasisym
import MlcUnconditional.Transition

/-! Compactness at a rescaled point of the upper half-disc, Section 13. -/

open Set Filter Topology Complex NoWanderingDomains MeasureTheory

namespace MLC.Qc

/-- Uniform two-sided height bound for the normalized extensions of disc maps.
Only the open upper half-disc has to be mapped above the line. -/
theorem exists_normalized_height (Q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, IsQCGeometric f Q → f 0 = 0 → f 1 = 1 →
      (∀ z : ℂ, ‖z‖ < 2 → 0 < z.im → 0 < (f z).im) →
      1 / C ≤ (f I).im ∧ (f I).im ≤ C := by
  by_contra hn
  push Not at hn
  choose f hf h0 h1 hu hbad using fun n : ℕ => hn (n + 1) (by positivity)
  obtain ⟨φ,g,hφ,hg,hlim⟩ :=
    exists_subseq_tendstoLocallyUniformly_isQCGeometric hf zero_ne_one zero_ne_one h0 h1
  have t : ∀ z, Tendsto (fun k => (f (φ k) z).im) atTop (𝓝 (g z).im) :=
    fun z => continuous_im.continuousAt.tendsto.comp
      ((tendstoLocallyUniformlyOn_univ.2 hlim).tendsto_at (mem_univ z))
  let U := {z : ℂ | ‖z‖ < 2 ∧ 0 < z.im}
  have o : IsOpen U := (isOpen_lt (continuous_norm (E := ℂ)) (continuous_const (y := (2 : ℝ)))).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_im)
  have nonneg : ∀ w ∈ g '' U, 0 ≤ w.im := by
    rintro _ ⟨z,hz,rfl⟩
    exact ge_of_tendsto (t z) (Eventually.of_forall fun k => (hu _ z hz.1 hz.2).le)
  have hi : g I ∈ g '' U := ⟨I, by simp [U], rfl⟩
  have pos : 0 < (g I).im := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      ((hg.2.1.isHomeomorph.isOpenMap _ o).mem_nhds hi)
    have h : g I - (r / 2 : ℝ) * I ∈ Metric.ball (g I) r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
        norm_mul, norm_I, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have := nonneg _ (hball h)
    simp only [sub_im, mul_I_im, ofReal_re] at this
    linarith
  have ts := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have tl := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop
  obtain ⟨n,hs,hh,hl⟩ := ((ts.eventually (gt_mem_nhds (half_pos pos))).and
    (((t I).eventually (Ioo_mem_nhds (half_lt_self pos) (lt_add_one _))).and
      (tl.eventually_ge_atTop (g I).im))).exists
  change 1 / ((φ n : ℝ) + 1) < (g I).im / 2 at hs
  have hhi : (f (φ n) I).im < (g I).im + 1 := hh.2
  have hlo : (g I).im / 2 < (f (φ n) I).im := hh.1
  change (g I).im ≤ (φ n : ℝ) at hl
  have := hbad (φ n)
  grind

/-- Only a local bound in the upper half-disc is needed. The global constant
of the extension may vary with the map. -/
theorem exists_local_height {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (Q : ℝ), IsQCGeometric f Q →
      (∀ z : ℂ, z.im ≤ 0 → f z = z) →
      (∀ z : ℂ, ‖z‖ < 3 → 0 < z.im → 0 < (f z).im ∧ QcAt k f z) →
      1 / C ≤ (f I).im ∧ (f I).im ≤ C := by
  obtain ⟨Q,hQ⟩ := exists_uniform_in_disc hk0 hk1 (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 3)
  obtain ⟨C,hC,H⟩ := exists_normalized_height Q
  refine ⟨C,hC,fun f q hq low up => ?_⟩
  obtain ⟨b,_,hb⟩ := isQCAnalytic_of_isQCGeometric hq.1 hq
  have off : ∀ᵐ z : ℂ, z.im ≠ 0 := by
    have m := Complex.volume_preserving_equiv_real_prod.measure_preimage
      (s := (univ : Set ℝ) ×ˢ ({0} : Set ℝ))
      (MeasurableSet.univ.prod (measurableSet_singleton _)).nullMeasurableSet
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero] at m
    simpa [ae_iff,Complex.measurableEquivRealProd,Set.preimage,Set.prod] using m
  have hμ : ∀ᵐ z, z ∈ Metric.ball (0 : ℂ) 3 → ‖b.μ z‖ ≤ k := by
    have h1 : ∀ᵐ z : ℂ, ‖z‖ < 3 ∧ z.im ≠ 0 → ‖dzbar f z‖ ≤ k * ‖dz f z‖ := by
      refine ae_of_local_on (Ω := {z : ℂ | ‖z‖ < 3 ∧ z.im ≠ 0}) fun z hz => ?_
      have h : QcAt k f z := by
        rcases lt_or_gt_of_ne hz.2 with hn | hp
        · refine ((qcAt_of_holo (T := id) analyticAt_id (by simp)).mono hk0).congr ?_
          filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds hn)]
            with w hw using low w (le_of_lt hw)
        · exact (up z hz.1 hp).2
      obtain ⟨g,_,_,eq,U,hU,hu⟩ := h
      obtain ⟨V,hV,ho,hzV⟩ := mem_nhds_iff.1 eq
      refine ⟨U ∩ V,inter_mem hU (ho.mem_nhds hzV),hu.mono fun w hw hw' => ?_⟩
      have e : f =ᶠ[𝓝 w] g := by filter_upwards [ho.mem_nhds hw'.2] with x hx using hV hx
      simpa only [dzbar,dz, e.fderiv_eq (𝕜 := ℝ)] using hw hw'.1
    filter_upwards [h1,off,hb.1.2,hb.2.2] with z h1 h2 h3 h4 hz
    have a := h1 ⟨mem_ball_zero_iff.mp hz,h2⟩
    rw [h4,norm_mul] at a
    exact le_of_mul_le_mul_right a (norm_pos_iff.mpr (dz_ne_of_det h3))
  obtain ⟨g,hg,e⟩ := hQ f b hb hμ
  rw [← e I (by norm_num)]
  refine H g hg ?_ ?_ ?_
  · rw [e 0 (by simp), low 0 (by simp)]
  · rw [e 1 (by norm_num), low 1 (by simp)]
  · intro z hz hp
    rw [e z hz.le]
    exact (up z (by linarith) hp).1

/-- Uniform height comparison in a strip, independent of its width and the
global dilatation. Rescale at the point directly below the argument. -/
theorem exists_strip_height {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℂ → ℂ) (Q a : ℝ), IsQCGeometric F Q →
      (∀ z : ℂ, z.im ≤ 0 → F z = z) →
      (∀ z : ℂ, 0 < z.im → z.im < a → 0 < (F z).im ∧ QcAt k F z) →
      ∀ z : ℂ, 0 < z.im → 3 * z.im ≤ a →
        z.im / C ≤ (F z).im ∧ (F z).im ≤ C * z.im := by
  have k2 := compBound_lt le_rfl one_pos hk0 hk1
  obtain ⟨C,hC,H⟩ := exists_local_height (Real.sqrt_nonneg _)
    (compBound_lt (Real.sqrt_nonneg _) k2 le_rfl one_pos)
  refine ⟨C,hC,fun F Q a q low up z hz ha => ?_⟩
  let A : ℂ → ℂ := fun u => z.im * u + z.re
  let B : ℂ → ℂ := fun u => (z.im : ℂ)⁻¹ * u + -((z.im : ℂ)⁻¹ * z.re)
  have hn : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  have ea (u : ℂ) : (A u).im = z.im * u.im := by simp [A]
  have eb (u : ℂ) : (B u).im = u.im / z.im := by
    simp [B, ← ofReal_inv, div_eq_mul_inv, mul_comm]
  have qA (u : ℂ) : QcAt 0 A u := by
    have d := ((hasDerivAt_id' u).const_mul (z.im : ℂ)).add_const (z.re : ℂ)
    exact qcAt_of_holo (by unfold A; fun_prop) (by rw [d.deriv,mul_one]; exact hn)
  have qB (u : ℂ) : QcAt 0 B u := by
    have d := ((hasDerivAt_id' u).const_mul (z.im : ℂ)⁻¹).add_const (-((z.im : ℂ)⁻¹ * z.re))
    exact qcAt_of_holo (by unfold B; fun_prop) (by rw [d.deriv,mul_one]; exact inv_ne_zero hn)
  have qf : IsQCGeometric (B ∘ F ∘ A) Q := isQCGeometric_affine_affine q hn (inv_ne_zero hn) _ _
  have hlow : ∀ u : ℂ, u.im ≤ 0 → (B ∘ F ∘ A) u = u := by
    intro u hu
    simp only [Function.comp_apply, low _ (show (A u).im ≤ 0 by rw [ea]; exact mul_nonpos_of_nonneg_of_nonpos hz.le hu)]
    unfold A B
    field_simp
    ring
  have hhi : ∀ u : ℂ, ‖u‖ < 3 → 0 < u.im → 0 < ((B ∘ F ∘ A) u).im ∧
      QcAt (compBound (compBound 0 k) 0) (B ∘ F ∘ A) u := by
    intro u hu hp
    have hl := (le_abs_self u.im).trans_lt ((abs_im_le_norm u).trans_lt hu)
    obtain ⟨pos,qc⟩ := up (A u) (by rw [ea]; positivity) (by rw [ea]; nlinarith)
    exact ⟨by simp only [Function.comp_apply, eb]; exact div_pos pos hz,
      QcAt.comp (Real.sqrt_nonneg _) k2 le_rfl one_pos (qB _) (QcAt.comp le_rfl one_pos hk0 hk1 qc (qA u))⟩
  have hh := H _ Q qf hlow hhi
  have ai : A I = z := by rw [show A I = z.re + z.im * I by unfold A; ring]; exact re_add_im z
  simp only [Function.comp_apply,ai,eb] at hh
  exact ⟨by rw [show z.im / C = 1 / C * z.im by ring]; exact (le_div_iff₀ hz).mp hh.1,
    (div_le_iff₀ hz).mp hh.2⟩

end MLC.Qc
