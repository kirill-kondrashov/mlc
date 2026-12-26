import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Connected.Clopen

/-!
# Two tools for the last step of the theorem of Yoccoz

* **`subset_of_component_disjoint_frontier`**: let `K` be compact and connected, and `P` open. If the component of a point in `K ∩ closure P` misses the
  frontier of `P`, then `K ⊆ P`.
* **`exists_log_cutoff`**: a point of the plane has capacity `0`. There are `C¹` functions that are `0` near the point, `1` off a given disc about it, and
  have arbitrarily small energy (the logarithmic cut-off).

Part of `docs/plans/yoccoz_theorem.md`, step Y6. By hand: classical.
-/

open Filter Topology Set Metric MeasureTheory
open scoped Real ContDiff

namespace MLC.Quadratic

noncomputable section

/-- **Boundary bumping.** -/
theorem subset_of_component_disjoint_frontier {K P : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K) (hP : IsOpen P) {x : ℂ}
    (hx : x ∈ K ∩ closure P) (hd : Disjoint (connectedComponentIn (K ∩ closure P) x) (frontier P)) : K ⊆ P := by
  set L := K ∩ closure P with hL
  have hLc : IsCompact L := hK.inter_right isClosed_closure
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  set x' : L := ⟨x, hx⟩ with hx'
  rw [connectedComponentIn_eq_image hx] at hd
  -- a clopen subset of `L` around `x` that misses the frontier
  obtain ⟨s, hs, hxs, hsT⟩ : ∃ s : Set L, IsClopen s ∧ x' ∈ s ∧ ∀ z ∈ s, (z : ℂ) ∉ frontier P := by
    have hT : IsCompact ((↑) ⁻¹' frontier P : Set L) := (isClosed_frontier.preimage continuous_subtype_val).isCompact
    have hne : Nonempty {s : Set L // IsClopen s ∧ x' ∈ s} := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
    obtain ⟨⟨s, hs, hxs⟩, hd'⟩ := hT.elim_directed_family_closed (fun s : {s : Set L // IsClopen s ∧ x' ∈ s} => (s : Set L))
      (fun s => s.2.1.isClosed) (by
        rw [← connectedComponent_eq_iInter_isClopen, disjoint_left]
        intro z hz1 hz2
        exact disjoint_left.1 hd (mem_image_of_mem _ hz2) hz1)
      (fun s t => ⟨⟨s ∩ t, s.2.1.inter t.2.1, s.2.2, t.2.2⟩, inter_subset_left, inter_subset_right⟩)
    exact ⟨s, hs, hxs, fun z hz hz' => (disjoint_left.1 hd') (show z ∈ ((↑) ⁻¹' frontier P : Set L) from hz') hz⟩
  obtain ⟨O, hO, hOs⟩ := isOpen_induced_iff.1 hs.isOpen
  set F : Set ℂ := (↑) '' s with hF
  have hFc : IsClosed F := (hs.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hFP : F ⊆ P := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra h
    exact hsT z hz ⟨z.2.2, by rwa [hP.interior_eq]⟩
  have hsub : K ∩ (O ∩ P) ⊆ F := fun z hz => ⟨⟨z, hz.1, subset_closure hz.2.2⟩, by rw [← hOs]; exact hz.2.1, rfl⟩
  have hFO : F ⊆ O ∩ P := fun z hz => ⟨by obtain ⟨w, hw, rfl⟩ := hz; rw [← hOs] at hw; exact hw, hFP hz⟩
  intro z hz
  by_contra hzP
  obtain ⟨w, hw, hw1, hw2⟩ := hKc (O ∩ P) Fᶜ (hO.inter hP) hFc.isOpen_compl
    (fun w _ => by by_cases h : w ∈ F; exacts [Or.inl (hFO h), Or.inr h]) ⟨x, hx.1, hFO ⟨x', hxs, rfl⟩⟩ ⟨z, hz, fun h => hzP (hFP h)⟩
  exact hw2 (hsub ⟨hw, hw1⟩)

/-! ## The logarithmic cut-off -/

lemma exists_deriv_smoothTransition_bound : ∃ C : ℝ, 0 < C ∧ ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C| + 1, by positivity, fun t => ?_⟩
  rcases lt_or_ge t 0 with h | h
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with u hu using Real.smoothTransition.zero_of_nonpos hu.le
    rw [this.deriv_eq, deriv_const, norm_zero]; positivity
  rcases lt_or_ge 1 t with h' | h'
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [lt_mem_nhds h'] with u hu using Real.smoothTransition.one_of_one_le hu.le
    rw [this.deriv_eq, deriv_const, norm_zero]; positivity
  · exact (hC t ⟨h, h'⟩).trans (by linarith [le_abs_self C])

/-- The cut-off about `0`. -/
def logCut (δ L : ℝ) (z : ℂ) : ℝ := Real.smoothTransition (1 + Real.log (‖z‖ / δ) / L)

variable {δ L : ℝ}

lemma logCut_eq_one (hδ : 0 < δ) (hL : 0 < L) {z : ℂ} (hz : δ ≤ ‖z‖) : logCut δ L z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 0 ≤ Real.log (‖z‖ / δ) := Real.log_nonneg ((one_le_div hδ).2 hz)
  linarith [div_nonneg this hL.le]

lemma logCut_eq_zero (hδ : 0 < δ) (hL : 0 < L) {z : ℂ} (hz : ‖z‖ ≤ δ * Real.exp (-L)) (h0 : z ≠ 0) : logCut δ L z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h1 : Real.log (‖z‖ / δ) ≤ -L := by
    rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hδ]; linarith
  have : Real.log (‖z‖ / δ) / L ≤ -1 := by rw [div_le_iff₀ hL]; linarith
  linarith

/-- **A point of the plane has capacity `0`.** -/
theorem exists_log_cutoff (x₀ : ℂ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∃ η : ℂ → ℝ, ContDiff ℝ 1 η ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
    (∀ᶠ z in 𝓝 x₀, η z = 0) ∧ (∀ z, δ ≤ ‖z - x₀‖ → η z = 1) ∧ Integrable (fun z => ‖fderiv ℝ η z‖ ^ 2) ∧ ∫ z, ‖fderiv ℝ η z‖ ^ 2 ≤ ε := by
  obtain ⟨C, hC, hCb⟩ := exists_deriv_smoothTransition_bound
  set L := 2 * π * C ^ 2 / ε + 1 with hL
  have hL0 : 0 < L := by positivity
  set r := δ * Real.exp (-L) with hr
  have hr0 : 0 < r := by positivity
  have hrδ : r < δ := by
    rw [hr]; exact mul_lt_of_lt_one_right hδ (by rw [Real.exp_lt_one_iff]; linarith)
  -- the function about `0`, with the value `0` at `0`
  set g : ℂ → ℝ := fun z => if z = 0 then 0 else logCut δ L z with hg
  have hg0 : ∀ z, ‖z‖ ≤ r → g z = 0 := fun z hz => by
    simp only [hg]; split_ifs with h
    · rfl
    · exact logCut_eq_zero hδ hL0 hz h
  have hg1 : ∀ z, δ ≤ ‖z‖ → g z = 1 := fun z hz => by
    have : z ≠ 0 := norm_pos_iff.1 (hδ.trans_le hz)
    simp only [hg, this, ite_false]; exact logCut_eq_one hδ hL0 hz
  have hloc : ∀ z : ℂ, z ≠ 0 → g =ᶠ[𝓝 z] logCut δ L := fun z hz => by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp only [hg, show w ≠ 0 from hw, ite_false]
  have hcd : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ 1 (logCut δ L) z := fun z hz => by
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    exact (Real.smoothTransition.contDiff.contDiffAt).comp z
      (contDiffAt_const.add ((((contDiffAt_norm ℝ hz).div_const δ).log (by positivity)).div_const L))
  have hgc : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) hr0] with w hw using hg0 w (by rw [mem_ball, dist_zero_right] at hw; exact hw.le)
    · exact (hcd z hz).congr_of_eventuallyEq (hloc z hz)
  -- the gradient
  have hgrad : ∀ z, ‖fderiv ℝ g z‖ ^ 2 ≤ (Icc r δ).indicator (fun t => (C / L) ^ 2 * t⁻¹ ^ 2) ‖z‖ := by
    intro z
    have hzero : ∀ {k : ℝ}, g =ᶠ[𝓝 z] (fun _ => k) → ‖fderiv ℝ g z‖ ^ 2 = 0 := fun {k} h => by
      rw [h.fderiv_eq]; simp
    rcases lt_or_ge ‖z‖ r with h | h
    · rw [hzero (k := 0) (by filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with w hw using hg0 w hw.le)]
      exact indicator_nonneg (fun t _ => by positivity) _
    rcases lt_or_ge δ ‖z‖ with h' | h'
    · rw [hzero (k := 1) (by filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h')] with w hw using hg1 w hw.le)]
      exact indicator_nonneg (fun t _ => by positivity) _
    rw [indicator_of_mem (show ‖z‖ ∈ Icc r δ from ⟨h, h'⟩)]
    have hn : 0 < ‖z‖ := hr0.trans_le h
    have hz : z ≠ 0 := norm_pos_iff.1 hn
    have h1 : HasFDerivAt (fun z : ℂ => ‖z‖) (fderiv ℝ (fun z : ℂ => ‖z‖) z) z := ((contDiffAt_norm ℝ hz (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
    have hN : ‖fderiv ℝ (fun z : ℂ => ‖z‖) z‖ ≤ 1 := by
      have := norm_fderiv_le_of_lipschitz ℝ (f := fun z : ℂ => ‖z‖) (x₀ := z) (C := 1) lipschitzWith_one_norm
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => 1 + Real.log (t / δ) / L) (‖z‖⁻¹ / L) ‖z‖ := by
      have h3 : HasDerivAt (fun t : ℝ => t / δ) (1 / δ) ‖z‖ := (hasDerivAt_id _).div_const δ
      have h4 := ((h3.log (by positivity)).div_const L).const_add 1
      convert h4 using 1
      field_simp
    have h5 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (1 + Real.log (‖z‖ / δ) / L)) (1 + Real.log (‖z‖ / δ) / L) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have h6 := (h5.comp ‖z‖ h2).comp_hasFDerivAt z h1
    have h7 : fderiv ℝ g z = (deriv Real.smoothTransition (1 + Real.log (‖z‖ / δ) / L) * (‖z‖⁻¹ / L)) • fderiv ℝ (fun z : ℂ => ‖z‖) z :=
      (h6.congr_of_eventuallyEq (hloc z hz)).fderiv
    have h8 : ‖fderiv ℝ g z‖ ≤ C / L * ‖z‖⁻¹ := by
      rw [h7, norm_smul, norm_mul, Real.norm_of_nonneg (show 0 ≤ ‖z‖⁻¹ / L by positivity)]
      calc _ ≤ C * (‖z‖⁻¹ / L) * 1 := by gcongr; exact hCb _
        _ = C / L * ‖z‖⁻¹ := by ring
    calc ‖fderiv ℝ g z‖ ^ 2 ≤ (C / L * ‖z‖⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h8 2
      _ = _ := by ring
  -- the integral
  set w : ℝ → ℝ := (Icc r δ).indicator (fun t => (C / L) ^ 2 * t⁻¹ ^ 2) with hw
  have hcont : Continuous fun z => ‖fderiv ℝ g z‖ ^ 2 := ((hgc.continuous_fderiv one_ne_zero).norm).pow 2
  have hsupp : ∀ z, z ∉ closedBall (0 : ℂ) δ → ‖fderiv ℝ g z‖ ^ 2 = 0 := fun z hz => by
    have h1 := hgrad z
    rw [hw, indicator_of_notMem (fun h => hz (by simpa using h.2))] at h1
    exact le_antisymm h1 (by positivity)
  have hint : Integrable fun z => ‖fderiv ℝ g z‖ ^ 2 := hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 δ) hsupp)
  have hfr : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hwe : (fun t : ℝ => t ^ (Module.finrank ℝ ℂ - 1) • w t) = (Icc r δ).indicator (fun t => (C / L) ^ 2 * t⁻¹) := by
    funext t
    rw [hfr, hw]
    by_cases ht : t ∈ Icc r δ
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul]
      have : t ≠ 0 := (hr0.trans_le ht.1).ne'
      rw [show 2 - 1 = 1 from rfl, pow_one]
      field_simp
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
  have hci : IntegrableOn (fun t : ℝ => (C / L) ^ 2 * t⁻¹) (Icc r δ) :=
    (continuousOn_const.mul (continuousOn_id.inv₀ fun t (ht : t ∈ Icc r δ) => (hr0.trans_le ht.1).ne')).integrableOn_compact isCompact_Icc
  have hwint : IntegrableOn (fun t : ℝ => t ^ (Module.finrank ℝ ℂ - 1) • w t) (Ioi 0) := by
    rw [hwe]; exact ((integrable_indicator_iff measurableSet_Icc).2 hci).integrableOn
  have hval : ∫ z : ℂ, w ‖z‖ ≤ ε := by
    rw [integral_fun_norm_addHaar volume w, hwe, setIntegral_indicator measurableSet_Icc,
      show Ioi (0 : ℝ) ∩ Icc r δ = Icc r δ from inter_eq_right.2 fun t ht => hr0.trans_le ht.1, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hrδ.le, intervalIntegral.integral_const_mul, integral_inv_of_pos hr0 hδ, hfr]
    have h1 : Real.log (δ / r) = L := by
      rw [hr, show δ / (δ * Real.exp (-L)) = Real.exp L by rw [Real.exp_neg]; field_simp, Real.log_exp]
    have h2 : volume.real (ball (0 : ℂ) 1) = π := by rw [Measure.real, Complex.volume_ball]; simp
    rw [h1, h2]
    have h3 : 2 * π * C ^ 2 ≤ ε * L := by
      rw [hL, mul_add, mul_div_cancel₀ _ hε.ne']; linarith
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [show (2 : ℝ) * (π * ((C / L) ^ 2 * L)) = 2 * π * C ^ 2 / L by field_simp, div_le_iff₀ hL0]
    exact h3
  have hwi : Integrable fun z : ℂ => w ‖z‖ := (integrable_fun_norm_addHaar volume).2 hwint
  have htot : ∫ z, ‖fderiv ℝ g z‖ ^ 2 ≤ ε := (integral_mono hint hwi hgrad).trans hval
  have hsub : ∀ z, fderiv ℝ (fun z => g (z - x₀)) z = fderiv ℝ g (z - x₀) := fun z => fderiv_comp_sub (𝕜 := ℝ) (f := g) (x := z) x₀
  refine ⟨fun z => g (z - x₀), hgc.comp (contDiff_id.sub contDiff_const), fun z => ?_, ?_, fun z hz => hg1 _ hz, ?_, ?_⟩
  · simp only [hg]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · filter_upwards [ball_mem_nhds x₀ hr0] with z hz using hg0 _ (by rw [mem_ball, dist_eq_norm] at hz; exact hz.le)
  · simp only [hsub]; exact hint.comp_sub_right x₀
  · simp only [hsub]; rw [integral_sub_right_eq_self (fun z => ‖fderiv ℝ g z‖ ^ 2) x₀]; exact htot

/-- **A logarithmic cut-off about finitely many points.** -/
theorem exists_log_cutoff_finite {Y : Set ℂ} (hY : Y.Finite) {δ : ℝ} (hδ : 0 < δ) : ∀ {ε : ℝ}, 0 < ε → ∃ η : ℂ → ℝ, ContDiff ℝ 1 η ∧
    (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧ (∀ y ∈ Y, ∀ᶠ z in 𝓝 y, η z = 0) ∧ (∀ z, (∀ y ∈ Y, δ ≤ ‖z - y‖) → η z = 1) ∧
    Integrable (fun z => ‖fderiv ℝ η z‖ ^ 2) ∧ ∫ z, ‖fderiv ℝ η z‖ ^ 2 ≤ ε := by
  induction Y, hY using Set.Finite.induction_on with
  | empty => exact fun {ε} hε => ⟨fun _ => 1, contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ h => h.elim, fun _ _ => rfl, by simp, by simpa using hε.le⟩
  | @insert x Y _ _ ih =>
    intro ε hε
    obtain ⟨u, hu, hu01, hu0, hu1, hui, huε⟩ := ih (show 0 < ε / 4 by linarith)
    obtain ⟨v, hv, hv01, hv0, hv1, hvi, hvε⟩ := exists_log_cutoff x hδ (show 0 < ε / 4 by linarith)
    have hc : ContDiff ℝ 1 fun z => u z * v z := hu.mul hv
    have hb : ∀ z, ‖fderiv ℝ (fun z => u z * v z) z‖ ^ 2 ≤ 2 * ‖fderiv ℝ u z‖ ^ 2 + 2 * ‖fderiv ℝ v z‖ ^ 2 := fun z => by
      have e : fderiv ℝ (fun z => u z * v z) z = u z • fderiv ℝ v z + v z • fderiv ℝ u z :=
        ((hu.differentiable one_ne_zero z).hasFDerivAt.mul (hv.differentiable one_ne_zero z).hasFDerivAt).fderiv
      have h1 : ‖u z • fderiv ℝ v z‖ ≤ ‖fderiv ℝ v z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hu01 z).1]; exact mul_le_of_le_one_left (norm_nonneg _) (hu01 z).2
      have h2 : ‖v z • fderiv ℝ u z‖ ≤ ‖fderiv ℝ u z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hv01 z).1]; exact mul_le_of_le_one_left (norm_nonneg _) (hv01 z).2
      rw [e]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (u z • fderiv ℝ v z) (v z • fderiv ℝ u z)).trans (add_le_add h1 h2)) 2
      nlinarith [sq_nonneg (‖fderiv ℝ v z‖ - ‖fderiv ℝ u z‖)]
    have hg : Integrable fun z => 2 * ‖fderiv ℝ u z‖ ^ 2 + 2 * ‖fderiv ℝ v z‖ ^ 2 := (hui.const_mul 2).add (hvi.const_mul 2)
    have hi : Integrable fun z => ‖fderiv ℝ (fun z => u z * v z) z‖ ^ 2 :=
      hg.mono' (((hc.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (by positivity)]; exact hb z)
    refine ⟨fun z => u z * v z, hc, fun z => ⟨mul_nonneg (hu01 z).1 (hv01 z).1, (mul_le_of_le_one_left (hv01 z).1 (hu01 z).2).trans (hv01 z).2⟩, ?_, fun z hz => ?_, hi, ?_⟩
    · rintro y (rfl | hy)
      · filter_upwards [hv0] with z hz; rw [hz, mul_zero]
      · filter_upwards [hu0 y hy] with z hz; rw [hz, zero_mul]
    · show u z * v z = 1
      rw [hu1 z fun y hy => hz y (Or.inr hy), hv1 z (hz x (Or.inl rfl)), one_mul]
    · refine (integral_mono hi hg hb).trans ?_
      rw [integral_add (hui.const_mul 2) (hvi.const_mul 2), integral_const_mul, integral_const_mul]
      linarith

end

end MLC.Quadratic
