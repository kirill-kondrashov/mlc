import MlcUnconditional.HoleMarks
import MlcUnconditional.PushWidth

/-!
# Paths between holes, lifted to arcs between marks

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

* `exists_path_lift`: a path in `Y` without its ends lifts to the half plane, through any given point.
* `isArc_of_image`: if the image of a set under a map without critical points is an arc, a σ-compact connected set over it is an arc.
* **`exists_mark_at_end`**: if the path tends to a hole, then the closure of its lift meets the closed mark that is the image of the half line in a suitable coordinate. This holds also if the lift runs to infinity along the edge of the annular cover: then it comes to an end of the mark.
* **`mem_classArcs_of_path`**: a path between two holes that is injective belongs to the class of a pair of marks over the two holes, or its lift returns to the mark where it starts.
-/

open Set Filter Topology Metric MeasureTheory Complex
open scoped ENNReal

namespace MLC.Waves

open MLC.Foundations MLC.Foundations.Riem

noncomputable section

variable {Y K : Set ℂ} {P₀ P₁ : ℂ → ℂ} {l : ℝ}

/-- **Lifts of open paths.** -/
theorem exists_path_lift (hP : IsDiscCov P₀ (ball 0 1) Y) (hY : IsOpen Y) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioo 0 1)) (hγY : MapsTo γ (Ioo 0 1) Y) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) {z₁ : ℂ} (hz₁ : z₁ ∈ upper) (he : (P₀ ∘ uncayley) z₁ = γ t₁) :
    ∃ σ : ℝ → ℂ, ContinuousOn σ (Ioo 0 1) ∧ MapsTo σ (Ioo 0 1) upper ∧ (∀ t ∈ Ioo (0 : ℝ) 1, (P₀ ∘ uncayley) (σ t) = γ t) ∧ σ t₁ = z₁ := by
  classical
  have hcov := hP.isCoveringMap hY
  have hconv : Convex ℝ (Ioo (0 : ℝ) 1) := convex_Ioo 0 1
  have : ContractibleSpace (Ioo (0 : ℝ) 1) := hconv.contractibleSpace ⟨t₁, ht₁⟩
  have : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyPathConnectedSpace
  set f : C(Ioo (0 : ℝ) 1, Y) := ⟨fun t => ⟨γ t, hγY t.2⟩, (continuousOn_iff_continuous_domRestrict.1 hγ).subtype_mk _⟩ with hf
  obtain ⟨F, ⟨hF1, hF2⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f ⟨t₁, ht₁⟩ ⟨uncayley z₁, uncayley_mem hz₁⟩ (Subtype.ext he)
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  set σ : ℝ → ℂ := fun t => if h : t ∈ Ioo (0 : ℝ) 1 then cayley 1 (F ⟨t, h⟩) else 0 with hσ
  have hσv : ∀ t (h : t ∈ Ioo (0 : ℝ) 1), σ t = cayley 1 (F ⟨t, h⟩) := fun t h => by simp only [hσ, h, dite_true]
  refine ⟨σ, ?_, fun t ht => by rw [hσv t ht]; exact hC.mapsTo (F ⟨t, ht⟩).2, fun t ht => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : (Ioo (0 : ℝ) 1).domRestrict σ = fun t => cayley 1 (F t) := funext fun t => hσv t t.2
    rw [e]
    exact (continuousOn_iff_continuous_domRestrict.1 (differentiableOn_cayley (ζ₁ := 1) norm_one).continuousOn).comp F.continuous
  · rw [hσv t ht, Function.comp_apply, uncayley_cayley (F ⟨t, ht⟩).2]
    exact congrArg Subtype.val (congrFun hF2 ⟨t, ht⟩)
  · rw [hσv t₁ ht₁, hF1]; exact cayley_uncayley hz₁

/-- **An arc from its image.** -/
theorem isArc_of_image {U : Set ℂ} (hU : IsOpen U) {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q U) (hd : ∀ z ∈ U, deriv Q z ≠ 0) {S : Set ℂ} (h1 : IsSigmaCompact S) (h2 : IsPreconnected S) (hSU : S ⊆ U) (h3 : SigmaFinite ((μH[1] : Measure ℂ).restrict (Q '' S))) : IsArc S := by
  refine ⟨h1, h2, ?_⟩
  obtain ⟨O, A, hO, hA, -, hcov⟩ := exists_sheets hU hQ hd
  -- on each sheet
  have hn : ∀ n, SigmaFinite ((μH[1] : Measure ℂ).restrict (S ∩ O n)) := by
    intro n
    obtain ⟨o1, o2, o3⟩ := hO n
    have hsc : IsSigmaCompact (S ∩ O n) := by
      have h4 : IsSigmaCompact (O n) := by
        have : LocallyCompactSpace (O n) := o1.locallyCompactSpace
        exact isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
      obtain ⟨K₁, k1, e1⟩ := h1
      obtain ⟨K₂, k2, e2⟩ := h4
      have e3 : S ∩ O n = ⋃ p : ℕ × ℕ, K₁ p.1 ∩ K₂ p.2 := by rw [← e1, ← e2, iUnion_inter_iUnion, iUnion_prod']
      rw [e3]
      exact isSigmaCompact_iUnion_of_isCompact (fun p : ℕ × ℕ => K₁ p.1 ∩ K₂ p.2) fun p => (k1 p.1).inter (k2 p.2)
    have hV : IsOpen (Q '' O n) := TauCeti.isOpen_image_of_differentiableOn_of_injOn o1 (hQ.mono o2) o3
    have hg := (hQ.mono o2).invFunOn o1 o3
    have h5 : SigmaFinite ((μH[1] : Measure ℂ).restrict (Q '' (S ∩ O n))) := Measure.sigmaFinite_of_le _ (Measure.restrict_mono (image_mono inter_subset_left) le_rfl)
    have h6 := sigmaFinite_image hV hg (hsc.image_of_continuousOn (hQ.continuousOn.mono (inter_subset_right.trans o2))) h5 (image_mono inter_subset_right)
    have e : Function.invFunOn Q (O n) '' (Q '' (S ∩ O n)) = S ∩ O n := by
      rw [← image_comp]
      exact (image_congr fun z (hz : z ∈ S ∩ O n) => o3.leftInvOn_invFunOn hz.2).trans (image_id _)
    rwa [e] at h6
  have hSm : MeasurableSet S := measurableSet_of_isSigmaCompact h1
  set B : ℕ × ℕ → Set ℂ := fun p => (S ∩ O p.1) ∩ spanningSets ((μH[1] : Measure ℂ).restrict (S ∩ O p.1)) p.2 with hB
  refine Measure.sigmaFinite_of_countable (S := insert Sᶜ (range B)) ((countable_range B).insert _) ?_ ?_
  · rintro _ (rfl | ⟨⟨n, k⟩, rfl⟩)
    · rw [Measure.restrict_apply hSm.compl, compl_inter_self, measure_empty]; exact ENNReal.zero_lt_top
    · have h4 : MeasurableSet (S ∩ O n) := hSm.inter (hO n).1.measurableSet
      refine (Measure.restrict_apply_le _ _).trans_lt ?_
      have h5 := measure_spanningSets_lt_top ((μH[1] : Measure ℂ).restrict (S ∩ O n)) k
      rwa [Measure.restrict_apply' h4, inter_comm] at h5
  · refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ S
    · obtain ⟨n, hn'⟩ := mem_iUnion.1 (hcov.symm ▸ hSU hz : z ∈ ⋃ n, A n)
      obtain ⟨k, hk⟩ := mem_iUnion.1 ((iUnion_spanningSets ((μH[1] : Measure ℂ).restrict (S ∩ O n))).symm ▸ mem_univ z)
      exact mem_sUnion.2 ⟨B (n, k), mem_insert_of_mem _ (mem_range_self _), ⟨hz, (hA n).2 hn'⟩, hk⟩
    · exact mem_sUnion.2 ⟨Sᶜ, mem_insert _ _, hz⟩

/-- Points of small argument come, after a map that is finite on the half line, near its closed image. -/
lemma exists_cluster {m : Moebius} (hrs : 0 < m.r * m.s) {z : ℕ → ℂ} (hz : ∀ n, z n ∈ upper) (harg : Tendsto (fun n => arg (z n)) atTop (𝓝 0)) :
    ∃ x ∈ Icc (m.onLine 0) (m.p / m.r), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => m.onPlane (z (φ n))) atTop (𝓝 (x : ℂ)) := by
  have hr : m.r ≠ 0 := left_ne_zero_of_mul hrs.ne'
  have hs : m.s ≠ 0 := right_ne_zero_of_mul hrs.ne'
  have hzn : ∀ n, 0 < ‖z n‖ := fun n => norm_pos_iff.2 (slitPlane_ne_zero (upper_subset_slit (hz n)))
  -- the radius in a compact interval
  set c : ℕ → ℝ := fun n => ‖z n‖ / (1 + ‖z n‖) with hc
  have hc1 : ∀ n, c n ∈ Icc (0 : ℝ) 1 := fun n => ⟨by have := hzn n; positivity, by rw [hc]; have := hzn n; rw [div_le_one (by positivity)]; linarith⟩
  obtain ⟨c', hc', φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hc1
  have hden : 0 < m.r * (m.r * c' + m.s * (1 - c')) := by
    have h1 : m.r * (m.r * c' + m.s * (1 - c')) = m.r ^ 2 * c' + (m.r * m.s) * (1 - c') := by ring
    rw [h1]
    have h2 : 0 < m.r ^ 2 := by positivity
    rcases eq_or_lt_of_le hc'.1 with h | h
    · rw [← h]; linarith
    · have := mul_pos h2 h; have := mul_nonneg hrs.le (sub_nonneg.2 hc'.2); linarith
  set D := m.r * c' + m.s * (1 - c') with hD
  have hD0 : D ≠ 0 := right_ne_zero_of_mul hden.ne'
  set x := (m.p * c' + m.q * (1 - c')) / D with hx
  have hdet := m.det
  have e0 : m.onLine 0 = m.q / m.s := by simp [Moebius.onLine, Moebius.den]
  have hsD : 0 < m.s * D := by
    have h1 : 0 < m.r ^ 2 := by positivity
    have h2 : (m.r * m.s) * (m.r * D) = m.r ^ 2 * (m.s * D) := by ring
    exact pos_of_mul_pos_right (h2 ▸ mul_pos hrs hden) h1.le
  refine ⟨x, ⟨?_, ?_⟩, φ, hφ, ?_⟩
  · have h1 : x - m.onLine 0 = c' / (m.s * D) := by
      rw [e0, hx, div_sub_div _ _ hD0 hs, mul_comm D m.s]; congr 1; rw [hD]; linear_combination c' * hdet
    have h2 : 0 ≤ c' / (m.s * D) := div_nonneg hc'.1 hsD.le
    linarith
  · have h1 : m.p / m.r - x = (1 - c') / (m.r * D) := by
      rw [hx, div_sub_div _ _ hr hD0]; congr 1; rw [hD]; linear_combination (1 - c') * hdet
    have h2 : 0 ≤ (1 - c') / (m.r * D) := div_nonneg (sub_nonneg.2 hc'.2) hden.le
    linarith
  · -- the formula in the coordinates `c` and the argument
    set G : ℝ × ℝ → ℂ := fun q => ((m.p : ℂ) * (q.1 * exp (q.2 * I)) + m.q * (1 - q.1)) / (m.r * (q.1 * exp (q.2 * I)) + m.s * (1 - q.1)) with hG
    have hG0 : G (c', 0) = (x : ℂ) := by simp only [hG, hx, hD]; push_cast; simp
    have hGc : ContinuousAt G (c', 0) := by
      have h1 : Continuous fun q : ℝ × ℝ => (m.p : ℂ) * (q.1 * exp (q.2 * I)) + m.q * (1 - q.1) := by fun_prop
      have h2 : Continuous fun q : ℝ × ℝ => (m.r : ℂ) * (q.1 * exp (q.2 * I)) + m.s * (1 - q.1) := by fun_prop
      refine h1.continuousAt.div h2.continuousAt ?_
      have : ((D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD0
      rw [hD] at this; push_cast at this
      simpa using this
    have h3 : Tendsto (fun n => (c (φ n), arg (z (φ n)))) atTop (𝓝 (c', 0)) := hlim.prodMk_nhds (harg.comp hφ.tendsto_atTop)
    have h4 := hGc.tendsto.comp h3
    rw [hG0] at h4
    refine h4.congr fun n => ?_
    have h5 : (‖z (φ n)‖ : ℂ) * exp (arg (z (φ n)) * I) = z (φ n) := norm_mul_exp_arg_mul_I _
    have h6 : ((1 + ‖z (φ n)‖ : ℝ) : ℂ) ≠ 0 := by have := hzn (φ n); exact_mod_cast (by positivity : (1 + ‖z (φ n)‖ : ℝ) ≠ 0)
    have h7 : ((c (φ n) : ℝ) : ℂ) * exp (arg (z (φ n)) * I) = z (φ n) / ((1 + ‖z (φ n)‖ : ℝ) : ℂ) := by
      rw [hc]; push_cast; rw [div_mul_eq_mul_div, h5]
    have h8 : (1 : ℂ) - ((c (φ n) : ℝ) : ℂ) = 1 / ((1 + ‖z (φ n)‖ : ℝ) : ℂ) := by
      rw [eq_div_iff h6, hc]; push_cast at h6 ⊢; field_simp; ring
    simp only [hG, Function.comp_apply, Moebius.onPlane]
    rw [h7, h8, ← mul_div_mul_right _ ((m.r : ℂ) * z (φ n) + m.s) (one_div_ne_zero h6)]
    congr 1 <;> ring

/-- **The end of a lifted path at a hole belongs to a mark**: in a coordinate at the hole its argument tends to `0`. -/
theorem exists_collar (hP : IsDiscCov P₀ (ball 0 1) Y) (hP₁ : IsDiscCov P₁ (ball 0 1) Y) (hY : IsOpen Y) (hYc : IsPreconnected Y) (hK : RingEnd (P₁ ∘ uncayley) Y K l)
    {σ : ℝ → ℂ} (hσ : ContinuousOn σ (Ioo 0 1)) (hσu : MapsTo σ (Ioo 0 1) upper) (h0 : Tendsto (fun t => infDist ((P₀ ∘ uncayley) (σ t)) K) (𝓝[>] 0) (𝓝 0)) :
    ∃ m : Moebius, (∀ z ∈ upper, (P₀ ∘ uncayley) (m.onPlane z) = (P₁ ∘ uncayley) z) ∧ Tendsto (fun t => arg (m.inv.onPlane (σ t))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨θ₀, hθ₀, hsep⟩ := hK.sep
  have hmaps := hP.halfPlane.2.1
  obtain ⟨ε, hε, hnear⟩ := hK.near (θ₀ / 2) (half_pos hθ₀)
  -- the part of the path near the hole
  obtain ⟨τ, hτ, hτε⟩ : ∃ τ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) τ, infDist ((P₀ ∘ uncayley) (σ t)) K < ε := by
    have h1 := (h0.eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))
    obtain ⟨u, hu, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
    have hu' : 0 < u := hu
    refine ⟨min (u / 2) (1 / 2), ⟨lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, fun t ht => (h2 ⟨ht.1, ht.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩).1⟩
  have hsub : Ioc 0 τ ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hτ.2⟩
  obtain ⟨z₁, hz₁, hz₁θ, hz₁e⟩ := hnear _ (hmaps (hσu hτ)) (hτε τ ⟨hτ.1, le_rfl⟩)
  -- the coordinate in which the lift starts at a point of small argument
  obtain ⟨g, hg, hgP⟩ := exists_aut hP hP₁ hY hYc
  obtain ⟨m₀, hm₀⟩ := exists_moebius hg
  have hm₀Q : ∀ z ∈ upper, (P₀ ∘ uncayley) (m₀.onPlane z) = (P₁ ∘ uncayley) z := fun z hz => by
    have h1 := hm₀ _ (uncayley_mem hz)
    rw [cayley_uncayley hz] at h1
    rw [Function.comp_apply, Function.comp_apply, ← h1, uncayley_cayley (hg.mapsTo (uncayley_mem hz)), hgP _ (uncayley_mem hz)]
  obtain ⟨f, hf1, hf2, -⟩ := hP.halfPlane.2.2.2 (m₀.onPlane z₁) (Moebius.onPlane_im hz₁) (σ τ) (hσu hτ) (by rw [hm₀Q z₁ hz₁, hz₁e])
  set m := f.comp m₀ with hm
  have hmQ : ∀ z ∈ upper, (P₀ ∘ uncayley) (m.onPlane z) = (P₁ ∘ uncayley) z := fun z hz => by
    rw [hm, Moebius.onPlane_comp hz, hf2 _ (Moebius.onPlane_im hz), hm₀Q z hz]
  have hmz : m.onPlane z₁ = σ τ := by rw [hm, Moebius.onPlane_comp hz₁, hf1]
  -- the lift in this coordinate
  set ρ : ℝ → ℂ := fun t => m.inv.onPlane (σ t) with hρ
  have hρu : ∀ t ∈ Ioo (0 : ℝ) 1, ρ t ∈ upper := fun t ht => Moebius.onPlane_im (hσu ht)
  have hmρ : ∀ t ∈ Ioo (0 : ℝ) 1, m.onPlane (ρ t) = σ t := fun t ht => by have := Moebius.onPlane_inv (g := m.inv) (z := σ t) (hσu ht); rwa [Moebius.inv_inv] at this
  have hρQ : ∀ t ∈ Ioo (0 : ℝ) 1, (P₁ ∘ uncayley) (ρ t) = (P₀ ∘ uncayley) (σ t) := fun t ht => by rw [← hmQ _ (hρu t ht), hmρ t ht]
  have hρτ : ρ τ = z₁ := by simp only [hρ]; rw [← hmz, Moebius.onPlane_inv hz₁]
  have hρc : ContinuousOn (fun t => arg (ρ t)) (Ioc 0 τ) := by
    have h1 : ContinuousOn m.inv.onPlane upper := by
      have h2 : Continuous fun z : ℂ => (m.inv.p : ℂ) * z + m.inv.q := by fun_prop
      have h3 : Continuous fun z : ℂ => (m.inv.r : ℂ) * z + m.inv.s := by fun_prop
      exact h2.continuousOn.div h3.continuousOn fun z hz => Moebius.den_ne hz
    have h2 : ContinuousOn ρ (Ioc 0 τ) := h1.comp (hσ.mono hsub) fun t ht => hσu (hsub ht)
    exact fun t ht => (continuousAt_arg (upper_subset_slit (hρu t (hsub ht)))).comp_continuousWithinAt (h2 t ht)
  -- the argument stays small
  have hstay : ∀ t ∈ Ioc 0 τ, arg (ρ t) < θ₀ / 2 := by
    intro t ht
    by_contra hge
    have h1 : arg (ρ τ) < θ₀ / 2 := by rw [hρτ]; exact hz₁θ
    obtain ⟨s, hs, hsθ⟩ := isPreconnected_Ioc.intermediate_value ⟨hτ.1, le_rfl⟩ ht hρc ⟨h1.le, not_lt.1 hge⟩
    obtain ⟨z, hz, hzθ, hze⟩ := hnear _ (hmaps (hσu (hsub hs))) (hτε s hs)
    have hsθ' : arg (ρ s) = θ₀ / 2 := hsθ
    have h2 := hsep _ (hρu s (hsub hs)) z hz (by rw [hsθ']; linarith) (by linarith) (by rw [hρQ s (hsub hs), hze])
    linarith
  -- and tends to `0`
  have hlim : Tendsto (fun t => arg (ρ t)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨ε', hε', hnear'⟩ := hK.near (min δ (θ₀ / 2)) (lt_min hδ (half_pos hθ₀))
    filter_upwards [h0.eventually (gt_mem_nhds hε'), Ioc_mem_nhdsGT hτ.1] with t ht htτ
    obtain ⟨z, hz, hzθ, hze⟩ := hnear' _ (hmaps (hσu (hsub htτ))) ht
    have h1 := hstay t htτ
    have h2 := hsep _ (hρu t (hsub htτ)) z hz (by linarith) (by have := hzθ.trans_le (min_le_right _ _); linarith) (by rw [hρQ t (hsub htτ), hze])
    have h3 : 0 ≤ arg (ρ t) := arg_nonneg_iff.2 (le_of_lt (hρu t (hsub htτ)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h3, h2]
    exact hzθ.trans_le (min_le_left _ _)
  exact ⟨m, hmQ, hlim⟩

/-- **The end of a lifted path at a hole**, with the collar: the path is eventually in the image of every sector `arg z < θ`. -/
theorem exists_mark_at_end' (hP : IsDiscCov P₀ (ball 0 1) Y) (hP₁ : IsDiscCov P₁ (ball 0 1) Y) (hY : IsOpen Y) (hYc : IsPreconnected Y) (hK : RingEnd (P₁ ∘ uncayley) Y K l) (hrs : ∀ m : Moebius, (∀ z ∈ upper, (P₀ ∘ uncayley) (m.onPlane z) = (P₁ ∘ uncayley) z) → 0 < m.r * m.s)
    {σ : ℝ → ℂ} (hσ : ContinuousOn σ (Ioo 0 1)) (hσu : MapsTo σ (Ioo 0 1) upper) (h0 : Tendsto (fun t => infDist ((P₀ ∘ uncayley) (σ t)) K) (𝓝[>] 0) (𝓝 0)) :
    ∃ m : Moebius, (∀ z ∈ upper, (P₀ ∘ uncayley) (m.onPlane z) = (P₁ ∘ uncayley) z) ∧
      (∀ θ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), σ t ∈ m.onPlane '' {z | z ∈ upper ∧ arg z < θ}) ∧
      ∀ u : ℕ → ℝ, (∀ n, u n ∈ Ioo (0 : ℝ) 1) → Tendsto u atTop (𝓝 0) → ∃ x ∈ Icc (m.onLine 0) (m.p / m.r), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => σ (u (φ n))) atTop (𝓝 (x : ℂ)) := by
  obtain ⟨m, hmQ, hlim⟩ := exists_collar hP hP₁ hY hYc hK hσ hσu h0
  have hρu : ∀ t ∈ Ioo (0 : ℝ) 1, m.inv.onPlane (σ t) ∈ upper := fun t ht => Moebius.onPlane_im (hσu ht)
  have hmρ : ∀ t ∈ Ioo (0 : ℝ) 1, m.onPlane (m.inv.onPlane (σ t)) = σ t := fun t ht => by have := Moebius.onPlane_inv (g := m.inv) (z := σ t) (hσu ht); rwa [Moebius.inv_inv] at this
  refine ⟨m, hmQ, fun θ hθ => ?_, fun u hu hu0 => ?_⟩
  · filter_upwards [hlim.eventually (gt_mem_nhds hθ), Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht ht1
    exact ⟨_, ⟨hρu t ht1, ht⟩, hmρ t ht1⟩
  have hu0' : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hu0, .of_forall fun n => (hu n).1⟩
  obtain ⟨x, hx, φ, hφm, hφ⟩ := exists_cluster (hrs m hmQ) (z := fun n => m.inv.onPlane (σ (u n))) (fun n => hρu _ (hu n)) (hlim.comp hu0')
  exact ⟨x, hx, φ, hφm, hφ.congr fun n => hmρ _ (hu _)⟩

/-- **The end of a lifted path at a hole.** -/
theorem exists_mark_at_end (hP : IsDiscCov P₀ (ball 0 1) Y) (hP₁ : IsDiscCov P₁ (ball 0 1) Y) (hY : IsOpen Y) (hYc : IsPreconnected Y) (hK : RingEnd (P₁ ∘ uncayley) Y K l) (hrs : ∀ m : Moebius, (∀ z ∈ upper, (P₀ ∘ uncayley) (m.onPlane z) = (P₁ ∘ uncayley) z) → 0 < m.r * m.s)
    {σ : ℝ → ℂ} (hσ : ContinuousOn σ (Ioo 0 1)) (hσu : MapsTo σ (Ioo 0 1) upper) (h0 : Tendsto (fun t => infDist ((P₀ ∘ uncayley) (σ t)) K) (𝓝[>] 0) (𝓝 0)) :
    ∃ m : Moebius, (∀ z ∈ upper, (P₀ ∘ uncayley) (m.onPlane z) = (P₁ ∘ uncayley) z) ∧
      ∀ u : ℕ → ℝ, (∀ n, u n ∈ Ioo (0 : ℝ) 1) → Tendsto u atTop (𝓝 0) → ∃ x ∈ Icc (m.onLine 0) (m.p / m.r), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => σ (u (φ n))) atTop (𝓝 (x : ℂ)) := by
  obtain ⟨m, h1, -, h2⟩ := exists_mark_at_end' hP hP₁ hY hYc hK hrs hσ hσu h0
  exact ⟨m, h1, h2⟩

/-- A path whose ends come near two compact sets of real points is compact together with them. -/
lemma isCompact_path {σ : ℝ → ℂ} (hσ : ContinuousOn σ (Ioo 0 1)) {I₀ I₁ : Set ℝ} (hI₀ : IsCompact I₀) (hI₁ : IsCompact I₁) (h0 : ∀ u : ℕ → ℝ, (∀ n, u n ∈ Ioo (0 : ℝ) 1) → Tendsto u atTop (𝓝 0) → ∃ x ∈ I₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => σ (u (φ n))) atTop (𝓝 (x : ℂ)))
    (h1 : ∀ u : ℕ → ℝ, (∀ n, u n ∈ Ioo (0 : ℝ) 1) → Tendsto u atTop (𝓝 0) → ∃ x ∈ I₁, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => σ (1 - u (φ n))) atTop (𝓝 (x : ℂ))) :
    IsCompact (σ '' Ioo 0 1 ∪ ((fun t : ℝ => (t : ℂ)) '' I₀ ∪ (fun t : ℝ => (t : ℂ)) '' I₁)) := by
  have hR : IsCompact ((fun t : ℝ => (t : ℂ)) '' I₀ ∪ (fun t : ℝ => (t : ℂ)) '' I₁) := (hI₀.image continuous_ofReal).union (hI₁.image continuous_ofReal)
  refine IsSeqCompact.isCompact fun z hz => ?_
  by_cases hfr : ∃ᶠ n in atTop, z n ∈ (fun t : ℝ => (t : ℂ)) '' I₀ ∪ (fun t : ℝ => (t : ℂ)) '' I₁
  · obtain ⟨φ, hφ, h2⟩ := Filter.extraction_of_frequently_atTop hfr
    obtain ⟨w, hw, ψ, hψ, h3⟩ := hR.tendsto_subseq h2
    exact ⟨w, .inr hw, φ ∘ ψ, hφ.comp hψ, h3⟩
  · -- from some index on the points are on the path
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.not_frequently.1 hfr)
    have hpath : ∀ n, z (n + N) ∈ σ '' Ioo 0 1 := fun n => (hz _).resolve_right (hN _ (by omega))
    choose t ht htz using hpath
    have hshift : StrictMono fun n : ℕ => n + N := fun a b hab => Nat.add_lt_add_right hab N
    obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq fun n => Ioo_subset_Icc_self (ht n)
    rcases eq_or_lt_of_le hs.1 with h | h
    · obtain ⟨x, hx, ψ, hψ, hl⟩ := h0 (fun n => t (φ n)) (fun n => ht _) (by rw [h]; exact hlim)
      exact ⟨x, .inr (.inl ⟨x, hx, rfl⟩), _, hshift.comp (hφ.comp hψ), hl.congr fun n => htz _⟩
    rcases eq_or_lt_of_le hs.2 with h' | h'
    · obtain ⟨x, hx, ψ, hψ, hl⟩ := h1 (fun n => 1 - t (φ n)) (fun n => ⟨by linarith [(ht (φ n)).2], by linarith [(ht (φ n)).1]⟩) (by
        have := hlim.const_sub 1; rw [h', sub_self] at this; exact this)
      refine ⟨x, .inr (.inr ⟨x, hx, rfl⟩), _, hshift.comp (hφ.comp hψ), hl.congr fun n => ?_⟩
      rw [sub_sub_cancel]; exact htz _
    · exact ⟨σ s, .inl ⟨s, ⟨h, h'⟩, rfl⟩, _, hshift.comp hφ, ((hσ.continuousAt (Ioo_mem_nhds h h')).tendsto.comp hlim).congr fun n => htz _⟩

/-- A sequence to the left end. -/
lemma exists_seq_zero : ∃ u : ℕ → ℝ, (∀ n, u n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto u atTop (𝓝 0) := by
  refine ⟨fun n => 1 / ((n : ℝ) + 2), fun n => ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]; push_cast; ring_nf

/-- A lift `S` of a path in `T` that joins the marks `L` and `M`. -/
structure LiftOf (Q : ℂ → ℂ) (T : Set ℂ) (L M : Seg) (S : Set ℂ) : Prop where
  connected : IsPreconnected S
  sub : S ⊆ upper
  image : Q '' S ⊆ T
  first : ∃ x ∈ Icc L.a L.b, (x : ℂ) ∈ closure S
  second : ∃ y ∈ Icc M.a M.b, (y : ℂ) ∈ closure S
  compact : IsCompact (S ∪ ((fun t : ℝ => (t : ℂ)) '' Icc L.a L.b ∪ (fun t : ℝ => (t : ℂ)) '' Icc M.a M.b))

/-- **Paths between holes belong to classes.** `Q = P₀ ∘ uncayley` is a covering with its marks, as in `exists_markedCover`; `K₁`, `K₂` are two holes, or the same. -/
theorem mem_classArcs_of_path {𝒦 : Set (Set ℂ)} {K₁ K₂ : Set ℂ} {P₁ P₂ : ℂ → ℂ} {l₁ l₂ : ℝ} (hY : IsOpen Y) (hYc : IsPreconnected Y) (hP : IsDiscCov P₀ (ball 0 1) Y) (hP₁ : IsDiscCov P₁ (ball 0 1) Y) (hP₂ : IsDiscCov P₂ (ball 0 1) Y) (hK₁ : RingEnd (P₁ ∘ uncayley) Y K₁ l₁) (hK₂ : RingEnd (P₂ ∘ uncayley) Y K₂ l₂)
    (hm₁ : K₁ ∈ 𝒦) (hm₂ : K₂ ∈ 𝒦) (hoff : ∀ K ∈ 𝒦, ∀ y ∈ Y, 0 < infDist y K) (hap : ∀ L ∈ marks (P₀ ∘ uncayley) 𝒦, ∀ M ∈ marks (P₀ ∘ uncayley) 𝒦, Apart L M)
    (hrs₁ : ∀ m : Moebius, (∀ z ∈ upper, (P₀ ∘ uncayley) (m.onPlane z) = (P₁ ∘ uncayley) z) → 0 < m.r * m.s) (hrs₂ : ∀ m : Moebius, (∀ z ∈ upper, (P₀ ∘ uncayley) (m.onPlane z) = (P₂ ∘ uncayley) z) → 0 < m.r * m.s)
    {T : Set ℂ} (hTa : IsArc T) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hT : T = γ '' Icc 0 1) (h0 : γ 0 ∈ K₁) (h1 : γ 1 ∈ K₂) (hγY : γ '' Ioo 0 1 ⊆ Y) (hγi : InjOn γ (Ioo 0 1)) :
    ∃ L ∈ marks (P₀ ∘ uncayley) 𝒦, ∃ M ∈ marks (P₀ ∘ uncayley) 𝒦, Ioo L.a L.b ⊆ overHole (P₀ ∘ uncayley) K₁ ∧ Ioo M.a M.b ⊆ overHole (P₀ ∘ uncayley) K₂ ∧
      (L = M ∨ (L.Left M ∧ T ∈ classArcs (P₀ ∘ uncayley) L M) ∨ (M.Left L ∧ T ∈ classArcs (P₀ ∘ uncayley) M L)) ∧
      ∃ S : Set ℂ, LiftOf (P₀ ∘ uncayley) T L M S ∧ IsArc S ∧ InjOn (P₀ ∘ uncayley) S := by
  have hmaps : MapsTo γ (Ioo 0 1) Y := fun t ht => hγY (mem_image_of_mem γ ht)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨b, hb, hbe⟩ := hP.surjOn hY hYc ⟨0, mem_ball_self one_pos⟩ (hmaps hhalf)
  have hz₁ : cayley 1 b ∈ upper := (bijOn_cayley (ζ₁ := 1) norm_one).mapsTo hb
  obtain ⟨σ, hσ, hσu, hσQ, -⟩ := exists_path_lift hP hY (hγ.mono Ioo_subset_Icc_self) hmaps hhalf hz₁ (by rw [Function.comp_apply, uncayley_cayley hb, hbe])
  have hzero : ∀ {K : Set ℂ} {y : ℂ}, y ∈ K → Tendsto (fun z => infDist z K) (𝓝 y) (𝓝 0) := fun {K y} hy => by
    have := (continuous_infDist_pt K).tendsto y; rwa [infDist_zero_of_mem hy] at this
  -- the two ends
  have e0 : Tendsto (fun t => infDist ((P₀ ∘ uncayley) (σ t)) K₁) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) := ((hγ 0 ⟨le_rfl, zero_le_one⟩).mono_left (by
      rw [← nhdsWithin_Ioo_eq_nhdsGT (one_pos : (0 : ℝ) < 1)]; exact nhdsWithin_mono _ Ioo_subset_Icc_self))
    refine ((hzero h0).comp h2).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
    rw [Function.comp_apply, hσQ t ht]
  have hrev : MapsTo (fun t : ℝ => 1 - t) (Ioo 0 1) (Ioo 0 1) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have e1 : Tendsto (fun t => infDist ((P₀ ∘ uncayley) (σ (1 - t))) K₂) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝[Icc 0 1] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => 1 - t := by fun_prop
        have h3 := this.tendsto 0
        rw [sub_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht using Ioo_subset_Icc_self (hrev ht)
    have h3 : Tendsto (fun t : ℝ => γ (1 - t)) (𝓝[>] 0) (𝓝 (γ 1)) := (hγ 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp h2
    refine ((hzero h1).comp h3).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
    rw [Function.comp_apply, hσQ _ (hrev ht)]
  obtain ⟨m, hm, hend⟩ := exists_mark_at_end hP hP₁ hY hYc hK₁ hrs₁ hσ hσu e0
  obtain ⟨m', hm', hend'⟩ := exists_mark_at_end hP hP₂ hY hYc hK₂ hrs₂ (hσ.comp (by fun_prop) hrev) (hσu.comp hrev) e1
  have hcl := isCompact_path hσ isCompact_Icc isCompact_Icc hend hend'
  obtain ⟨u, hu, hu0⟩ := exists_seq_zero
  obtain ⟨x, hx, φ, -, hφ⟩ := hend u hu hu0
  obtain ⟨x', hx', φ', -, hφ'⟩ := hend' u hu hu0
  have hxc : (x : ℂ) ∈ closure (σ '' Ioo 0 1) := mem_closure_of_tendsto hφ (.of_forall fun n => mem_image_of_mem σ (hu _))
  have hxc'' : (x' : ℂ) ∈ closure (σ '' Ioo 0 1) := mem_closure_of_tendsto hφ' (.of_forall fun n => mem_image_of_mem σ (hrev (hu _)))
  have hoff' : ∀ K ∈ 𝒦, ∀ z ∈ upper, 0 < infDist ((P₀ ∘ uncayley) z) K := fun K hK z hz => hoff K hK _ (hP.halfPlane.2.1 hz)
  obtain ⟨L, hL, hLo, La, Lb⟩ := mark_of_overRay hK₁.toOverRay hm₁ hm (hrs₁ m hm) hoff'
  obtain ⟨M, hM, hMo, Ma, Mb⟩ := mark_of_overRay hK₂.toOverRay hm₂ hm' (hrs₂ m' hm') hoff'
  rw [← La, ← Lb] at hx hcl
  rw [← Ma, ← Mb] at hx' hcl
  -- the lift is an arc on which the covering is injective
  have hQS : (P₀ ∘ uncayley) '' (σ '' Ioo 0 1) = γ '' Ioo 0 1 := by rw [← image_comp]; exact image_congr hσQ
  have hST : (P₀ ∘ uncayley) '' (σ '' Ioo 0 1) ⊆ T := by rw [hQS, hT]; exact image_mono Ioo_subset_Icc_self
  have hSU : σ '' Ioo 0 1 ⊆ upper := by rintro _ ⟨t, ht, rfl⟩; exact hσu ht
  have hSi : InjOn (P₀ ∘ uncayley) (σ '' Ioo 0 1) := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩ e
    rw [hσQ t ht, hσQ s hs] at e
    rw [hγi ht hs e]
  have hSa : IsArc (σ '' Ioo 0 1) := by
    have h2 : IsSigmaCompact (Ioo (0 : ℝ) 1) := by
      have : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace
      exact isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
    refine isArc_of_image isOpen_upper hP.halfPlane.1 hP.halfPlane.2.2.1 (h2.image_of_continuousOn hσ) (isPreconnected_Ioo.image _ hσ) hSU ?_
    have := hTa.sigmaFinite
    exact Measure.sigmaFinite_of_le _ (Measure.restrict_mono hST le_rfl)
  refine ⟨L, hL, M, hM, hLo, hMo, ?_, _, ⟨isPreconnected_Ioo.image _ hσ, hSU, hST, ⟨x, hx, hxc⟩, ⟨x', hx', hxc''⟩, hcl⟩, hSa, hSi⟩
  rcases hap L hL M hM with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, _, ⟨hSU, x, hx, x', hx', hxc, hxc''⟩, hSa, hSi, hST⟩)
  · exact .inr (.inr ⟨h, _, ⟨hSU, x', hx', x, hx, hxc'', hxc⟩, hSa, hSi, hST⟩)

end

end MLC.Waves
