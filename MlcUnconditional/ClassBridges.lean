import MlcUnconditional.PathClasses

/-!
# Simple arcs of one class

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

* `SameLifts.lift_to`: a path of the class of `γ` has a lift between any marks of `γ`; so `SameLifts` is an equivalence relation (`SameLifts.refl`, `symm`, `trans`, `reverse`).
* **`width_class_le`**: the simple paths of one class have width at most `pathWidth`.
* `width_infinite_length`: the arcs of infinite length in a bounded domain have width `0`; `exists_landing`: a simple path of finite length lands.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Research MLC.Foundations MLC.Foundations.Riem MLC.Covering

noncomputable section

variable {P P₁ P₂ : ℂ → ℂ} {Y K K₂ : Set ℂ} {m n : Moebius} {γ γ' γ'' σ σ₀ : ℝ → ℂ}

lemma Coord.deck {R : ℂ → ℂ} {q g : Moebius} (hq : Coord P R q) (hg : ∀ z ∈ upper, (P ∘ uncayley) (g.onPlane z) = (P ∘ uncayley) z) : Coord P R (g.comp q) := fun z hz => by
  rw [Moebius.onPlane_comp hz, hg _ (Moebius.onPlane_im hz)]; exact hq z hz

/-- **A path of the class of `γ` has a lift between any marks of `γ`.** -/
theorem SameLifts.lift_to (hP : IsDiscCov P (ball 0 1) Y) (hK : RingCov Y K P₁) (hK₂ : RingCov Y K₂ P₂) (h : SameLifts P P₁ P₂ γ' γ) (l0 : IsLift P γ σ₀) (hm : Coord P P₁ m) (hn : Coord P P₂ n) (b : Begins σ₀ m) (e : Begins (rev σ₀) n) :
    ∃ σ, IsLift P γ' σ ∧ Begins σ m ∧ Begins (rev σ) n := by
  obtain ⟨σ₁, σ₂, m', n', l1, l2, hm', hn', b1, b2, e1, e2⟩ := h
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨g, g1, g2, -⟩ := hP.halfPlane.2.2.2 _ (l2.maps hhalf) _ (l0.maps hhalf) ((l2.eq _ hhalf).trans (l0.eq _ hhalf).symm)
  have hl : ∀ {δ τ : ℝ → ℂ}, IsLift P δ τ → IsLift P δ (g.onPlane ∘ τ) := fun h => ⟨(Branch.onPlane_diff g).continuousOn.comp h.cont h.maps, fun t ht => Moebius.onPlane_im (h.maps ht), fun t ht => (g2 _ (h.maps ht)).trans (h.eq t ht)⟩
  have h1 : EqOn (g.onPlane ∘ σ₂) σ₀ (Ioo 0 1) := (hl l2).eqOn hP l0 hhalf g1
  exact ⟨g.onPlane ∘ σ₁, hl l1, (begins_iff hK (hm'.deck g2) hm ((b2.moebius g).congr_path h1) b _).1 (b1.moebius g), (begins_iff hK₂ (hn'.deck g2) hn ((e2.moebius g).congr_path (rev_eqOn h1)) e _).1 (e1.moebius g)⟩

lemma SameLifts.symm (h : SameLifts P P₁ P₂ γ γ') : SameLifts P P₁ P₂ γ' γ := by
  obtain ⟨σ₁, σ₂, m, n, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨σ₂, σ₁, m, n, h2, h1, h3, h4, h6, h5, h8, h7⟩

lemma SameLifts.refl (hP : Dom Y P) (hK : RingCov Y K P₁) (hK₂ : RingCov Y K₂ P₂) (hγ : IsPath Y K K₂ γ) : SameLifts P P₁ P₂ γ γ := by
  obtain ⟨m, n, σ, h1, h2, h3, h4, h5⟩ := exists_hasMarks hP hK hK₂ hγ
  exact ⟨σ, σ, m, n, h1, h1, h2, h3, h4, h4, h5, h5⟩

lemma SameLifts.trans (hP : IsDiscCov P (ball 0 1) Y) (hK : RingCov Y K P₁) (hK₂ : RingCov Y K₂ P₂) (h : SameLifts P P₁ P₂ γ γ') (h' : SameLifts P P₁ P₂ γ' γ'') : SameLifts P P₁ P₂ γ γ'' := by
  obtain ⟨σ₁, σ₂, m, n, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h'
  obtain ⟨σ, s1, s2, s3⟩ := h.lift_to hP hK hK₂ h1 h3 h4 h5 h7
  exact ⟨σ, σ₂, m, n, s1, h2, h3, h4, s2, h6, s3, h8⟩

@[simp] lemma rev_rev (σ : ℝ → ℂ) : rev (rev σ) = σ := funext fun t => by simp [rev]

lemma mem_rev {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma IsLift.reverse (h : IsLift P γ σ) : IsLift P (rev γ) (rev σ) :=
  ⟨h.cont.comp (by fun_prop) fun _ ht => mem_rev ht, fun _ ht => h.maps (mem_rev ht), fun t ht => h.eq _ (mem_rev ht)⟩

/-- The reversed paths are of one class too. -/
lemma SameLifts.reverse (h : SameLifts P P₁ P₂ γ γ') : SameLifts P P₂ P₁ (rev γ) (rev γ') := by
  obtain ⟨σ₁, σ₂, m, n, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨rev σ₁, rev σ₂, n, m, h1.reverse, h2.reverse, h4, h3, h7, h8, by rwa [rev_rev], by rwa [rev_rev]⟩

lemma image_rev (γ : ℝ → ℂ) : rev γ '' Ioo 0 1 = γ '' Ioo 0 1 := by
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, mem_rev ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, mem_rev ht, by simp [rev]⟩

/-- **The simple paths of one class have at most the width of the class.** -/
theorem width_class_le (hP : Dom Y P) (hK : RingCov Y K P₁) (hK₂ : RingCov Y K₂ P₂) (hγ : IsPath Y K K₂ γ) : width {T | ∃ γ', InjOn γ' (Ioo 0 1) ∧ SameLifts P P₁ P₂ γ' γ ∧ γ' '' Ioo 0 1 ⊆ T} ≤ pathWidth Y K K₂ γ := by
  obtain ⟨m, n, h⟩ := exists_hasMarks hP hK hK₂ hγ
  rw [h.pathWidth_eq hP hK hK₂]
  obtain ⟨σ₀, l0, hm, hn, b, e⟩ := h
  obtain ⟨q1, -, q3, -⟩ := hP.cov.halfPlane
  refine width_le_of_push isOpen_upper q1 q3 fun T ⟨γ', hi, hs, hT⟩ hTa => ?_
  obtain ⟨σ, l1, b1, e1⟩ := hs.lift_to hP.cov hK hK₂ l0 hm hn b e
  have hSU : σ '' Ioo 0 1 ⊆ upper := image_subset_iff.2 l1.maps
  have hQS : (P ∘ uncayley) '' (σ '' Ioo 0 1) ⊆ T := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rw [l1.eq t ht]; exact hT ⟨t, ht, rfl⟩
  refine ⟨_, ⟨σ, l1.cont, l1.maps, b1, e1, rfl⟩, ?_, hSU, ?_, hQS⟩
  · have h2 : IsSigmaCompact (Ioo (0 : ℝ) 1) := by
      have : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace
      exact isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
    refine isArc_of_image isOpen_upper q1 q3 (h2.image_of_continuousOn l1.cont) (isPreconnected_Ioo.image _ l1.cont) hSU ?_
    have := hTa.sigmaFinite
    exact Measure.sigmaFinite_of_le _ (Measure.restrict_mono hQS le_rfl)
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩ h
    rw [l1.eq t ht, l1.eq s hs] at h
    rw [hi ht hs h]

/-! ### Arcs of infinite length -/

/-- **The arcs of infinite length in a bounded domain have width `0`.** -/
theorem width_infinite_length (hYb : Bornology.IsBounded Y) (hYm : MeasurableSet Y) : width {T | T ⊆ Y ∧ μH[1] T = ⊤} = 0 := by
  have hv : volume Y ≠ ⊤ := hYb.measure_lt_top.ne
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  -- a small constant metric
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : NNReal, 0 < δ ∧ (δ : ℝ≥0∞) ^ 2 * volume Y ≤ ε := by
    have h1 : Tendsto (fun δ : NNReal => (δ : ℝ≥0∞) ^ 2 * volume Y) (𝓝 0) (𝓝 0) := by
      have h2 : Tendsto (fun δ : NNReal => (δ : ℝ≥0∞) ^ 2) (𝓝 0) (𝓝 0) := by
        have : Continuous fun δ : NNReal => (δ : ℝ≥0∞) ^ 2 := by fun_prop
        simpa using this.tendsto 0
      simpa using ENNReal.Tendsto.mul_const h2 (.inr hv)
    have h3 := (h1.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0 : NNReal)) _).eventually (ge_mem_nhds (ENNReal.coe_pos.2 hε))
    obtain ⟨δ, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨δ, h5, h4⟩
  have hlow : ∀ T ∈ {T : Set ℂ | T ⊆ Y ∧ μH[1] T = ⊤}, IsArc T → 1 ≤ ∫⁻ z in T, Y.indicator (fun _ => (δ : ℝ≥0∞)) z ∂μH[1] := by
    rintro T ⟨hT, hl⟩ _
    have h1 : ∫⁻ z in T, Y.indicator (fun _ => (δ : ℝ≥0∞)) z ∂μH[1] = ⊤ := by
      rw [lintegral_indicator hYm, Measure.restrict_restrict hYm, inter_eq_right.2 hT, setLIntegral_const, hl, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hδ.ne')]
    rw [h1]; exact le_top
  refine (width_le_rhoArea (measurable_const.indicator hYm) hlow).trans ?_
  · refine le_trans (le_of_eq ?_) hδ'
    rw [rhoArea, ← setLIntegral_const, ← lintegral_indicator hYm]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ Y <;> simp [hz]

/-- **A simple path of finite length lands.** -/
theorem exists_landing (hγ : ContinuousOn γ (Ioo 0 1)) (hi : InjOn γ (Ioo 0 1)) (hl : μH[1] (γ '' Ioo 0 1) ≠ ⊤) : ∃ x, Tendsto γ (𝓝[>] 0) (𝓝 x) := by
  set A : ℕ → Set ℂ := fun n => γ '' Ioo 0 (1 / ((n : ℝ) + 2)) with hA
  have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ≤ 1 := fun n => by rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have hsub : ∀ n : ℕ, Ioo (0 : ℝ) (1 / ((n : ℝ) + 2)) ⊆ Ioo 0 1 := fun n => Ioo_subset_Ioo_right (hle n)
  have hanti : Antitone A := fun a b hab => image_mono (Ioo_subset_Ioo_right (one_div_le_one_div_of_le (by positivity) (by have : (a : ℝ) ≤ b := Nat.cast_le.2 hab; linarith)))
  have hsc : ∀ r : ℝ, IsSigmaCompact (Ioo (0 : ℝ) r) := fun r => by
    have : LocallyCompactSpace (Ioo (0 : ℝ) r) := isOpen_Ioo.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
  have hmeas : ∀ n, MeasurableSet (A n) := fun n => measurableSet_of_isSigmaCompact ((hsc _).image_of_continuousOn (hγ.mono (hsub n)))
  have hinter : ⋂ n, A n = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_iInter.1 hz 0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht.1
    obtain ⟨s, hs, e⟩ := mem_iInter.1 hz n
    have h1 := hi (hsub n hs) (hsub 0 ht) e
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by gcongr; norm_num
    rw [h1] at hs; linarith [hs.2]
  have hlim : Tendsto (fun n => μH[1] (A n)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := (μH[1] : Measure ℂ)) (fun n => (hmeas n).nullMeasurableSet) hanti ⟨0, ne_top_of_le_ne_top hl (measure_mono (image_mono (hsub 0)))⟩
    rwa [hinter, measure_empty] at this
  -- so the filter is Cauchy
  have hc : Cauchy (map γ (𝓝[>] 0)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
    refine ⟨A n, image_mem_map (Ioo_mem_nhdsGT (by positivity)), fun x hx y hy => ?_⟩
    have h1 := dist_le_of_mem_closure (isPreconnected_Ioo.image _ (hγ.mono (hsub n))) (subset_closure hx) (subset_closure hy)
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (h1.trans_lt hn)
  obtain ⟨x, hx⟩ := CompleteSpace.complete hc
  exact ⟨x, hx⟩

end

end MLC.Waves
