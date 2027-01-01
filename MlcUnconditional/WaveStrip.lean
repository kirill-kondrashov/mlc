import MlcUnconditional.ArcWidth

/-!
# Arcs above an interval, in a strip

The definitions and first properties for the Wave Lemma (`WaveLemma.lean`), stage 3 of `docs/plans/bounded_satellites.md`. Nothing of the external project is imported.

An *arc of height at most `κ` above the interval `(a, b)`* of the line (`IsAbove`) is a connected set in `0 < im z ≤ κ`, closed in the half plane, that separates the points near `(a, b)` from the points of height more than `κ`.

* `width_le_of_covers`: connected sets of height at most `κ` whose projection to the line covers an interval of length `ℓ` have width at most `κ / ℓ`; `width_above_le`: so the arcs above `(a, b)` have width at most `κ / (b - a)`.
* `IsAbove.exists_low`: a bounded arc above an interval comes arbitrarily near the line. `width_above_add`: the width does not change under translations.
* `germ M κ a b`: a connected set of points near `(a, b)` and off `M`.
-/

open Set Filter Topology MeasureTheory Complex Metric
open scoped ENNReal

namespace MLC.Waves

open MLC.Foundations

noncomputable section

/-- The upper half plane. -/
def upper : Set ℂ := {z | 0 < z.im}

lemma isOpen_upper : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

/-- The strip `0 < im z < h`. -/
def strip (h : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < h}

lemma isOpen_strip (h : ℝ) : IsOpen (strip h) := isOpen_upper.inter (isOpen_lt Complex.continuous_im continuous_const)

/-- `M` is an arc of height at most `κ` above the interval `(a, b)` of the line. -/
structure IsAbove (κ a b : ℝ) (M : Set ℂ) : Prop where
  sub : ∀ z ∈ M, 0 < z.im ∧ z.im ≤ κ
  closed : ∀ z ∈ closure M, 0 < z.im → z ∈ M
  conn : IsPreconnected M
  free : ∀ t ∈ Ioo a b, (t : ℂ) ∉ closure M
  sep : ∀ t ∈ Ioo a b, ∀ C : Set ℂ, C ⊆ upper → Disjoint C M → IsPreconnected C → (t : ℂ) ∈ closure C → ∀ z ∈ C, z.im ≤ κ

/-- The arcs above an interval. -/
def above (κ a b : ℝ) : Set (Set ℂ) := {M | IsAbove κ a b M}

/-- A set that is closed in the half plane is `σ`-compact. -/
lemma isSigmaCompact_of_closed {M : Set ℂ} (hM : M ⊆ upper) (h : ∀ z ∈ closure M, 0 < z.im → z ∈ M) : IsSigmaCompact M := by
  have he : M = ⋃ n : ℕ, closure M ∩ {z | ((n : ℝ) + 1)⁻¹ ≤ z.im} := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < z.im from hM hz)
      exact ⟨n, subset_closure hz, by rw [← one_div]; exact hn.le⟩
    · rintro ⟨n, hz, hn⟩
      exact h z hz (lt_of_lt_of_le (by positivity) hn)
  rw [he]
  exact isSigmaCompact_iUnion _ fun n => (isClosed_closure.inter (isClosed_le continuous_const Complex.continuous_im)) |> fun hc => isSigmaCompact_univ.of_isClosed_subset hc (subset_univ _)

/-- **Sets that cover an interval of length `ℓ`** under the projection to the line, with height at most `κ`, have width at most `κ / ℓ`. -/
theorem width_le_of_covers {𝒯 : Set (Set ℂ)} {κ a b : ℝ} (hab : a < b) (h1 : ∀ M ∈ 𝒯, ∀ z ∈ M, 0 < z.im ∧ z.im ≤ κ) (h2 : ∀ M ∈ 𝒯, Ioo a b ⊆ Complex.re '' M) :
    width 𝒯 ≤ ENNReal.ofReal (κ / (b - a)) := by
  have hl : 0 < b - a := sub_pos.2 hab
  have hR : MeasurableSet (Qc.closedRect a b 0 κ) := (Qc.isClosed_closedRect a b 0 κ).measurableSet
  have h := width_le_of_metric (Qc.measurable_closedRectMetric a b 0 κ) (s := (ENNReal.ofReal (b - a))⁻¹) (𝒯 := 𝒯) fun M hM hA => by
    have hlen : ENNReal.ofReal (b - a) ≤ ∫⁻ z in M, Qc.closedRectMetric a b 0 κ z ∂μH[1] := by
      calc ENNReal.ofReal (b - a) = μH[1] (Ioo a b) := by rw [hausdorffMeasure_real, Real.volume_Ioo]
        _ ≤ μH[1] (Complex.re '' (Qc.closedRect a b 0 κ ∩ M)) := measure_mono fun t ht => by
            obtain ⟨z, hz, rfl⟩ := h2 M hM ht
            exact ⟨z, ⟨⟨Ioo_subset_Icc_self ht, (h1 M hM z hz).1.le, (h1 M hM z hz).2⟩, hz⟩, rfl⟩
        _ ≤ μH[1] (Qc.closedRect a b 0 κ ∩ M) := by simpa using Qc.lipschitzWith_re.hausdorffMeasure_image_le (zero_le_one' ℝ) (Qc.closedRect a b 0 κ ∩ M)
        _ = _ := by rw [Qc.closedRectMetric, lintegral_indicator_one hR, Measure.restrict_apply hR]
    calc (1 : ℝ≥0∞) = (ENNReal.ofReal (b - a))⁻¹ * ENNReal.ofReal (b - a) := (ENNReal.inv_mul_cancel (by simpa using hab) ENNReal.ofReal_ne_top).symm
      _ ≤ _ := by gcongr
  refine h.trans (le_of_eq ?_)
  have hne : ENNReal.ofReal (b - a) ≠ 0 := by simpa using hab
  rw [Qc.rhoArea_closedRectMetric, sub_zero, ENNReal.ofReal_div_of_pos hl, div_eq_mul_inv]
  set H := ENNReal.ofReal (b - a)
  calc H⁻¹ ^ 2 * (H * ENNReal.ofReal κ) = ENNReal.ofReal κ * H⁻¹ * (H⁻¹ * H) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, mul_one]

/-! ### The points near an interval -/

/-- The points above `(a, b)` whose height is less than the distance of their foot to `M`, and at most `κ`. -/
def germ (M : Set ℂ) (κ a b : ℝ) : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + ((p.2 * min κ (infDist (p.1 : ℂ) M) : ℝ) : ℂ) * I) '' (Ioo a b ×ˢ Ioo 0 1)

section Germ

variable {M : Set ℂ} {κ a b : ℝ}

lemma isPreconnected_germ : IsPreconnected (germ M κ a b) := by
  refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  have : Continuous fun p : ℝ × ℝ => infDist (p.1 : ℂ) M := (continuous_infDist_pt M).comp (Complex.continuous_ofReal.comp continuous_fst)
  fun_prop

lemma infDist_pos_of_free (hne : M.Nonempty) (hfree : ∀ t ∈ Ioo a b, (t : ℂ) ∉ closure M) {t : ℝ} (ht : t ∈ Ioo a b) : 0 < infDist (t : ℂ) M :=
  (infDist_pos_iff_notMem_closure hne).1 (hfree t ht)

lemma mem_germ_iff (hκ : 0 < κ) (hne : M.Nonempty) (hfree : ∀ t ∈ Ioo a b, (t : ℂ) ∉ closure M) {z : ℂ} :
    z ∈ germ M κ a b ↔ z.re ∈ Ioo a b ∧ 0 < z.im ∧ z.im < min κ (infDist (z.re : ℂ) M) := by
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    have hp := lt_min hκ (infDist_pos_of_free hne hfree ht)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨ht, mul_pos hs.1 hp, by nlinarith [hs.2]⟩
  · rintro ⟨h1, h2, h3⟩
    have hp := h2.trans h3
    refine ⟨(z.re, z.im / min κ (infDist (z.re : ℂ) M)), ⟨h1, div_pos h2 hp, (div_lt_one hp).2 h3⟩, ?_⟩
    simp only [div_mul_cancel₀ _ hp.ne', re_add_im]

/-- The germ is off `M`. -/
lemma disjoint_germ (hκ : 0 < κ) (hne : M.Nonempty) (hfree : ∀ t ∈ Ioo a b, (t : ℂ) ∉ closure M) : Disjoint (germ M κ a b) M := by
  refine disjoint_left.2 fun z hz hzM => ?_
  obtain ⟨-, h2, h3⟩ := (mem_germ_iff hκ hne hfree).1 hz
  have h4 : infDist (z.re : ℂ) M ≤ dist (z.re : ℂ) z := infDist_le_dist_of_mem hzM
  have h5 : dist (z.re : ℂ) z = z.im := by
    rw [dist_eq_norm, show (z.re : ℂ) - z = ((-z.im : ℝ) : ℂ) * I by apply Complex.ext <;> simp, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos h2]
  linarith [h3.trans_le (min_le_right _ _)]

/-- A point of the interval is in the closure of the germ. -/
lemma mem_closure_germ (hκ : 0 < κ) (hne : M.Nonempty) (hfree : ∀ t ∈ Ioo a b, (t : ℂ) ∉ closure M) {t : ℝ} (ht : t ∈ Ioo a b) : (t : ℂ) ∈ closure (germ M κ a b) := by
  have hp := lt_min hκ (infDist_pos_of_free hne hfree ht)
  have hc : Tendsto (fun s : ℝ => (t : ℂ) + (s : ℂ) * I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
    have : Continuous fun s : ℝ => (t : ℂ) + (s : ℂ) * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsGT hp] with s hs
  refine (mem_germ_iff hκ hne hfree).2 ?_
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
  exact ⟨ht, hs⟩

/-- A set of the half plane that accumulates at a point of the interval meets the germ. -/
lemma inter_germ_nonempty (hκ : 0 < κ) (hne : M.Nonempty) (hfree : ∀ t ∈ Ioo a b, (t : ℂ) ∉ closure M) {t : ℝ} (ht : t ∈ Ioo a b) {C : Set ℂ} (hC : C ⊆ upper) (htC : (t : ℂ) ∈ closure C) :
    (C ∩ germ M κ a b).Nonempty := by
  have hp := lt_min hκ (infDist_pos_of_free hne hfree ht)
  have hO : IsOpen {z : ℂ | z.re ∈ Ioo a b ∧ z.im < min κ (infDist (z.re : ℂ) M)} := by
    refine (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im ?_)
    exact continuous_const.min ((continuous_infDist_pt M).comp (Complex.continuous_ofReal.comp Complex.continuous_re))
  obtain ⟨z, hz, hzC⟩ := mem_closure_iff.1 htC _ hO ⟨by simpa using ht, by simpa only [ofReal_im, ofReal_re] using hp⟩
  exact ⟨z, hzC, (mem_germ_iff hκ hne hfree).2 ⟨hz.1, hC hzC, hz.2⟩⟩

/-- The germ is in the half plane, at height less than `κ`. -/
lemma germ_im (hκ : 0 < κ) (hne : M.Nonempty) (hfree : ∀ t ∈ Ioo a b, (t : ℂ) ∉ closure M) {z : ℂ} (hz : z ∈ germ M κ a b) : 0 < z.im ∧ z.im < κ :=
  ((mem_germ_iff hκ hne hfree).1 hz).2.imp_right fun h => h.trans_le (min_le_left _ _)

end Germ

/-! ### The first properties of the arcs above an interval -/

section Above

variable {M : Set ℂ} {κ a b : ℝ}

/-- An arc above `(a, b)` covers it under the projection to the line. -/
lemma IsAbove.covers (h : IsAbove κ a b M) : Ioo a b ⊆ Complex.re '' M := by
  intro t ht
  by_contra hno
  set C : Set ℂ := (fun s : ℝ => (t : ℂ) + (s : ℂ) * I) '' Ioi 0 with hC
  have hcont : Continuous fun s : ℝ => (t : ℂ) + (s : ℂ) * I := by fun_prop
  have h1 : C ⊆ upper := by rintro _ ⟨s, hs, rfl⟩; simpa [upper] using hs
  have h2 : Disjoint C M := disjoint_left.2 (by rintro _ ⟨s, hs, rfl⟩ hM; exact hno ⟨_, hM, by simp⟩)
  have h3 : (t : ℂ) ∈ closure C := by
    have : Tendsto (fun s : ℝ => (t : ℂ) + (s : ℂ) * I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto this (by filter_upwards [self_mem_nhdsWithin] with s hs using ⟨s, hs, rfl⟩)
  have h4 := h.sep t ht C h1 h2 (isPreconnected_Ioi.image _ hcont.continuousOn) h3 _ ⟨|κ| + 1, by simp only [mem_Ioi]; positivity, rfl⟩
  simp at h4
  linarith [le_abs_self κ]

lemma IsAbove.nonempty (h : IsAbove κ a b M) (hab : a < b) : M.Nonempty := by
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hab
  obtain ⟨z, hz, -⟩ := h.covers ht
  exact ⟨z, hz⟩

/-- The width of the arcs above an interval is finite. -/
theorem width_above_le (κ : ℝ) {a b : ℝ} (hab : a < b) : width (above κ a b) ≤ ENNReal.ofReal (κ / (b - a)) :=
  width_le_of_covers hab (fun _ hM => hM.sub) fun _ hM => hM.covers

/-- A bounded arc above an interval comes arbitrarily near the line. -/
lemma IsAbove.exists_low (h : IsAbove κ a b M) (hab : a < b) {R : ℝ} (hR : ∀ z ∈ M, |z.re| ≤ R) {ε : ℝ} (hε : 0 < ε) : ∃ z ∈ M, z.im < ε := by
  by_contra hno
  push Not at hno
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hab
  -- the thin strip along the line, and a half plane far to the right
  set C : Set ℂ := {z | 0 < z.im ∧ z.im < ε} ∪ {z | R < z.re ∧ 0 < z.im} with hC
  have hc1 : Convex ℝ {z : ℂ | 0 < z.im ∧ z.im < ε} := (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt ε)
  have hc2 : Convex ℝ {z : ℂ | R < z.re ∧ 0 < z.im} := (convex_halfSpace_re_gt R).inter (convex_halfSpace_im_gt 0)
  have h1 : IsPreconnected C := hc1.isPreconnected.union ⟨R + 1, ε / 2⟩ ⟨half_pos hε, half_lt_self hε⟩ ⟨lt_add_one R, half_pos hε⟩ hc2.isPreconnected
  have h2 : C ⊆ upper := by rintro z (hz | hz); exacts [hz.1, hz.2]
  have h3 : Disjoint C M := disjoint_left.2 (by
    rintro z (hz | hz) hM
    · exact absurd (hno z hM) (not_le.2 hz.2)
    · exact absurd ((le_abs_self _).trans (hR z hM)) (not_le.2 hz.1))
  have h4 : (t : ℂ) ∈ closure C := by
    have hcont : Continuous fun s : ℝ => (t : ℂ) + (s : ℂ) * I := by fun_prop
    have : Tendsto (fun s : ℝ => (t : ℂ) + (s : ℂ) * I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto this (by filter_upwards [Ioo_mem_nhdsGT hε] with s hs using .inl (by simpa using hs))
  have h5 := h.sep t ht C h2 h3 h1 h4 ⟨R + 1, |κ| + 1⟩ (.inr ⟨by simp, by simp; positivity⟩)
  simp at h5
  linarith [le_abs_self κ]

/-- The arcs above a translated interval have the same width. -/
lemma width_above_add (κ a b s : ℝ) : width (above κ (a + s) (b + s)) = width (above κ a b) := by
  have key : ∀ (a b s : ℝ) (M : Set ℂ), IsAbove κ a b M → IsAbove κ (a + s) (b + s) ((fun z => z + (s : ℂ)) '' M) := by
    intro a b s M h
    set e : ℂ ≃ₜ ℂ := Homeomorph.addRight (s : ℂ) with he
    have hcl : closure ((fun z => z + (s : ℂ)) '' M) = (fun z => z + (s : ℂ)) '' closure M := (e.image_closure M).symm
    refine ⟨?_, ?_, h.conn.image _ (by fun_prop), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      simpa using h.sub z hz
    · intro z hz hz0
      rw [hcl] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨w, h.closed w hw (by simpa using hz0), rfl⟩
    · intro t ht ht'
      rw [hcl] at ht'
      obtain ⟨w, hw, hwt⟩ := ht'
      have : w = ((t - s : ℝ) : ℂ) := by push_cast; rw [← hwt]; ring
      exact h.free (t - s) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (this ▸ hw)
    · intro t ht C hC hCM hCc htC z hz
      have h1 := h.sep (t - s) ⟨by linarith [ht.1], by linarith [ht.2]⟩ ((fun z => z - (s : ℂ)) '' C) (by rintro _ ⟨w, hw, rfl⟩; simpa [upper] using hC hw)
        (disjoint_left.2 (by rintro _ ⟨w, hw, rfl⟩ hM; exact disjoint_left.1 hCM hw ⟨_, hM, by ring⟩)) (hCc.image _ (by fun_prop))
        (by
          have := image_closure_subset_closure_image (s := C) (f := fun z => z - (s : ℂ)) (by fun_prop) ⟨_, htC, rfl⟩
          push_cast
          exact this) _ ⟨z, hz, rfl⟩
      simpa using h1
  have hle : ∀ a b s : ℝ, width (above κ (a + s) (b + s)) ≤ width (above κ a b) := fun a b s => by
    have h := width_eq_of_conformal (𝒯 := above κ a b) isOpen_univ (f := fun z => z + (s : ℂ)) (by fun_prop) (add_left_injective _).injOn fun _ _ => subset_univ _
    rw [← h]
    refine width_mono fun M hM => ⟨(fun z => z + ((-s : ℝ) : ℂ)) '' M, ?_, ?_⟩
    · have := key _ _ (-s) M hM
      simpa [above] using this
    · simp only [← image_comp]
      refine (image_congr fun z _ => ?_).trans (image_id M)
      simp
  refine le_antisymm (hle a b s) ?_
  have := hle (a + s) (b + s) (-s)
  simpa using this

end Above

end

end MLC.Waves
