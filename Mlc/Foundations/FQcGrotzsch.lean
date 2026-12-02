import Mlc.Foundations.FQcRect
import Mlc.Foundations.FQcDef
/-!
# Grötzsch's extremal problem for rectangles: the lower bound

A `K`-quasiconformal map carries the family `Δ(E, F; G)` of the simple curves in `G` that join `E`
to `F` onto the family `Δ(f E, f F; f G)` (`modulus_joinFamily_image_le`), so the moduli of the two
families differ by at most the factor `K` in both directions (`modulus_joinFamily_twoSided`).

**Grötzsch's theorem for rectangles** (`grotzsch_rect`; Ahlfors, *Lectures on quasiconformal
mappings*, ch. I, §A; Lehto–Virtanen, ch. I, §3): if a `K`-quasiconformal map takes the closed
rectangle `R = [x₀, x₁] × [y₀, y₁]` onto `R' = [x₀', x₁'] × [y₀', y₁']`, the left side to the left
side and the right side to the right side, then the moduli `m = (y₁ - y₀)/(x₁ - x₀)` and
`m' = (y₁' - y₀')/(x₁' - x₀')` satisfy `max (m'/m) (m/m') ≤ K`. The affine stretch attains the bound
(`FQcStretch.lean`).
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology NNReal MLC.Research

noncomputable section

namespace IsQCOn

variable {U V : Set ℂ} {f g : ℂ → ℂ} {K : ℝ≥0}

lemma image_inv_of_image (h : IsQCOn U V f g K) {S S' : Set ℂ} (hS : S ⊆ U) (hfS : f '' S = S') :
    g '' S' = S := by
  rw [← hfS, image_image]
  exact (EqOn.image_eq (f₂ := _root_.id) fun z hz => h.left_inv z (hS hz)).trans (image_id _)

/-- **A quasiconformal map carries joining families to joining families**: if `f` maps `G ⊆ U`,
`E` and `F` onto `G'`, `E'` and `F'`, then `M(Δ(E', F'; G')) ≤ K · M(Δ(E, F; G))`. -/
theorem modulus_joinFamily_image_le (h : IsQCOn U V f g K) {G E F G' E' F' : Set ℂ}
    (hG : G ⊆ U) (hEU : E ⊆ U) (hFU : F ⊆ U) (hfG : f '' G = G') (hfE : f '' E = E')
    (hfF : f '' F = F') :
    modulus (joinFamily G' E' F') ≤ K * modulus (joinFamily G E F) := by
  have hG'V : G' ⊆ V := hfG ▸ (image_mono hG).trans (mapsTo_iff_image_subset.1 h.mapsTo)
  have hgG' : g '' G' = G := h.image_inv_of_image hG hfG
  refine le_trans ?_ (h.modulus_image_le _ fun γ hγ => hγ.2.1.trans hG)
  refine modulus_le_of_eqOn fun γ' hγ' => ⟨f ∘ (g ∘ γ'), ⟨g ∘ γ', ?_, rfl⟩, fun t ht => ?_⟩
  · obtain ⟨⟨hc, hinj⟩, hT, ⟨w, hw, hwE⟩, ⟨w', hw', hwF⟩⟩ := hγ'
    have hTV : ∀ t ∈ Icc (0 : ℝ) 1, γ' t ∈ V := fun t ht => hG'V (hT ⟨t, ht, rfl⟩)
    refine ⟨⟨h.continuousOn_inv.comp hc hTV, fun s hs t ht hst => hinj hs ht ?_⟩, ?_, ?_, ?_⟩
    · have := congrArg f hst
      simp only [Function.comp_apply] at this
      rwa [h.right_inv _ (hTV s (Ico_subset_Icc_self hs)),
        h.right_inv _ (hTV t (Ico_subset_Icc_self ht))] at this
    · rw [trace_comp, ← hgG']
      exact image_mono hT
    · rw [← hfE] at hwE
      obtain ⟨z, hz, rfl⟩ := hwE
      refine ⟨z, ?_, hz⟩
      rw [trace_comp]
      exact ⟨f z, hw, h.left_inv z (hEU hz)⟩
    · rw [← hfF] at hwF
      obtain ⟨z, hz, rfl⟩ := hwF
      refine ⟨z, ?_, hz⟩
      rw [trace_comp]
      exact ⟨f z, hw', h.left_inv z (hFU hz)⟩
  · simp only [Function.comp_apply]
    exact (h.right_inv _ (hG'V (hγ'.2.1 ⟨t, ht, rfl⟩))).symm

/-- **Two-sided distortion of joining families**: under the same hypotheses,
`M(Δ(E, F; G)) ≤ K · M(Δ(E', F'; G'))` as well. -/
theorem modulus_joinFamily_le_image (h : IsQCOn U V f g K) {G E F G' E' F' : Set ℂ}
    (hG : G ⊆ U) (hEU : E ⊆ U) (hFU : F ⊆ U) (hfG : f '' G = G') (hfE : f '' E = E')
    (hfF : f '' F = F') :
    modulus (joinFamily G E F) ≤ K * modulus (joinFamily G' E' F') := by
  have hV : ∀ {S S' : Set ℂ}, S ⊆ U → f '' S = S' → S' ⊆ V := fun hS hfS =>
    hfS ▸ (image_mono hS).trans (mapsTo_iff_image_subset.1 h.mapsTo)
  exact h.symm.modulus_joinFamily_image_le (hV hG hfG) (hV hEU hfE) (hV hFU hfF)
    (h.image_inv_of_image hG hfG) (h.image_inv_of_image hEU hfE) (h.image_inv_of_image hFU hfF)

end IsQCOn

lemma leftSide_subset (x₀ x₁ y₀ y₁ : ℝ) : leftSide x₀ x₁ y₀ y₁ ⊆ closedRect x₀ x₁ y₀ y₁ :=
  fun _ hz => hz.1

lemma rightSide_subset (x₀ x₁ y₀ y₁ : ℝ) : rightSide x₀ x₁ y₀ y₁ ⊆ closedRect x₀ x₁ y₀ y₁ :=
  fun _ hz => hz.1

lemma ofReal_le_coe_mul_ofReal_iff {a b : ℝ} (hb : 0 ≤ b) (K : ℝ≥0) :
    ENNReal.ofReal a ≤ (K : ℝ≥0∞) * ENNReal.ofReal b ↔ a ≤ K * b := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg hb)]

/-- **Grötzsch's theorem for rectangles.** A `K`-quasiconformal map that takes the closed rectangle
`R = [x₀, x₁] × [y₀, y₁]` onto `R' = [x₀', x₁'] × [y₀', y₁']`, the left side onto the left side
and the right side onto the right side, satisfies `m' ≤ K m` and `m ≤ K m'` for the moduli
`m = (y₁ - y₀)/(x₁ - x₀)` and `m' = (y₁' - y₀')/(x₁' - x₀')`. -/
theorem grotzsch_rect {U V : Set ℂ} {f g : ℂ → ℂ} {K : ℝ≥0} (h : IsQCOn U V f g K)
    {x₀ x₁ y₀ y₁ x₀' x₁' y₀' y₁' : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) (hx' : x₀' < x₁')
    (hy' : y₀' < y₁') (hR : closedRect x₀ x₁ y₀ y₁ ⊆ U)
    (hfR : f '' closedRect x₀ x₁ y₀ y₁ = closedRect x₀' x₁' y₀' y₁')
    (hfl : f '' leftSide x₀ x₁ y₀ y₁ = leftSide x₀' x₁' y₀' y₁')
    (hfr : f '' rightSide x₀ x₁ y₀ y₁ = rightSide x₀' x₁' y₀' y₁') :
    (y₁' - y₀') / (x₁' - x₀') ≤ K * ((y₁ - y₀) / (x₁ - x₀)) ∧
      (y₁ - y₀) / (x₁ - x₀) ≤ K * ((y₁' - y₀') / (x₁' - x₀')) := by
  have hm : 0 ≤ (y₁ - y₀) / (x₁ - x₀) := div_nonneg (sub_pos.2 hy).le (sub_pos.2 hx).le
  have hm' : 0 ≤ (y₁' - y₀') / (x₁' - x₀') := div_nonneg (sub_pos.2 hy').le (sub_pos.2 hx').le
  have hl := (leftSide_subset x₀ x₁ y₀ y₁).trans hR
  have hr := (rightSide_subset x₀ x₁ y₀ y₁).trans hR
  have h1 := h.modulus_joinFamily_image_le hR hl hr hfR hfl hfr
  have h2 := h.modulus_joinFamily_le_image hR hl hr hfR hfl hfr
  change modulus (rectFamily _ _ _ _) ≤ _ * modulus (rectFamily _ _ _ _) at h1 h2
  rw [modulus_rectFamily hx hy, modulus_rectFamily hx' hy'] at h1 h2
  exact ⟨(ofReal_le_coe_mul_ofReal_iff hm K).1 h1, (ofReal_le_coe_mul_ofReal_iff hm' K).1 h2⟩

/-- **Grötzsch's inequality, ratio form**: under the hypotheses of `grotzsch_rect`,
`max (m'/m) (m/m') ≤ K`. -/
theorem grotzsch_rect_max {U V : Set ℂ} {f g : ℂ → ℂ} {K : ℝ≥0} (h : IsQCOn U V f g K)
    {x₀ x₁ y₀ y₁ x₀' x₁' y₀' y₁' : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) (hx' : x₀' < x₁')
    (hy' : y₀' < y₁') (hR : closedRect x₀ x₁ y₀ y₁ ⊆ U)
    (hfR : f '' closedRect x₀ x₁ y₀ y₁ = closedRect x₀' x₁' y₀' y₁')
    (hfl : f '' leftSide x₀ x₁ y₀ y₁ = leftSide x₀' x₁' y₀' y₁')
    (hfr : f '' rightSide x₀ x₁ y₀ y₁ = rightSide x₀' x₁' y₀' y₁') :
    max (((y₁' - y₀') / (x₁' - x₀')) / ((y₁ - y₀) / (x₁ - x₀)))
      (((y₁ - y₀) / (x₁ - x₀)) / ((y₁' - y₀') / (x₁' - x₀'))) ≤ K := by
  obtain ⟨h1, h2⟩ := grotzsch_rect h hx hy hx' hy' hR hfR hfl hfr
  have hm : 0 < (y₁ - y₀) / (x₁ - x₀) := div_pos (sub_pos.2 hy) (sub_pos.2 hx)
  have hm' : 0 < (y₁' - y₀') / (x₁' - x₀') := div_pos (sub_pos.2 hy') (sub_pos.2 hx')
  exact max_le ((div_le_iff₀ hm).2 h1) ((div_le_iff₀ hm').2 h2)

end

end MLC.Foundations.Qc
