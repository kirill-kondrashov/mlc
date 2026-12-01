import Mlc.Foundations.FQcCurve
/-!
# Quasiconformal maps: the geometric definition

A homeomorphism `f : U → V` between open sets of the plane, with inverse `g`, is
**`K`-quasiconformal** (`IsQCOn U V f g K`) when it distorts the modulus of every family of curves
by at most `K` in both directions:

  `M(f Γ) ≤ K · M(Γ)` for every family `Γ` of curves in `U`, and
  `M(g Δ) ≤ K · M(Δ)` for every family `Δ` of curves in `V`.

This is the geometric definition of Väisälä (*Lectures on n-dimensional quasiconformal mappings*,
Def. 13.1, with `K_I(f) ≤ K` and `K_O(f) ≤ K`) and of Ahlfors (*Lectures on quasiconformal
mappings*, ch. I, §D) for the modulus of `FQcCurve.lean`; `IsQCOn.modulus_le_mul_modulus_image`
and `IsQCOn.of_twoSided` prove that the second condition is the left half
`M(Γ) / K ≤ M(f Γ)` of Väisälä's two-sided form `M(Γ)/K ≤ M(fΓ) ≤ K M(Γ)`. In the plane the two
halves are equivalent (`K_I = K_O`, through the analytic theory); that equivalence is not proved
here, so the definition keeps both halves.

Proved here: the identity is `1`-quasiconformal (`IsQCOn.id`, non-vacuity), the inverse of a
`K`-quasiconformal map is `K`-quasiconformal (`IsQCOn.symm`), compositions multiply the constants
(`IsQCOn.comp`), restrictions to open subsets are quasiconformal (`IsQCOn.restrict`), and a map is
`K`-quasiconformal for every `K' ≥ K` (`IsQCOn.mono`).

The values of curves outside `[0, 1]` do not matter (`modulus_le_of_eqOn`).
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology NNReal MLC.Research

noncomputable section

/-- The image `f Γ = {f ∘ γ : γ ∈ Γ}` of a family of curves. -/
def imageFamily (f : ℂ → ℂ) (Γ : Set (ℝ → ℂ)) : Set (ℝ → ℂ) := (fun γ => f ∘ γ) '' Γ

/-- A family of curves in `U`: every trace lies in `U`. -/
def FamilyIn (Γ : Set (ℝ → ℂ)) (U : Set ℂ) : Prop := ∀ γ ∈ Γ, trace γ ⊆ U

lemma trace_comp (f : ℂ → ℂ) (γ : ℝ → ℂ) : trace (f ∘ γ) = f '' trace γ := by
  rw [trace, trace, image_comp]

lemma FamilyIn.image {Γ : Set (ℝ → ℂ)} {U V : Set ℂ} (h : FamilyIn Γ U) {f : ℂ → ℂ}
    (hf : MapsTo f U V) : FamilyIn (imageFamily f Γ) V := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [trace_comp]
  exact (image_mono (h γ hγ)).trans (mapsTo_iff_image_subset.1 hf)

lemma FamilyIn.mono {Γ : Set (ℝ → ℂ)} {U U' : Set ℂ} (h : FamilyIn Γ U) (hU : U ⊆ U') :
    FamilyIn Γ U' := fun γ hγ => (h γ hγ).trans hU

lemma imageFamily_comp (f f' : ℂ → ℂ) (Γ : Set (ℝ → ℂ)) :
    imageFamily (f' ∘ f) Γ = imageFamily f' (imageFamily f Γ) := by
  rw [imageFamily, imageFamily, imageFamily, image_image]
  rfl

lemma imageFamily_id (Γ : Set (ℝ → ℂ)) : imageFamily id Γ = Γ := by
  simp [imageFamily]

lemma IsSimpleCurve.congr {γ γ' : ℝ → ℂ} (h : IsSimpleCurve γ) (he : EqOn γ γ' (Icc 0 1)) :
    IsSimpleCurve γ' :=
  ⟨h.1.congr fun t ht => (he ht).symm, h.2.congr (he.mono Ico_subset_Icc_self)⟩

lemma trace_congr {γ γ' : ℝ → ℂ} (he : EqOn γ γ' (Icc 0 1)) : trace γ = trace γ' :=
  he.image_eq

/-- The modulus only sees the curves on `[0, 1]`. -/
theorem modulus_le_of_eqOn {Γ Γ' : Set (ℝ → ℂ)}
    (h : ∀ γ ∈ Γ, ∃ γ' ∈ Γ', EqOn γ γ' (Icc 0 1)) : modulus Γ ≤ modulus Γ' := by
  refine extWidth_mono ?_
  rintro _ ⟨γ, ⟨hγ, hr⟩, rfl⟩
  obtain ⟨γ', hγ', he⟩ := h γ hγ
  refine ⟨γ', ⟨hγ', hr.1.congr he, ?_⟩, ?_⟩
  · rw [← trace_congr he]; exact hr.2
  · rw [curveMeasure, curveMeasure, trace_congr he]

/-- The curves of `g (f Γ)` agree with those of `Γ` on `[0, 1]` when `g ∘ f = id` on `U`. -/
lemma imageFamily_imageFamily_le {Γ : Set (ℝ → ℂ)} {U : Set ℂ} (hΓ : FamilyIn Γ U)
    {f g : ℂ → ℂ} (hgf : ∀ z ∈ U, g (f z) = z) :
    modulus Γ ≤ modulus (imageFamily g (imageFamily f Γ)) := by
  refine modulus_le_of_eqOn fun γ hγ => ⟨g ∘ (f ∘ γ), ⟨f ∘ γ, ⟨γ, hγ, rfl⟩, rfl⟩, fun t ht => ?_⟩
  simp only [Function.comp_apply]
  exact (hgf _ (hΓ γ hγ ⟨t, ht, rfl⟩)).symm

/-- **`K`-quasiconformal maps** (geometric definition, two-sided form): `f : U → V` is a
homeomorphism with inverse `g`, and both `f` and `g` increase the modulus of the curve families of
their domains by at most the factor `K`. -/
structure IsQCOn (U V : Set ℂ) (f g : ℂ → ℂ) (K : ℝ≥0) : Prop where
  isOpen_source : IsOpen U
  isOpen_target : IsOpen V
  mapsTo : MapsTo f U V
  mapsTo_inv : MapsTo g V U
  left_inv : ∀ z ∈ U, g (f z) = z
  right_inv : ∀ w ∈ V, f (g w) = w
  continuousOn : ContinuousOn f U
  continuousOn_inv : ContinuousOn g V
  modulus_image_le : ∀ Γ, FamilyIn Γ U → modulus (imageFamily f Γ) ≤ K * modulus Γ
  modulus_image_inv_le : ∀ Δ, FamilyIn Δ V → modulus (imageFamily g Δ) ≤ K * modulus Δ

namespace IsQCOn

variable {U V W : Set ℂ} {f g f' g' : ℂ → ℂ} {K K' : ℝ≥0}

/-- **Non-vacuity**: the identity of an open set is `1`-quasiconformal. -/
theorem id (hU : IsOpen U) : IsQCOn U U id id 1 where
  isOpen_source := hU
  isOpen_target := hU
  mapsTo := mapsTo_id U
  mapsTo_inv := mapsTo_id U
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  continuousOn := continuousOn_id
  continuousOn_inv := continuousOn_id
  modulus_image_le Γ _ := by simp [imageFamily_id]
  modulus_image_inv_le Γ _ := by simp [imageFamily_id]

/-- **The inverse of a `K`-quasiconformal map is `K`-quasiconformal.** -/
theorem symm (h : IsQCOn U V f g K) : IsQCOn V U g f K where
  isOpen_source := h.isOpen_target
  isOpen_target := h.isOpen_source
  mapsTo := h.mapsTo_inv
  mapsTo_inv := h.mapsTo
  left_inv := h.right_inv
  right_inv := h.left_inv
  continuousOn := h.continuousOn_inv
  continuousOn_inv := h.continuousOn
  modulus_image_le := h.modulus_image_inv_le
  modulus_image_inv_le := h.modulus_image_le

/-- A `K`-quasiconformal map is `K'`-quasiconformal for `K ≤ K'`. -/
theorem mono (h : IsQCOn U V f g K) (hK : K ≤ K') : IsQCOn U V f g K' where
  __ := h
  modulus_image_le Γ hΓ := (h.modulus_image_le Γ hΓ).trans (by gcongr)
  modulus_image_inv_le Δ hΔ := (h.modulus_image_inv_le Δ hΔ).trans (by gcongr)

/-- **The left half of the two-sided inequality**: `M(Γ) ≤ K · M(f Γ)`. -/
theorem modulus_le_mul_modulus_image (h : IsQCOn U V f g K) {Γ : Set (ℝ → ℂ)}
    (hΓ : FamilyIn Γ U) : modulus Γ ≤ K * modulus (imageFamily f Γ) :=
  (imageFamily_imageFamily_le hΓ h.left_inv).trans
    (h.modulus_image_inv_le _ (hΓ.image h.mapsTo))

/-- **Väisälä's two-sided form defines the same maps**: a homeomorphism `f : U → V` with inverse
`g` such that `M(Γ) ≤ K M(f Γ)` and `M(f Γ) ≤ K M(Γ)` for every family `Γ` in `U` is
`K`-quasiconformal. -/
theorem of_twoSided (hU : IsOpen U) (hV : IsOpen V) (hf : MapsTo f U V) (hg : MapsTo g V U)
    (hgf : ∀ z ∈ U, g (f z) = z) (hfg : ∀ w ∈ V, f (g w) = w) (hfc : ContinuousOn f U)
    (hgc : ContinuousOn g V)
    (hup : ∀ Γ, FamilyIn Γ U → modulus (imageFamily f Γ) ≤ K * modulus Γ)
    (hlow : ∀ Γ, FamilyIn Γ U → modulus Γ ≤ K * modulus (imageFamily f Γ)) :
    IsQCOn U V f g K where
  isOpen_source := hU
  isOpen_target := hV
  mapsTo := hf
  mapsTo_inv := hg
  left_inv := hgf
  right_inv := hfg
  continuousOn := hfc
  continuousOn_inv := hgc
  modulus_image_le := hup
  modulus_image_inv_le Δ hΔ := by
    have hΔ' : FamilyIn (imageFamily g Δ) U := hΔ.image hg
    calc modulus (imageFamily g Δ) ≤ K * modulus (imageFamily f (imageFamily g Δ)) := hlow _ hΔ'
      _ ≤ K * modulus Δ := by
          gcongr
          refine modulus_le_of_eqOn ?_
          rintro _ ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩
          exact ⟨δ, hδ, fun t ht => hfg _ (hΔ δ hδ ⟨t, ht, rfl⟩)⟩

/-- **Composition**: the composition of a `K₁`- and a `K₂`-quasiconformal map is
`K₂ K₁`-quasiconformal. -/
theorem comp {K₁ K₂ : ℝ≥0} (h₁ : IsQCOn U V f g K₁) (h₂ : IsQCOn V W f' g' K₂) :
    IsQCOn U W (f' ∘ f) (g ∘ g') (K₂ * K₁) where
  isOpen_source := h₁.isOpen_source
  isOpen_target := h₂.isOpen_target
  mapsTo := h₂.mapsTo.comp h₁.mapsTo
  mapsTo_inv := h₁.mapsTo_inv.comp h₂.mapsTo_inv
  left_inv z hz := by
    simp only [Function.comp_apply]
    rw [h₂.left_inv _ (h₁.mapsTo hz), h₁.left_inv z hz]
  right_inv w hw := by
    simp only [Function.comp_apply]
    rw [h₁.right_inv _ (h₂.mapsTo_inv hw), h₂.right_inv w hw]
  continuousOn := h₂.continuousOn.comp h₁.continuousOn h₁.mapsTo
  continuousOn_inv := h₁.continuousOn_inv.comp h₂.continuousOn_inv h₂.mapsTo_inv
  modulus_image_le Γ hΓ := by
    rw [imageFamily_comp]
    calc modulus (imageFamily f' (imageFamily f Γ)) ≤ K₂ * modulus (imageFamily f Γ) :=
          h₂.modulus_image_le _ (hΓ.image h₁.mapsTo)
      _ ≤ K₂ * (K₁ * modulus Γ) := by gcongr; exact h₁.modulus_image_le Γ hΓ
      _ = ((K₂ * K₁ : ℝ≥0) : ℝ≥0∞) * modulus Γ := by rw [ENNReal.coe_mul, mul_assoc]
  modulus_image_inv_le Δ hΔ := by
    rw [imageFamily_comp]
    calc modulus (imageFamily g (imageFamily g' Δ)) ≤ K₁ * modulus (imageFamily g' Δ) :=
          h₁.modulus_image_inv_le _ (hΔ.image h₂.mapsTo_inv)
      _ ≤ K₁ * (K₂ * modulus Δ) := by gcongr; exact h₂.modulus_image_inv_le Δ hΔ
      _ = ((K₂ * K₁ : ℝ≥0) : ℝ≥0∞) * modulus Δ := by
          rw [ENNReal.coe_mul, ← mul_assoc, mul_comm (K₁ : ℝ≥0∞)]

lemma image_eq (h : IsQCOn U V f g K) {U' : Set ℂ} (hU' : U' ⊆ U) :
    f '' U' = V ∩ g ⁻¹' U' := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨h.mapsTo (hU' hz), by rw [mem_preimage, h.left_inv z (hU' hz)]; exact hz⟩
  · rintro ⟨hw, hw'⟩
    exact ⟨g w, hw', h.right_inv w hw⟩

/-- **Restriction**: the restriction of a `K`-quasiconformal map to an open subset is
`K`-quasiconformal onto its image. -/
theorem restrict (h : IsQCOn U V f g K) {U' : Set ℂ} (hU' : IsOpen U') (hsub : U' ⊆ U) :
    IsQCOn U' (f '' U') f g K where
  isOpen_source := hU'
  isOpen_target := by
    rw [h.image_eq hsub]
    exact h.continuousOn_inv.isOpen_inter_preimage h.isOpen_target hU'
  mapsTo := mapsTo_image f U'
  mapsTo_inv := by
    rintro _ ⟨z, hz, rfl⟩
    rw [h.left_inv z (hsub hz)]
    exact hz
  left_inv z hz := h.left_inv z (hsub hz)
  right_inv w hw := by
    obtain ⟨z, hz, rfl⟩ := hw
    rw [h.left_inv z (hsub hz)]
  continuousOn := h.continuousOn.mono hsub
  continuousOn_inv := h.continuousOn_inv.mono (by
    rintro _ ⟨z, hz, rfl⟩
    exact h.mapsTo (hsub hz))
  modulus_image_le Γ hΓ := h.modulus_image_le Γ (hΓ.mono hsub)
  modulus_image_inv_le Δ hΔ := h.modulus_image_inv_le Δ (hΔ.mono (by
    rintro _ ⟨z, hz, rfl⟩
    exact h.mapsTo (hsub hz)))

end IsQCOn

end

end MLC.Foundations.Qc
