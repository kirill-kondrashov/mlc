import Mlc.Foundations.FHypSchwarzPick
/-!
# The holomorphic automorphisms of the unit disc

A **holomorphic automorphism** of `𝔻 = ball (0 : ℂ) 1` is a holomorphic bijection of `𝔻` onto
itself whose inverse is holomorphic (`IsDiscAut`, a biholomorphism; that the inverse of a
holomorphic bijection is automatically holomorphic is a separate theorem, not proved here). We
prove the classical description (Rudin, *Real and complex analysis*, Theorem 12.6):

* `isDiscAut_mobius`, `isDiscAut_rotation`, `IsDiscAut.comp`: the Möbius maps `mobius a`, the
  rotations, and their compositions are automorphisms;
* **`isDiscAut_iff`**: `f` is an automorphism if and only if `f z = c * mobius a z` on `𝔻` for some
  `|c| = 1` and `|a| < 1` (via the Schwarz lemma and its rigidity, applied to `f ∘ φ_{-a}` and to
  its inverse);
* `IsDiscAut.hypDist_eq`, `IsDiscAut.pseudoDist_eq`: automorphisms are isometries of the
  hyperbolic and pseudo-hyperbolic distances;
* `exists_isDiscAut_map`: the automorphism group acts transitively.
-/

namespace MLC.Foundations.Hyp

open Complex Metric Set Real

noncomputable section

/-- A **holomorphic automorphism** of the unit disc: a holomorphic self-map of `𝔻` with a
holomorphic two-sided inverse `𝔻 → 𝔻`. -/
structure IsDiscAut (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  mapsTo : MapsTo f (ball 0 1) (ball 0 1)
  exists_inv : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ MapsTo g (ball 0 1) (ball 0 1) ∧
    LeftInvOn g f (ball 0 1) ∧ RightInvOn g f (ball 0 1)

namespace IsDiscAut

variable {f g : ℂ → ℂ}

theorem bijOn (hf : IsDiscAut f) : BijOn f (ball 0 1) (ball 0 1) := by
  obtain ⟨g, -, hgm, hl, hr⟩ := hf.exists_inv
  exact (InvOn.bijOn ⟨hl, hr⟩ hf.mapsTo hgm)

theorem comp (hf : IsDiscAut f) (hg : IsDiscAut g) : IsDiscAut (f ∘ g) := by
  obtain ⟨f', hf'd, hf'm, hfl, hfr⟩ := hf.exists_inv
  obtain ⟨g', hg'd, hg'm, hgl, hgr⟩ := hg.exists_inv
  refine ⟨hf.differentiableOn.comp hg.differentiableOn hg.mapsTo, hf.mapsTo.comp hg.mapsTo,
    g' ∘ f', hg'd.comp hf'd hf'm, hg'm.comp hf'm, fun z hz => ?_, fun z hz => ?_⟩
  · simp only [Function.comp, hfl (hg.mapsTo hz), hgl hz]
  · simp only [Function.comp, hgr (hf'm hz), hfr hz]

/-- The inverse of an automorphism is an automorphism. -/
theorem exists_inv_isDiscAut (hf : IsDiscAut f) :
    ∃ g, IsDiscAut g ∧ LeftInvOn g f (ball 0 1) ∧ RightInvOn g f (ball 0 1) := by
  obtain ⟨g, hgd, hgm, hl, hr⟩ := hf.exists_inv
  exact ⟨g, ⟨hgd, hgm, f, hf.differentiableOn, hf.mapsTo, hr, hl⟩, hl, hr⟩

/-- **Automorphisms preserve the pseudo-hyperbolic distance** (Schwarz–Pick in both directions). -/
theorem pseudoDist_eq (hf : IsDiscAut f) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    pseudoDist (f z) (f w) = pseudoDist z w := by
  obtain ⟨g, hgd, hgm, hl, -⟩ := hf.exists_inv
  have hfz := mem_ball_zero_iff.1 (hf.mapsTo (mem_ball_zero_iff.2 hz))
  have hfw := mem_ball_zero_iff.1 (hf.mapsTo (mem_ball_zero_iff.2 hw))
  refine le_antisymm (pseudoDist_le_of_mapsTo hf.differentiableOn hf.mapsTo hz hw) ?_
  have := pseudoDist_le_of_mapsTo hgd hgm hfz hfw
  rwa [hl (mem_ball_zero_iff.2 hz), hl (mem_ball_zero_iff.2 hw)] at this

/-- **Automorphisms are isometries of the hyperbolic distance.** -/
theorem hypDist_eq (hf : IsDiscAut f) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    hypDist (f z) (f w) = hypDist z w := by
  rw [hypDist, hypDist, hf.pseudoDist_eq hz hw]

end IsDiscAut

/-- The Möbius map `mobius a` is an automorphism of the disc, with inverse `mobius (-a)`. -/
theorem isDiscAut_mobius {a : ℂ} (ha : ‖a‖ < 1) : IsDiscAut (mobius a) := by
  have ha' : ‖-a‖ < 1 := by simpa using ha
  exact ⟨differentiableOn_mobius ha, mapsTo_mobius ha, mobius (-a), differentiableOn_mobius ha',
    mapsTo_mobius ha', fun z hz => mobius_neg_mobius ha (mem_ball_zero_iff.1 hz),
    fun z hz => mobius_mobius_neg ha (mem_ball_zero_iff.1 hz)⟩

/-- A rotation `z ↦ c z`, `|c| = 1`, is an automorphism of the disc. -/
theorem isDiscAut_rotation {c : ℂ} (hc : ‖c‖ = 1) : IsDiscAut (fun z => c * z) := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  have hmaps : ∀ {d : ℂ}, ‖d‖ = 1 → MapsTo (fun z => d * z) (ball 0 1) (ball 0 1) :=
    fun hd z hz => by simpa [norm_mul, hd] using hz
  have hci : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc, inv_one]
  exact ⟨(differentiable_id.const_mul c).differentiableOn, hmaps hc, fun z => c⁻¹ * z,
    (differentiable_id.const_mul _).differentiableOn, hmaps hci,
    fun z _ => by simp [← mul_assoc, inv_mul_cancel₀ hc0],
    fun z _ => by simp [← mul_assoc, mul_inv_cancel₀ hc0]⟩

/-- An automorphism of the disc is determined by its values on the disc. -/
theorem IsDiscAut.congr {f g : ℂ → ℂ} (hf : IsDiscAut f) (h : EqOn f g (ball 0 1)) :
    IsDiscAut g := by
  obtain ⟨f', hf'd, hf'm, hl, hr⟩ := hf.exists_inv
  refine ⟨hf.differentiableOn.congr (fun z hz => (h hz).symm), fun z hz => h hz ▸ hf.mapsTo hz,
    f', hf'd, hf'm, fun z hz => ?_, fun z hz => ?_⟩
  · rw [← h hz, hl hz]
  · rw [← h (hf'm hz), hr hz]

/-- **The automorphisms of the disc** (Rudin, Theorem 12.6): every holomorphic automorphism is
`z ↦ c * mobius a z` with `|c| = 1`, `|a| < 1`, and conversely. -/
theorem isDiscAut_iff {f : ℂ → ℂ} :
    IsDiscAut f ↔ ∃ c a : ℂ, ‖c‖ = 1 ∧ ‖a‖ < 1 ∧ ∀ z, ‖z‖ < 1 → f z = c * mobius a z := by
  constructor
  · intro hf
    obtain ⟨g, hgd, hgm, hl, hr⟩ := hf.exists_inv
    set a := g 0 with ha_def
    have ha : ‖a‖ < 1 := mem_ball_zero_iff.1 (hgm (mem_ball_self one_pos))
    have hna : ‖-a‖ < 1 := by simpa using ha
    have hfa : f a = 0 := hr (mem_ball_self one_pos)
    -- `h = f ∘ φ_{-a}` fixes `0`, and so does its inverse `k = φ_a ∘ g`
    set h := f ∘ mobius (-a) with hh
    have hhd : DifferentiableOn ℂ h (ball 0 1) :=
      hf.differentiableOn.comp (differentiableOn_mobius hna) (mapsTo_mobius hna)
    have hhm : MapsTo h (ball 0 1) (ball 0 1) := hf.mapsTo.comp (mapsTo_mobius hna)
    have hh0 : h 0 = 0 := by simp [hh, hfa]
    set k := mobius a ∘ g with hk
    have hkd : DifferentiableOn ℂ k (ball 0 1) := (differentiableOn_mobius ha).comp hgd hgm
    have hkm : MapsTo k (ball 0 1) (ball 0 1) := (mapsTo_mobius ha).comp hgm
    have hk0 : k 0 = 0 := by simp [hk, ← ha_def]
    have hkh : ∀ u, ‖u‖ < 1 → k (h u) = u := fun u hu => by
      simp only [hk, hh, Function.comp]
      rw [hl (mobius_mem_ball hna (mem_ball_zero_iff.2 hu)), mobius_mobius_neg ha hu]
    set u : ℂ := 1 / 2
    have hu : ‖u‖ < 1 := by norm_num [u]
    have hu0 : u ≠ 0 := by norm_num [u]
    have hhu : ‖h u‖ < 1 := mem_ball_zero_iff.1 (hhm (mem_ball_zero_iff.2 hu))
    have h1 : ‖h u‖ ≤ ‖u‖ := Complex.norm_le_norm_of_mapsTo_ball hhd
      (fun x hx => ball_subset_closedBall (hhm hx)) hh0 hu
    have h2 : ‖k (h u)‖ ≤ ‖h u‖ := Complex.norm_le_norm_of_mapsTo_ball hkd
      (fun x hx => ball_subset_closedBall (hkm hx)) hk0 hhu
    rw [hkh u hu] at h2
    obtain ⟨c, hc, hrot⟩ := eq_rotation_of_norm_eq hhd hhm hh0 hu hu0 (le_antisymm h1 h2)
    refine ⟨c, a, hc, ha, fun z hz => ?_⟩
    rw [← hrot _ (norm_mobius_lt_one ha hz)]
    simp only [hh, Function.comp, mobius_neg_mobius ha hz]
  · rintro ⟨c, a, hc, ha, h⟩
    exact ((isDiscAut_rotation hc).comp (isDiscAut_mobius ha)).congr
      (fun z hz => (h z (mem_ball_zero_iff.1 hz)).symm)

/-- **Transitivity**: for `z, w ∈ 𝔻` the automorphism `φ_{-w} ∘ φ_z` sends `z` to `w`. -/
theorem exists_isDiscAut_map {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ∃ f, IsDiscAut f ∧ f z = w :=
  ⟨mobius (-w) ∘ mobius z, (isDiscAut_mobius (by simpa using hw)).comp (isDiscAut_mobius hz),
    by simp⟩

/-- The automorphisms fixing `0` are the rotations. -/
theorem isDiscAut_fix_zero_iff {f : ℂ → ℂ} :
    IsDiscAut f ∧ f 0 = 0 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z, ‖z‖ < 1 → f z = c * z := by
  constructor
  · rintro ⟨hf, h0⟩
    obtain ⟨c, a, hc, ha, h⟩ := isDiscAut_iff.1 hf
    have h00 := h 0 (by simp)
    rw [h0, mobius_zero_right, mul_neg, eq_comm, neg_eq_zero, mul_eq_zero] at h00
    have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
    have ha0 : a = 0 := h00.resolve_left hc0
    exact ⟨c, hc, fun z hz => by rw [h z hz, ha0, mobius_zero_left]⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨(isDiscAut_rotation hc).congr (fun z hz => (h z (mem_ball_zero_iff.1 hz)).symm),
      by simpa using h 0 (by simp)⟩

end

end MLC.Foundations.Hyp
