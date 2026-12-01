import Mlc.Research.ExtremalLength
import Mlc.Research.Wave.WD2Harmonic
/-!
# The arithmetic of the satellite alternative for extremal widths

`WD2Harmonic.lean` proves the arithmetic of §4.3 for real numbers. This module connects it to the
extremal width of the repository (`Mlc/Research/ExtremalLength.lean`), where a family of curves is
a set of length measures and `extWidth m Γ` is the reciprocal of its extremal length.

* **`extWidth_le_ofReal_hsum`**: the Grötzsch inequality in the form of Dudko–Lyubich
  (arXiv:2309.02107, §4.2): a family that overflows two families in disjoint regions in series
  has width at most the harmonic sum of their widths.
* **`extWidth_ge_cDelta_of_series`**: the estimate (4.6) with the explicit constant
  `C_δ = (1 - δ)/δ`. A family of width at least `(1 - δ) K` that overflows in series a family of
  width at most `K` (the periodic lift of the rectangle) and a family `Γ₁` forces
  `W(Γ₁) ≥ C_δ K`.
* **`extWidth_vertical_ge`**: the vertical case of the Wave Lemma. If a family of width at least
  `K/3` is carried to a family of the range by a map of area multiplicity `2^n`, the range
  family has width at least `K/(3 · 2^n)`: the loss `2^{-n}/3`.

The three results are the abstract laws behind the estimates of the survey; that the families of
the dynamical plane (the rectangles `G`, `G'`, the waves, the vertical families of `U^n ∖ T`)
satisfy their hypotheses is the dynamical content and is not proved here.
-/

namespace MLC.Research.WD2

open MeasureTheory ENNReal MLC.Research

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- **The Grötzsch inequality for widths.** If every curve of `Γ` contains a curve of `Γ₁` and a
curve of `Γ₂`, these two living in disjoint measurable regions, and `Γ₁`, `Γ₂` have widths
`a`, `b > 0`, then `W(Γ) ≤ a ⊕ b`. -/
theorem extWidth_le_ofReal_hsum {m : Measure α} {Γ Γ₁ Γ₂ : Set (Measure α)} {Ω₁ Ω₂ : Set α}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    (h₁ : ∀ μ ∈ Γ₁, μ Ω₁ᶜ = 0) (h₂ : ∀ μ ∈ Γ₂, μ Ω₂ᶜ = 0)
    (h : ∀ μ ∈ Γ, ∃ μ₁ ∈ Γ₁, ∃ μ₂ ∈ Γ₂, μ₁ + μ₂ ≤ μ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hW₁ : extWidth m Γ₁ = ENNReal.ofReal a) (hW₂ : extWidth m Γ₂ = ENNReal.ofReal b) :
    extWidth m Γ ≤ ENNReal.ofReal (hsum a b) := by
  have hser := extLength_series (m := m) hΩ₁ hΩ₂ hdisj h₁ h₂ h
  have e₁ : extLength m Γ₁ = ENNReal.ofReal a⁻¹ := by
    have := congrArg (fun x => x⁻¹) hW₁
    simp only [extWidth, inv_inv] at this
    rw [this, ENNReal.ofReal_inv_of_pos ha]
  have e₂ : extLength m Γ₂ = ENNReal.ofReal b⁻¹ := by
    have := congrArg (fun x => x⁻¹) hW₂
    simp only [extWidth, inv_inv] at this
    rw [this, ENNReal.ofReal_inv_of_pos hb]
  rw [e₁, e₂, ← ENNReal.ofReal_add (inv_nonneg.2 ha.le) (inv_nonneg.2 hb.le)] at hser
  have hpos : 0 < hsum a b := hsum_pos ha hb
  have h3 : ENNReal.ofReal (hsum a b)⁻¹ ≤ extLength m Γ := by
    have : (hsum a b)⁻¹ = a⁻¹ + b⁻¹ := inv_hsum ha hb
    rw [this]
    exact hser
  unfold extWidth
  calc (extLength m Γ)⁻¹ ≤ (ENNReal.ofReal (hsum a b)⁻¹)⁻¹ := ENNReal.inv_le_inv.2 h3
    _ = ENNReal.ofReal (hsum a b) := by
        rw [← ENNReal.ofReal_inv_of_pos (inv_pos.2 hpos), inv_inv]

/-- **The estimate (4.6) with the constant `C_δ = (1 - δ)/δ`.** Let every curve of `Γ` contain a
curve of `Γ₁` and a curve of `Γ₂` in disjoint measurable regions, let `Γ` have width at least
`(1 - δ) K` (a `(1 - δ)` part of the rectangle overflows its lift) and `Γ₂` width at most `K`
(the lift `R^{(q)}` has the width of `R`). Then `W(Γ₁) ≥ ((1 - δ)/δ) K`. -/
theorem extWidth_ge_cDelta_of_series {m : Measure α} {Γ Γ₁ Γ₂ : Set (Measure α)}
    {Ω₁ Ω₂ : Set α} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    (h₁ : ∀ μ ∈ Γ₁, μ Ω₁ᶜ = 0) (h₂ : ∀ μ ∈ Γ₂, μ Ω₂ᶜ = 0)
    (h : ∀ μ ∈ Γ, ∃ μ₁ ∈ Γ₁, ∃ μ₂ ∈ Γ₂, μ₁ + μ₂ ≤ μ) {K δ : ℝ} (hK : 0 < K) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hΓ : ENNReal.ofReal ((1 - δ) * K) ≤ extWidth m Γ)
    (hΓ₂ : extWidth m Γ₂ ≤ ENNReal.ofReal K) :
    ENNReal.ofReal (cDelta δ * K) ≤ extWidth m Γ₁ := by
  have h1δ : 0 < 1 - δ := by linarith
  have hpos : 0 < (1 - δ) * K := by positivity
  -- the extremal length of `Γ` is at most `1 / ((1 - δ) K)`
  have hL : extLength m Γ ≤ ENNReal.ofReal ((1 - δ) * K)⁻¹ := by
    have := ENNReal.inv_le_inv.2 hΓ
    unfold extWidth at this
    rw [inv_inv] at this
    rwa [← ENNReal.ofReal_inv_of_pos hpos] at this
  have hfin : extLength m Γ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL
  -- the extremal length of `Γ₂` is at least `1 / K`
  have hL₂ : ENNReal.ofReal K⁻¹ ≤ extLength m Γ₂ := by
    have := ENNReal.inv_le_inv.2 hΓ₂
    unfold extWidth at this
    rw [inv_inv, ← ENNReal.ofReal_inv_of_pos hK] at this
    exact this
  have hlift : (1 - ENNReal.ofReal δ) * extLength m Γ ≤ extLength m Γ₂ := by
    have e : 1 - ENNReal.ofReal δ = ENNReal.ofReal (1 - δ) := by
      rw [ENNReal.ofReal_sub 1 hδ0.le, ENNReal.ofReal_one]
    rw [e]
    calc ENNReal.ofReal (1 - δ) * extLength m Γ
        ≤ ENNReal.ofReal (1 - δ) * ENNReal.ofReal ((1 - δ) * K)⁻¹ := by gcongr
      _ = ENNReal.ofReal ((1 - δ) * ((1 - δ) * K)⁻¹) := by
          rw [← ENNReal.ofReal_mul h1δ.le]
      _ = ENNReal.ofReal K⁻¹ := by
          congr 1
          field_simp
      _ ≤ extLength m Γ₂ := hL₂
  have hmain := extWidth_ge_of_series hΩ₁ hΩ₂ hdisj h₁ h₂ h (δ := ENNReal.ofReal δ)
    (by simpa using hδ0) (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ1.le)
    hfin hlift
  calc ENNReal.ofReal (cDelta δ * K) = (ENNReal.ofReal δ)⁻¹ * ENNReal.ofReal ((1 - δ) * K) := by
        rw [← ENNReal.ofReal_inv_of_pos hδ0, ← ENNReal.ofReal_mul (inv_nonneg.2 hδ0.le)]
        congr 1
        unfold cDelta
        field_simp
    _ ≤ (ENNReal.ofReal δ)⁻¹ * extWidth m Γ := by gcongr
    _ ≤ extWidth m Γ₁ := hmain

section Pullback

variable {β : Type*} [MeasurableSpace β]

/-- **The vertical case of the Wave Lemma.** If the curves of a family `ΓX` of width at least
`K / 3` are carried by `φ` to curves of `ΓY`, with area multiplicity at most `2^n` (a holomorphic
map of degree `2^n`), then `W(ΓY) ≥ (2^{-n}/3) K`. -/
theorem extWidth_vertical_ge {mX : Measure α} {mY : Measure β} {ΓX : Set (Measure α)}
    {ΓY : Set (Measure β)} {φ : α → β} {J : α → ℝ≥0∞} (hφ : Measurable φ) (hJ : Measurable J)
    (n : ℕ)
    (harea : (mX.withDensity fun x => J x ^ 2).map φ ≤ ((2 : ℝ≥0∞) ^ n) • mY)
    (hcurve : ∀ μ ∈ ΓX, (μ.withDensity J).map φ ∈ ΓY) {K : ℝ}
    (hX : ENNReal.ofReal (K / 3) ≤ extWidth mX ΓX) :
    ENNReal.ofReal (waveLoss n * K) ≤ extWidth mY ΓY := by
  have hd0 : ((2 : ℝ≥0∞) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdtop : ((2 : ℝ≥0∞) ^ n) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hpull := extWidth_pullback_le hφ hJ hd0 hdtop harea hcurve
  have e : ENNReal.ofReal (waveLoss n * K) = ((2 : ℝ≥0∞) ^ n)⁻¹ * ENNReal.ofReal (K / 3) := by
    unfold waveLoss
    have h2 : ((2 : ℝ≥0∞) ^ n) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [e]
  calc ((2 : ℝ≥0∞) ^ n)⁻¹ * ENNReal.ofReal (K / 3)
      ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ * (((2 : ℝ≥0∞) ^ n) * extWidth mY ΓY) := by
        gcongr
        exact hX.trans hpull
    _ = extWidth mY ΓY := by rw [← mul_assoc, ENNReal.inv_mul_cancel hd0 hdtop, one_mul]

end Pullback

end

end MLC.Research.WD2
