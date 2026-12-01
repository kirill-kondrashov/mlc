import Mlc.Research.Stacking
import Mlc.Research.RectangleModulus
import Mlc.Research.Wave.WD2Harmonic
/-!
# Leaves of the cluster D closed by repository theorems or by one line of arithmetic

Each statement below restates an existing theorem of the repository (or adds a one-line
arithmetic consequence), so that the leaves of the tree that rest on them point to a declaration
of this directory.

* `stackedAnnuli_iff_linearDichotomy` (D.1.4.1): in the round model Lemma D is equivalent to the
  stacked annuli (`Mlc/Research/Stacking.lean`).
* `rectangle_width_length` (D.3.2.2.5.2.4.1.2.1): width and length of a Euclidean rectangle.
* `overflow_comparison` (D.3.2.2.5.2.4.1.2.2): overflow and subfamily monotonicity.
* `round_annulus_lengths` (D.4.2.1): the radial segments and the circles of a round annulus.
* `parallel_law_le` (D.4.3.4): disjoint families add up inside any larger family.
* `pullback_law` (D.3.3.4.2.3.2.2): the covering law `W(Γ_X) ≤ d · W(Γ_Y)`.
* `exists_delta_mul_cDelta_gt` (D.3.3.6.1): `C_δ` stays above any bound after multiplication by a
  fixed positive loss constant.
-/

namespace MLC.Research.WD2

open MeasureTheory ENNReal MLC.Research

noncomputable section

/-- **Round model: the stacked annuli are exactly the linear dichotomy.** -/
theorem stackedAnnuli_iff_linearDichotomy (T : WidthTower) :
    T.LinearDichotomy ↔
      ∀ C : ℝ, 0 < C → ∃ c' : ℝ, 0 < c' ∧ ∃ A' : ℝ, 0 ≤ A' ∧
        T.toLevelTower.StackedAnnuli C c' A' :=
  T.linearDichotomy_iff_stacked

/-- **The Euclidean rectangle.** The horizontal segments of `(x₀, x₁] × (y₀, y₁]` have extremal
width `(y₁ - y₀)/(x₁ - x₀)` and extremal length `(x₁ - x₀)/(y₁ - y₀)`. -/
theorem rectangle_width_length {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    extWidth volume (horizFamily x₀ x₁ y₀ y₁) = ENNReal.ofReal ((y₁ - y₀) / (x₁ - x₀)) ∧
      extLength volume (horizFamily x₀ x₁ y₀ y₁) = ENNReal.ofReal ((x₁ - x₀) / (y₁ - y₀)) :=
  ⟨extWidth_horizFamily hx hy, extLength_horizFamily hx hy⟩

/-- **Overflow comparison.** If every curve of `Γ` contains a curve of `Γ'` then
`extLength Γ' ≤ extLength Γ`; a subfamily has the smaller width. -/
theorem overflow_comparison {α : Type*} [MeasurableSpace α] {m : Measure α}
    {Γ Γ' : Set (Measure α)} :
    ((∀ μ ∈ Γ, ∃ ν ∈ Γ', ν ≤ μ) → extLength m Γ' ≤ extLength m Γ) ∧
      (Γ ⊆ Γ' → extWidth m Γ ≤ extWidth m Γ') :=
  ⟨extLength_mono, extWidth_mono⟩

/-- **The round annulus.** The radial segments have extremal length `log(R/r)/(2π)`, the
separating circles `2π/log(R/r)`, and the length of the circles is the width of the segments. -/
theorem round_annulus_lengths {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    extLength volume (radialFamily r R) = ENNReal.ofReal (Real.log (R / r) / (2 * Real.pi)) ∧
      extLength volume (circleFamily r R) = ENNReal.ofReal (2 * Real.pi / Real.log (R / r)) ∧
      extLength volume (circleFamily r R) = extWidth volume (radialFamily r R) :=
  ⟨extLength_radialFamily hr hrR, extLength_circleFamily hr hrR,
    extLength_circleFamily_eq_extWidth_radialFamily hr hrR⟩

/-- **The parallel law inside a larger family.** If the families `Γ i` live in pairwise disjoint
measurable regions `Ω i` and all lie in `Γtot`, their widths add up to at most `W(Γtot)`. -/
theorem parallel_law_le {α ι : Type*} [MeasurableSpace α] {m : Measure α} (s : Finset ι)
    {Γ : ι → Set (Measure α)} {Ω : ι → Set α} {Γtot : Set (Measure α)}
    (hΩ : ∀ i ∈ s, MeasurableSet (Ω i)) (hdisj : (s : Set ι).PairwiseDisjoint Ω)
    (h : ∀ i ∈ s, ∀ μ ∈ Γ i, μ (Ω i)ᶜ = 0) (hsub : ∀ i ∈ s, Γ i ⊆ Γtot) :
    ∑ i ∈ s, extWidth m (Γ i) ≤ extWidth m Γtot :=
  (extWidth_parallel_finset s hΩ hdisj h).trans
    (extWidth_mono (Set.iUnion₂_subset fun i hi => hsub i hi))

/-- **The covering law.** If the curves of `Γ_X` are carried by `φ` to curves of `Γ_Y` and `φ` has
area multiplicity at most `d`, then `W(Γ_X) ≤ d · W(Γ_Y)`. -/
theorem pullback_law {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {mX : Measure α}
    {mY : Measure β} {ΓX : Set (Measure α)} {ΓY : Set (Measure β)} {φ : α → β} {J : α → ℝ≥0∞}
    {d : ℝ≥0∞} (hφ : Measurable φ) (hJ : Measurable J) (hd0 : d ≠ 0) (hdtop : d ≠ ⊤)
    (harea : (mX.withDensity fun x => J x ^ 2).map φ ≤ d • mY)
    (hcurve : ∀ μ ∈ ΓX, (μ.withDensity J).map φ ∈ ΓY) :
    extWidth mX ΓX ≤ d * extWidth mY ΓY :=
  extWidth_pullback_le hφ hJ hd0 hdtop harea hcurve

/-- **Absorption of a fixed loss constant.** For `c > 0` and any bound `Δ > 0` there is
`δ ∈ (0, 1)` with `Δ < c · C_δ`. -/
theorem exists_delta_mul_cDelta_gt {c Δ : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Δ < c * cDelta δ := by
  obtain ⟨δ, h0, h1, h⟩ := exists_delta_cDelta_gt (Δ := Δ / c) (div_pos hΔ hc)
  refine ⟨δ, h0, h1, ?_⟩
  rw [div_lt_iff₀ hc] at h
  calc Δ < cDelta δ * c := h
    _ = c * cDelta δ := mul_comm _ _

end

end MLC.Research.WD2
