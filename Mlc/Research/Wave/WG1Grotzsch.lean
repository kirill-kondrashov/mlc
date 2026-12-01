import Mlc.Research.ExtremalLength

/-!
# The Grötzsch arithmetic of estimate (4.6), with the exact constant

Dudko's survey (arXiv:2512.24171, §4.3) and Dudko–Lyubich (arXiv:2309.02107, proof of the
non-spiraling case of the pull-off for periodic rectangles, display `eq:Grotzsch:ineq`) obtain the
estimate `W(G ∖ G′) ≥ C_δ W(G)` from the chain
`(1 - δ) W(R) ≤ W(𝒢^q) ≤ W(R^{(q)}) ⊕ W(𝒢_a) = W(R) ⊕ W(𝒢_a)`,
where `x ⊕ y = (x⁻¹ + y⁻¹)⁻¹` is the harmonic sum (the series law of extremal length), `R` is the
almost periodic rectangle, `𝒢^q ⊂ R` its `(1 - δ)`-part that overflows the lift `R^{(q)}`, and
`𝒢_a` the family of purple sub-curves that precede the lift.

This module proves, for real widths and for the extremal widths of `Mlc/Research/ExtremalLength.lean`:

* `grotzsch46`, `grotzsch46_iff`: `(1 - δ) W ≤ W ⊕ y` holds exactly when `y ≥ C_δ W`, where
  `C_δ = (1 - δ) / δ`. The constant is sharp for the series law: `hsum_cDelta` shows equality.
* `exists_delta_for_constant`, `tendsto_cDelta`: `C_δ → ∞` as `δ → 0`, and for every prescribed
  constant (for instance the base `Δ` of a Teichmüller contraction) there is an explicit `δ`.
* `width_purple_ge`: the same estimate for the extremal widths of families of curves, from the
  series law `extLength_series`; the hypothesis `W(R^{(q)}) = W(R)` is the statement that the lift
  is a conformal copy of `R`, and the hypothesis on `𝒢^q` is the `(1 - δ)`-overflow.
* `iterate_jump`: `n` consecutive jumps by `C_δ` multiply the width by `C_δ^n`, the form in which
  the conclusion of the proof of Dudko–Lyubich (Theorem 7.1) is used.

Not proved: that the families of the dynamical rectangles satisfy the hypotheses. The topological
overflow (every curve of `𝒢^q` splits into a purple piece followed by a curve of the lift, in disjoint
regions) is the dynamical content of the pull-off for periodic rectangles. The existing
`extWidth_ge_of_series` (`ExtremalLength.lean`) states the estimate relative to the width of the
overflowing part `𝒢^q`, with the constant `δ⁻¹`; the relation of the two forms is the factor
`1 - δ` that `width_purple_ge` makes explicit.
-/

namespace MLC.Research.WG1

open MeasureTheory ENNReal Filter Topology

noncomputable section

/-- The harmonic sum `x ⊕ y = x y / (x + y) = (x⁻¹ + y⁻¹)⁻¹` of two positive widths: the width of a
series (Grötzsch) combination is at most the harmonic sum of the widths of its pieces. -/
def hsum (x y : ℝ) : ℝ := x * y / (x + y)

theorem hsum_comm (x y : ℝ) : hsum x y = hsum y x := by
  unfold hsum
  rw [mul_comm, add_comm]

theorem hsum_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < hsum x y := by
  unfold hsum
  positivity

theorem hsum_le_left {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : hsum x y ≤ x := by
  unfold hsum
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg x]

theorem hsum_le_right {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : hsum x y ≤ y := by
  rw [hsum_comm]
  exact hsum_le_left hy hx

/-- The harmonic sum of a width with itself is half of it: `x ⊕ x = x / 2`. -/
theorem hsum_self {x : ℝ} (hx : 0 < x) : hsum x x = x / 2 := by
  unfold hsum
  field_simp
  ring

/-- **The contradiction `1 ≤ 1 ⊕ 1 = 1/2` of the Calibration Lemma.** Two disjoint families of
width at least `K` in series cannot carry a family of width at least `K`: the harmonic sum of two
widths at most `K` is at most `K / 2`. -/
theorem not_le_hsum_self {K : ℝ} (hK : 0 < K) : ¬ K ≤ hsum K K := by
  rw [hsum_self hK]
  intro h
  linarith

/-- The harmonic sum is monotone in the second argument. -/
theorem hsum_mono_right {x y y' : ℝ} (hx : 0 < x) (hy : 0 < y) (hyy' : y ≤ y') :
    hsum x y ≤ hsum x y' := by
  have hy' : 0 < y' := lt_of_lt_of_le hy hyy'
  unfold hsum
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hx hx, mul_nonneg hx.le (sub_nonneg.2 hyy')]

/-- **The Calibration contradiction with a loss.** A rectangle of width `W` that overflows its two
conformal pullbacks, each of width `W`, up to a loss `ε W` with `ε < 1/2`, is impossible:
`(1 - ε) W ≤ W ⊕ W = W / 2` fails. This is the display
`χ K − O(χ^{0.9} K) ≤ W(P₋) ⊕ W(P₊) = 0.5 χ K` of the proof of the Calibration Lemma. -/
theorem not_overflow_of_small_loss {W ε : ℝ} (hW : 0 < W) (hε : ε < 1 / 2) :
    ¬ (1 - ε) * W ≤ hsum W W := by
  rw [hsum_self hW]
  intro h
  nlinarith

/-- The constant `C_δ = (1 - δ)/δ` of estimate (4.6): `C_δ = δ⁻¹ - 1`. -/
def cDelta (δ : ℝ) : ℝ := (1 - δ) / δ

theorem cDelta_eq_inv_sub_one {δ : ℝ} (hδ : δ ≠ 0) : cDelta δ = δ⁻¹ - 1 := by
  unfold cDelta
  field_simp

theorem cDelta_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < cDelta δ := by
  unfold cDelta
  exact div_pos (by linarith) hδ0

/-- `C_δ` is decreasing in `δ`: a smaller loss `δ` forces a wider purple family. -/
theorem cDelta_anti {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') : cDelta δ' ≤ cDelta δ := by
  have hδ' : 0 < δ' := lt_of_lt_of_le hδ hδδ'
  rw [cDelta_eq_inv_sub_one hδ.ne', cDelta_eq_inv_sub_one hδ'.ne']
  have : δ'⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hδδ'
  linarith

/-- **Estimate (4.6), real form.** If the `(1 - δ)`-part of a rectangle of width `W`, which
overflows a conformal lift of the rectangle, has width at most the harmonic sum `W ⊕ y` of the
width `W` of the lift and the width `y` of the purple family, then `y ≥ C_δ W`. -/
theorem grotzsch46 {δ W y : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) (hW : 0 < W) (hy : 0 < y)
    (h : (1 - δ) * W ≤ hsum W y) : cDelta δ * W ≤ y := by
  unfold hsum at h
  rw [le_div_iff₀ (by positivity)] at h
  have h2 : (1 - δ) * (W + y) ≤ y := by
    have h3 : W * ((1 - δ) * (W + y)) ≤ W * y := by nlinarith
    exact le_of_mul_le_mul_left h3 hW
  unfold cDelta
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ0]
  nlinarith

/-- The harmonic sum of the width `W` and the width `C_δ W` is `(1 - δ) W`: the constant of
estimate (4.6) is sharp for the series law. -/
theorem hsum_cDelta {δ W : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hW : 0 < W) :
    hsum W (cDelta δ * W) = (1 - δ) * W := by
  have hc : 0 < cDelta δ := cDelta_pos hδ0 hδ1
  unfold hsum cDelta
  have h1 : W + (1 - δ) / δ * W = W / δ := by
    field_simp
    ring
  rw [h1]
  field_simp

/-- **Estimate (4.6) is an equivalence.** `(1 - δ) W ≤ W ⊕ y` if and only if `y ≥ C_δ W`. -/
theorem grotzsch46_iff {δ W y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hW : 0 < W) (hy : 0 < y) :
    (1 - δ) * W ≤ hsum W y ↔ cDelta δ * W ≤ y := by
  refine ⟨grotzsch46 hδ0 hδ1 hW hy, fun h => ?_⟩
  have hc : 0 < cDelta δ * W := mul_pos (cDelta_pos hδ0 hδ1) hW
  calc (1 - δ) * W = hsum W (cDelta δ * W) := (hsum_cDelta hδ0 hδ1 hW).symm
    _ ≤ hsum W y := hsum_mono_right hW hc h

/-- **The loss `δ` is chosen from the target constant.** For every constant `Δ` (for instance the
base of the Teichmüller contraction, increased by one) there is `δ ∈ (0, 1)` with `C_δ ≥ Δ`. -/
theorem exists_delta_for_constant (Δ : ℝ) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Δ ≤ cDelta δ := by
  refine ⟨1 / (|Δ| + 2), by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith [abs_nonneg Δ]
  · have h : cDelta (1 / (|Δ| + 2)) = |Δ| + 1 := by
      unfold cDelta
      field_simp
      ring
    rw [h]
    linarith [le_abs_self Δ]

/-- `C_δ → ∞` as `δ → 0⁺`. -/
theorem tendsto_cDelta : Tendsto cDelta (𝓝[>] (0 : ℝ)) atTop := by
  have h1 : Tendsto (fun δ : ℝ => δ⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun δ : ℝ => δ⁻¹ - 1) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_atTop_add_const_right _ _ h1
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (cDelta_eq_inv_sub_one (ne_of_gt hδ)).symm

/-- **Consecutive jumps multiply.** If the width jumps by the factor `C ≥ 0` at each of the first
`j` steps, then `W_j ≥ C^j W_0`. -/
theorem iterate_jump {C : ℝ} (hC : 0 ≤ C) (w : ℕ → ℝ) (h : ∀ i, C * w i ≤ w (i + 1))
    (j : ℕ) : C ^ j * w 0 ≤ w j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc C ^ (j + 1) * w 0 = C * (C ^ j * w 0) := by ring
      _ ≤ C * w j := mul_le_mul_of_nonneg_left ih hC
      _ ≤ w (j + 1) := h j

/-- **Estimate (4.6) in real widths, assembled.** The equivalence `(1 - δ) W ≤ W ⊕ y ↔ C_δ W ≤ y`, the
choice of `δ` from a prescribed constant, and `C_δ → ∞` as `δ → 0⁺`. -/
theorem grotzsch_package :
    (∀ {δ W y : ℝ}, 0 < δ → δ < 1 → 0 < W → 0 < y →
        ((1 - δ) * W ≤ hsum W y ↔ cDelta δ * W ≤ y)) ∧
      (∀ Δ : ℝ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Δ ≤ cDelta δ) ∧
      Tendsto cDelta (𝓝[>] (0 : ℝ)) atTop :=
  ⟨fun hδ0 hδ1 hW hy => grotzsch46_iff hδ0 hδ1 hW hy, exists_delta_for_constant, tendsto_cDelta⟩

section Widths

variable {α : Type*} [MeasurableSpace α]

/-- **Estimate (4.6) for extremal widths.** Let `ΓR` be the family of the rectangle `R`, `ΓG ⊂ R`
the `(1 - δ)`-part that overflows the lift, `Γ₂` the family of the lift `R^{(q)}` (a conformal copy of
`R`: `W(Γ₂) = W(ΓR)`), and `Γ₁` the family of the purple pieces that precede the lift, in regions
disjoint from that of the lift. If every curve of `ΓG` contains a purple piece and a curve of the lift
(`hser`) and `W(ΓG) ≥ (1 - δ) W(ΓR)` (`hpart`), then `W(Γ₁) ≥ C_δ W(ΓR)` with `C_δ = (1 - δ)/δ`. -/
theorem width_purple_ge {m : Measure α} {ΓR ΓG Γ₁ Γ₂ : Set (Measure α)} {Ω₁ Ω₂ : Set α} {δ : ℝ}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    (h₁ : ∀ μ ∈ Γ₁, μ Ω₁ᶜ = 0) (h₂ : ∀ μ ∈ Γ₂, μ Ω₂ᶜ = 0)
    (hser : ∀ μ ∈ ΓG, ∃ μ₁ ∈ Γ₁, ∃ μ₂ ∈ Γ₂, μ₁ + μ₂ ≤ μ)
    (hlift : extWidth m Γ₂ = extWidth m ΓR)
    (hpart : ENNReal.ofReal (1 - δ) * extWidth m ΓR ≤ extWidth m ΓG)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR0 : extWidth m ΓR ≠ 0) (hRtop : extWidth m ΓR ≠ ⊤) :
    ENNReal.ofReal (cDelta δ) * extWidth m ΓR ≤ extWidth m Γ₁ := by
  set a := extLength m ΓR with ha
  have haR : extWidth m ΓR = a⁻¹ := rfl
  have ha0 : a ≠ 0 := by
    intro h0
    apply hRtop
    rw [haR, h0, ENNReal.inv_zero]
  have hatop : a ≠ ⊤ := by
    intro ht
    apply hR0
    rw [haR, ht, ENNReal.inv_top]
  have hL₂ : extLength m Γ₂ = a := by
    have h := hlift
    unfold extWidth at h
    exact inv_inj.1 h
  -- the `(1 - δ)`-part has a finite extremal length
  have hGtop : extLength m ΓG ≠ ⊤ := by
    intro ht
    have h0 : extWidth m ΓG = 0 := by
      unfold extWidth
      rw [ht, ENNReal.inv_top]
    rw [h0, nonpos_iff_eq_zero] at hpart
    rcases mul_eq_zero.1 hpart with h | h
    · simp at h
      linarith
    · exact hR0 h
  have hδ' : ENNReal.ofReal δ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hδ1.le
  have h1δ : (1 : ℝ≥0∞) - ENNReal.ofReal δ = ENNReal.ofReal (1 - δ) := by
    rw [ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one]
  have hlift' : (1 - ENNReal.ofReal δ) * extLength m ΓG ≤ extLength m Γ₂ := by
    rw [hL₂, h1δ]
    have hGne : extLength m ΓG ≠ 0 := by
      intro h0
      have : extWidth m ΓG = ⊤ := by
        unfold extWidth
        rw [h0, ENNReal.inv_zero]
      have hser' := extLength_series (m := m) hΩ₁ hΩ₂ hdisj h₁ h₂ hser
      rw [h0, nonpos_iff_eq_zero, hL₂] at hser'
      simp at hser'
      exact ha0 hser'.2
    have hpart' : ENNReal.ofReal (1 - δ) * a⁻¹ ≤ (extLength m ΓG)⁻¹ := hpart
    have key : ENNReal.ofReal (1 - δ) * a⁻¹ * (a * extLength m ΓG) ≤
        (extLength m ΓG)⁻¹ * (a * extLength m ΓG) := by gcongr
    have e1 : ENNReal.ofReal (1 - δ) * a⁻¹ * (a * extLength m ΓG) =
        ENNReal.ofReal (1 - δ) * extLength m ΓG := by
      calc ENNReal.ofReal (1 - δ) * a⁻¹ * (a * extLength m ΓG)
          = ENNReal.ofReal (1 - δ) * (a⁻¹ * a) * extLength m ΓG := by ring
        _ = ENNReal.ofReal (1 - δ) * extLength m ΓG := by
          rw [ENNReal.inv_mul_cancel ha0 hatop, mul_one]
    have e2 : (extLength m ΓG)⁻¹ * (a * extLength m ΓG) = a := by
      calc (extLength m ΓG)⁻¹ * (a * extLength m ΓG)
          = ((extLength m ΓG)⁻¹ * extLength m ΓG) * a := by ring
        _ = a := by rw [ENNReal.inv_mul_cancel hGne hGtop, one_mul]
    rw [e1, e2] at key
    exact key
  have hmain := extWidth_ge_of_series (m := m) hΩ₁ hΩ₂ hdisj h₁ h₂ hser
    (δ := ENNReal.ofReal δ) (by simpa using hδ0) hδ' hGtop hlift'
  calc ENNReal.ofReal (cDelta δ) * extWidth m ΓR
      = (ENNReal.ofReal δ)⁻¹ * (ENNReal.ofReal (1 - δ) * extWidth m ΓR) := by
        unfold cDelta
        rw [ENNReal.ofReal_div_of_pos hδ0, div_eq_mul_inv]
        ring
    _ ≤ (ENNReal.ofReal δ)⁻¹ * extWidth m ΓG := by gcongr
    _ ≤ extWidth m Γ₁ := hmain

end Widths

end

end MLC.Research.WG1
