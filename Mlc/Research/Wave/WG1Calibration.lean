import Mathlib
import Mlc.Research.Wave.WG1Grotzsch
/-!
# The Grötzsch arithmetic of the Calibration Lemma

The proof of the Calibration Lemma of Dudko–Lyubich (arXiv:2210.09280, §9, Lemma 9.1) uses the
Grötzsch inequality for a wide rectangle `P` of width `χ K` that overflows its two univalent lifts
`P₋, P₊`:

1. **Claim `cl4:1+1=1`**: `χ K - O(χ^{0.9} K) ≤ W(P₋) ⊕ W(P₊) = 0.5 χ K`, a contradiction for large
   `χ` (`WG1Grotzsch.not_overflow_of_small_loss` is this step);
2. **The second family**: for a rectangle `P^new_J` of width `x - O(K)` that overflows a lift of
   width `x = χ^{0.9} K`, the family `F₂` of the second halves satisfies
   `x ⊕ W(F₂) ≥ x - O(K)`, hence `W(F₂) ≥ χ^{1.7} K`.

The second step is the estimate (4.6) of the survey with the loss `δ = c / x`: `grotzsch_additive_loss`
gives `W(F₂) ≥ (x - c) x / c`, and `calibration_second_family` is the case `x = a K`, `c = C₀ K`,
`a ≥ 2 C₀`, `W(F₂) ≥ a² K / (2 C₀)`; with `a = χ^{0.9}` this exceeds `χ^{1.7} K` as soon as
`χ^{0.1} ≥ 2 C₀`. The Calibration Lemma is therefore an instance of the mechanism of (4.6), with
`C_δ ~ χ^{0.9} / C₀`.

Not proved here: the overflow of the rectangles (the geometric content) and the choice of `χ`
after the absolute constant `C₀` of the buffers.
-/

namespace MLC.Research.WG1

noncomputable section

/-- **The Grötzsch inequality with an additive loss.** If the family of width `x` (the lift) and a
second family of width `y` in series have harmonic sum at least `x - c`, with `0 < c < x`, then
`y ≥ (x - c) x / c`. -/
theorem grotzsch_additive_loss {x y c : ℝ} (hc : 0 < c) (hcx : c < x) (hy : 0 < y)
    (h : x - c ≤ hsum x y) : (x - c) * x / c ≤ y := by
  have hx : 0 < x := lt_trans hc hcx
  unfold hsum at h
  rw [le_div_iff₀ (by positivity)] at h
  rw [div_le_iff₀ hc]
  nlinarith

/-- **The second family of the Calibration Lemma.** With `x = a K` and the additive loss `c = C₀ K`,
`a ≥ 2 C₀`, the second family has width at least `a² K / (2 C₀)`. -/
theorem calibration_second_family {a C₀ K y : ℝ} (hC : 0 < C₀) (ha : 2 * C₀ ≤ a) (hK : 0 < K)
    (hy : 0 < y) (h : a * K - C₀ * K ≤ hsum (a * K) y) : a ^ 2 * K / (2 * C₀) ≤ y := by
  have ha0 : 0 < a := by linarith
  have hcx : C₀ * K < a * K := by nlinarith
  have h1 := grotzsch_additive_loss (x := a * K) (y := y) (c := C₀ * K) (by positivity) hcx hy h
  have e : (a * K - C₀ * K) * (a * K) / (C₀ * K) = (a - C₀) * a * K / C₀ := by
    field_simp
  rw [e] at h1
  have h2 : a ^ 2 * K / (2 * C₀) ≤ (a - C₀) * a * K / C₀ := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hA : 0 ≤ a * K * C₀ * (a - 2 * C₀) := mul_nonneg (by positivity) (by linarith)
    nlinarith [hA]
  exact h2.trans h1

end

end MLC.Research.WG1
