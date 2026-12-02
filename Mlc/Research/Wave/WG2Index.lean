import Mathlib

/-!
# The quadratic tangency of Cheraghi–Shishikura's Remark 6.9, with an explicit constant

Cheraghi–Shishikura (arXiv:1509.07843, proof of Lemma 6.8 and Remark 6.9) use the holomorphic index
formula for a map `f` in the Inou–Shishikura class with two fixed points `0` and `σ` of multipliers
`e^{2πiα}` and `e^{2πiβ}`: the sum of the holomorphic indices is bounded,
`|1 / (1 - e^{2πiα}) + 1 / (1 - e^{2πiβ})| ≤ B₄` (Lemma 6.8, with `B₄` a constant of the class).
Remark 6.9 says that, consequently, the set of `α` for which `β` is real is tangent to the real line at
`0` with quadratic order. This module proves that statement with explicit constants from the bound:

* `norm_index_add_inv_le`: for `0 < |w| ≤ 1/2` the index of a fixed point of multiplier `e^w` is
  `-1/w` up to an error of norm at most `2`.
* `norm_inv_add_inv_le_of_index_bound`: for `|α|, |β| ≤ 1/(4π)` the index bound `B` gives
  `|1/α + 1/β| ≤ 2π (B + 4)`.
* `abs_im_le_of_inv_add_inv_le`: if `β` is real and `|1/α + 1/β| ≤ B` with `B |α| ≤ 1/2`, then
  `|Im α| ≤ 2 B |α|²`.
* `tangency_of_index_bound`: the two combined, `|Im α| ≤ 4π (B + 4) |α|²`.

What is not modelled: the Inou–Shishikura class, the holomorphic index formula (the bound `B₄` is a
hypothesis), and the location results of Cheraghi–Shishikura that use the tangency.
-/

namespace MLC.Research.WG2

open Complex

noncomputable section

/-- The holomorphic index `1 / (1 - e^w)` of a fixed point of multiplier `e^w` is `-1 / w` up to a
bounded error. -/
theorem norm_index_add_inv_le {w : ℂ} (hw : w ≠ 0) (hr : ‖w‖ ≤ 1 / 2) :
    ‖1 / (1 - exp w) + 1 / w‖ ≤ 2 := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : ‖exp w - 1 - w‖ ≤ ‖w‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le (by linarith)
  have h2 : ‖w‖ - ‖exp w - 1 - w‖ ≤ ‖exp w - 1‖ := by
    have := norm_sub_norm_le w (w - (exp w - 1))
    rw [sub_sub_cancel, norm_sub_rev] at this
    exact this
  have h3 : ‖w‖ / 2 ≤ ‖exp w - 1‖ := by nlinarith
  have hne : 1 - exp w ≠ 0 := by
    intro h
    have h0 : exp w - 1 = 0 := by linear_combination -h
    have : ‖exp w - 1‖ = 0 := by rw [h0, norm_zero]
    linarith
  have heq : 1 / (1 - exp w) + 1 / w = (w + (1 - exp w)) / (w * (1 - exp w)) := by
    field_simp
  have hden : 0 < ‖w * (1 - exp w)‖ := norm_pos_iff.2 (mul_ne_zero hw hne)
  rw [heq, norm_div, div_le_iff₀ hden, norm_mul, norm_sub_rev (1 : ℂ) (exp w)]
  have hnum : ‖w + (1 - exp w)‖ ≤ ‖w‖ ^ 2 := by
    have : w + (1 - exp w) = -(exp w - 1 - w) := by ring
    rw [this, norm_neg]
    exact h1
  nlinarith [mul_le_mul_of_nonneg_left h3 hn.le]

/-- The index bound for the pair of fixed points bounds the sum `1/α + 1/β` of the reciprocal
complex rotations. -/
theorem norm_inv_add_inv_le_of_index_bound {α β : ℂ} {B : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαr : ‖α‖ ≤ 1 / (4 * Real.pi)) (hβr : ‖β‖ ≤ 1 / (4 * Real.pi))
    (h : ‖1 / (1 - exp (2 * Real.pi * I * α)) + 1 / (1 - exp (2 * Real.pi * I * β))‖ ≤ B) :
    ‖1 / α + 1 / β‖ ≤ 2 * Real.pi * (B + 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set c : ℂ := 2 * Real.pi * I with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)) I_ne_zero
  have hcn : ‖c‖ = 2 * Real.pi := by
    rw [hc, norm_mul, norm_I, mul_one]
    simp [abs_of_pos hpi]
  have hr : ∀ z : ℂ, ‖z‖ ≤ 1 / (4 * Real.pi) → ‖c * z‖ ≤ 1 / 2 := fun z hz => by
    rw [norm_mul, hcn]
    calc 2 * Real.pi * ‖z‖ ≤ 2 * Real.pi * (1 / (4 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hz (by positivity)
      _ = 1 / 2 := by field_simp; ring
  have hEα := norm_index_add_inv_le (mul_ne_zero hc0 hα) (hr α hαr)
  have hEβ := norm_index_add_inv_le (mul_ne_zero hc0 hβ) (hr β hβr)
  have key : 1 / α + 1 / β = c * (((1 / (1 - exp (c * α)) + 1 / (c * α)) +
      (1 / (1 - exp (c * β)) + 1 / (c * β))) -
      (1 / (1 - exp (c * α)) + 1 / (1 - exp (c * β)))) := by
    field_simp
    ring
  rw [key, norm_mul, hcn]
  have h4 : ‖((1 / (1 - exp (c * α)) + 1 / (c * α)) + (1 / (1 - exp (c * β)) + 1 / (c * β))) -
      (1 / (1 - exp (c * α)) + 1 / (1 - exp (c * β)))‖ ≤ B + 4 := by
    calc _ ≤ ‖(1 / (1 - exp (c * α)) + 1 / (c * α)) + (1 / (1 - exp (c * β)) + 1 / (c * β))‖ +
          ‖1 / (1 - exp (c * α)) + 1 / (1 - exp (c * β))‖ := norm_sub_le _ _
      _ ≤ (‖1 / (1 - exp (c * α)) + 1 / (c * α)‖ + ‖1 / (1 - exp (c * β)) + 1 / (c * β)‖) +
          ‖1 / (1 - exp (c * α)) + 1 / (1 - exp (c * β))‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ (2 + 2) + B := by gcongr
      _ = B + 4 := by ring
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- If `β` is real and `|1/α + 1/β| ≤ B` with `B |α| ≤ 1/2`, then the imaginary part of `α` is at most
`2 B |α|²`: the set of `α` with real `β` is tangent to the real line at `0` with quadratic order. -/
theorem abs_im_le_of_inv_add_inv_le {α β : ℂ} {B : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hβre : β.im = 0) (hB : 0 ≤ B) (hBα : B * ‖α‖ ≤ 1 / 2) (h : ‖1 / α + 1 / β‖ ≤ B) :
    |α.im| ≤ 2 * B * ‖α‖ ^ 2 := by
  have hαn : 0 < ‖α‖ := norm_pos_iff.2 hα
  have hβn : 0 < ‖β‖ := norm_pos_iff.2 hβ
  have hsum : ‖α + β‖ ≤ B * (‖α‖ * ‖β‖) := by
    have e : α + β = (1 / α + 1 / β) * (α * β) := by
      field_simp
      ring
    rw [e, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have himα : |α.im| ≤ ‖α + β‖ := by
    have : (α + β).im = α.im := by simp [hβre]
    rw [← this]
    exact Complex.abs_im_le_norm _
  have hβα : ‖β‖ ≤ ‖α‖ + ‖α + β‖ := by
    have : β = (α + β) - α := by ring
    calc ‖β‖ = ‖(α + β) - α‖ := by rw [← this]
      _ ≤ ‖α + β‖ + ‖α‖ := norm_sub_le _ _
      _ = ‖α‖ + ‖α + β‖ := by ring
  have hβ2 : ‖β‖ ≤ 2 * ‖α‖ := by
    have h5 := mul_le_mul_of_nonneg_right hBα hβn.le
    nlinarith
  calc |α.im| ≤ ‖α + β‖ := himα
    _ ≤ B * (‖α‖ * ‖β‖) := hsum
    _ ≤ B * (‖α‖ * (2 * ‖α‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ2 hαn.le) hB
    _ = 2 * B * ‖α‖ ^ 2 := by ring

/-- **The quadratic tangency of Remark 6.9 with an explicit constant.** For fixed points of multipliers
`e^{2πiα}` and `e^{2πiβ}` with a bounded sum of holomorphic indices (bound `B`), `β` real and `α`
small, `|Im α| ≤ 4π (B + 4) |α|²`. -/
theorem tangency_of_index_bound {α β : ℂ} {B : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hβre : β.im = 0)
    (hαr : ‖α‖ ≤ 1 / (4 * Real.pi)) (hβr : ‖β‖ ≤ 1 / (4 * Real.pi)) (hB : 0 ≤ B)
    (hidx : ‖1 / (1 - exp (2 * Real.pi * I * α)) + 1 / (1 - exp (2 * Real.pi * I * β))‖ ≤ B)
    (hsmall : 2 * Real.pi * (B + 4) * ‖α‖ ≤ 1 / 2) :
    |α.im| ≤ 4 * Real.pi * (B + 4) * ‖α‖ ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 := norm_inv_add_inv_le_of_index_bound hα hβ hαr hβr hidx
  have h2 := abs_im_le_of_inv_add_inv_le hα hβ hβre (by positivity) hsmall h1
  calc |α.im| ≤ 2 * (2 * Real.pi * (B + 4)) * ‖α‖ ^ 2 := h2
    _ = 4 * Real.pi * (B + 4) * ‖α‖ ^ 2 := by ring

end

end MLC.Research.WG2
