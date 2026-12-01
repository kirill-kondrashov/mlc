import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The Möbius automorphisms of the unit disc

For `c` in the unit disc `𝔻 = ball 0 1`, `mobius c w = (w - c) / (1 - conj c * w)` is the
holomorphic automorphism of `𝔻` that sends `c` to `0` (Ahlfors, *Complex Analysis*, §1.3.4;
Rudin, *Real and Complex Analysis*, 12.4, where it is called `φ_α`).

Proved here: it maps `𝔻` into `𝔻` (`norm_mobius_lt`), its inverse is `mobius (-c)`
(`mobius_neg_mobius`), it is injective on `𝔻`, vanishes exactly at `c`, and its derivative is
`(1 - conj c * c) / (1 - conj c * w) ^ 2` (`hasDerivAt_mobius`).
-/

open Set Metric ComplexConjugate

namespace MLC.Foundations.Riem

/-- The Möbius automorphism `w ↦ (w - c) / (1 - conj c * w)` of the unit disc. -/
noncomputable def mobius (c w : ℂ) : ℂ := (w - c) / (1 - conj c * w)

theorem one_sub_conj_mul_ne_zero {c w : ℂ} (hc : ‖c‖ < 1) (hw : ‖w‖ < 1) :
    1 - conj c * w ≠ 0 := by
  intro h
  have h1 : conj c * w = 1 := (sub_eq_zero.mp h).symm
  have h2 : ‖conj c * w‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, Complex.norm_conj] at h2
  nlinarith [norm_nonneg c, norm_nonneg w]

theorem conj_mul_self_eq (c : ℂ) : conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']; push_cast; rfl

theorem one_sub_conj_mul_self_ne_zero {c : ℂ} (hc : ‖c‖ < 1) : 1 - conj c * c ≠ 0 :=
  one_sub_conj_mul_ne_zero hc hc

theorem norm_one_sub_conj_mul_self {c : ℂ} (hc : ‖c‖ < 1) : ‖1 - conj c * c‖ = 1 - ‖c‖ ^ 2 := by
  rw [conj_mul_self_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos]
  nlinarith [norm_nonneg c]

@[simp] theorem mobius_self (c : ℂ) : mobius c c = 0 := by simp [mobius]

@[simp] theorem mobius_zero_right (c : ℂ) : mobius c 0 = -c := by simp [mobius]

@[simp] theorem mobius_zero_left (w : ℂ) : mobius 0 w = w := by simp [mobius]

theorem mobius_eq_zero_iff {c w : ℂ} (hc : ‖c‖ < 1) (hw : ‖w‖ < 1) : mobius c w = 0 ↔ w = c := by
  rw [mobius, div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h => h.resolve_right (one_sub_conj_mul_ne_zero hc hw), Or.inl⟩

/-- `mobius c` maps the unit disc into itself. -/
theorem norm_mobius_lt {c w : ℂ} (hc : ‖c‖ < 1) (hw : ‖w‖ < 1) : ‖mobius c w‖ < 1 := by
  have hD := one_sub_conj_mul_ne_zero hc hw
  rw [mobius, norm_div, div_lt_one (norm_pos_iff.mpr hD)]
  have hc2 : c.re * c.re + c.im * c.im < 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith [norm_nonneg c]
  have hw2 : w.re * w.re + w.im * w.im < 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith [norm_nonneg w]
  have key : ‖w - c‖ ^ 2 < ‖1 - conj c * w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.one_im]
    nlinarith [mul_pos (sub_pos.2 hc2) (sub_pos.2 hw2)]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp key

theorem mapsTo_mobius {c : ℂ} (hc : ‖c‖ < 1) : MapsTo (mobius c) (ball 0 1) (ball 0 1) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw ⊢
  exact norm_mobius_lt hc hw

/-- `mobius (-c)` inverts `mobius c` on the unit disc. -/
theorem mobius_neg_mobius {c w : ℂ} (hc : ‖c‖ < 1) (hw : ‖w‖ < 1) :
    mobius (-c) (mobius c w) = w := by
  have hD := one_sub_conj_mul_ne_zero hc hw
  have hcc := one_sub_conj_mul_self_ne_zero hc
  have hu : (w - c) / (1 - conj c * w) + c = w * (1 - conj c * c) / (1 - conj c * w) := by
    rw [div_add' _ _ _ hD]; congr 1; ring
  have hv : 1 + conj c * ((w - c) / (1 - conj c * w)) = (1 - conj c * c) / (1 - conj c * w) := by
    rw [mul_div_assoc', add_div' _ _ _ hD]; congr 1; ring
  simp only [mobius, map_neg, sub_neg_eq_add, neg_mul]
  rw [hu, hv, div_div_div_cancel_right₀ hD, mul_div_cancel_right₀ _ hcc]

theorem mobius_mobius_neg {c w : ℂ} (hc : ‖c‖ < 1) (hw : ‖w‖ < 1) :
    mobius c (mobius (-c) w) = w := by
  have := mobius_neg_mobius (c := -c) (w := w) (by rwa [norm_neg]) hw
  rwa [neg_neg] at this

theorem injOn_mobius {c : ℂ} (hc : ‖c‖ < 1) : InjOn (mobius c) (ball 0 1) := by
  intro z hz w hw h
  rw [mem_ball_zero_iff] at hz hw
  rw [← mobius_neg_mobius hc hz, ← mobius_neg_mobius hc hw, h]

/-- `mobius c` maps the unit disc onto itself. -/
theorem image_mobius {c : ℂ} (hc : ‖c‖ < 1) : mobius c '' ball 0 1 = ball 0 1 := by
  refine (mapsTo_mobius hc).image_subset.antisymm fun w hw => ?_
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  refine ⟨mobius (-c) w, mem_ball_zero_iff.mpr (norm_mobius_lt (by rwa [norm_neg]) hw'), ?_⟩
  exact mobius_mobius_neg hc hw'

theorem hasDerivAt_mobius {c w : ℂ} (hD : 1 - conj c * w ≠ 0) :
    HasDerivAt (mobius c) ((1 - conj c * c) / (1 - conj c * w) ^ 2) w := by
  have h1 : HasDerivAt (fun y : ℂ => y - c) 1 w := (hasDerivAt_id w).sub_const c
  have h2 : HasDerivAt (fun y : ℂ => 1 - conj c * y) (-conj c) w := by
    simpa using ((hasDerivAt_id w).const_mul (conj c)).const_sub 1
  have h := h1.fun_div h2 hD
  convert h using 1
  congr 1
  ring

theorem differentiableOn_mobius {c : ℂ} (hc : ‖c‖ < 1) :
    DifferentiableOn ℂ (mobius c) (ball 0 1) := by
  intro w hw
  exact (hasDerivAt_mobius (one_sub_conj_mul_ne_zero hc
    (mem_ball_zero_iff.mp hw))).differentiableAt.differentiableWithinAt

theorem deriv_mobius_self {c : ℂ} (hc : ‖c‖ < 1) :
    HasDerivAt (mobius c) (1 / (1 - conj c * c)) c := by
  have hcc := one_sub_conj_mul_self_ne_zero hc
  convert hasDerivAt_mobius hcc using 1
  field_simp

theorem deriv_mobius_zero (c : ℂ) : HasDerivAt (mobius c) (1 - conj c * c) 0 := by
  convert hasDerivAt_mobius (c := c) (w := (0 : ℂ)) (by simp) using 1
  simp

end MLC.Foundations.Riem
