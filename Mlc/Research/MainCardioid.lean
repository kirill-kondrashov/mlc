import Mlc.Research.RealSlice
import Mlc.Research.Wave.WG1Multiplier
import Mlc.Foundations.FDynCycleContinuation

/-!
# The multiplier of the fixed point `α`, and the closed main cardioid

For `c ∈ ℂ` let `mult c = 1 - √(1 - 4c)`, the multiplier of the fixed point `α = mult c / 2` of `f_c`. It is continuous on `M`
(`continuousAt_mult`), and `c = l/2 - l²/4` for `l = mult c` (`paramOfMultiplier`). **The closed main cardioid is in `M`**: `l/2 - l²/4 ∈ M` for
`|l| ≤ 1` (`paramOfMultiplier_mem`).

For `|l| < 1` the last fact is a case of `mem_mandelbrot_of_attracting`; `M` is closed.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

open MLC.Research.WG1

noncomputable section

variable {c : ℂ}

/-- The multiplier `1 - √(1 - 4c)` of the fixed point `α` of `f_c`. -/
def mult (c : ℂ) : ℂ := 1 - (1 - 4 * c) ^ (2⁻¹ : ℂ)

lemma paramOfMultiplier_mult (c : ℂ) : paramOfMultiplier (mult c) = c := by
  have h : ((1 - 4 * c) ^ (2⁻¹ : ℂ)) ^ 2 = 1 - 4 * c := Complex.cpow_ofNat_inv_pow _ 2
  unfold paramOfMultiplier mult
  linear_combination (-1 / 4 : ℂ) * h

lemma mult_paramOfMultiplier {l : ℂ} (hl : ‖l‖ ≤ 1) : mult (paramOfMultiplier l) = l := by
  have e : 1 - 4 * paramOfMultiplier l = (1 - l) ^ 2 := by unfold paramOfMultiplier; ring
  rw [mult, e]
  by_cases h1 : l = 1
  · subst h1; simp
  have hre : l.re < 1 := by
    refine lt_of_le_of_ne ((Complex.re_le_norm l).trans hl) fun h => h1 ?_
    have h2 : l.re ^ 2 + l.im ^ 2 ≤ 1 := by
      have := Complex.normSq_eq_norm_sq l
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg l]
    exact Complex.ext (by simpa using h) (by rw [h] at h2; simpa using (by nlinarith [sq_nonneg l.im] : l.im ^ 2 = 0))
  rw [Complex.sq_cpow_two_inv (by simpa using hre)]; ring

/-- `α = mult c / 2` is a fixed point of `f_c`. -/
lemma fc_alpha (c : ℂ) : fc c (mult c / 2) = mult c / 2 := by
  have h := paramOfMultiplier_mult c
  unfold paramOfMultiplier at h
  rw [fc_eq]; linear_combination -h

lemma deriv_fc_alpha (c : ℂ) : HasDerivAt (fc c) (mult c) (mult c / 2) := by
  have h : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * (mult c / 2)) (mult c / 2) := by
    simpa using (hasDerivAt_pow 2 (mult c / 2)).add_const c
  rw [mul_div_cancel₀ _ (two_ne_zero' ℂ)] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => fc_eq c z)

lemma continuousAt_mult (hc : c ∈ MandelbrotSet) : ContinuousAt mult c := by
  refine continuousAt_const.sub (ContinuousAt.comp (f := fun c : ℂ => 1 - 4 * c) (g := fun x : ℂ => x ^ (2⁻¹ : ℂ))
    (Complex.continuousAt_cpow_const_of_re_pos ?_ (by simp)) (by fun_prop))
  by_cases him : c.im = 0
  · left
    have e : c = (c.re : ℂ) := Complex.ext (by simp) (by simpa using him)
    have h1 : c.re ≤ 1 / 4 := not_lt.1 fun h => not_mem_mandelbrot_of_gt h (e ▸ hc)
    simp; linarith
  · right; simpa using him

lemma continuous_paramOfMultiplier : Continuous paramOfMultiplier := by unfold paramOfMultiplier; fun_prop

/-- The open main cardioid is in `M`: the fixed point `α` is attracting. -/
lemma paramOfMultiplier_mem_of_lt {l : ℂ} (hl : ‖l‖ < 1) : paramOfMultiplier l ∈ MandelbrotSet := by
  refine mem_mandelbrot_of_attracting (z := mult (paramOfMultiplier l) / 2) le_rfl (fc_alpha _) ?_
  rwa [Function.iterate_one, (deriv_fc_alpha _).deriv, mult_paramOfMultiplier hl.le]

/-- **The closed main cardioid is in `M`.** -/
theorem paramOfMultiplier_mem {l : ℂ} (hl : ‖l‖ ≤ 1) : paramOfMultiplier l ∈ MandelbrotSet := by
  have h1 : l ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; simpa using hl
  exact closure_minimal (s := paramOfMultiplier '' ball 0 1) (by rintro _ ⟨x, hx, rfl⟩; exact paramOfMultiplier_mem_of_lt (by simpa using hx)) isClosed_mandelbrot
    (image_closure_subset_closure_image continuous_paramOfMultiplier (mem_image_of_mem _ h1))

end

end MLC.Quadratic
