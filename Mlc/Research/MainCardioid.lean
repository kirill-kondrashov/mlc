import Mlc.Research.RealSlice
import Mlc.Research.Wave.WG1Multiplier
import Mlc.Foundations.FDynExteriorLanding

/-!
# The multiplier of the fixed point `α`, and the closed main cardioid

For `c ∈ ℂ` let `mult c = 1 - √(1 - 4c)`, the multiplier of the fixed point `α = mult c / 2` of `f_c`. It is continuous on `M`
(`continuousAt_mult`), and `c = l/2 - l²/4` for `l = mult c` (`paramOfMultiplier`). **The closed main cardioid is in `M`**: `l/2 - l²/4 ∈ M` for
`|l| ≤ 1` (`paramOfMultiplier_mem`).

Proof of the last fact, for `0 < |l| < 1`. If `c ∉ M`, the ray through `c` is connected, unbounded and off the domain `{G < G(c)}`, so `z - c` has a
holomorphic square root there. One of its signs is an inverse branch of `f_c` that fixes `α` and maps this bounded domain into itself, with the
derivative `1/l` at `α`. By Cauchy's inequality `|1/l| ≤ 1`. No critical orbit is followed.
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

/-- The open main cardioid is in `M`. -/
lemma paramOfMultiplier_mem_of_lt {l : ℂ} (hl : ‖l‖ < 1) : paramOfMultiplier l ∈ MandelbrotSet := by
  by_cases hl0 : l = 0
  · subst hl0
    simpa [paramOfMultiplier] using mem_mandelbrot_of_real (x := 0) (by norm_num) (by norm_num)
  by_contra hM
  set c := paramOfMultiplier l with hc
  have hml : mult c = l := mult_paramOfMultiplier hl.le
  set α := l / 2 with hα
  have hfix : fc c α = α := by have := fc_alpha c; rwa [hml] at this
  have hα2 : α ^ 2 = α - c := by rw [fc_eq] at hfix; linear_combination hfix
  have hG0 : 0 < green_function c 0 := green_zero_pos hM
  have hGc : green_function c c = 2 * green_function c 0 := by
    have := PuzzleBase.green_iterate (c := c) 1 0
    rwa [Function.iterate_one, pow_one, show fc c 0 = c by simp [fc_eq]] at this
  have hGα : green_function c α = 0 := by
    have := PuzzleBase.green_iterate (c := c) 1 α
    rw [Function.iterate_one, hfix, pow_one] at this; linarith
  -- the ray through `c`
  obtain ⟨θ, hθ⟩ := exists_dynRay_eq (c := c) (z := c) (by linarith)
  have hE : eG c < Real.exp (green_function c c) := Real.exp_lt_exp.2 (by linarith)
  set P : Set ℂ := dynRay c θ '' Ici (Real.exp (green_function c c)) with hP
  have hPc : IsPreconnected P := isPreconnected_Ici.image _ ((continuousOn_dynRay_level c θ).mono fun s hs => hE.trans_le hs)
  have hPG : ∀ s, Real.exp (green_function c c) ≤ s → green_function c (dynRay c θ s) = Real.log s := fun s hs => green_dynRay (hE.trans_le hs)
  have hPb : ¬ Bornology.IsBounded P := fun hb => by
    obtain ⟨C, hC⟩ := ((hb.isCompact_closure.image (continuous_green_function c)).isBounded).exists_norm_le
    set s := max (Real.exp (green_function c c)) (Real.exp (C + 1)) with hs
    have h1 := hC _ (mem_image_of_mem _ (subset_closure (mem_image_of_mem _ (le_max_left _ _ : _ ≤ s))))
    rw [hPG s (le_max_left _ _)] at h1
    have h2 : C + 1 ≤ Real.log s := by rw [← Real.log_exp (C + 1)]; exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    linarith [Real.le_norm_self (Real.log s)]
  -- the domain and the inverse branch
  set D : Set ℂ := {x | green_function c x < green_function c c} with hD
  have hDo : IsOpen D := isOpen_lt (continuous_green_function c) continuous_const
  have hαD : α ∈ D := by show green_function c α < green_function c c; rw [hGα, hGc]; linarith
  have hDc : IsConnected D := ⟨⟨α, hαD⟩, isPreconnected_sublevel_green (by linarith)⟩
  obtain ⟨Q, hQd, hQ⟩ := exists_sqrt_sub hPc hPb ⟨_, self_mem_Ici, hθ⟩ hDo hDc fun z hz hzP => by
    obtain ⟨s, hs, rfl⟩ := hzP
    have h1 : green_function c (dynRay c θ s) < green_function c c := hz
    rw [hPG s hs, Real.log_lt_iff_lt_exp ((Real.exp_pos _).trans_le hs)] at h1
    exact absurd h1 (not_lt.2 hs)
  obtain ⟨g, hgd, hg, hgα⟩ : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ (∀ z ∈ D, g z ^ 2 = z - c) ∧ g α = α := by
    have h1 : Q α ^ 2 = α ^ 2 := by rw [hQ α hαD, hα2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · exact ⟨Q, hQd, hQ, h⟩
    · exact ⟨fun z => -Q z, hQd.neg, fun z hz => by rw [neg_sq, hQ z hz], by show -Q α = α; rw [h, neg_neg]⟩
  have hgD : MapsTo g D D := fun z hz => by
    have h1 := PuzzleBase.green_iterate (c := c) 1 (g z)
    rw [Function.iterate_one, fc_eq, hg z hz, sub_add_cancel] at h1
    have h2 : green_function c z < green_function c c := hz
    have h3 := green_function_nonneg c z
    show green_function c (g z) < green_function c c
    linarith
  -- the derivative at `α` is `1 / l`
  have hga := (hgd.differentiableAt (hDo.mem_nhds hαD)).hasDerivAt
  have hlg : l * deriv g α = 1 := by
    have h1 : HasDerivAt (fun z => g z ^ 2) (2 * g α * deriv g α) α := by simpa using hga.fun_pow 2
    have h2 : HasDerivAt (fun z => g z ^ 2) 1 α :=
      ((hasDerivAt_id α).sub_const c).congr_of_eventuallyEq (by filter_upwards [hDo.mem_nhds hαD] with z hz using hg z hz)
    have := h1.unique h2
    rwa [hgα, hα, mul_div_cancel₀ _ (two_ne_zero' ℂ)] at this
  have hnorm : 1 < ‖deriv g α‖ := by
    have h1 : ‖l‖ * ‖deriv g α‖ = 1 := by rw [← norm_mul, hlg, norm_one]
    have h2 : 0 < ‖l‖ := norm_pos_iff.2 hl0
    by_contra h3; push Not at h3; nlinarith
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hDo.mem_nhds hαD)
  have hit : ∀ n, DifferentiableOn ℂ g^[n] D := fun n => by
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih => rw [Function.iterate_succ']; exact hgd.comp ih (hgD.iterate n)
  have hbd : ∀ n : ℕ, ‖deriv g α‖ ^ n ≤ max (48 * (1 + ‖c‖)) (Real.exp (green_function c c) + 1) / r := fun n => by
    have h1 : HasDerivAt g^[n] (deriv g α ^ n) α := HasDerivAt.iterate α hga hgα n
    have h2 := norm_deriv_le_of_forall_mem_sphere_norm_le hr ((hit n).diffContOnCl_ball hrD) fun x hx =>
      norm_le_of_green_le c (le_of_lt (hgD.iterate n (hrD (sphere_subset_closedBall hx))) : green_function c (g^[n] x) ≤ green_function c c)
    rwa [h1.deriv, norm_pow] at h2
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hnorm).eventually_gt_atTop _).exists
  exact absurd (hbd n) (not_le.2 hn)

/-- **The closed main cardioid is in `M`.** -/
theorem paramOfMultiplier_mem {l : ℂ} (hl : ‖l‖ ≤ 1) : paramOfMultiplier l ∈ MandelbrotSet := by
  have h1 : l ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; simpa using hl
  exact closure_minimal (s := paramOfMultiplier '' ball 0 1) (by rintro _ ⟨x, hx, rfl⟩; exact paramOfMultiplier_mem_of_lt (by simpa using hx)) isClosed_mandelbrot
    (image_closure_subset_closure_image continuous_paramOfMultiplier (mem_image_of_mem _ h1))

end

end MLC.Quadratic
