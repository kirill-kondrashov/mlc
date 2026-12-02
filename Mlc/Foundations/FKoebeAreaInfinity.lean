import Mlc.Foundations.FKoebeAreaAnnulus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The omitted set of an exterior map near infinity

Let `φ` be holomorphic on the unit disc with `φ(0) = 0` and `g(ζ) = ζ + φ(1/ζ)`, so that
`g(ζ) = ζ + b₁/ζ + O(|ζ|⁻²)` near `∞`, `b₁ = φ'(0)`. Its omitted set `ℂ ∖ g({|ζ| > R})` is close
to the disc `|w| ≤ R` in **area**, up to `o(1)` as `R → ∞`:

* **Theorem `mem_image_of_lt`** (covering at infinity): there are `R₀` and `D` such that for
  `R ≥ R₀` every `w` with `|w| > R + a(w)/R + D/R²`, `a(w) = Re(b₁ w̄²)/|w|²`, is a value of `g` on
  `|ζ| > R`. The proof solves `g(ζ) = w` near `ζ₀ = w - b₁/w` with the quantitative inverse
  function theorem of Mathlib (`ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse`:
  `g' = 1 + O(|ζ|⁻²)`), and `|ζ₀| ≥ |w| - a(w)/|w|`.
* **Theorem `volume_compl_image_le`**: for `R ≥ R₀`,
  `area(ℂ ∖ g({|ζ| > R})) ≤ π (R + D/R²)² + π |b₁|²/R²`. The omitted set lies in the star-shaped
  region `|w| ≤ τ(arg w)`, `τ(θ) = R + D/R² + Re(b₁ e^{-2iθ})/R`, whose area `∫ τ²/2 dθ` is computed
  in polar coordinates; the term `Re(b₁ e^{-2iθ})` has mean zero, which is why the error is `o(1)`
  (the disc `|w| ≤ R + |b₁|/R` would only give `O(1)`, too weak for the sharp area theorem).
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology MeasureTheory Real

variable {φ : ℂ → ℂ}

/-- Second-order bounds of `φ` near `0`. -/
lemma exists_bounds_near_zero (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hφ0 : φ 0 = 0) :
    ∃ δ > 0, δ < 1 ∧ ∃ M ≥ 0, ∀ z : ℂ, ‖z‖ < δ →
      ‖φ z - deriv φ 0 * z‖ ≤ M * ‖z‖ ^ 2 ∧ ‖deriv φ z‖ ≤ M := by
  have ha : AnalyticAt ℂ φ 0 := hφ.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  obtain ⟨F, hFa, hF⟩ := ha.exists_eq_sum_add_pow_mul 2
  have hFc : ContinuousAt F 0 := hFa.continuousAt
  have hdc : ContinuousAt (deriv φ) 0 :=
    ((hφ.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.1 hFc 1 one_pos
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.1 hdc 1 one_pos
  refine ⟨min (min δ₁ δ₂) (1 / 2), by positivity, by
    calc min (min δ₁ δ₂) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      _ < 1 := by norm_num, max (‖F 0‖ + 1) (‖deriv φ 0‖ + 1), by positivity, ?_⟩
  intro z hz
  have hz1 : dist z 0 < δ₁ := by
    rw [dist_zero_right]
    exact hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hz2 : dist z 0 < δ₂ := by
    rw [dist_zero_right]
    exact hz.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  constructor
  · have hFz : ‖F z‖ ≤ ‖F 0‖ + 1 := by
      have := h₁ hz1
      rw [dist_eq_norm] at this
      calc ‖F z‖ = ‖(F z - F 0) + F 0‖ := by ring_nf
        _ ≤ ‖F z - F 0‖ + ‖F 0‖ := norm_add_le _ _
        _ ≤ ‖F 0‖ + 1 := by linarith
    have hexp : φ z - deriv φ 0 * z = z ^ 2 * F z := by
      rw [hF z]
      simp [Finset.sum_range_succ, hφ0]
      ring
    rw [hexp, norm_mul, norm_pow, mul_comm]
    gcongr
    exact hFz.trans (le_max_left _ _)
  · have := h₂ hz2
    rw [dist_eq_norm] at this
    calc ‖deriv φ z‖ = ‖(deriv φ z - deriv φ 0) + deriv φ 0‖ := by ring_nf
      _ ≤ ‖deriv φ z - deriv φ 0‖ + ‖deriv φ 0‖ := norm_add_le _ _
      _ ≤ ‖deriv φ 0‖ + 1 := by linarith
      _ ≤ _ := le_max_right _ _

/-- The elementary inequality behind the covering: if `t > R + a/R + D/R²` with `D ≥ 4C`,
`|a| ≤ B`, `R² ≥ 2B`, then `t - a/t - 2C/t² > R`. -/
lemma key_real {R t a B C D : ℝ} (hR : 0 < R) (hB : |a| ≤ B) (hRB : 2 * B ≤ R ^ 2) (hC : 0 ≤ C)
    (hD : 4 * C ≤ D) (ht : R + a / R + D / R ^ 2 < t) : R / 2 ≤ t ∧ R < t - a / t - 2 * C / t ^ 2 := by
  have hD0 : 0 ≤ D := by linarith
  have haR : -(R / 2) ≤ a / R := by
    rw [le_div_iff₀ hR]
    have := neg_abs_le a
    nlinarith
  have hDR : 0 ≤ D / R ^ 2 := by positivity
  have ht2 : R / 2 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  refine ⟨ht2, ?_⟩
  set e := t - R with he
  have he1 : a / R + D / R ^ 2 < e := by linarith
  -- `e R > a + D/R`
  have heR : a + D / R < e * R := by
    have := mul_lt_mul_of_pos_right he1 hR
    have h1 : (a / R + D / R ^ 2) * R = a + D / R := by field_simp
    linarith
  have hkey : D / R < e * t - a := by
    have : e * t - a = e * R + e ^ 2 - a := by rw [he]; ring
    nlinarith [sq_nonneg e]
  have hfin : D / 2 < (e * t - a) * t := by
    have h1 : D / R * t ≥ D / R * (R / 2) := by
      apply mul_le_mul_of_nonneg_left ht2 (by positivity)
    have h2 : D / R * (R / 2) = D / 2 := by field_simp
    have h3 : D / R * t < (e * t - a) * t := mul_lt_mul_of_pos_right hkey ht0
    linarith
  rw [← sub_pos]
  have : t - a / t - 2 * C / t ^ 2 - R = ((e * t - a) * t - 2 * C) / t ^ 2 := by
    rw [he]
    field_simp
    ring
  rw [this]
  apply div_pos _ (by positivity)
  linarith

/-- The angular term `a(w) = Re(b₁ w̄²)/|w|²`. -/
noncomputable def angTerm (b : ℂ) (w : ℂ) : ℝ := (b * (starRingEnd ℂ) w ^ 2).re / ‖w‖ ^ 2

lemma abs_angTerm_le (b w : ℂ) : |angTerm b w| ≤ ‖b‖ := by
  unfold angTerm
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖w‖ ^ 2), div_le_iff₀ (by positivity)]
  calc |(b * (starRingEnd ℂ) w ^ 2).re| ≤ ‖b * (starRingEnd ℂ) w ^ 2‖ := abs_re_le_norm _
    _ = ‖b‖ * ‖w‖ ^ 2 := by rw [norm_mul, norm_pow, Complex.norm_conj]

/-- **Covering at infinity.** -/
theorem mem_image_of_lt (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hφ0 : φ 0 = 0) :
    ∃ R₀ ≥ 1, ∃ D ≥ 0, ∀ R ≥ R₀, ∀ w : ℂ, R + angTerm (deriv φ 0) w / R + D / R ^ 2 < ‖w‖ →
      w ∈ extMap φ '' {ζ | R < ‖ζ‖} := by
  obtain ⟨δ, hδ, hδ1, M, hM, hb⟩ := exists_bounds_near_zero hφ hφ0
  set b := deriv φ 0 with hb_def
  set B := ‖b‖ with hB_def
  have hB0 : 0 ≤ B := norm_nonneg _
  set C₁ := 4 * M + 2 * B ^ 2 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set T₀ := max (max 1 (2 * B)) (max (8 * C₁) (max (4 / δ + 1) (32 * M))) with hT₀
  have hT₀1 : 1 ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨2 * T₀ + 2 * B, by nlinarith [norm_nonneg b], 4 * C₁, by positivity, ?_⟩
  intro R hR w hw
  have hR1 : 1 ≤ R := by nlinarith [norm_nonneg b]
  have hR0 : 0 < R := by linarith
  have hRB : 2 * B ≤ R ^ 2 := by nlinarith [norm_nonneg b]
  obtain ⟨ht2, hkey⟩ := key_real hR0 (abs_angTerm_le b w) hRB hC₁0 le_rfl hw
  set t := ‖w‖ with ht
  have htT : T₀ ≤ t := by linarith
  have ht1 : 1 ≤ t := hT₀1.trans htT
  have ht0 : 0 < t := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 ht0
  have htB : 2 * B ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans htT
  have htC : 8 * C₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans htT
  have htδ : 4 / δ + 1 ≤ t :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans htT
  have htM : 32 * M ≤ t :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans htT
  -- the approximate preimage
  set ζ₀ : ℂ := w - b / w with hζ₀
  have hζ₀w : ‖ζ₀ - w‖ = B / t := by
    rw [hζ₀, sub_sub_cancel_left, norm_neg, norm_div]
  have hζ₀half : t / 2 ≤ ‖ζ₀‖ := by
    have h1 : ‖w‖ - ‖ζ₀ - w‖ ≤ ‖ζ₀‖ := by
      have := norm_sub_norm_le w ζ₀
      rw [norm_sub_rev w ζ₀] at this
      linarith
    rw [hζ₀w] at h1
    have : B / t ≤ t / 2 := by
      rw [div_le_iff₀ ht0]
      nlinarith
    linarith
  -- `|ζ₀| ≥ t - a/t`
  have hζ₀a : t - angTerm b w / t ≤ ‖ζ₀‖ := by
    have hconj : w * (starRingEnd ℂ) w = ((t ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have ht2c : ((t ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have : t ^ 2 ≠ 0 := by positivity
      exact_mod_cast this
    have hprod : ζ₀ * (starRingEnd ℂ) w =
        ((t ^ 2 : ℝ) : ℂ) - b * (starRingEnd ℂ) w ^ 2 / ((t ^ 2 : ℝ) : ℂ) := by
      rw [hζ₀, ← hconj]
      field_simp
    have hre : (ζ₀ * (starRingEnd ℂ) w).re = t ^ 2 - angTerm b w := by
      rw [hprod, Complex.sub_re, Complex.ofReal_re, Complex.div_ofReal_re, angTerm]
    have hle : (ζ₀ * (starRingEnd ℂ) w).re ≤ ‖ζ₀‖ * t := by
      calc (ζ₀ * (starRingEnd ℂ) w).re ≤ ‖ζ₀ * (starRingEnd ℂ) w‖ := re_le_norm _
        _ = ‖ζ₀‖ * t := by rw [norm_mul, Complex.norm_conj]
    rw [hre] at hle
    rw [show t - angTerm b w / t = (t ^ 2 - angTerm b w) / t by field_simp, div_le_iff₀ ht0]
    linarith
  -- estimates on `|ζ| ≥ t/4`
  have hδt : 1 / δ < t / 4 := by
    have : 4 / δ = 4 * (1 / δ) := by ring
    linarith
  have hest : ∀ ζ : ℂ, t / 4 ≤ ‖ζ‖ →
      ‖φ ζ⁻¹ - b * ζ⁻¹‖ ≤ M * ‖ζ‖⁻¹ ^ 2 ∧ ‖deriv (extMap φ) ζ - 1‖ ≤ M * ‖ζ‖⁻¹ ^ 2 ∧
        1 < ‖ζ‖ := by
    intro ζ hζ
    have hζ1 : 1 / δ < ‖ζ‖ := hδt.trans_le hζ
    have hζpos : 0 < ‖ζ‖ := lt_trans (by positivity) hζ1
    have hinv : ‖ζ⁻¹‖ < δ := by
      rw [norm_inv]
      rw [one_div] at hζ1
      exact inv_lt_of_inv_lt₀ hδ hζ1
    have h1ζ : 1 < ‖ζ‖ := by
      have : 1 < 1 / δ := by rw [lt_div_iff₀ hδ]; linarith
      linarith
    obtain ⟨e1, e2⟩ := hb ζ⁻¹ hinv
    refine ⟨by rw [← norm_inv]; exact e1, ?_, h1ζ⟩
    rw [(hasDerivAt_extMap hφ h1ζ).deriv, extDerivAux, sub_sub_cancel_left, norm_neg, norm_mul,
      norm_pow, ← norm_inv, mul_comm]
    gcongr
  -- the value at `ζ₀`
  set ε : ℝ := 2 * C₁ / t ^ 2 with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεt : ε ≤ t / 4 := by
    rw [hε]
    calc 2 * C₁ / t ^ 2 ≤ 2 * C₁ := div_le_self (by positivity) (one_le_pow₀ ht1)
      _ ≤ t / 4 := by linarith
  have hball : ∀ ζ ∈ closedBall ζ₀ ε, t / 4 ≤ ‖ζ‖ := by
    intro ζ hζ
    rw [mem_closedBall, dist_eq_norm] at hζ
    have := norm_sub_norm_le ζ₀ ζ
    rw [norm_sub_rev ζ₀ ζ] at this
    linarith
  have hgζ₀ : ‖extMap φ ζ₀ - w‖ ≤ C₁ / t ^ 2 := by
    have hζ₀t : t / 4 ≤ ‖ζ₀‖ := by linarith
    have hζ₀0 : ζ₀ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hζ₀half
      linarith
    obtain ⟨e1, -, -⟩ := hest ζ₀ hζ₀t
    have hsplit : extMap φ ζ₀ - w = (φ ζ₀⁻¹ - b * ζ₀⁻¹) + b * (ζ₀⁻¹ - w⁻¹) := by
      simp only [extMap, hζ₀]
      ring
    have h2 : ‖b * (ζ₀⁻¹ - w⁻¹)‖ ≤ 2 * B ^ 2 / t ^ 3 := by
      have : ζ₀⁻¹ - w⁻¹ = (w - ζ₀) / (ζ₀ * w) := by field_simp
      rw [this, norm_mul, norm_div, norm_mul, norm_sub_rev, hζ₀w]
      calc B * (B / t / (‖ζ₀‖ * ‖w‖)) = B ^ 2 / (‖ζ₀‖ * t ^ 2) := by
            rw [← ht]; field_simp
        _ ≤ B ^ 2 / ((t / 2) * t ^ 2) := by gcongr
        _ = 2 * B ^ 2 / t ^ 3 := by field_simp
    have h1 : M * ‖ζ₀‖⁻¹ ^ 2 ≤ 4 * M / t ^ 2 := by
      calc M * ‖ζ₀‖⁻¹ ^ 2 ≤ M * (t / 2)⁻¹ ^ 2 := by gcongr
        _ = 4 * M / t ^ 2 := by field_simp; ring
    calc ‖extMap φ ζ₀ - w‖ ≤ ‖φ ζ₀⁻¹ - b * ζ₀⁻¹‖ + ‖b * (ζ₀⁻¹ - w⁻¹)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ 4 * M / t ^ 2 + 2 * B ^ 2 / t ^ 3 := add_le_add (e1.trans h1) h2
      _ ≤ 4 * M / t ^ 2 + 2 * B ^ 2 / t ^ 2 := by
          have := div_le_div_of_nonneg_left (show 0 ≤ 2 * B ^ 2 by positivity)
            (show 0 < t ^ 2 by positivity) (pow_le_pow_right₀ ht1 (show 2 ≤ 3 by norm_num))
          linarith
      _ = C₁ / t ^ 2 := by rw [hC₁]; ring
  -- the quantitative inverse function theorem
  set c : NNReal := ⟨16 * M / t ^ 2, by positivity⟩ with hc
  have hc2 : (c : ℝ) ≤ 1 / 2 := by
    show 16 * M / t ^ 2 ≤ 1 / 2
    calc 16 * M / t ^ 2 ≤ 16 * M / t := by
          gcongr
          nlinarith
      _ ≤ 1 / 2 := by rw [div_le_iff₀ ht0]; linarith
  have happrox : ApproximatesLinearOn (extMap φ) (ContinuousLinearMap.id ℂ ℂ)
      (closedBall ζ₀ ε) c := by
    intro x hx y hy
    have hdiff : ∀ z ∈ closedBall ζ₀ ε, DifferentiableAt ℂ (fun ζ => extMap φ ζ - ζ) z :=
      fun z hz => ((hasDerivAt_extMap hφ (hest z (hball z hz)).2.2).sub
        (hasDerivAt_id z)).differentiableAt
    have hbound : ∀ z ∈ closedBall ζ₀ ε, ‖deriv (fun ζ => extMap φ ζ - ζ) z‖ ≤ c := by
      intro z hz
      have hz4 := hball z hz
      obtain ⟨-, e2, e3⟩ := hest z hz4
      have hd : HasDerivAt (fun ζ => extMap φ ζ - ζ) (extDerivAux φ z⁻¹ - 1) z :=
        (hasDerivAt_extMap hφ e3).sub (hasDerivAt_id' z)
      rw [hd.deriv, ← (hasDerivAt_extMap hφ e3).deriv]
      refine e2.trans ?_
      show M * ‖z‖⁻¹ ^ 2 ≤ 16 * M / t ^ 2
      have hzpos : 0 < ‖z‖ := by linarith
      calc M * ‖z‖⁻¹ ^ 2 ≤ M * (t / 4)⁻¹ ^ 2 := by gcongr
        _ = 16 * M / t ^ 2 := by field_simp; ring
    have := (convex_closedBall ζ₀ ε).norm_image_sub_le_of_norm_deriv_le hdiff hbound hy hx
    simp only [ContinuousLinearMap.id_apply]
    convert this using 2
    ring
  let f'symm : (ContinuousLinearMap.id ℂ ℂ).NonlinearRightInverse :=
    { toFun := id
      nnnorm := 1
      bound' := fun y => by simp
      right_inv' := fun y => rfl }
  have hsurj := happrox.surjOn_closedBall_of_nonlinearRightInverse f'symm hε0 subset_rfl
  have hwmem : w ∈ closedBall (extMap φ ζ₀) (((f'symm.nnnorm : ℝ)⁻¹ - c) * ε) := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    show ‖extMap φ ζ₀ - w‖ ≤ (((1 : NNReal) : ℝ)⁻¹ - c) * ε
    rw [NNReal.coe_one, inv_one]
    refine hgζ₀.trans ?_
    rw [hε]
    have : (1 / 2 : ℝ) * (2 * C₁ / t ^ 2) = C₁ / t ^ 2 := by ring
    rw [← this]
    gcongr
    linarith
  obtain ⟨ζ, hζ, hgζ⟩ := hsurj hwmem
  refine ⟨ζ, ?_, hgζ⟩
  show R < ‖ζ‖
  rw [mem_closedBall, dist_eq_norm] at hζ
  have h1 : ‖ζ₀‖ - ε ≤ ‖ζ‖ := by
    have := norm_sub_norm_le ζ₀ ζ
    rw [norm_sub_rev ζ₀ ζ] at this
    linarith
  have : t - angTerm b w / t - 2 * C₁ / t ^ 2 ≤ ‖ζ₀‖ - ε := by
    rw [hε]
    linarith
  linarith

end MLC.Foundations.Koebe
