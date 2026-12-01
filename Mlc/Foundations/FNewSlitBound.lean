import Mlc.Research.RoundAnnulus

/-!
# A Grötzsch-type bound: separating loops of a disc around two far points

Let `K ⊆ 𝔻` contain `0` and a point `a ≠ 0`. Every `C¹` loop of `𝔻` that separates `K` from
`ℂ ∖ 𝔻` (in the sense of `MLC.Research.Separates`: every path from `K` to the outside meets the
loop) passes within `1 - |a|` of the boundary point `ζ = a/|a|` (it meets the segment `[a, ζ]`) and
at distance `≥ 1` from `ζ` (it meets the segment `[0, -ζ]`). For the metric `1/|z - ζ|` on the ring
`1 - |a| ≤ |z - ζ| ≤ 1`, of area `2π log (1/(1 - |a|))`, its length is therefore at least
`log (1/(1 - |a|))`. Hence (`extWidth_loopFamily_le_of_mem`)

  `mod(𝔻 ∖ K) ≤ 2π / log (1 / (1 - |a|))`,

where `mod` is the extremal width of the separating loops, the modulus of the repository
(`RoundAnnulus.lean`: equal to `log(R/r)/2π` on round annuli). This is an elementary,
non-sharp form of Grötzsch's extremality theorem `mod(𝔻 ∖ K) ≤ μ_G(|a|)` (Ahlfors, *Conformal
invariants*, §4-11; Lehto–Virtanen, *Quasiconformal mappings in the plane*, II.1): the bound tends
to `0` as `|a| → 1`, which is all that the collar statement of register entry R59 uses.

Inverting it (`norm_le_of_extWidth_ge`): if `mod(𝔻 ∖ K) ≥ m₀ > 0` and `0 ∈ K ⊆ 𝔻`, then
`K ⊆ closedBall 0 ρ(m₀)` with the explicit `ρ(m₀) = 1 - exp(-2π/m₀) < 1`.
-/

namespace MLC.Foundations.New

open MeasureTheory ENNReal Set Real Metric MLC.Research

/-- **Crossing a ring.** A `C¹` loop avoiding `c` that comes within `r` of `c` and reaches the
distance `R ≥ r` has length at least `log (R/r)` for the metric `1/|z - c|` of the ring
`r ≤ |z - c| ≤ R`. -/
lemma log_le_rhoLength_of_cross {γ : ℝ → ℂ} {c : ℂ} (hγ : IsLoop γ) {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (hne : ∀ t, γ t ≠ c) {a b : ℝ} (ha : ‖γ a - c‖ ≤ r) (hb : R ≤ ‖γ b - c‖) :
    ENNReal.ofReal (Real.log (R / r)) ≤ rhoLength (ringMetric c r R) (loopMeasure γ) := by
  obtain ⟨a', ha01, hγa⟩ := hγ.exists_mem_Icc a
  obtain ⟨b', hb01, hγb⟩ := hγ.exists_mem_Icc b
  rw [← hγa] at ha
  rw [← hγb] at hb
  have hR : 0 < R := hr.trans_le hrR
  have hpos : ∀ t, 0 < ‖γ t - c‖ := fun t => norm_pos_iff.2 (sub_ne_zero.2 (hne t))
  have hfc : Continuous fun t => Real.log ‖γ t - c‖ :=
    (hγ.continuous.sub continuous_const).norm.log fun t => (hpos t).ne'
  set S : Set ℝ := uIcc a' b' ∩ (fun t => Real.log ‖γ t - c‖) ⁻¹'
    Icc (Real.log r) (Real.log R) with hSdef
  have hS : MeasurableSet S := measurableSet_uIcc.inter (hfc.measurable measurableSet_Icc)
  have hS01 : S ⊆ Icc (0 : ℝ) 1 := fun t ht => uIcc_subset_Icc ha01 hb01 ht.1
  have hρS : ∀ t ∈ S, ringMetric c r R (γ t) = ENNReal.ofReal ‖γ t - c‖⁻¹ := by
    intro t ht
    have h1 := ht.2.1
    have h2 := ht.2.2
    have hl : r ≤ ‖γ t - c‖ := (Real.log_le_log_iff hr (hpos t)).1 h1
    have hu : ‖γ t - c‖ ≤ R := (Real.log_le_log_iff (hpos t) hR).1 h2
    simp [ringMetric, hl, hu]
  have hI : Icc (Real.log r) (Real.log R) ⊆ (fun t => Real.log ‖γ t - c‖) '' S := by
    intro y hy
    have hfa : Real.log ‖γ a' - c‖ ≤ Real.log r := Real.log_le_log (hpos a') ha
    have hfb : Real.log R ≤ Real.log ‖γ b' - c‖ := Real.log_le_log hR hb
    have hy' : y ∈ uIcc (Real.log ‖γ a' - c‖) (Real.log ‖γ b' - c‖) :=
      Set.mem_uIcc.2 (Or.inl ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    obtain ⟨t, ht, hty⟩ := intermediate_value_uIcc hfc.continuousOn hy'
    have hty' : Real.log ‖γ t - c‖ = y := hty
    exact ⟨t, ⟨ht, show Real.log ‖γ t - c‖ ∈ Icc (Real.log r) (Real.log R) by
      rw [hty']; exact hy⟩, hty⟩
  have h := volume_le_rhoLength_loopMeasure hγ (measurable_ringMetric c r R) hS hS01 (c := c)
    hρS (fun t _ => hasDerivAt_log_norm_sub hγ hne t)
    (fun t _ => abs_deriv_log_norm_le hne t) hI
  rwa [Real.volume_Icc, ← Real.log_div hR.ne' hr.ne'] at h

/-- **Grötzsch-type bound.** If `K` contains `0` and `a` with `0 < |a| < 1`, the extremal width
of the `C¹` loops in `A ⊆ 𝔻` separating `K` from `ℂ ∖ 𝔻` is at most `2π / log (1/(1 - |a|))`. -/
theorem extWidth_loopFamily_le_of_mem {A K : Set ℂ} (hA : A ⊆ ball 0 1) (h0 : (0 : ℂ) ∈ K)
    {a : ℂ} (ha : a ∈ K) (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) :
    extWidth volume (loopFamily A K (ball 0 1)) ≤
      ENNReal.ofReal (2 * π / Real.log (1 / (1 - ‖a‖))) := by
  set n := ‖a‖ with hn
  have hna : 0 < n := norm_pos_iff.2 ha0
  set r := 1 - n with hrdef
  have hr : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hL : 0 < Real.log (1 / r) := Real.log_pos (by rw [lt_div_iff₀ hr]; linarith)
  set ζ : ℂ := a / (n : ℂ) with hζdef
  have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hna.ne'
  have hζ : ‖ζ‖ = 1 := by
    rw [hζdef, norm_div, Complex.norm_real, Real.norm_of_nonneg hna.le, ← hn, div_self hna.ne']
  have haζ : a = (n : ℂ) * ζ := by rw [hζdef]; field_simp
  have hζout : ζ ∉ ball (0 : ℂ) 1 := by simp [hζ]
  have hlen : ENNReal.ofReal (Real.log (1 / r)) ≤
      minLength (ringMetric ζ r 1) (loopFamily A K (ball 0 1)) := by
    refine le_minLength fun μ hμ => ?_
    obtain ⟨γ, hγ, hAγ, hsep, rfl⟩ := hμ
    have hne : ∀ t, γ t ≠ ζ := fun t h => hζout (h ▸ hA (hAγ t))
    obtain ⟨τ, hτ, s, hs⟩ := hsep a ha ζ hζout 0 1 (fun τ : ℝ => a + (τ : ℂ) * (ζ - a))
      zero_le_one (by fun_prop) (by simp) (by simp)
    have hmζ : -ζ ∉ ball (0 : ℂ) 1 := by simp [hζ]
    obtain ⟨τ', hτ', s', hs'⟩ := hsep 0 h0 (-ζ) hmζ 0 1 (fun τ : ℝ => -((τ : ℂ) * ζ))
      zero_le_one (by fun_prop) (by simp) (by simp)
    refine log_le_rhoLength_of_cross hγ hr hr1.le hne (a := s) (b := s') ?_ ?_
    · rw [← hs]
      have e : a + (τ : ℂ) * (ζ - a) - ζ = (((1 - τ) * (n - 1) : ℝ) : ℂ) * ζ := by
        rw [haζ]; push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ, mul_one,
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith [hτ.2]) (by linarith))]
      nlinarith [hτ.1, hτ.2]
    · rw [← hs']
      have e : -((τ' : ℂ) * ζ) - ζ = ((-(τ' + 1) : ℝ) : ℂ) * ζ := by push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ, mul_one,
        abs_of_nonpos (by linarith [hτ'.1])]
      linarith [hτ'.1]
  have harea := rhoArea_ringMetric_eq ζ hr hr1.le
  have hfin : ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (1 / r)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hne : ENNReal.ofReal (Real.log (1 / r)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ENNReal.ofReal_pos.2 hL).ne'
  have h1 := ratio_le_extLength (m := volume) (Γ := loopFamily A K (ball 0 1))
    (measurable_ringMetric ζ r 1) (harea.trans_lt hfin.lt_top)
  have h2 := le_trans (ENNReal.div_le_div (pow_le_pow_left' hlen 2) harea.le) h1
  unfold extWidth
  refine (ENNReal.inv_le_inv.2 h2).trans (le_of_eq ?_)
  rw [ENNReal.inv_div (Or.inl hfin) (Or.inr hne), ← ENNReal.ofReal_pow hL.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

/-- **Inverting the bound: a disc of radius `ρ(m₀) < 1` contains `K`.** If `0 ∈ K ⊆ 𝔻` and the
separating loops of `𝔻 ∖ K` have extremal width at least `m₀ > 0`, then
`|a| ≤ 1 - exp (-2π/m₀)` for every `a ∈ K`. -/
theorem norm_le_of_extWidth_ge {A K : Set ℂ} (hA : A ⊆ ball 0 1) (h0 : (0 : ℂ) ∈ K)
    (hK : K ⊆ ball 0 1) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hmod : ENNReal.ofReal m₀ ≤ extWidth volume (loopFamily A K (ball 0 1))) :
    ∀ a ∈ K, ‖a‖ ≤ 1 - Real.exp (-(2 * π / m₀)) := by
  intro a ha
  have hx : 0 ≤ 2 * π / m₀ := by positivity
  by_cases ha0 : a = 0
  · rw [ha0, norm_zero, sub_nonneg]
    exact Real.exp_le_one_iff.2 (by linarith)
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 (hK ha)
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hr : 0 < 1 - ‖a‖ := by linarith
  have hL : 0 < Real.log (1 / (1 - ‖a‖)) := Real.log_pos (by rw [lt_div_iff₀ hr]; linarith)
  have hb := hmod.trans (extWidth_loopFamily_le_of_mem hA h0 ha ha0 ha1)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_iff₀ hL] at hb
  have hLx : Real.log (1 / (1 - ‖a‖)) ≤ 2 * π / m₀ := by
    rw [le_div_iff₀ hm₀]; linarith
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hr] at hLx
  have : Real.exp (-(2 * π / m₀)) ≤ 1 - ‖a‖ := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  linarith

/-- The radius `ρ(m₀) = 1 - exp (-2π/m₀)` is `< 1`. -/
theorem collar_radius_lt_one (m₀ : ℝ) : 1 - Real.exp (-(2 * π / m₀)) < 1 := by
  have := Real.exp_pos (-(2 * π / m₀)); linarith

/-- Non-vacuity of the hypothesis of `norm_le_of_extWidth_ge`: for the closed disc `K` of radius
`ρ ∈ (0,1)` the separating loops of the round annulus have width `log (1/ρ)/2π > 0`. -/
theorem extWidth_round_example {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ENNReal.ofReal (Real.log (1 / ρ) / (2 * π)) ≤
      extWidth volume (loopFamily (ball 0 1 \ closedBall 0 ρ) (closedBall 0 ρ) (ball 0 1)) :=
  (extWidth_loopFamily_round_open (c := 0) hρ hρ1).ge

end MLC.Foundations.New
