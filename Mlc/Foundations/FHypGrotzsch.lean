import Mlc.Foundations.FHypDomain
/-!
# Modulus and hyperbolic distance: the Grötzsch estimate (register entry R206)

Statement (R206): for `Ω ⊃ Ω'` and `c, c' ∈ Ω'` with `μ = mod(Ω ∖ Ω') ≥ log 8 / 2π`,
`d_Ω(c, c') ≤ 12 e^{-2πμ}`.

* **The round case, in full** (`dist_le_of_round`): if a disc chart `φ` of `Ω` maps `Ω'` into the
  disc `B(0, s)`, `s ≤ 1/2`, then `d_Ω(c, c') ≤ 6 s`; when `Ω' = φ⁻¹(B(0, s))` the annulus `Ω ∖ Ω'` is carried
  by `φ` onto the round annulus `{s ≤ |z| < 1}` of modulus `μ = log(1/s) / 2π`
  (`roundModulus`), and `dist_le_of_round_modulus` gives `d_Ω(c, c') ≤ 6 e^{-2πμ} ≤ 12 e^{-2πμ}`
  for `μ ≥ log 8 / 2π`.
* **The general case, from Grötzsch's inequality** (`dist_le_of_grotzsch`): for a disc chart `φ`
  with `φ c = 0`, `r = |φ c'| > 0`, the inequality assumed is Grötzsch's modulus theorem
  (Lehto–Virtanen, *Quasiconformal mappings in the plane*, II.1.3, (2.10); Ahlfors, *Conformal
  invariants*, 4-11 and 4-12): the ring domain `𝔻 ∖ E` separating a continuum `E ∋ 0, φ(c')` from
  `∂𝔻` has modulus `≤ mod(𝔻 ∖ [0, r]) ≤ log(4/r) / 2π`. It is the hypothesis `hμ`; the
  conformal invariance of the modulus under `φ` is part of the same hypothesis. The conclusion is
  `d_Ω(c, c') ≤ 12 e^{-2πμ}` for the hyperbolic distance of `Ω` built in `FHypDomain.lean`.

The Grötzsch inequality itself (symmetrization, or the extremal-length comparison with the
Grötzsch ring) is **not** proved here.
-/

namespace MLC.Foundations.Hyp

open Complex Metric Set Real

noncomputable section

/-- `log ((1 + r) / (1 - r)) ≤ 3 r` for `0 ≤ r ≤ 1/2`. -/
theorem log_one_add_div_one_sub_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
    Real.log ((1 + r) / (1 - r)) ≤ 3 * r := by
  have hr1 : 0 < 1 - r := by linarith
  have h2 : Real.log (1 + r) ≤ r := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + r)
    linarith
  have h3 : Real.log (1 - r)⁻¹ ≤ (1 - r)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hr1)
  have h4 : (1 - r)⁻¹ - 1 ≤ 2 * r := by
    rw [inv_eq_one_div, div_sub_one hr1.ne', div_le_iff₀ hr1]
    nlinarith
  have h5 := Real.log_inv (1 - r)
  rw [Real.log_div (by linarith) hr1.ne']
  linarith

/-- `d_𝔻(0, z) ≤ 3 |z|` for `|z| ≤ 1/2`. -/
theorem hypDist_zero_le_three_mul {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : hypDist 0 z ≤ 3 * ‖z‖ := by
  rw [hypDist_zero_left (by linarith)]
  exact log_one_add_div_one_sub_le (norm_nonneg z) hz

/-- **The round case.** If a disc chart of `Ω` maps `c, c'` into the disc `B(0, s)`, `s ≤ 1/2`,
then `d_Ω(c, c') ≤ 6 s`. -/
theorem dist_le_of_round {Ω : Set ℂ} (φ : DiscChart Ω) {s : ℝ} (hs : s ≤ 1 / 2) {c c' : ℂ}
    (hc : c ∈ Ω) (hc' : c' ∈ Ω) (hφc : ‖φ c‖ < s) (hφc' : ‖φ c'‖ < s) :
    φ.dist c c' ≤ 6 * s := by
  have h1 := hypDist_zero_le_three_mul (z := φ c) (by linarith)
  have h2 := hypDist_zero_le_three_mul (z := φ c') (by linarith)
  calc φ.dist c c' ≤ hypDist (φ c) 0 + hypDist 0 (φ c') :=
        hypDist_triangle (φ.norm_lt_one hc) (by simp) (φ.norm_lt_one hc')
    _ = hypDist 0 (φ c) + hypDist 0 (φ c') := by rw [hypDist_comm]
    _ ≤ 3 * ‖φ c‖ + 3 * ‖φ c'‖ := add_le_add h1 h2
    _ ≤ 6 * s := by linarith

/-- The modulus `log (1/s) / 2π` of the round annulus `{s < |z| < 1}`. -/
def roundModulus (s : ℝ) : ℝ := Real.log (1 / s) / (2 * π)

theorem exp_neg_two_pi_roundModulus {s : ℝ} (hs : 0 < s) :
    Real.exp (-(2 * π * roundModulus s)) = s := by
  rw [roundModulus, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0), Real.log_div one_ne_zero
    hs.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hs]

/-- **R206 in the round case.** Let `φ` be a disc chart of `Ω` and `Ω' = φ⁻¹(B(0, s))`, so that
`φ` maps `Ω ∖ Ω'` onto the round annulus `{s ≤ |z| < 1}` of modulus `μ = log(1/s)/2π`. If
`μ ≥ log 8 / 2π`, then `d_Ω(c, c') ≤ 12 e^{-2πμ}` for all `c, c' ∈ Ω'`. -/
theorem dist_le_of_round_modulus {Ω : Set ℂ} (φ : DiscChart Ω) {s : ℝ} (hs : 0 < s)
    (hμ : Real.log 8 / (2 * π) ≤ roundModulus s) {c c' : ℂ} (hc : c ∈ Ω ∩ φ ⁻¹' ball 0 s)
    (hc' : c' ∈ Ω ∩ φ ⁻¹' ball 0 s) :
    φ.dist c c' ≤ 12 * Real.exp (-(2 * π * roundModulus s)) := by
  rw [exp_neg_two_pi_roundModulus hs]
  have hs8 : s ≤ 1 / 8 := by
    have h := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).1 hμ
    rw [Real.log_div one_ne_zero hs.ne', Real.log_one, zero_sub, ← Real.log_inv] at h
    have := Real.exp_le_exp.2 h
    rw [Real.exp_log (by norm_num), Real.exp_log (inv_pos.2 hs)] at this
    rw [le_inv_comm₀ (by norm_num) hs] at this
    simpa using this
  have := dist_le_of_round φ (s := s) (by linarith) hc.1 hc'.1 (mem_ball_zero_iff.1 hc.2)
    (mem_ball_zero_iff.1 hc'.2)
  linarith

/-- **R206 from Grötzsch's inequality.** Let `φ` be a disc chart of `Ω` with `φ c = 0` and
`r = |φ c'| > 0`. If the modulus `μ` satisfies Grötzsch's bound `μ ≤ log(4/r)/2π` (the hypothesis
`hμ`, Lehto–Virtanen II.(2.10)) and `μ ≥ log 8 / 2π`, then `d_Ω(c, c') ≤ 12 e^{-2πμ}`. -/
theorem dist_le_of_grotzsch {Ω : Set ℂ} (φ : DiscChart Ω) {c c' : ℂ} (h0 : φ c = 0) (hr : 0 < ‖φ c'‖) {μ : ℝ}
    (hμ : μ ≤ Real.log (4 / ‖φ c'‖) / (2 * π)) (hbig : Real.log 8 / (2 * π) ≤ μ) :
    φ.dist c c' ≤ 12 * Real.exp (-(2 * π * μ)) := by
  set r := ‖φ c'‖ with hrdef
  have hpi : 0 < 2 * π := by positivity
  have hμ' : 2 * π * μ ≤ Real.log (4 / r) := by
    have := (le_div_iff₀ hpi).1 hμ
    linarith [mul_comm μ (2 * π)]
  have hr4 : r ≤ 4 * Real.exp (-(2 * π * μ)) := by
    have h1 : Real.exp (2 * π * μ) ≤ 4 / r := by
      have := Real.exp_le_exp.2 hμ'
      rwa [Real.exp_log (by positivity)] at this
    have h2 := (le_div_iff₀ hr).1 h1
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    linarith [mul_comm r (Real.exp (2 * π * μ))]
  have h8 : Real.exp (-(2 * π * μ)) ≤ 1 / 8 := by
    have hb : Real.log 8 ≤ 2 * π * μ := by
      have := (div_le_iff₀ hpi).1 hbig
      linarith [mul_comm μ (2 * π)]
    have := Real.exp_le_exp.2 hb
    rw [Real.exp_log (by norm_num)] at this
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) this
  have hr2 : r ≤ 1 / 2 := by linarith
  have hd : φ.dist c c' = hypDist 0 (φ c') := by rw [DiscChart.dist, h0]
  rw [hd]
  calc hypDist 0 (φ c') ≤ 3 * r := hypDist_zero_le_three_mul hr2
    _ ≤ 12 * Real.exp (-(2 * π * μ)) := by linarith

end

end MLC.Foundations.Hyp
