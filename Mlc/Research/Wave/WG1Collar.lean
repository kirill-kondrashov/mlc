import Mlc.Research.CollarCriterion

/-!
# Collars and the cap on the jumps in the round model

`Mlc/Research/LevelTower.lean` proves that collars at the jumps give the cap G
(`LevelTower.largePeriodJumpCap_of_collars`). The converse needs, for levels that are not round, the
Riemann mapping theorem and the extremal property of the Grötzsch ring (a continuum in a simply
connected domain with a modulus bound has a conformal collar), neither of which is in Mathlib. This
module proves the converse for the levels that are round annuli, where the collar is the identity.

* `IsCollar.of_round_log`: a round level with `log (R/r) ≥ μ` has a collar of dilatation `1` and
  modulus `log (R'/r) = log (R/r) / 2 ≥ μ / 2` (the geometric mean radius `R' = r √(R/r)`).
* `largePeriodJumpCap_iff_collars_round`: on a level tower whose levels are all round, the cap G at
  the large periods holds with some ceiling exactly when the collars at the jumps exist with
  dilatation `≤ K₀` and modulus `μ₀`. So in the round model the collar form of G is G itself, with
  `K₀ = 1`, `μ₀ = π / B₀`, and the collar form adds no content.

This is a statement about the dictionary: that the level sets of the pseudo-Siegel tower are round
(or, in general, carry conformal collars with the modulus of the level) is the faithfulness that
`RoundTower.lean` shows cannot be read off from the widths.
-/

namespace MLC.Research.WG1

open MeasureTheory ENNReal Set Real Metric MLC.Research

noncomputable section

/-- **A round level has a collar of dilatation one.** If `log (R/r) ≥ μ > 0` the annulus
`B(c, R) ∖ B̄(c, r)` has a collar of dilatation `1` with radii `r` and `R' = r √(R/r)`, and
`log (R'/r) = log (R/r) / 2 ≥ μ / 2`. -/
theorem IsCollar.of_round_log {c : ℂ} {r R μ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hμ : μ ≤ Real.log (R / r)) :
    ∃ Kd r' R' : ℝ, Kd ≤ 1 ∧ μ / 2 ≤ Real.log (R' / r') ∧
      IsCollar (closedBall c r) (ball c R) Kd r' R' := by
  have hx : 1 < R / r := (one_lt_div hr).2 hrR
  have hx0 : 0 ≤ R / r := by linarith
  set R' : ℝ := r * Real.sqrt (R / r) with hR'
  have hs1 : 1 < Real.sqrt (R / r) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hs2 : Real.sqrt (R / r) < R / r :=
    (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  have hrR' : r < R' := by
    rw [hR']
    nlinarith
  have hR'R : R' < R := by
    rw [hR']
    have : r * Real.sqrt (R / r) < r * (R / r) := mul_lt_mul_of_pos_left hs2 hr
    rwa [mul_div_cancel₀ _ hr.ne'] at this
  refine ⟨1, r, R', le_rfl, ?_, IsCollar.round hr hrR' hR'R⟩
  have : R' / r = Real.sqrt (R / r) := by
    rw [hR']
    field_simp
  rw [this, Real.log_sqrt hx0]
  linarith

/-- **The collar form of the cap G is the cap in the round model.** Let all the levels of the tower
be round annuli. Then the cap on the jumps at the levels of relative period above `P₀` holds with
some positive ceiling if and only if the annuli that follow such jumps have collars of dilatation at
most `K₀` and modulus at least `μ₀ / 2π` for some `K₀, μ₀ > 0`. -/
theorem largePeriodJumpCap_iff_collars_round (T : MLC.Research.LevelTower)
    (hround : ∀ k, ∃ (c : ℂ) (r R : ℝ), 0 < r ∧ r < R ∧ T.filled k = closedBall c r ∧
      T.target k = ball c R) (P₀ : ℕ) (C₀ : ℝ) :
    (∃ B₀ : ℝ, 0 < B₀ ∧ T.LargePeriodJumpCap P₀ C₀ B₀) ↔
      ∃ K₀ μ₀ : ℝ, 0 < K₀ ∧ 0 < μ₀ ∧ ∀ m, P₀ < T.rel m → T.Jumps C₀ m → ∃ Kd r R : ℝ,
        Kd ≤ K₀ ∧ μ₀ ≤ Real.log (R / r) ∧
        IsCollar (T.filled (m + 1)) (T.target (m + 1)) Kd r R := by
  constructor
  · rintro ⟨B₀, hB₀, hcap⟩
    refine ⟨1, Real.pi / B₀, one_pos, by positivity, fun m hm hj => ?_⟩
    have hw := hcap m hm hj
    obtain ⟨c, r, R, hr, hrR, hf, ht⟩ := hround (m + 1)
    have hwid := T.width_eq_of_round hr hrR hf ht
    have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 hrR)
    have h2 : 2 * Real.pi / B₀ ≤ Real.log (R / r) := by
      rw [hwid, div_le_iff₀ hlog] at hw
      rw [div_le_iff₀ hB₀]
      linarith
    obtain ⟨Kd, r', R', hKd, hμ, hcol⟩ :=
      IsCollar.of_round_log (c := c) (μ := 2 * Real.pi / B₀) hr hrR h2
    refine ⟨Kd, r', R', hKd, ?_, by rw [hf, ht]; exact hcol⟩
    have : Real.pi / B₀ = 2 * Real.pi / B₀ / 2 := by ring
    linarith
  · rintro ⟨K₀, μ₀, hK₀, hμ₀, h⟩
    exact ⟨2 * Real.pi * K₀ / μ₀, by positivity,
      T.largePeriodJumpCap_of_collars hK₀ hμ₀ h⟩

end

end MLC.Research.WG1
