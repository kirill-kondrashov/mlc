import Mlc.Research.Wave.WDYModulus
import Mlc.Research.Wave.WDYGeometry
import Mlc.Research.ChebyshevWitness
import Mlc.Research.BoundarySplit

/-!
# The explicit examples `c = 0`, `c = -2` and `c = 1/4`

The levels of the dictionary at three parameters, in the language of `WDYPolyLike.lean`,
`WDYQuadratic.lean` and `WDYModulus.lean`.

* **`c = 0`.** `K 0` is the closed unit disc (`K_zero`), so the quadratic-like map
  `quadraticLike 0 R` has the round annulus `B(0, R) ∖ B̄(0, 1)` of modulus `log R / 2π`
  (`modulus_quadraticLike_zero`), and the width of its level is `2π / log R`
  (`width_zero_eq`).
* **`c = -2`.** `K (-2) = [-2, 2]` (`ChebyshevWitness.lean`), the filled Julia set of
  `quadraticLike (-2) R` is that interval (`filled_quadraticLike_neg_two`), and the critical orbit is
  `0 ↦ -2 ↦ 2 ↦ 2` (Misiurewicz). The modulus of level `0` is positive and finite
  (`WDYModulus.lean`), and at least `log (R'/2) / 2π` for every `2 < R' < R`
  (`modulus_quadraticLike_neg_two_ge`).
* **`c = 1/4`.** The fixed point `1/2` has multiplier `1` (`deriv_fc_quarter`): `1/4` is the root of the
  main cardioid, a parabolic parameter. It is in `M` (the critical orbit increases to `1/2`,
  `quarter_mem_mandelbrotSet`), the parameters `1/4 + ε` with `ε > 0` are not
  (`quarter_add_not_mem`), so `1/4` lies on the boundary of `M` (`quarter_mem_frontier`), and `f_{1/4}`
  has an indifferent cycle in the sense of `BoundarySplit.lean`
  (`hasIndifferentCycle_quarter`). The parabolic parameters have no quadratic-like renormalization
  chain of positive length in the programme: their renormalizations arise as limits `c_n → c`
  (the survey §3.5), which is not modelled here.

None of these theorems asserts that the chain of `c = 0, -2, 1/4` has length `0`; the non-existence of
a renormalization at these parameters is a theorem of the literature (Yoccoz, Hubbard) and is recorded
in the tree `FD.2`.
-/

namespace MLC.Research.WDY

open Set Metric Filter Topology MLC.Quadratic MLC.Research Real

noncomputable section

/-! ### `c = 0` -/

theorem orbit_zero_param (z : ℂ) (n : ℕ) : orbit 0 z n = z ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [orbit_succ, ih, fc, add_zero, ← pow_mul, pow_succ]

/-- **The filled Julia set of `z ↦ z²` is the closed unit disc.** -/
theorem K_zero : K 0 = closedBall 0 1 := by
  ext z
  simp only [mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨M, hM⟩
    by_contra hz
    push_neg at hz
    have hn : ∀ n, ‖z‖ ^ (2 ^ n) ≤ M := fun n => by
      have := hM n
      rwa [orbit_zero_param, norm_pow] at this
    have ht : Tendsto (fun n : ℕ => ‖z‖ ^ (2 ^ n)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hz).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
    obtain ⟨n, hn'⟩ := (ht.eventually_gt_atTop M).exists
    exact absurd (hn n) (not_le.2 hn')
  · intro hz
    refine ⟨1, fun n => ?_⟩
    rw [orbit_zero_param, norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz

variable {R : ℝ} (hR : MLC.Quadratic.R 0 < R)

theorem filled_quadraticLike_zero : (quadraticLike 0 R hR).filled = closedBall 0 1 := by
  rw [filled_quadraticLike, K_zero]

/-- **The modulus of the quadratic-like map of `z ↦ z²` is `log R / 2π`**: the annulus
`B(0, R) ∖ B̄(0, 1)` is round. -/
theorem modulus_quadraticLike_zero :
    (quadraticLike 0 R hR).modulus = ENNReal.ofReal (Real.log R / (2 * π)) := by
  have hR1 : 1 < R := lt_of_le_of_lt (by have := R_ge_two (0 : ℂ); linarith) hR
  unfold PolynomialLike.modulus
  rw [filled_quadraticLike_zero hR, quadraticLike_cod,
    extWidth_loopFamily_round_open (c := 0) one_pos hR1, div_one]

/-- **The width of level `0` at `c = 0`.** A level tower whose level `0` is `quadraticLike 0 R` has the
width `2π / log R` there: the dictionary is exact on this round annulus. -/
theorem width_zero_eq (T : LevelTower) (hT : T.filled 0 = (quadraticLike 0 R hR).filled)
    (hV : T.target 0 = (quadraticLike 0 R hR).cod) : T.width 0 = 2 * π / Real.log R := by
  have hR1 : 1 < R := lt_of_le_of_lt (by have := R_ge_two (0 : ℂ); linarith) hR
  rw [filled_quadraticLike_zero hR] at hT
  rw [quadraticLike_cod] at hV
  have := T.width_eq_of_round (k := 0) (c := 0) (r := 1) (R := R) one_pos hR1 hT hV
  rwa [div_one] at this

/-! ### `c = -2` -/

theorem filled_quadraticLike_neg_two {R : ℝ} (hR : MLC.Quadratic.R (-2) < R) :
    (quadraticLike (-2) R hR).filled = ((↑) : ℝ → ℂ) '' Icc (-2 : ℝ) 2 := by
  rw [filled_quadraticLike, neg_two_K_eq]

/-- **The critical orbit of `c = -2` is `0 ↦ -2 ↦ 2 ↦ 2`** (a Misiurewicz parameter). -/
theorem critical_orbit_neg_two : fc (-2) 0 = -2 ∧ fc (-2) (-2) = 2 ∧ fc (-2) 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [fc] <;> norm_num

/-- **The modulus of level `0` at `c = -2`** is at least `log (R'/2) / 2π` for every `2 < R' < R`:
the filled Julia set lies in `B̄(0, 2)`, the round collar of the Chebyshev interval. -/
theorem modulus_quadraticLike_neg_two_ge {R R' : ℝ} (hR : MLC.Quadratic.R (-2) < R) (h2 : 2 < R')
    (hR' : R' < R) :
    ENNReal.ofReal (Real.log (R' / 2) / (2 * π)) ≤ (quadraticLike (-2) R hR).modulus := by
  unfold PolynomialLike.modulus
  refine ofReal_le_extWidth_of_round (w := 0) (r := 2) (R := R') two_pos h2 ?_ ?_
  · rw [filled_quadraticLike_neg_two hR]
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 hx
  · intro z hz
    rw [quadraticLike_cod, mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at hz
    linarith

/-! ### `c = 1/4` -/

/-- The parameter `1/4` as a complex number. -/
abbrev quarter : ℂ := 1 / 4

theorem fc_quarter_half : fc quarter (1 / 2) = 1 / 2 := by
  simp only [fc]
  norm_num

/-- **The fixed point `1/2` of `f_{1/4}` is parabolic: its multiplier is `1`.** -/
theorem deriv_fc_quarter : deriv (fc quarter) (1 / 2) = 1 := by
  rw [deriv_fc]
  norm_num

/-- The real orbit of `0` under `x ↦ x² + c`. -/
def realOrbit (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => realOrbit c n ^ 2 + c

theorem orbit_ofReal_zero (c : ℝ) (n : ℕ) : orbit (c : ℂ) 0 n = ((realOrbit c n : ℝ) : ℂ) := by
  induction n with
  | zero => simp [realOrbit]
  | succ n ih => rw [orbit_succ, ih]; simp [fc, realOrbit]

theorem realOrbit_bounds_quarter (n : ℕ) : 0 ≤ realOrbit (1 / 4) n ∧ realOrbit (1 / 4) n ≤ 1 / 2 := by
  induction n with
  | zero => norm_num [realOrbit]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    simp only [realOrbit]
    constructor <;> nlinarith

/-- **`1/4` lies in the Mandelbrot set**: the critical orbit stays in `[0, 1/2]`. -/
theorem quarter_mem_mandelbrotSet : quarter ∈ MandelbrotSet := by
  refine ⟨1 / 2, fun n => ?_⟩
  have h := orbit_ofReal_zero (1 / 4) n
  have hq : (((1 / 4 : ℝ)) : ℂ) = quarter := by simp [quarter]
  rw [hq] at h
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (realOrbit_bounds_quarter n).1]
  exact (realOrbit_bounds_quarter n).2

theorem realOrbit_ge (c : ℝ) (n : ℕ) : (n : ℝ) * (c - 1 / 4) ≤ realOrbit c n := by
  induction n with
  | zero => simp [realOrbit]
  | succ n ih =>
    simp only [realOrbit, Nat.cast_succ]
    nlinarith [sq_nonneg (realOrbit c n - 1 / 2)]

/-- **The parameters `1/4 + ε` with `ε > 0` are not in the Mandelbrot set**: the critical orbit
increases at least linearly. -/
theorem quarter_add_not_mem {ε : ℝ} (hε : 0 < ε) : ((1 / 4 + ε : ℝ) : ℂ) ∉ MandelbrotSet := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (M / ε)
  have h1 := hM n
  rw [orbit_ofReal_zero, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 := realOrbit_ge (1 / 4 + ε) n
  have h3 : (n : ℝ) * ε ≤ M := by
    have : (n : ℝ) * (1 / 4 + ε - 1 / 4) = n * ε := by ring
    linarith [le_abs_self (realOrbit (1 / 4 + ε) n)]
  have h4 : M < n * ε := by
    rwa [div_lt_iff₀ hε] at hn
  linarith

/-- **`1/4` lies on the boundary of the Mandelbrot set.** -/
theorem quarter_mem_frontier : quarter ∈ frontier MandelbrotSet := by
  refine ⟨subset_closure quarter_mem_mandelbrotSet, ?_⟩
  rw [interior_eq_compl_closure_compl, mem_compl_iff, not_not]
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨((1 / 4 + ε / 2 : ℝ) : ℂ), hball ?_, quarter_add_not_mem (by positivity)⟩
  rw [mem_ball, dist_eq_norm]
  have : ((1 / 4 + ε / 2 : ℝ) : ℂ) - quarter = ((ε / 2 : ℝ) : ℂ) := by simp [quarter]
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith

theorem hasIndifferentCycle_quarter : HasIndifferentCycle quarter :=
  ⟨1, one_pos, 1 / 2, by rw [Function.iterate_one]; exact fc_quarter_half,
    by rw [Function.iterate_one, deriv_fc_quarter, norm_one]⟩

/-- **An irrationally indifferent cycle is an indifferent cycle** in the sense of `BoundarySplit.lean`: the
class `neutral` of a faithful dictionary lies in the parameters with an indifferent cycle. -/
theorem IrrationallyIndifferent.hasIndifferentCycle {c : ℂ} (h : IrrationallyIndifferent c) :
    HasIndifferentCycle c := by
  obtain ⟨n, hn, z, hz, θ, -, hd⟩ := h
  refine ⟨n, hn, z, hz, ?_⟩
  rw [hd]
  have : 2 * π * Complex.I * (θ : ℂ) = ((2 * π * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

end

end MLC.Research.WDY
