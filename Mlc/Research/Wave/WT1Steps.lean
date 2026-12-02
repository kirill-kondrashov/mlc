import Mlc.Research.Wave.WT1Inv
import Mlc.Research.Wave.WT1Shrink
/-!
# Small standalone steps of the tree (nodes T.2.2.2.1.1, T.2.2.4.1.1.2.*, T.2.1.2.3.2.2.1.1.2.*)

Elementary lemmas that the tree cites as separate steps of larger proofs:

* `extWidth_round_annulus`: the loop width of a round annulus is `log (R/r)/2π` (repository theorem);
* `loop_exists_mem_Icc`: times of a periodic loop reduce to `[0,1]`;
* `crossing_arg`: the crossing point of a ray at angle `θ ∈ (-π, π)` has argument `θ`;
* `ivt_cover_interval`: a continuous function going from below `y₁` to above `y₂` covers `[y₁, y₂]`
  by points of the segment where its value lies in `[y₁, y₂]`;
* `amgm_defect`, `agm_step`: one step of the arithmetic-geometric mean iteration (the quadratic
  convergence estimate behind the asymptotics of the Grötzsch modulus).

These are standalone elementary steps; the convergence of the AGM sequences and the elliptic
integral asymptotics themselves are left to the nodes that cite them.
-/

namespace MLC.Research.WT1

open Set Metric MeasureTheory Real

/-- **Round annuli**: the loop width of the open round annulus is `log (R/r) / 2π`. -/
theorem extWidth_round_annulus {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    extWidth volume (loopFamily (ball c R \ closedBall c r) (closedBall c r) (ball c R)) =
      ENNReal.ofReal (Real.log (R / r) / (2 * π)) :=
  extWidth_loopFamily_round_open hr hrR

/-- A time of a loop is equivalent to a time in `[0, 1]`. -/
theorem loop_exists_mem_Icc {γ : ℝ → ℂ} (h : IsLoop γ) (t : ℝ) :
    ∃ t' ∈ Icc (0 : ℝ) 1, γ t' = γ t :=
  h.exists_mem_Icc t

/-- The crossing point of a ray at angle `θ ∈ (-π, π)` has argument `θ` and lies in the slit
plane. -/
theorem crossing_arg {θ s : ℝ} (hθ : θ ∈ Ioo (-π) π) (hs : 0 < s) :
    (s : ℂ) * Complex.exp (θ * Complex.I) ∈ Complex.slitPlane ∧
      Complex.arg ((s : ℂ) * Complex.exp (θ * Complex.I)) = θ := by
  have harg : Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
    rw [Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩
  have h2 : Complex.arg ((s : ℂ) * Complex.exp (θ * Complex.I)) = θ := by
    rw [Complex.arg_real_mul _ hs, harg]
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨by rw [h2]; exact hθ.2.ne, ?_⟩, h2⟩
  exact mul_ne_zero (by exact_mod_cast hs.ne') (Complex.exp_ne_zero _)

/-- **Intermediate value, covering form.** If `ℓ` is continuous on the segment between `a` and `b`
with `ℓ a < y₁ ≤ y₂ < ℓ b`, then every `y ∈ [y₁, y₂]` is a value `ℓ t` at a point `t` of the segment
with `ℓ t ∈ [y₁, y₂]`. -/
theorem ivt_cover_interval {ℓ : ℝ → ℝ} {a b y₁ y₂ : ℝ} (hℓ : ContinuousOn ℓ (uIcc a b))
    (ha : ℓ a < y₁) (hb : y₂ < ℓ b) (h12 : y₁ ≤ y₂) :
    Icc y₁ y₂ ⊆ ℓ '' (uIcc a b ∩ ℓ ⁻¹' Icc y₁ y₂) := by
  intro y hy
  have hab : ℓ a ≤ ℓ b := by linarith
  have hyab : y ∈ uIcc (ℓ a) (ℓ b) := by
    rw [uIcc_of_le hab]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨t, ht, hty⟩ := intermediate_value_uIcc hℓ hyab
  exact ⟨t, ⟨ht, by rw [mem_preimage, hty]; exact hy⟩, hty⟩

/-- The defect of the arithmetic-geometric mean inequality: `(a+b)/2 - √(ab) = (√a - √b)²/2`. -/
theorem amgm_defect {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / 2 - Real.sqrt (a * b) = (Real.sqrt a - Real.sqrt b) ^ 2 / 2 := by
  have h1 : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
  have h2 := Real.sq_sqrt ha
  have h3 := Real.sq_sqrt hb
  have e : (Real.sqrt a - Real.sqrt b) ^ 2 =
      Real.sqrt a ^ 2 + Real.sqrt b ^ 2 - 2 * (Real.sqrt a * Real.sqrt b) := by ring
  rw [h1, e, h2, h3]
  ring

/-- **One step of the arithmetic-geometric mean iteration**: for `0 < b ≤ a` the new means satisfy
`b ≤ √(ab) ≤ (a+b)/2 ≤ a` and `(a+b)/2 - √(ab) ≤ (a-b)²/(8 √(ab))` (quadratic convergence). -/
theorem agm_step {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ a ∧
      (a + b) / 2 - Real.sqrt (a * b) ≤ (a - b) ^ 2 / (8 * Real.sqrt (a * b)) := by
  have ha : 0 < a := hb.trans_le hba
  have hdef := amgm_defect ha.le hb.le
  refine ⟨?_, ?_, by linarith, ?_⟩
  · exact Real.le_sqrt_of_sq_le (by nlinarith)
  · have : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 / 2 := by positivity
    linarith
  · obtain ⟨x, hx, rfl⟩ : ∃ x, 0 < x ∧ a = x ^ 2 :=
      ⟨Real.sqrt a, Real.sqrt_pos.2 ha, (Real.sq_sqrt ha.le).symm⟩
    obtain ⟨y, hy, rfl⟩ : ∃ y, 0 < y ∧ b = y ^ 2 :=
      ⟨Real.sqrt b, Real.sqrt_pos.2 hb, (Real.sq_sqrt hb.le).symm⟩
    have hs : Real.sqrt (x ^ 2 * y ^ 2) = x * y := by
      rw [← mul_pow, Real.sqrt_sq (mul_pos hx hy).le]
    rw [hs, le_div_iff₀ (by positivity)]
    have key : (x ^ 2 - y ^ 2) ^ 2 - ((x ^ 2 + y ^ 2) / 2 - x * y) * (8 * (x * y)) =
        (x - y) ^ 4 := by ring
    have h4 : 0 ≤ (x - y) ^ 4 := by positivity
    linarith

end MLC.Research.WT1
