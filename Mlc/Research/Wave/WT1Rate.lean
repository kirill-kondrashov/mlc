import Mlc.Research.Wave.WT1Shrink
import Mlc.Research.Wave.WT1Chart
/-!
# A quantitative shrinking rate from the modulus sum (node T.2.2.4)

The Grötzsch–Teichmüller bound of the repository (`ConnectedNest.sum_extWidth_loops_le`) says: while
the closure of the piece `n` reaches distance `δ` from `c`, the loop widths of the first `n` annuli
add up to at most `2π log (4 (R + δ) / δ) / (log 2)²`. Solving for `δ` gives an explicit rate.

* **`shrink_rate`**: with `κ = (log 2)² / 2π`, if the first `n` annuli have total loop width at least
  `s` then `closure (D.piece n) ⊆ closedBall c (8 R exp (-κ s))`, where `closure (D.piece 0)` lies in
  `closedBall c R`. The size of the piece decays exponentially in the total modulus.
* **`shrink_geometric`**: if every annulus has loop width at least `ε` (bounded geometry of the
  parameter annuli, the output of the transfer of nodes T.2.2.1 and T.2.2.2), the pieces shrink
  geometrically: `closure (D.piece n) ⊆ closedBall c (8 R exp (-κ n ε))`.
* **`shrink_geometric_of_chart`**: the dynamical form. If a `C¹` chart of dilatation `K` carries the
  parameter nest onto a dynamical nest whose annuli have loop width at least `ε` (an a priori bound),
  the parameter pieces shrink geometrically with rate `κ ε / K`.

Lower bounds for the widths are hypotheses here (the transfer supplies them); the constant `κ` comes
from the ring-metric argument of the repository and is not optimized.
-/

namespace MLC.Research.WT1

open MeasureTheory ENNReal Set Real Topology Metric

/-- **Exponential decay of the size of the pieces in the total modulus.** -/
theorem shrink_rate {S : Set ℂ} {c : ℂ} (D : ConnectedNest S c) {R : ℝ} (hR0 : 0 < R)
    (hR : closure (D.piece 0) ⊆ closedBall c R) {n : ℕ} {s : ℝ}
    (hs : ENNReal.ofReal s ≤ ∑ j ∈ Finset.range n, extWidth volume (D.loops j)) :
    closure (D.piece n) ⊆
      closedBall c (8 * R * Real.exp (-((Real.log 2) ^ 2 / (2 * π) * s))) := by
  intro z hz
  rw [mem_closedBall]
  by_contra hlt
  push_neg at hlt
  have hmono : closure (D.piece n) ⊆ closure (D.piece 0) :=
    antitone_nat_of_succ_le (f := fun m => closure (D.piece m)) D.closure_nested (Nat.zero_le n)
  have hδR : dist z c ≤ R := mem_closedBall.1 (hR (hmono hz))
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = dist z c := ⟨_, rfl⟩
  rw [← hδ] at hlt hδR
  have hδ0 : 0 < δ := lt_of_le_of_lt (by positivity) hlt
  have hsum := grotzsch_sum_bound D hδ0 hR hz hδ.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : 0 ≤ Real.log (4 * (R + δ) / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; nlinarith)
  have hconv : ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (4 * (R + δ) / δ)) /
        ENNReal.ofReal (Real.log 2) ^ 2 =
      ENNReal.ofReal (2 * π * Real.log (4 * (R + δ) / δ) / Real.log 2 ^ 2) := by
    rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * π by positivity),
      ← ENNReal.ofReal_pow hlog2.le,
      ENNReal.ofReal_div_of_pos (show 0 < Real.log 2 ^ 2 by positivity)]
  rw [hconv] at hsum
  have hs' := (ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg (by positivity) hL)
    (by positivity))).1 (hs.trans hsum)
  have h1 : s * Real.log 2 ^ 2 ≤ 2 * π * Real.log (4 * (R + δ) / δ) := by
    rwa [le_div_iff₀ (by positivity)] at hs'
  have h2 : Real.log 2 ^ 2 / (2 * π) * s ≤ Real.log (4 * (R + δ) / δ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [h1]
  have h3 : Real.log (4 * (R + δ) / δ) ≤ Real.log (8 * R / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le)
  have h4 : Real.exp (Real.log 2 ^ 2 / (2 * π) * s) ≤ 8 * R / δ :=
    calc Real.exp (Real.log 2 ^ 2 / (2 * π) * s) ≤ Real.exp (Real.log (8 * R / δ)) :=
          Real.exp_le_exp.2 (h2.trans h3)
      _ = 8 * R / δ := Real.exp_log (by positivity)
  rw [le_div_iff₀ hδ0] at h4
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at hlt
  nlinarith [h4, hlt]

/-- **Geometric shrinking under bounded geometry.** If every annulus of the nest has loop width at
least `ε`, then `closure (D.piece n) ⊆ closedBall c (8 R exp (-κ n ε))` with
`κ = (log 2)² / 2π`. -/
theorem shrink_geometric {S : Set ℂ} {c : ℂ} (D : ConnectedNest S c) {R ε : ℝ} (hR0 : 0 < R)
    (hR : closure (D.piece 0) ⊆ closedBall c R)
    (hw : ∀ j, ENNReal.ofReal ε ≤ extWidth volume (D.loops j)) (n : ℕ) :
    closure (D.piece n) ⊆
      closedBall c (8 * R * Real.exp (-((Real.log 2) ^ 2 / (2 * π) * (n * ε)))) := by
  refine shrink_rate D hR0 hR ?_
  calc ENNReal.ofReal (n * ε) = ∑ _j ∈ Finset.range n, ENNReal.ofReal ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    _ ≤ ∑ j ∈ Finset.range n, extWidth volume (D.loops j) :=
        Finset.sum_le_sum fun j _ => hw j

/-- **Geometric shrinking through a smooth chart.** A `C¹` chart `φ` of dilatation `K` carries the
parameter nest `D` onto a dynamical nest whose annuli have loop width at least `ε`; then every
annulus of `D` has loop width at least `ε / K` and the pieces of `D` shrink geometrically:
`closure (D.piece n) ⊆ closedBall c (8 R exp (-κ n ε / K))`. -/
theorem shrink_geometric_of_chart {S S' : Set ℂ} {c : ℂ} (D : ConnectedNest S c) {Ω : Set ℂ}
    {φ : ℂ → ℂ} {K : ℝ} (h : QcEmbedding Ω φ K) (hK : 0 < K) (hΩ : closure (D.piece 0) ⊆ Ω)
    (hS : φ '' D.piece 0 ∩ S' = φ '' (D.piece 0 ∩ S)) {R ε : ℝ} (hR0 : 0 < R)
    (hR : closure (D.piece 0) ⊆ closedBall c R)
    (hmod : ∀ j, ENNReal.ofReal ε ≤ extWidth volume ((D.map h hΩ hS).loops j)) (n : ℕ) :
    closure (D.piece n) ⊆
      closedBall c (8 * R * Real.exp (-((Real.log 2) ^ 2 / (2 * π) * (n * (ε / K))))) := by
  refine shrink_geometric D hR0 hR (fun j => ?_) n
  rw [ENNReal.ofReal_div_of_pos hK]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm]
  exact (hmod j).trans (extWidth_loops_map_le D h hK hΩ hS j)

end MLC.Research.WT1
