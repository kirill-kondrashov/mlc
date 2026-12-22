import Mlc.Research.LevelGeometry

/-!
# The comparison route (V.6.3): from charts of bounded dilatation to Lemma VT

`LevelGeometry.VirtualComparison` asks, from a bound `B` on the virtual tower of a virtual boundary
parameter `c`, for a connected nest `D` in `M` around `c` and a constant `Kd` with
`mod(virtual level k) ≤ Kd · mod(annulus k of D)` for every `k` (extremal widths of `C¹` loops).
`LevelGeometry.virtualTransfer` derives Lemma VT from it. This module reduces the comparison to the
existence of charts, which is the form in which Lyubich's phase–parameter relation is used.

* `PhaseChartData c L D K`: for every level `k`, a `C¹` embedding `φ_k` of dilatation at most `K`,
  defined near the closure of the range domain `V_k` of the level, that sends the annulus of the
  level into the `k`-th annulus of the nest, `V_k` into the `k`-th piece, and whose image of the
  filled set `K_k` contains the closure of the next piece. It is the *inverse* of the
  phase–parameter map: the parameter annulus carries an image of the whole virtual annulus.
* `comparison_of_charts`: such charts give the comparison with `Kd = K` (the quasi-invariance of the
  extremal width, `extWidth_loopFamily_le_map`).
* `virtualComparison_of_charts`, `virtualTransfer_of_charts`: the dictionary-level statements, with
  Lemma VT as consequence.
* `lambda_dilatation_round`, `bootstrap_counterexample_lambda`: the dilatation `(R + r)/(R - r)` of a
  holomorphic motion over a disc of radius `R` at a parameter at distance `r` from its center is
  `collarDilatation a`, `a = log (R/r) / 2π` the modulus of the collar; the recursion
  `a_{k+1} ≥ (1/B) / collarDilatation a_k` has a positive summable solution as soon as `2π/B < 1`.
  So the λ-lemma route fails to give divergent moduli for a degeneration bound `B > 2π`.
* `bootstrap_counterexample`: a dilatation bound that depends on the previous parameter modulus,
  like `K_k ≤ max 1 (1/a_k)`, does not give divergent moduli. The recursion
  `a_{k+1} ≥ (1/B) / K_k` is solved by the summable sequence `a_k = b^k`, `b = 1/B < 1`. A bound on
  the dilatation that is independent of the parameter annuli is therefore part of the comparison,
  and it is the content of the phase–parameter relation: a holomorphic motion of the virtual hull
  over the parameter annulus with a dilatation controlled by the dynamical side.

What is not proved: the existence of the nest, of the charts, and of the uniform dilatation. The
phase–parameter map of the virtual levels (the holomorphic motion of the Cantor small Julia sets and
the critical value over the parameter pieces) is not defined in the repository, and the chart is a
`C¹` embedding where the dynamics gives a quasiconformal one.
-/

namespace MLC.Research.WV2

open MLC.Research MeasureTheory ENNReal Set
open scoped Real

noncomputable section

/-- **Charts of bounded dilatation from the virtual annuli into the parameter annuli.** -/
structure PhaseChartData (c : ℂ) (L : LevelTower)
    (D : ConnectedNest MLC.Quadratic.MandelbrotSet c) (K : ℝ) where
  dom : ℕ → Set ℂ
  chart : ℕ → ℂ → ℂ
  qc : ∀ k, QcEmbedding (dom k) (chart k) K
  measurable : ∀ k, Measurable (chart k)
  target_open : ∀ k, IsOpen (L.target k)
  target_compact : ∀ k, IsCompact (closure (L.target k))
  target_subset : ∀ k, closure (L.target k) ⊆ dom k
  annulus_to_annulus : ∀ k, chart k '' (L.target k \ L.filled k) ⊆ D.annulus k
  filled_covers : ∀ k, closure (D.piece (k + 1)) ⊆ chart k '' L.filled k
  target_to_piece : ∀ k, chart k '' L.target k ⊆ D.piece k

/-- **Charts of dilatation at most `K` give the comparison with `Kd = K`**: the modulus of the
virtual level `k` is at most `K` times the modulus of the `k`-th annulus of the nest. -/
theorem comparison_of_charts {c : ℂ} {L : LevelTower}
    {D : ConnectedNest MLC.Quadratic.MandelbrotSet c} {K : ℝ} (hK : 0 < K)
    (h : PhaseChartData c L D K) (k : ℕ) :
    L.modulus k ≤ ENNReal.ofReal K * extWidth volume (D.loops k) :=
  extWidth_loopFamily_le_map (h.qc k) hK (h.measurable k) (h.target_open k)
    (h.target_compact k) (h.target_subset k)
    (sdiff_subset.trans (subset_closure.trans (h.target_subset k))) (Or.inr sdiff_subset)
    (h.annulus_to_annulus k) (h.filled_covers k) (h.target_to_piece k)

/-- **The virtual comparison from charts.** If at every boundary parameter of the virtual Molecule
with a bounded virtual tower there are a nest and charts of bounded dilatation from the level
annuli, the virtual comparison holds. -/
theorem virtualComparison_of_charts (LG : LevelGeometry)
    (h : ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
      LG.toGeometry.IsVirtual c → ∀ B : ℝ, 0 < B →
      (∃ T, LG.toGeometry.vtower c = some T ∧ ∀ k, T.width k ≤ B) →
        ∃ L : LevelTower, LG.vlevels c = some L ∧
          ∃ (D : ConnectedNest MLC.Quadratic.MandelbrotSet c) (K : ℝ), 0 < K ∧
            Nonempty (PhaseChartData c L D K)) :
    LG.VirtualComparison := by
  intro c hc hi hv B hB hbd
  obtain ⟨L, hL, D, K, hK, ⟨P⟩⟩ := h c hc hi hv B hB hbd
  exact ⟨L, hL, D, K, hK, fun k => comparison_of_charts hK P k⟩

/-- **Lemma VT from charts.** -/
theorem virtualTransfer_of_charts (LG : LevelGeometry)
    (h : ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
      LG.toGeometry.IsVirtual c → ∀ B : ℝ, 0 < B →
      (∃ T, LG.toGeometry.vtower c = some T ∧ ∀ k, T.width k ≤ B) →
        ∃ L : LevelTower, LG.vlevels c = some L ∧
          ∃ (D : ConnectedNest MLC.Quadratic.MandelbrotSet c) (K : ℝ), 0 < K ∧
            Nonempty (PhaseChartData c L D K)) :
    LG.toGeometry.VirtualTransfer :=
  LG.virtualTransfer (virtualComparison_of_charts LG h)

/-! ### A dilatation that depends on the previous modulus does not suffice -/

/-- **The bootstrap does not close.** Let `0 < b < 1` (`b = 1/B` for a degeneration bound
`B > 1`). The recursion `a_{k+1} ≥ b / max 1 (1 / a_k)` (the parameter modulus at level `k + 1` is at
least the dynamical modulus `b` divided by a dilatation that is at most `max 1 (1/a_k)`, a bound
that worsens as the previous parameter annulus gets thin) has the positive summable solution
`a_k = b^k`. So divergence of the moduli cannot be derived from the collar-dependent bound of the
dilatation alone. -/
theorem bootstrap_counterexample {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ (∀ k, b / max 1 (1 / a k) ≤ a (k + 1)) ∧ Summable a := by
  refine ⟨fun k => b ^ k, fun k => pow_pos hb0 k, fun k => ?_, summable_geometric_of_lt_one hb0.le hb1⟩
  have h1 : 1 ≤ 1 / b ^ k := by
    rw [le_div_iff₀ (pow_pos hb0 k)]
    simpa using pow_le_one₀ hb0.le hb1.le
  have h2 : (fun k : ℕ => b ^ k) (k + 1) = b ^ k * b := pow_succ b k
  rw [max_eq_right h1, h2]
  have : 0 < b ^ k := pow_pos hb0 k
  apply le_of_eq
  field_simp


/-- The dilatation `(1 + e^{-2π a}) / (1 - e^{-2π a}) = coth (π a)` of the holomorphic motion over
a disc, at a point that lies inside a collar of modulus `a`. -/
def collarDilatation (a : ℝ) : ℝ := (1 + Real.exp (-(2 * π * a))) / (1 - Real.exp (-(2 * π * a)))

lemma collarDilatation_pos {a : ℝ} (ha : 0 < a) : 0 < collarDilatation a := by
  have h1 : Real.exp (-(2 * π * a)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have := Real.pi_pos
    nlinarith
  unfold collarDilatation
  exact div_pos (by positivity) (by linarith)

/-- **The dilatation of the λ-lemma in round coordinates.** A holomorphic motion over the disc of
radius `R` extends to a quasiconformal map whose dilatation at a parameter at distance `r < R` from
the center is at most `(R + r) / (R - r)` (Sullivan–Thurston, Bers–Royden, Slodkowski, not
formalized); with the collar modulus `a = log (R / r) / 2π` this is `collarDilatation a`. -/
theorem lambda_dilatation_round {R r : ℝ} (hr : 0 < r) (hrR : r < R) :
    (R + r) / (R - r) = collarDilatation (Real.log (R / r) / (2 * π)) := by
  have hR : 0 < R := hr.trans hrR
  have hπ := Real.pi_pos
  unfold collarDilatation
  have h1 : -(2 * π * (Real.log (R / r) / (2 * π))) = -Real.log (R / r) := by
    have : (2 * π) ≠ 0 := by positivity
    field_simp
  rw [h1, Real.exp_neg, Real.exp_log (by positivity)]
  have hRr : R - r ≠ 0 := (sub_pos.2 hrR).ne'
  field_simp

/-- **The λ-lemma bootstrap does not close in the degenerate regime.** Let `0 < b` with
`2π b < 1` (`b = 1/B` for a degeneration bound `B > 2π`). The recursion
`a_{k+1} ≥ b / collarDilatation a_k` (the parameter modulus at level `k + 1` is at least the
dynamical modulus `b` divided by the dilatation that the λ-lemma gives for the collar of level `k`)
has the positive summable solution `a_0 = 1`, `a_{k+1} = b (1 - e^{-2π a_k}) / (1 + e^{-2π a_k})`.
So the comparison constant `Kd` cannot be obtained from the λ-lemma alone when the virtual levels
are degenerate. -/
theorem bootstrap_counterexample_lambda {b : ℝ} (hb0 : 0 < b) (hb : 2 * π * b < 1) :
    ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ (∀ k, b / collarDilatation (a k) ≤ a (k + 1)) ∧ Summable a := by
  have hπ := Real.pi_pos
  let step : ℝ → ℝ := fun x =>
    b * ((1 - Real.exp (-(2 * π * x))) / (1 + Real.exp (-(2 * π * x))))
  have hstep_pos : ∀ x, 0 < x → 0 < step x := by
    intro x hx
    have h1 : Real.exp (-(2 * π * x)) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith
    exact mul_pos hb0 (div_pos (by linarith) (by positivity))
  have hstep_le : ∀ x, 0 < x → step x ≤ 2 * π * b * x := by
    intro x hx
    have h0 : 0 < Real.exp (-(2 * π * x)) := Real.exp_pos _
    have h1 : 1 - Real.exp (-(2 * π * x)) ≤ 2 * π * x := by
      have := Real.add_one_le_exp (-(2 * π * x))
      linarith
    have h2 : (1 - Real.exp (-(2 * π * x))) / (1 + Real.exp (-(2 * π * x))) ≤ 2 * π * x := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : 0 < 2 * π * x := by positivity
      nlinarith [mul_pos h3 h0]
    calc step x = b * ((1 - Real.exp (-(2 * π * x))) / (1 + Real.exp (-(2 * π * x)))) := rfl
      _ ≤ b * (2 * π * x) := mul_le_mul_of_nonneg_left h2 hb0.le
      _ = 2 * π * b * x := by ring
  let a : ℕ → ℝ := fun k => step^[k] 1
  have hapos : ∀ k, 0 < a k := by
    intro k
    induction k with
    | zero => simp [a]
    | succ k ih =>
      show 0 < step^[k + 1] 1
      rw [Function.iterate_succ_apply']
      exact hstep_pos _ ih
  have hasucc : ∀ k, a (k + 1) = step (a k) := fun k => Function.iterate_succ_apply' step k 1
  refine ⟨a, hapos, fun k => ?_, ?_⟩
  · rw [hasucc]
    have hpos := hapos k
    have h1 : Real.exp (-(2 * π * a k)) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith
    unfold collarDilatation
    simp only [step]
    rw [div_div_eq_mul_div]
    apply le_of_eq
    field_simp
  · have hgeo : ∀ k, a k ≤ (2 * π * b) ^ k := by
      intro k
      induction k with
      | zero => simp [a]
      | succ k ih =>
        rw [hasucc, pow_succ]
        calc step (a k) ≤ 2 * π * b * a k := hstep_le _ (hapos k)
          _ ≤ 2 * π * b * (2 * π * b) ^ k := by gcongr
          _ = (2 * π * b) ^ k * (2 * π * b) := by ring
    exact Summable.of_nonneg_of_le (fun k => (hapos k).le) hgeo
      (summable_geometric_of_lt_one (by positivity) hb)

/-- **A width bound is a modulus bound.** For a level tower the modulus of the level `k` is the
reciprocal of its width (`LevelTower.modulus_eq`), so `W_k ≤ B` gives `mod(level k) ≥ 1/B`: the step
from a bound on the virtual tower to moduli bounded below that precedes the comparison with the
nest (`LevelGeometry.virtualNest`). -/
theorem modulus_ge_of_width_le (L : LevelTower) {B : ℝ} (hB : 0 < B) {k : ℕ}
    (h : L.width k ≤ B) : ENNReal.ofReal B⁻¹ ≤ L.modulus k := by
  rw [L.modulus_eq k]
  calc ENNReal.ofReal B⁻¹ = (ENNReal.ofReal B)⁻¹ := ENNReal.ofReal_inv_of_pos hB
    _ ≤ (ENNReal.ofReal (L.width k))⁻¹ := ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal h)

end

end MLC.Research.WV2
