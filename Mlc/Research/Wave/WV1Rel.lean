import Mlc.Research.Wave.WV1Stmts
import Mlc.Research.Wave.WV1Distort
/-!
# The relative exponential bound from a Teichmüller comparison

`WV1Stmts.lean` states the open lemma `V.2.3` in the relative form `RelExpGrowth`
(`W_{s'} ≤ K (1 + W_s) Δ^{s' - s}` on the stretches of relative period at most `P₀`). This module
splits the relative form into the three geometric inputs of the Teichmüller contraction of
Dudko–Lyubich (arXiv:2309.02107, proof of Proposition 2.7), and proves the arithmetic that assembles
them. Nothing here defines a dilatation or a model: `κ s` is the dilatation of the best
quasiconformal comparison of the level `s` with a model, and the three inputs are the open
statements of the virtual case.

* **`TeichComparison T P₀ Δ c₀ B`** (data): a function `κ ≥ 0` with
  1. *contraction*: `κ (i + 1) ≤ Δ κ i` at the levels `i` of relative period at most `P₀` (the
     comparison at the level `i`, restricted to the next level, composed with one straightening of
     dilatation at most `Δ`);
  2. *standardization*: `κ s ≤ c₀ (1 + W_s)` (a level of width `W_s` has a comparison with a model of
     dilatation at most `c₀ (1 + W_s)`);
  3. *distortion*: `W_s ≤ κ s · B` (the quasi-invariance of the width: the models have widths at
     most `B`).
* **`TeichComparison.relExpGrowth`**: these give `RelExpGrowth T P₀ (c₀ B) Δ`.
* **`relExp_of_oneStep`**: the one-step form `1 + W_{i+1} ≤ D (1 + W_i)` on the levels of relative
  period at most `P₀` gives `RelExpGrowth T P₀ 1 D`.
* **`RelExpGrowth.mono`**: the constants may be enlarged.

The relative form with the factor `1 + W_s` (and not `W_s`) is what these inputs give and what
`WV1ChainBound.lean` consumes.
-/

namespace MLC.Research.WV1

open Finset

noncomputable section

/-- **Data of a Teichmüller comparison of the levels of a tower** on the stretches of relative period
at most `P₀`, with the contraction constant `Δ`, the standardization constant `c₀` and the bound
`B` of the model widths. `κ s` is the dilatation of the comparison of the level `s` with a model. -/
structure TeichComparison (T : WidthTower) (P₀ : ℕ) (Δ c₀ B : ℝ) where
  κ : ℕ → ℝ
  nonneg : ∀ s, 0 ≤ κ s
  Δ_nonneg : 0 ≤ Δ
  step : ∀ i, T.rel i ≤ P₀ → κ (i + 1) ≤ Δ * κ i
  standard : ∀ s, κ s ≤ c₀ * (1 + T.width s)
  dist : ∀ s, T.width s ≤ κ s * B

namespace TeichComparison

variable {T : WidthTower} {P₀ : ℕ} {Δ c₀ B : ℝ}

/-- The dilatation along a stretch of small relative period grows at most like `Δ^j`. -/
theorem κ_le_pow (h : TeichComparison T P₀ Δ c₀ B) {s s' : ℕ} (hss : s ≤ s')
    (hrel : ∀ i, s ≤ i → i < s' → T.rel i ≤ P₀) : h.κ s' ≤ Δ ^ (s' - s) * h.κ s := by
  have key : ∀ j, s + j ≤ s' → h.κ (s + j) ≤ Δ ^ j * h.κ s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := h.step (s + j) (hrel (s + j) (by omega) (by omega))
      calc h.κ (s + j + 1) ≤ Δ * h.κ (s + j) := h2
        _ ≤ Δ * (Δ ^ j * h.κ s) := mul_le_mul_of_nonneg_left h1 h.Δ_nonneg
        _ = Δ ^ (j + 1) * h.κ s := by ring
  have := key (s' - s) (by omega)
  have e : s + (s' - s) = s' := by omega
  rwa [e] at this

/-- **The relative exponential bound from a Teichmüller comparison.** -/
theorem relExpGrowth (h : TeichComparison T P₀ Δ c₀ B) : RelExpGrowth T P₀ (c₀ * B) Δ := by
  intro s s' hss hrel
  have hB : 0 < B := by
    by_contra hneg
    push_neg at hneg
    have h1 := h.dist 0
    have h2 := T.width_pos 0
    nlinarith [mul_nonneg (h.nonneg 0) (neg_nonneg.2 hneg)]
  have hW : 0 ≤ 1 + T.width s := by linarith [T.width_pos s]
  calc T.width s' ≤ h.κ s' * B := h.dist s'
    _ ≤ (Δ ^ (s' - s) * h.κ s) * B :=
        mul_le_mul_of_nonneg_right (h.κ_le_pow hss hrel) hB.le
    _ ≤ (Δ ^ (s' - s) * (c₀ * (1 + T.width s))) * B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h.standard s) (pow_nonneg h.Δ_nonneg _)) hB.le
    _ = c₀ * B * (1 + T.width s) * Δ ^ (s' - s) := by ring

end TeichComparison

/-- **The one-step form gives the relative form.** If `1 + W_{i+1} ≤ D (1 + W_i)` at the levels `i`
of relative period at most `P₀`, then `W_{s'} ≤ (1 + W_s) D^{s' - s}` on the stretches of small
relative period: the constants are `K = 1` and `Δ = D`. -/
theorem relExp_of_oneStep (T : WidthTower) {P₀ : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hstep : ∀ i, T.rel i ≤ P₀ → 1 + T.width (i + 1) ≤ D * (1 + T.width i)) :
    RelExpGrowth T P₀ 1 D := by
  intro s s' hss hrel
  have key : ∀ j, s + j ≤ s' → 1 + T.width (s + j) ≤ D ^ j * (1 + T.width s) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstep (s + j) (hrel (s + j) (by omega) (by omega))
      calc 1 + T.width (s + j + 1) ≤ D * (1 + T.width (s + j)) := h2
        _ ≤ D * (D ^ j * (1 + T.width s)) := mul_le_mul_of_nonneg_left h1 hD
        _ = D ^ (j + 1) * (1 + T.width s) := by ring
  have h3 := key (s' - s) (by omega)
  have e : s + (s' - s) = s' := by omega
  rw [e] at h3
  calc T.width s' ≤ 1 + T.width s' := by linarith
    _ ≤ D ^ (s' - s) * (1 + T.width s) := h3
    _ = 1 * (1 + T.width s) * D ^ (s' - s) := by ring

/-- **The constants of the relative form may be enlarged.** -/
theorem RelExpGrowth.mono {T : WidthTower} {P₀ : ℕ} {K K' Δ Δ' : ℝ}
    (h : RelExpGrowth T P₀ K Δ) (hK : 0 ≤ K) (hKK : K ≤ K') (hΔ : 0 ≤ Δ) (hΔΔ : Δ ≤ Δ') :
    RelExpGrowth T P₀ K' Δ' := by
  intro s s' hss hrel
  have hW : 0 ≤ 1 + T.width s := by linarith [T.width_pos s]
  calc T.width s' ≤ K * (1 + T.width s) * Δ ^ (s' - s) := h s s' hss hrel
    _ ≤ K' * (1 + T.width s) * Δ' ^ (s' - s) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hKK hW) (pow_le_pow_left₀ hΔ hΔΔ _)
          (pow_nonneg hΔ _)
        exact mul_nonneg (le_trans hK hKK) hW

/-- **Relative form for every bound of the relative periods, from comparisons.** If for every `P`
there is a Teichmüller comparison on the stretches of relative period at most `P`, the tower has
`RelExpAll`. -/
theorem relExpAll_of_comparisons (T : WidthTower)
    (h : ∀ P : ℕ, ∃ Δ c₀ B : ℝ, Nonempty (TeichComparison T P Δ c₀ B)) : RelExpAll T := by
  intro P
  obtain ⟨Δ, c₀, B, ⟨hc⟩⟩ := h P
  have hrel := hc.relExpGrowth
  have hB : 0 < B := by
    by_contra hneg
    push_neg at hneg
    have h1 := hc.dist 0
    have h2 := T.width_pos 0
    nlinarith [mul_nonneg (hc.nonneg 0) (neg_nonneg.2 hneg)]
  have hc₀ : 0 ≤ c₀ := by
    have h1 := hc.standard 0
    have h2 := hc.nonneg 0
    have h3 : 0 < 1 + T.width 0 := by linarith [T.width_pos 0]
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_nonneg (neg_nonneg.2 hneg.le) h3.le]
  refine ⟨max 1 (c₀ * B), max 1 Δ, le_max_left _ _, le_max_left _ _, ?_⟩
  exact hrel.mono (mul_nonneg hc₀ hB.le) (le_max_right _ _) hc.Δ_nonneg (le_max_right _ _)

end

end MLC.Research.WV1
