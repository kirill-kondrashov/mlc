import Mlc.Research.Wave.WTCGroupoid
import Mlc.Research.Wave.WTCRecord
/-!
# From a linear dilatation bound to the one-step form and the cap

In the abstract model of `WTCGroupoid.lean` the renormalization orbit `x_k = R^k (a 0)` is
conjugate to the model `a_k` with dilatation at most `Δ^k`, so its width is at most `w₀ Δ^k`: an
exponential bound and nothing about consecutive levels (`alternatingTower_not_oneStep`). The one-step
form needs one more statement, which this module isolates.

* **`width_succ_le_of_dilatation`**: if `x_k` is conjugate to the model `a_k` with dilatation `K'`,
  then `W(x_{k+1}) ≤ K' Δ w₀`: restrict the conjugacy and compose with the model step.
* **`growth_with_ceiling_of_dilatation`**: **linear dilatation** (the hybrid conjugacy of the level
  `k` to the model has dilatation at most `max B (c W(x_k))`: above a threshold the dilatation
  to the model is at most linear in the degeneration of the level) gives the one-step bound with
  a ceiling `W(x_{k+1}) ≤ max (Δ w₀ B) (Δ w₀ c · W(x_k))`.
* **`jumpCap_of_dilatation_bound`**, **`aPrioriBounds_of_dilatation_bound`**: for the tower of
  widths, the ceiling form is the cap on the jumps (`WidthTower.exists_jumpCap_iff`), and with the
  linear dichotomy it gives a priori bounds.

What is not proved is the linear dilatation bound itself, a quantitative form of the compactness
lemma of Avila–Lyubich (Lemma 2.6): two germs of modulus at least `ε₀` are `(C, ε)`-close with
`C = C(ε₀, ε)`. It is not in the literature in this form, and it concerns the Teichmüller distance
to the model, which is not controlled by the width of one annulus in general (the distance is
a supremum over all curve families); see the nodes `TC.2.2.1.*`.
-/

namespace MLC.Research.WTC

open Finset MLC.Research

noncomputable section

section Model

variable {X : Type*} (G : ConjGroupoid X) {R : X → X} {W : X → ℝ}

/-- **The next width from a conjugacy to the model.** If `x_k = R^k (a 0)` is conjugate to `a_k`
with dilatation `K'` and the model step has displacement `Δ`, then
`W(x_{k+1}) ≤ K' Δ w₀`. -/
theorem width_succ_le_of_dilatation (hR : G.Restricts G R) (hW : G.QuasiInvariant W) (a : ℕ → X)
    {Δ w₀ : ℝ} (hstep : ∀ k, G.Conj (R (a k)) (a (k + 1)) Δ) (hw : ∀ k, W (a k) ≤ w₀) {k : ℕ}
    {K' : ℝ} (hK : G.Conj (R^[k] (a 0)) (a k) K') :
    W (R^[k + 1] (a 0)) ≤ K' * Δ * w₀ := by
  have h1 : G.Conj (R (R^[k] (a 0))) (a (k + 1)) (K' * Δ) :=
    G.trans (hR hK) (hstep k)
  have h2 := hW h1
  have h3 : W (a (k + 1)) ≤ w₀ := hw _
  have hKΔ : 0 ≤ K' * Δ :=
    mul_nonneg (zero_le_one.trans (G.one_le hK)) (zero_le_one.trans (G.one_le (hstep k)))
  rw [Function.iterate_succ_apply']
  calc W (R (R^[k] (a 0))) ≤ K' * Δ * W (a (k + 1)) := h2
    _ ≤ K' * Δ * w₀ := mul_le_mul_of_nonneg_left h3 hKΔ

/-- **Linear dilatation gives the one-step bound with a ceiling.** If for every `k` the orbit point
`x_k` is conjugate to the model `a_k` with dilatation at most `max B (c W(x_k))`, the model step has
displacement `Δ` and the model widths are at most `w₀`, then
`W(x_{k+1}) ≤ max (Δ w₀ B) (Δ w₀ c · W(x_k))`. -/
theorem growth_with_ceiling_of_dilatation (hR : G.Restricts G R) (hW : G.QuasiInvariant W)
    (hW0 : ∀ x, 0 ≤ W x) (a : ℕ → X) {Δ w₀ : ℝ} (hstep : ∀ k, G.Conj (R (a k)) (a (k + 1)) Δ)
    (hw : ∀ k, W (a k) ≤ w₀) {B c : ℝ}
    (hKL : ∀ k, ∃ K', G.Conj (R^[k] (a 0)) (a k) K' ∧ K' ≤ max B (c * W (R^[k] (a 0)))) (k : ℕ) :
    W (R^[k + 1] (a 0)) ≤ max (Δ * w₀ * B) (Δ * w₀ * c * W (R^[k] (a 0))) := by
  obtain ⟨K', hK, hK'⟩ := hKL k
  have h1 := width_succ_le_of_dilatation G hR hW a hstep hw hK
  have hΔ0 : 0 ≤ Δ := zero_le_one.trans (G.one_le (hstep 0))
  have hw0 : 0 ≤ w₀ := (hW0 (a 0)).trans (hw 0)
  have hΔw : 0 ≤ Δ * w₀ := mul_nonneg hΔ0 hw0
  have h2 : K' * Δ * w₀ ≤ max B (c * W (R^[k] (a 0))) * Δ * w₀ := by
    have := mul_le_mul_of_nonneg_right hK' hΔ0
    exact mul_le_mul_of_nonneg_right this hw0
  refine h1.trans (h2.trans ?_)
  rcases le_total B (c * W (R^[k] (a 0))) with h | h
  · rw [max_eq_right h]
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    ring
  · rw [max_eq_left h]
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    ring

end Model

/-- **The linear-dilatation bound is a cap on the jumps.** For a width tower whose widths are those
of the orbit of the model, the one-step bound with a ceiling is the cap on the jumps
(`WidthTower.exists_jumpCap_iff`). -/
theorem jumpCap_of_dilatation_bound {X : Type*} (G : ConjGroupoid X) {R : X → X}
    (hR : G.Restricts G R) {W : X → ℝ} (hW : G.QuasiInvariant W) (hW0 : ∀ x, 0 ≤ W x)
    (a : ℕ → X) {Δ w₀ : ℝ} (hstep : ∀ k, G.Conj (R (a k)) (a (k + 1)) Δ)
    (hw : ∀ k, W (a k) ≤ w₀) {B c : ℝ}
    (hKL : ∀ k, ∃ K', G.Conj (R^[k] (a 0)) (a k) K' ∧ K' ≤ max B (c * W (R^[k] (a 0))))
    (T : WidthTower) (hT : ∀ n, T.width n = W (R^[n] (a 0))) :
    ∃ C₀ B₀ : ℝ, 0 < C₀ ∧ T.JumpCap C₀ B₀ := by
  refine (T.exists_jumpCap_iff).2 ⟨Δ * w₀ * c, Δ * w₀ * B, fun m => ?_⟩
  rw [hT (m + 1), hT m]
  exact growth_with_ceiling_of_dilatation G hR hW hW0 a hstep hw hKL m

/-- **A priori bounds from the linear-dilatation bound and the linear dichotomy.** -/
theorem aPrioriBounds_of_dilatation_bound {X : Type*} (G : ConjGroupoid X) {R : X → X}
    (hR : G.Restricts G R) {W : X → ℝ} (hW : G.QuasiInvariant W) (hW0 : ∀ x, 0 ≤ W x)
    (a : ℕ → X) {Δ w₀ : ℝ} (hstep : ∀ k, G.Conj (R (a k)) (a (k + 1)) Δ)
    (hw : ∀ k, W (a k) ≤ w₀) {B c : ℝ}
    (hKL : ∀ k, ∃ K', G.Conj (R^[k] (a 0)) (a k) K' ∧ K' ≤ max B (c * W (R^[k] (a 0))))
    (T : WidthTower) (hT : ∀ n, T.width n = W (R^[n] (a 0))) (hD : T.LinearDichotomy) :
    T.APrioriBounds := by
  obtain ⟨C₀, B₀, hC, hJ⟩ := jumpCap_of_dilatation_bound G hR hW hW0 a hstep hw hKL T hT
  exact T.aPrioriBounds_of_jumpCap hC hJ hD

/-- **The pure one-step form from the ceiling form and a lower bound on the widths.** -/
theorem oneStep_of_ceiling_of_lower_bound {T : WidthTower} {Δ B w_lo : ℝ} (hw : 0 < w_lo)
    (hlo : ∀ k, w_lo ≤ T.width k) (h : ∀ m, T.width (m + 1) ≤ max B (Δ * T.width m)) (m : ℕ) :
    T.width (m + 1) ≤ (|Δ| + |B| / w_lo) * T.width m := by
  have hm := hlo m
  have hpos := T.width_pos m
  have h1 : B ≤ |B| / w_lo * T.width m := by
    have : |B| / w_lo * w_lo ≤ |B| / w_lo * T.width m :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    rw [div_mul_cancel₀ _ hw.ne'] at this
    exact (le_abs_self B).trans this
  have h2 : Δ * T.width m ≤ |Δ| * T.width m := mul_le_mul_of_nonneg_right (le_abs_self Δ) hpos.le
  rcases le_max_iff.1 (h m) with hB | hΔ
  · calc T.width (m + 1) ≤ B := hB
      _ ≤ |B| / w_lo * T.width m := h1
      _ ≤ (|Δ| + |B| / w_lo) * T.width m := by
          have : 0 ≤ |Δ| * T.width m := by positivity
          nlinarith
  · calc T.width (m + 1) ≤ Δ * T.width m := hΔ
      _ ≤ |Δ| * T.width m := h2
      _ ≤ (|Δ| + |B| / w_lo) * T.width m := by
          have : 0 ≤ |B| / w_lo * T.width m := by positivity
          nlinarith

end

end MLC.Research.WTC
