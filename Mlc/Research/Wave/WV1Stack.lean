import Mlc.Research.Stacking
import Mlc.Research.Wave.WV1ChainBound
/-!
# Stacked annuli at one distance

`Mlc/Research/Stacking.lean` proves the linear dichotomy from *stacked annuli* at every pair of
levels `(k, n)` (`LevelTower.linearDichotomy_of_stacked`). The recursion of the a priori bounds uses
the dichotomy at a single distance `n₀` (the halving alternative of `WV1ChainBound.lean`), so the
geometric hypothesis can be weakened to one distance. This module records the pair-level form:

* **`StackedPair L C c' A' k n`**: the pair `(k, n)` has a jump by `C` at `k + n`, or `p = period k n`
  pairwise disjoint measurable sub-annuli of the annulus of the level `k + n`, each of modulus at
  least `c' / (W_k + A' p)`. `LevelTower.StackedAnnuli` is the statement for all pairs
  (`stackedAnnuli_iff`).
* **`amplifies_or_jumps_of_stackedPair`**: a stacked pair gives the amplification or the jump for
  that pair (the proof of `amplifies_or_jumps_of_stacked` uses one pair only).
* **`halving_of_stackedAt`**: stacked annuli at the distance `n₀` with `c' 2^{n₀} ≥ 2` give the halving
  or jump alternative, and **`chain_bound_of_stacked`** the chain bound of `WV1ChainBound.lean`.

So the geometric content of Lemma D that the recursion consumes is the stacking at one distance: the
annulus of the level `k + n₀` contains `period k n₀ ≥ 2^{n₀}` disjoint sub-annuli of modulus at
least `c' / (W_k + A' p)`. Nothing here constructs the sub-annuli from dynamics.
-/

namespace MLC.Research.WV1

open MeasureTheory ENNReal Set Real Metric

noncomputable section

/-- **Stacked annuli at the pair `(k, n)`.** -/
def StackedPair (L : LevelTower) (C c' A' : ℝ) (k n : ℕ) : Prop :=
  L.Jumps C (k + n) ∨ ∃ B : Fin (L.period k n) → Set ℂ, (∀ i, MeasurableSet (B i)) ∧
    Pairwise (Function.onFun Disjoint B) ∧
    (∀ i, B i ⊆ L.target (k + n) \ L.filled (k + n)) ∧
    ∀ i, ENNReal.ofReal (c' / (L.width k + A' * L.period k n)) ≤
      extWidth volume (loopFamily (B i) (L.filled (k + n)) (L.target (k + n)))

theorem stackedAnnuli_iff (L : LevelTower) (C c' A' : ℝ) :
    L.StackedAnnuli C c' A' ↔ ∀ k n, StackedPair L C c' A' k n := Iff.rfl

/-- **A stacked pair gives the amplification or the jump for that pair.** -/
theorem amplifies_or_jumps_of_stackedPair (L : LevelTower) {C c' A' : ℝ} {k n : ℕ}
    (hc' : 0 < c') (hA' : 0 ≤ A') (h : StackedPair L C c' A' k n) :
    L.Amplifies c' (fun p => A' * p) k n ∨ L.Jumps C (k + n) := by
  rcases h with hj | ⟨B, hmeas, hdisj, hsub, hmod⟩
  · exact Or.inr hj
  · left
    have hWk := L.width_pos k
    have hWn := L.width_pos (k + n)
    have hAp : 0 ≤ A' * (L.period k n : ℝ) := mul_nonneg hA' (Nat.cast_nonneg _)
    have hden : 0 < L.width k + A' * L.period k n := by linarith
    have hx : 0 < c' / (L.width k + A' * L.period k n) := div_pos hc' hden
    have hsum : ((L.period k n : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (c' / (L.width k + A' * L.period k n)) ≤ L.modulus (k + n) := by
      have h1 := sum_extWidth_loopFamily_le (Finset.univ : Finset (Fin (L.period k n))) (B := B)
        (A := L.target (k + n) \ L.filled (k + n)) (K := L.filled (k + n))
        (O := L.target (k + n)) (fun i _ => hmeas i) (fun i _ j _ hij => hdisj hij)
        (fun i _ => hsub i)
      calc ((L.period k n : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (c' / (L.width k + A' * L.period k n))
          = ∑ _i : Fin (L.period k n),
              ENNReal.ofReal (c' / (L.width k + A' * L.period k n)) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∑ i, extWidth volume (loopFamily (B i) (L.filled (k + n)) (L.target (k + n))) :=
            Finset.sum_le_sum fun i _ => hmod i
        _ ≤ L.modulus (k + n) := h1
    rw [L.modulus_eq (k + n)] at hsum
    have h2 := ENNReal.le_inv_iff_mul_le.1 hsum
    have h3 : ENNReal.ofReal ((L.period k n : ℝ) *
        (c' / (L.width k + A' * L.period k n)) * L.width (k + n)) ≤ 1 := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast]
      exact h2
    have h4 := ENNReal.ofReal_le_one.1 h3
    have h5 : c' * (L.period k n : ℝ) * L.width (k + n) /
        (L.width k + A' * L.period k n) ≤ 1 := by
      calc c' * (L.period k n : ℝ) * L.width (k + n) / (L.width k + A' * L.period k n)
          = (L.period k n : ℝ) * (c' / (L.width k + A' * L.period k n)) * L.width (k + n) := by
            ring
        _ ≤ 1 := h4
    rw [div_le_one hden] at h5
    show c' * (L.period k n : ℝ) * L.width (k + n) - A' * (L.period k n : ℝ) ≤ L.width k
    linarith

/-- **Stacked annuli give the linear dichotomy (V.5.1, exact form).** If for every threshold `C` there
are constants `c' > 0`, `A' ≥ 0` such that every pair of levels is stacked, the linear dichotomy
holds, and, the error `A' p` being a function of the period, the dichotomy of the bounded subcase
(VD1) too. -/
theorem linearDichotomy_of_stackedPairs (L : LevelTower)
    (h : ∀ C : ℝ, 0 < C → ∃ c' : ℝ, 0 < c' ∧ ∃ A' : ℝ, 0 ≤ A' ∧
      ∀ k n, StackedPair L C c' A' k n) :
    L.LinearDichotomy ∧ L.Dichotomy := by
  have hlin : L.LinearDichotomy := fun C hC => by
    obtain ⟨c', hc', A', hA', hst⟩ := h C hC
    exact ⟨c', hc', A', hA', fun k n => amplifies_or_jumps_of_stackedPair L hc' hA' (hst k n)⟩
  exact ⟨hlin, hlin.toDichotomy⟩

/-- **Stacked annuli at one distance give the halving or jump alternative.** If for every `k` with
`k + n₀ < Lmax` the pair `(k, n₀)` is stacked with constants `c' > 0`, `A' ≥ 0` and
`c' 2^{n₀} ≥ 2`, then halving or jump holds at the distance `n₀` with the constant `2 A' / c'`. -/
theorem halving_of_stackedAt (L : LevelTower) {C c' A' : ℝ} {n₀ Lmax : ℕ} (hc' : 0 < c')
    (hA' : 0 ≤ A') (hcn : 2 ≤ c' * 2 ^ n₀)
    (h : ∀ k, k + n₀ < Lmax → StackedPair L C c' A' k n₀) :
    HalvingOrJump L.toWidthTower C (2 * A' / c') n₀ Lmax := by
  intro k hk
  rcases amplifies_or_jumps_of_stackedPair L hc' hA' (h k hk) with hA | hJ
  · exact Or.inl (L.toWidthTower.two_mul_le_of_amplifies hcn hA)
  · exact Or.inr hJ

/-- **The chain bound from stacked annuli at one distance.** The relative exponential bound on the
stretches of relative period at most `P₀`, the cap above `P₀`, and stacked annuli at one distance
give the bound of `chain_bound` along the chain of length `Lmax`. -/
theorem chain_bound_of_stacked (L : LevelTower) {Lmax n₀ j₀ P₀ : ℕ}
    {C₀ B₀ K Δ C c' A' : ℝ} (hC₀ : 0 < C₀) (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hn₀ : 0 < n₀)
    (hC : max C₀ 2 ≤ C) (hCΔ : Δ < C) (hj₀ : 2 * K < (C / Δ) ^ j₀) (hc' : 0 < c') (hA' : 0 ≤ A')
    (hcn : 2 ≤ c' * 2 ^ n₀)
    (hexp : ∀ s s' : ℕ, s ≤ s' → s' ≤ Lmax → (∀ i, s ≤ i → i < s' → L.rel i ≤ P₀) →
      L.width s' ≤ K * (1 + L.width s) * Δ ^ (s' - s))
    (hcap : ∀ m, m < Lmax → P₀ < L.rel m → L.Jumps C₀ m → L.width (m + 1) ≤ B₀)
    (hst : ∀ k, k + n₀ < Lmax → StackedPair L C c' A' k n₀) :
    ∀ s, s ≤ Lmax → L.width s ≤
      chainBound (chainM L.toWidthTower n₀ (2 * A' / c') B₀ C)
        (chainB₁ (chainM L.toWidthTower n₀ (2 * A' / c') B₀ C) C₀ B₀ K Δ) K Δ j₀ :=
  chain_bound L.toWidthTower hC₀ hK hΔ hn₀ hC hCΔ hj₀ hexp hcap
    (halving_of_stackedAt L hc' hA' hcn hst)

end

end MLC.Research.WV1
