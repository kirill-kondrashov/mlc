import Mlc.Research.RecordArgument
import Mlc.Research.Wave.WD2Alternatives
/-!
# Lemma D is neither too strong nor too weak: explicit constants

The relations of Lemma D (`WidthTower.LinearDichotomy`) to a priori bounds, with the constants of the
proofs written out.

* **D is implied by a priori bounds** (`amplifies_of_bound`, `jumpCap_of_bound`): a bound `B` of
  the degeneration gives the amplification with `c = 1` and `A = max B 0`, and a jump cap with the
  ceiling `B` for every threshold `C₀`.
* **D and G are equivalent to a priori bounds** (`aPrioriBounds_iff_dichotomy_and_cap`): for a
  tower, the linear dichotomy and the existence of a jump cap hold together exactly when the
  degeneration is bounded. The programme's two lemmas are thus the two halves of the conclusion.
* **The linear error is a period-independent threshold, with explicit constants**
  (`uniformThreshold_of_linear`, `linear_of_uniformThreshold`): `(c, A)` gives the threshold
  `Θ = 2A/c` with `c/2`, and `(c, Θ)` gives the error `A = c Θ`; this is the constant of Kahn's theorem
  (arXiv:math/0609045, Theorem 1.2: `ε` absolute, the threshold `M(p)` depends on `p`).
* **A weaker form** (`SuperOptimisticRecord`, `aPrioriBounds_of_superOptimisticRecord`): the
  amplification by every factor `M` with a threshold independent of the period, asked only at the
  record levels and with the wave alternative (iii), together with a jump cap, gives a priori bounds
  (Kahn–Kapiamba–Lyubich, arXiv:2606.27272, Lemma A, in its abstract form).

All statements are about the widths of a `WidthTower`; nothing is asserted about the dynamics.
-/

namespace MLC.Research.WD2

open MLC.Research Finset

noncomputable section

section Bound

variable {T : WidthTower}

/-- **D from a bound, with constants.** If `W_k ≤ B` for all `k`, the amplification holds at
every pair of levels with `c = 1` and `A = max B 0`. -/
theorem amplifies_of_bound {B : ℝ} (hB : ∀ k, T.width k ≤ B) (k n : ℕ) :
    T.Amplifies 1 (fun p => max B 0 * p) k n := by
  unfold WidthTower.Amplifies
  simp only
  have h1 : T.width (k + n) ≤ max B 0 := (hB (k + n)).trans (le_max_left _ _)
  have hp : (0 : ℝ) ≤ (T.period k n : ℝ) := Nat.cast_nonneg _
  have h2 := T.width_pos k
  nlinarith [mul_nonneg hp (sub_nonneg.2 h1)]

/-- **G from a bound, with constants.** If `W_k ≤ B` for all `k`, a jump by any factor `C₀` lands
below the ceiling `B`. -/
theorem jumpCap_of_bound {B : ℝ} (hB : ∀ k, T.width k ≤ B) (C₀ : ℝ) : T.JumpCap C₀ B :=
  fun m _ => hB (m + 1)

/-- **D and G are jointly equivalent to a priori bounds.** For a tower of degenerations, the linear
dichotomy together with a jump cap holds exactly when the degeneration is bounded. -/
theorem aPrioriBounds_iff_dichotomy_and_cap (T : WidthTower) :
    T.APrioriBounds ↔ T.LinearDichotomy ∧ ∃ C₀ B₀ : ℝ, 0 < C₀ ∧ T.JumpCap C₀ B₀ := by
  constructor
  · intro hb
    have hb' := hb
    obtain ⟨B, hB⟩ := hb'
    exact ⟨hb.linearDichotomy, 1, B, one_pos, jumpCap_of_bound hB 1⟩
  · rintro ⟨hD, C₀, B₀, hC, hJ⟩
    exact T.aPrioriBounds_of_jumpCap hC hJ hD

/-- **From the linear dichotomy to the period-independent threshold, with constants.** If the
amplification `c p W_{k+n} − A p ≤ W_k` or a jump holds at every pair, then the degeneration is at
most `Θ = 2A/c`, or `(c/2) p W_{k+n} ≤ W_k`, or the degeneration jumps. -/
theorem uniformThreshold_of_linear {C c A : ℝ} (hc : 0 < c)
    (h : ∀ k n, T.Amplifies c (fun p => A * p) k n ∨ T.Jumps C (k + n)) (k n : ℕ) :
    T.width (k + n) ≤ 2 * A / c ∨ c / 2 * (T.period k n : ℝ) * T.width (k + n) ≤ T.width k ∨
      T.Jumps C (k + n) := by
  rcases h k n with h1 | h1
  · by_cases hW : T.width (k + n) ≤ 2 * A / c
    · exact Or.inl hW
    · right; left
      push_neg at hW
      have hp : (0 : ℝ) ≤ (T.period k n : ℝ) := Nat.cast_nonneg _
      have h2 : 2 * A < T.width (k + n) * c := (div_lt_iff₀ hc).1 hW
      unfold WidthTower.Amplifies at h1
      simp only at h1
      nlinarith [mul_nonneg hp (le_of_lt (sub_pos.2 h2))]
  · exact Or.inr (Or.inr h1)

/-- **From the period-independent threshold to the linear dichotomy, with constants.** The
threshold `Θ` and the factor `c` give the error `A = c Θ`. -/
theorem linear_of_uniformThreshold {C c Θ : ℝ} (hc : 0 < c) (hΘ : 0 ≤ Θ)
    (h : ∀ k n, T.width (k + n) ≤ Θ ∨ c * (T.period k n : ℝ) * T.width (k + n) ≤ T.width k ∨
      T.Jumps C (k + n)) (k n : ℕ) :
    T.Amplifies c (fun p => c * Θ * p) k n ∨ T.Jumps C (k + n) := by
  have hp : (0 : ℝ) ≤ (T.period k n : ℝ) := Nat.cast_nonneg _
  have hWk := T.width_pos k
  rcases h k n with h1 | h1 | h1
  · left
    unfold WidthTower.Amplifies
    simp only
    nlinarith [mul_nonneg hp (mul_nonneg hc.le (sub_nonneg.2 h1))]
  · left
    unfold WidthTower.Amplifies
    simp only
    nlinarith [mul_nonneg hp (mul_nonneg hc.le hΘ)]
  · exact Or.inr h1

end Bound

/-- **D and G from a bound** (the edge of node D.1.1): a bound `B` of the degeneration gives the
linear dichotomy and, for every threshold `C₀`, a jump cap with the ceiling `B`. -/
theorem dichotomy_and_cap_of_bound {T : WidthTower} {B : ℝ} (hB : ∀ k, T.width k ≤ B) :
    T.LinearDichotomy ∧ ∀ C₀ : ℝ, T.JumpCap C₀ B :=
  ⟨(show T.APrioriBounds from ⟨B, hB⟩).linearDichotomy, jumpCap_of_bound hB⟩

/-- **The linear error is a period-independent threshold** (the edge of node D.1.2): the linear
dichotomy holds exactly when for every `C` there are `c > 0` and `Θ ≥ 0` such that at every pair
of levels the degeneration is at most `Θ`, or `c p W_{k+n} ≤ W_k`, or the degeneration jumps by
`C`. -/
theorem linearDichotomy_iff_threshold (T : WidthTower) :
    T.LinearDichotomy ↔ ∀ C : ℝ, 0 < C → ∃ c Θ : ℝ, 0 < c ∧ 0 ≤ Θ ∧ ∀ k n,
      T.width (k + n) ≤ Θ ∨ c * (T.period k n : ℝ) * T.width (k + n) ≤ T.width k ∨
        T.Jumps C (k + n) := by
  constructor
  · intro h C hC
    obtain ⟨c, hc, A, hA, hamp⟩ := h C hC
    exact ⟨c / 2, 2 * A / c, by positivity, by positivity, uniformThreshold_of_linear hc hamp⟩
  · intro h C hC
    obtain ⟨c, Θ, hc, hΘ, hth⟩ := h C hC
    exact ⟨c, hc, c * Θ, by positivity, linear_of_uniformThreshold hc hΘ hth⟩

/-- **Super-optimism at the record levels.** For all `C, M > 0` there are a threshold `Θ` and a
period `p₀` such that at every pair of levels `k`, `k + n` with `k + n` a record, `p(k, n) ≥ p₀` and
`W_{k+n} ≥ Θ`: amplification by `M`, or a jump by `C`, or the wave alternative (iii). The threshold
does not depend on the period. -/
def SuperOptimisticRecord (T : WidthTower) : Prop :=
  ∀ C M : ℝ, 0 < C → 0 < M → ∃ (Θ : ℝ) (p₀ : ℕ), ∀ k n, p₀ ≤ T.period k n →
    Θ ≤ T.width (k + n) → IsRecord T (k + n) →
      M * T.width (k + n) ≤ T.width k ∨ T.Jumps C (k + n) ∨ Wave T C (k + n)

/-- **A priori bounds from super-optimism at the records and a jump cap.** At the level `m` where
the degeneration is maximal on `[0, m₁]` (a record), amplification by `2` at a distance `n₀` with
`2^{n₀} ≥ p₀` is impossible, the wave is impossible, and a jump lands below the ceiling. -/
theorem aPrioriBounds_of_superOptimisticRecord (T : WidthTower) {C₀ B₀ : ℝ} (hC : 0 < C₀)
    (hJ : T.JumpCap C₀ B₀) (hS : SuperOptimisticRecord T) : T.APrioriBounds := by
  obtain ⟨Θ, p₀, hΘ⟩ := hS (max C₀ 2) 2 (lt_of_lt_of_le hC (le_max_left _ _)) two_pos
  have hC2 : 2 ≤ max C₀ 2 := le_max_right _ _
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, p₀ ≤ 2 ^ n₀ := ⟨p₀, (Nat.lt_two_pow_self).le⟩
  set B : ℝ := max (max (∑ j ∈ range n₀, T.width j) Θ) (B₀ / C₀) with hB
  refine ⟨B, fun m₁ => ?_⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (range (m₁ + 1)) T.width ⟨0, by simp⟩
  have hm1 : m ≤ m₁ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hWm : B < T.width m := lt_of_lt_of_le hlt (hmax m₁ (by simp))
  have hle : ∀ j ≤ m₁, T.width j ≤ T.width m := fun j hj => hmax j (by simp; omega)
  have hrec : IsRecord T m := fun j hj => hle j (by omega)
  have hn : n₀ ≤ m := by
    by_contra hcon
    push_neg at hcon
    have : T.width m ≤ ∑ j ∈ range n₀, T.width j :=
      Finset.single_le_sum (fun j _ => (T.width_pos j).le) (Finset.mem_range.2 hcon)
    have : (∑ j ∈ range n₀, T.width j) ≤ B := le_max_of_le_left (le_max_left _ _)
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, m = k + n₀ := ⟨m - n₀, by omega⟩
  have hper : p₀ ≤ T.period k n₀ := hn₀.trans (T.two_pow_le_period k n₀)
  have hΘm : Θ ≤ T.width (k + n₀) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hWm.le
  rcases hΘ k n₀ hper hΘm hrec with h1 | h1 | h1
  · have := hle k (by omega)
    have hpos := T.width_pos (k + n₀)
    linarith
  · have h1' : T.Jumps C₀ (k + n₀) := by
      unfold WidthTower.Jumps at h1 ⊢
      have hpos := T.width_pos (k + n₀)
      calc C₀ * T.width (k + n₀) ≤ max C₀ 2 * T.width (k + n₀) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
        _ ≤ _ := h1
    have h2 := hJ (k + n₀) h1'
    have h3 : T.width (k + n₀) ≤ B₀ / C₀ := by
      rw [le_div_iff₀ hC]
      unfold WidthTower.Jumps at h1'
      linarith
    have : B₀ / C₀ ≤ B := le_max_right _ _
    linarith
  · exact absurd h1 (not_wave_of_isRecord (by linarith) hrec)

/-- **Linear dichotomy gives super-optimism at the records.** With the constants `(c, A)` of the
dichotomy, the threshold `Θ = 2A/c + 1` and the period `p₀ = ⌈2M/c⌉` give the amplification by `M`
(or the jump) at every pair of levels with `p ≥ p₀` and `W_{k+n} ≥ Θ`. -/
theorem superOptimisticRecord_of_linearDichotomy {T : WidthTower} (h : T.LinearDichotomy) :
    SuperOptimisticRecord T := by
  intro C M hC hM
  obtain ⟨c, hc, A, hA, hamp⟩ := h C hC
  obtain ⟨p₀, hp₀⟩ := exists_nat_ge (2 * M / c)
  refine ⟨2 * A / c + 1, p₀, fun k n hp hW _ => ?_⟩
  rcases uniformThreshold_of_linear hc hamp k n with h1 | h1 | h1
  · exact absurd h1 (by linarith)
  · left
    have hWpos := T.width_pos (k + n)
    have hpc : M ≤ c / 2 * (T.period k n : ℝ) := by
      have : (p₀ : ℝ) ≤ (T.period k n : ℝ) := by exact_mod_cast hp
      have h2 : 2 * M / c ≤ (T.period k n : ℝ) := hp₀.trans this
      have := (div_le_iff₀ hc).1 h2
      linarith
    calc M * T.width (k + n) ≤ c / 2 * (T.period k n : ℝ) * T.width (k + n) :=
          mul_le_mul_of_nonneg_right hpc hWpos.le
      _ ≤ T.width k := h1
  · exact Or.inr (Or.inl h1)

end

end MLC.Research.WD2
