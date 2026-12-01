import Mathlib
import Mlc.Research.Wave.WG1Descent
/-!
# The induction of Dudko–Lyubich closes from four implications; the order of the constants

The induction of arXiv:2210.09280 (§10, Lemma "Induction" and Figure 27) runs over the levels from
deep to shallow with three statements at each level `m`:

* `A m`: the external parabolic rectangles of level `m` are absorbed by the pseudo-Siegel disk,
  `W⁺_{λ,ext,m}(J) ≤ 2 √K + O(1)`;
* `B m`: every grounded interval of the scale `L_{m+1} ≤ |J| ≤ L_m` has `W⁺_λ(J) ≤ 2 χ K`;
* `C m`: every combinatorial interval of level `m` has `W⁺_λ(I) ≤ K`;

and four implications between violations:

1. `¬ A m` gives, by the exponential boost of Corollary 7.3 (and the Calibration Lemma for Case 2), a
   violation of `B` on a deeper level (`a^{√K} ≫ 2 χ K`);
2. `¬ B m` gives `¬ A m` or a diving degeneration `> 1.5 χ K` (`W⁺ = W⁺_div ⊔ W⁺_ext`);
3. a diving degeneration gives, by the Calibration Lemma, `¬ C (m+1)` or a violation of `B` deeper
   (the size `1.5 χ^{3/2} K` beats `2 χ K` when `χ ≥ 2`);
4. `¬ C m` gives `¬ B m`, by the Amplification Theorem (the size `β K` beats `2 χ K` when `β > 2 χ`).

This module proves, with the geometric implications as hypotheses:

* `three_statement_induction`: the four implications and the deep base give `A m ∧ B m ∧ C m` for
  all `m`;
* the arithmetic of the order of choice: `exp_boost_sqrt_ge` (`t K ≤ exp (c √K)` for `K` large),
  `absorption_small` (`2 √K + C ≤ χ K / 2` for `K` large), `diving_from_external`,
  `calibration_gain`, and `induction_constants` (one threshold `K₀` depending on `χ`, `c`, `C`
  only);
* `lambda_beats_C`: in the Snake-Lair Lemma of §8 (`K ≫ λ ≫ κ ≫ β`) the window of `λ / 20` intervals
  contains `λ / (22 k)` Type-2 intervals with `k = k(β, κ)`, and `λ` is taken after `β, κ, k` and the
  Covering-Lemma constant `C`, so that `λ / (22 k) · C K ≥ β K`.

Not proved here: the four implications for any dynamical family (they are the Amplification Theorem,
the Calibration Lemma, Corollary 7.3 and the splitting of the outer family), and the base of the
induction. Whether the constants `χ`, `c`, `C` and `β` can be chosen independently of the relative
period `q` is the content of the open nodes of the decomposition.
-/

namespace MLC.Research.WG1

noncomputable section

/-- **The induction closes from the four implications.** `A`, `B`, `C` are the three statements
at each level and `Div m` is the diving degeneration at the level `m`. -/
theorem three_statement_induction {A B C Div : ℕ → Prop} (N : ℕ)
    (hbase : ∀ m, N ≤ m → A m ∧ B m ∧ C m)
    (I1 : ∀ m, ¬ A m → ∃ m', m < m' ∧ ¬ B m')
    (I2 : ∀ m, ¬ B m → ¬ A m ∨ Div m)
    (I3 : ∀ m, Div m → ¬ C (m + 1) ∨ ∃ m', m < m' ∧ ¬ B m')
    (I4 : ∀ m, ¬ C m → ¬ B m) :
    ∀ m, A m ∧ B m ∧ C m := by
  refine downward_induction (P := fun m => A m ∧ B m ∧ C m) N hbase ?_
  intro m ih
  have hA : A m := by
    by_contra h
    obtain ⟨m', hm', hB⟩ := I1 m h
    exact hB (ih m' hm').2.1
  have hB : B m := by
    by_contra h
    rcases I2 m h with h1 | h1
    · exact h1 hA
    · rcases I3 m h1 with h2 | ⟨m', hm', hB'⟩
      · exact h2 (ih (m + 1) (Nat.lt_succ_self m)).2.2
      · exact hB' (ih m' hm').2.1
  have hC : C m := by
    by_contra h
    exact I4 m h hB
  exact ⟨hA, hB, hC⟩

/-- **A boost `exp (c √K)` beats the linear size `t K`** once `K ≥ (6 t / c³)²`: the form `a^{√K}`
of the exponential boost against the threshold `2 χ K` (`t = 2 χ`, `a = exp c`). -/
theorem exp_boost_sqrt_ge {c t K : ℝ} (hc : 0 < c) (ht : 0 < t) (hK : (6 * t / c ^ 3) ^ 2 ≤ K) :
    t * K ≤ Real.exp (c * Real.sqrt K) := by
  have hK0 : 0 ≤ K := le_trans (sq_nonneg _) hK
  have h1 : 6 * t / c ^ 3 ≤ Real.sqrt K := (Real.le_sqrt (by positivity) hK0).2 hK
  have huK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0
  generalize Real.sqrt K = u at h1 huK ⊢
  have hu0 : 0 ≤ u := le_trans (by positivity) h1
  subst huK
  have h2 : (c * u) ^ 3 / 6 ≤ Real.exp (c * u) := by
    have := Real.pow_div_factorial_le_exp (x := c * u) (by positivity) 3
    norm_num [Nat.factorial] at this
    exact this
  have h4 : 6 * t ≤ c ^ 3 * u := by
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg u)
  have h3 : t * u ^ 2 ≤ (c * u) ^ 3 / 6 := by nlinarith [h5]
  exact h3.trans h2

/-- **The absorbed residual is small against `χ K`**: `2 √K + C ≤ χ K / 2` once `K ≥ (8 / χ)²` and
`K ≥ 4 C / χ`. -/
theorem absorption_small {χ C K : ℝ} (hχ : 0 < χ) (h1 : (8 / χ) ^ 2 ≤ K)
    (h2 : 4 * C / χ ≤ K) : 2 * Real.sqrt K + C ≤ χ * K / 2 := by
  have hK0 : 0 ≤ K := le_trans (sq_nonneg _) h1
  have h3 : 8 / χ ≤ Real.sqrt K := (Real.le_sqrt (by positivity) hK0).2 h1
  have huK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0
  generalize Real.sqrt K = u at h3 huK ⊢
  have hu0 : 0 ≤ u := le_trans (by positivity) h3
  subst huK
  have h4 : 8 ≤ χ * u := by
    rw [div_le_iff₀ hχ] at h3
    linarith
  have h5 : 4 * C ≤ χ * u ^ 2 := by
    rw [div_le_iff₀ hχ] at h2
    linarith
  have h6 := mul_le_mul_of_nonneg_left h4 hu0
  nlinarith [h6, h5]

/-- **Diving degeneration from the external bound.** If the whole family has width `W > 2 χ K`, is
the sum of an external part `E ≤ 2 √K + C` and a diving part `D` up to the additive constant `c₀` of
the splitting (`W ≤ E + D + c₀`, Lemma "ext famil" (A) of arXiv:2210.09280), and the total additive
error is at most `χ K / 2`, then `D > 1.5 χ K`. -/
theorem diving_from_external {W E D χ K C c₀ : ℝ} (hW : 2 * χ * K < W) (hsum : W ≤ E + D + c₀)
    (hE : E ≤ 2 * Real.sqrt K + C) (hsmall : 2 * Real.sqrt K + C + c₀ ≤ χ * K / 2) :
    3 / 2 * χ * K < D := by
  linarith

/-- **The calibration gain.** For `χ ≥ 2` the size `1.5 χ^{3/2} K` of the Calibration Lemma exceeds
the threshold `2 χ K`. -/
theorem calibration_gain {χ K : ℝ} (hχ : 2 ≤ χ) (hK : 0 < K) :
    2 * χ * K < 3 / 2 * (χ * Real.sqrt χ) * K := by
  have hχ0 : 0 < χ := by linarith
  have h1 : (4 / 3 : ℝ) < Real.sqrt χ := (Real.lt_sqrt (by norm_num)).2 (by nlinarith)
  have h2 : 0 < χ * K := mul_pos hχ0 hK
  nlinarith [mul_pos (show (0 : ℝ) < 3 / 2 * Real.sqrt χ - 2 by linarith) h2]

/-- **The order of choice of the constants.** Given the calibration constant `χ ≥ 2`, the rate
`c > 0` of the exponential boost (`a = exp c`) and the additive constant `C` of the absorption,
there is a threshold `K₀` such that for every `K ≥ K₀` the boost beats `2 χ K` and the absorbed
residual is at most `χ K / 2`. The threshold depends on `χ`, `c`, `C` only. -/
theorem induction_constants {χ c C : ℝ} (hχ : 2 ≤ χ) (hc : 0 < c) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K, K₀ ≤ K →
      2 * χ * K ≤ Real.exp (c * Real.sqrt K) ∧ 2 * Real.sqrt K + C ≤ χ * K / 2 := by
  have hχ0 : 0 < χ := by linarith
  refine ⟨max (max ((6 * (2 * χ) / c ^ 3) ^ 2) ((8 / χ) ^ 2)) (max (4 * C / χ) 1), ?_, ?_⟩
  · exact lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (le_max_right _ _))
  · intro K hK
    refine ⟨exp_boost_sqrt_ge hc (by positivity) ?_, absorption_small hχ0 ?_ ?_⟩
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK

/-- **`λ` beats `C` in the Snake-Lair Lemma.** Let `β > 0` be the target gain, `κ`-dependent `k > 0`
the number of consecutive Type-1 intervals that already finishes the argument and `C > 0` the
Covering-Lemma constant of Type-2 intervals (neither depends on `λ`). A window of `λ / 20` consecutive
intervals contains at least `λ / (22 k)` Type-2 intervals; if their widths `C K` add up in parallel,
the total is at least `β K` once `λ ≥ 22 k β / C`: `λ` is chosen after `β, κ, k, C`, and `K` after
`λ`. -/
theorem lambda_beats_C {β C k : ℝ} (hβ : 0 < β) (hC : 0 < C) (hk : 0 < k) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ lam K : ℝ, L₀ ≤ lam → 0 ≤ K → β * K ≤ lam / (22 * k) * (C * K) := by
  refine ⟨22 * k * β / C, by positivity, ?_⟩
  intro lam K hlam hK
  have h1 : 22 * k * β ≤ lam * C := by
    rw [div_le_iff₀ hC] at hlam
    exact hlam
  have h2 : β ≤ lam / (22 * k) * C := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc β * K ≤ (lam / (22 * k) * C) * K := mul_le_mul_of_nonneg_right h2 hK
    _ = lam / (22 * k) * (C * K) := by ring

end

end MLC.Research.WG1
