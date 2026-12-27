import Mathlib

/-!
# General lemmas

Lemmas that several files of this library use and that say nothing about the Mandelbrot set. They were searched for in Mathlib and Tau Ceti and not found. `scripts/general_lemmas.lean` lists the general lemmas of the whole repository and
finds two copies of one statement.
-/

open Set Filter Topology MeasureTheory

namespace MLC

/-- The numerical part: `d` decreases, the `v n` have a finite sum, `κ n · d (n + 1) ^ 2 ≤ v n + v (n + 1)`, and `∑ κ n = ∞`; then `d` tends to `0`. -/
lemma tendsto_zero_of_divergent {d κ : ℕ → ℝ} {v : ℕ → ENNReal} (hd : Antitone d) (hd0 : ∀ n, 0 ≤ d n) (hv : ∑' n, v n ≠ ⊤) (hκ : ∀ n, 0 ≤ κ n) (hdiv : ¬ Summable κ)
    (h : ∀ n, ENNReal.ofReal (κ n * d (n + 1) ^ 2) ≤ v n + v (n + 1)) : Tendsto d atTop (𝓝 0) := by
  have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hd0 n⟩
  have hlim := tendsto_atTop_ciInf hd hbdd
  obtain ⟨e, he⟩ : ∃ e, e = ⨅ n, d n := ⟨_, rfl⟩
  rw [← he] at hlim
  have hle : ∀ n, e ≤ d n := fun n => he ▸ ciInf_le hbdd n
  have he0 : 0 ≤ e := he ▸ le_ciInf hd0
  rcases he0.eq_or_lt with h0 | h0
  · rwa [← h0] at hlim
  exfalso
  have h2 : ∑' n, v (n + 1) ≠ ⊤ := ne_top_of_le_ne_top hv (tsum_comp_le_tsum_of_injective (add_left_injective 1) v)
  have h3 : ∑' n, ENNReal.ofReal (κ n * e ^ 2) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hv, h2⟩) ?_
    rw [← tsum_add]
    exact tsum_le_tsum fun n => (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he0 (hle _) 2) (hκ n))).trans (h n)
  have h4 : Summable fun n => κ n * e ^ 2 := (ENNReal.summable_toReal h3).congr fun n => ENNReal.toReal_ofReal (mul_nonneg (hκ n) (by positivity))
  exact hdiv ((summable_mul_right_iff (by positivity)).1 h4)

end MLC
