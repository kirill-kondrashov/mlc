import Mathlib

/-!
# General lemmas

Lemmas that several files of this library use and that say nothing about the Mandelbrot set. They were searched for in Mathlib and Tau Ceti and not found. `scripts/general_lemmas.lean` lists the general lemmas of the whole repository and
finds two copies of one statement.
-/

open Set Filter Topology MeasureTheory Metric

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

/-- **Nested compact sets with room.** If `κ n · d (n + 1) ^ 2 ≤ area (D n ∖ D (n + 2))` with `∑ κ n = ∞`, the decreasing numbers `d n` tend to `0`. -/
lemma tendsto_zero_of_room {D : ℕ → Set ℂ} (hD : Antitone D) (hc : ∀ n, IsCompact (D n)) {d κ : ℕ → ℝ} (hd : Antitone d) (hd0 : ∀ n, 0 ≤ d n) (hκ : ∀ n, 0 ≤ κ n) (hdiv : ¬ Summable κ)
    (h : ∀ n, ENNReal.ofReal (κ n * d (n + 1) ^ 2) ≤ volume (D n \ D (n + 2))) : Tendsto d atTop (𝓝 0) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun n => D n \ D (n + 1)) := by
    have key : ∀ m n, m < n → Disjoint (D m \ D (m + 1)) (D n \ D (n + 1)) := fun m n hmn => disjoint_left.2 fun z hz hz' => hz.2 (hD hmn hz'.1)
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact key m n h
    · exact (key n m h).symm
  have hv : ∑' n, volume (D n \ D (n + 1)) ≠ ⊤ := by
    rw [← measure_iUnion hdisj fun n => (hc n).measurableSet.diff (hc _).measurableSet]
    exact ((measure_mono (iUnion_subset fun n => sdiff_subset.trans (hD (Nat.zero_le n)))).trans_lt (hc 0).measure_lt_top).ne
  refine tendsto_zero_of_divergent hd hd0 hv hκ hdiv fun n => (h n).trans ((measure_mono fun z hz => ?_).trans (measure_union_le _ _))
  by_cases h1 : z ∈ D (n + 1)
  · exact .inr ⟨h1, hz.2⟩
  · exact .inl ⟨hz.1, h1⟩

/-- A disc in `D`, and `D'` in a much smaller disc: there is room between them. -/
lemma room_of_ball {c : ℂ} {ρ d : ℝ} (hρ : 0 < ρ) {D D' : Set ℂ} (h1 : ball c ρ ⊆ D) (h2 : D' ⊆ ball c (ρ / 8)) (hd0 : 0 ≤ d) (hd : d ≤ ρ / 4) : ENNReal.ofReal (1 * d ^ 2) ≤ volume (D \ D') := by
  have e4 : ball (c + (ρ / 2 : ℝ)) (ρ / 4) ⊆ D \ D' := fun z hz => by
    have h3 : dist (c + (ρ / 2 : ℝ)) c = ρ / 2 := by rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h4 := mem_ball.1 hz
    refine ⟨h1 (mem_ball.2 ?_), fun h => ?_⟩
    · linarith [dist_triangle z (c + (ρ / 2 : ℝ)) c]
    · have h5 := mem_ball.1 (h2 h)
      linarith [dist_triangle_left (c + (ρ / 2 : ℝ)) c z]
  refine le_trans ?_ (measure_mono e4)
  have e5 : 1 * d ^ 2 ≤ (ρ / 4) ^ 2 * Real.pi := by
    have := pow_le_pow_left₀ hd0 hd 2
    nlinarith [Real.pi_gt_three, sq_nonneg (ρ / 4)]
  refine (ENNReal.ofReal_le_ofReal e5).trans (le_of_eq ?_)
  rw [Complex.volume_ball, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  congr 1
  exact ENNReal.ofReal_coe_nnreal (p := NNReal.pi)

end MLC
