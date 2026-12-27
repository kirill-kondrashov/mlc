import MlcUnconditional.Links

/-!
# Uniform room gives geometric decay

`shrinks_of_room` says that a nest with room of divergent sum shrinks. If the room has one constant `κ` at all levels, more is true, and this does not follow from the local connectivity of `M`: the diameters decrease at least geometrically, with a ratio and a constant that depend on `κ` only.

* `sq_le_geometric`: the lemma on sequences.
* **`diam_sq_le_of_room`**: `diam(K_n)² ≤ θⁿ (1 + 2π/κ) diam(K_0)²` with `θ = (2π/κ) / (1 + 2π/κ) < 1`, for every nest with `κ diam(K_{n+1})² ≤ area(K_n ∖ K_{n+2})` at all levels.
* `diam_sq_le_of_primitive`: with the external estimate for primitive copies this holds for all nests of primitive copies, with one `κ`.
-/

open Set Filter Topology Metric MeasureTheory

namespace MLC.Necklace

noncomputable section

/-- A sequence whose tails of squares are bounded by its terms decreases geometrically. If `0 ≤ d n`, and `∑_{k < N} d (n + 1 + k) ^ 2 ≤ C * d n ^ 2` for all `n`, `N`, then `d n ^ 2 ≤ (C / (1 + C)) ^ n * (1 + C) * d 0 ^ 2`. -/
lemma sq_le_geometric {d : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n N, ∑ k ∈ Finset.range N, d (n + 1 + k) ^ 2 ≤ C * d n ^ 2) (n : ℕ) : d n ^ 2 ≤ (C / (1 + C)) ^ n * ((1 + C) * d 0 ^ 2) := by
  -- the tails `T n = ∑_{k ≥ n} d k ^ 2`
  have hs : ∀ n, Summable fun k => d (n + k) ^ 2 := fun n => by
    rw [← summable_nat_add_iff 1]
    refine summable_of_sum_range_le (c := C * d n ^ 2) (fun k => sq_nonneg _) fun N => ?_
    simpa [add_assoc, add_comm 1] using h n N
  let T : ℕ → ℝ := fun n => ∑' k, d (n + k) ^ 2
  have hT : ∀ n, T n = d n ^ 2 + T (n + 1) := fun n => by
    show ∑' k, d (n + k) ^ 2 = _
    rw [(hs n).tsum_eq_zero_add]
    congr 1
    exact tsum_congr fun k => by rw [show n + (k + 1) = n + 1 + k by ring]
  have hT1 : ∀ n, T (n + 1) ≤ C * d n ^ 2 := fun n => (hs (n + 1)).tsum_le_of_sum_range_le fun N => h n N
  have hC1 : 0 < 1 + C := by linarith
  have hstep : ∀ n, T (n + 1) ≤ C / (1 + C) * T n := fun n => by
    have h1 := hT n
    have h2 := hT1 n
    rw [div_mul_eq_mul_div, le_div_iff₀ hC1]
    nlinarith
  have hq : 0 ≤ C / (1 + C) := by positivity
  have hgeo : ∀ n, T n ≤ (C / (1 + C)) ^ n * T 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ']; exact (hstep n).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih hq)
  have hTn : d n ^ 2 ≤ T n := by rw [hT n]; exact le_add_of_nonneg_right (tsum_nonneg fun k => sq_nonneg _)
  have hT0 : T 0 ≤ (1 + C) * d 0 ^ 2 := by rw [hT 0]; linarith [hT1 0]
  exact hTn.trans ((hgeo n).trans (mul_le_mul_of_nonneg_left hT0 (pow_nonneg hq n)))
/-- **Uniform room gives geometric decay.** -/
theorem diam_sq_le_of_room {κ : ℝ} (hκ : 0 < κ) {l : ℕ → T.P} (h : ∀ n, Room κ l n) (n : ℕ) :
    diam (T.copy (T.pre l n)) ^ 2 ≤ (2 * Real.pi / κ / (1 + 2 * Real.pi / κ)) ^ n * ((1 + 2 * Real.pi / κ) * diam (T.copy (T.pre l 0)) ^ 2) := by
  set A : ℕ → Set ℂ := fun n => Subtype.val '' T.copy (T.pre l n) with hA
  have hanti : Antitone A := fun m n hmn => image_mono (antitone_copy l hmn)
  have hcomp : ∀ n, IsCompact (A n) := fun n => (isCompact_copy _).image continuous_subtype_val
  have hfin : ∀ n, volume (A n) ≠ ⊤ := fun n => (hcomp n).measure_lt_top.ne
  have hd : ∀ n, diam (A n) = diam (T.copy (T.pre l n)) := fun n => isometry_subtype_coe.diam_image _
  let v : ℕ → ℝ := fun n => (volume (A n)).toReal
  have hv0 : ∀ n, 0 ≤ v n := fun n => ENNReal.toReal_nonneg
  have hring : ∀ n, volume (A n \ A (n + 1)) = ENNReal.ofReal (v n - v (n + 1)) := fun n => by
    rw [measure_sdiff (hanti (Nat.le_succ n)) (hcomp _).measurableSet.nullMeasurableSet (hfin _), ENNReal.ofReal_sub _ (hv0 _), ENNReal.ofReal_toReal (hfin _), ENNReal.ofReal_toReal (hfin _)]
  have hmono : ∀ n, v (n + 1) ≤ v n := fun n => ENNReal.toReal_mono (hfin n) (measure_mono (hanti (Nat.le_succ n)))
  have hstep : ∀ n, κ * diam (T.copy (T.pre l (n + 1))) ^ 2 ≤ v n - v (n + 2) := fun n => by
    have h1 := h n
    rw [Room, hring n, hring (n + 1), ← ENNReal.ofReal_add (sub_nonneg.2 (hmono n)) (sub_nonneg.2 (hmono (n + 1)))] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (sub_nonneg.2 (hmono n)) (sub_nonneg.2 (hmono (n + 1))))).1 h1
    linarith
  -- the area of a copy
  have harea : ∀ n, v n ≤ Real.pi * diam (T.copy (T.pre l n)) ^ 2 := fun n => by
    obtain ⟨x, hx⟩ : (A n).Nonempty := ⟨_, ⟨_, ⟨⟨0, zero_mem_M⟩, rfl⟩, rfl⟩⟩
    have h1 : A n ⊆ closedBall x (diam (A n)) := fun y hy => mem_closedBall.2 (dist_le_diam_of_mem (hcomp n).isBounded hy hx)
    have h2 := measure_mono (μ := volume) h1
    rw [Complex.volume_closedBall, hd] at h2
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal diam_nonneg] at h3
    calc v n ≤ _ := h3
      _ = _ := by rw [mul_comm]; rfl
  refine sq_le_geometric (d := fun n => diam (T.copy (T.pre l n))) (by positivity) (fun n N => ?_) n
  have hsum : ∀ N, ∑ k ∈ Finset.range N, κ * diam (T.copy (T.pre l (n + 1 + k))) ^ 2 ≤ v n + v (n + 1) - v (n + N) - v (n + N + 1) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 := hstep (n + N)
      rw [show n + N + 1 = n + 1 + N by ring] at h1
      have e1 : v (n + (N + 1)) = v (n + N + 1) := rfl
      have e2 : v (n + (N + 1) + 1) = v (n + N + 2) := rfl
      rw [e1, e2]; linarith
  have h1 := hsum N
  rw [← Finset.mul_sum] at h1
  have h2 := harea n
  have h3 := hmono n
  have h4 := hv0 (n + N)
  have h5 := hv0 (n + N + 1)
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  nlinarith

/-- All nests of primitive copies decrease geometrically with one ratio. This uses the external estimate for primitive copies. -/
theorem diam_sq_le_of_primitive : ∃ θ A : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ l : ℕ → T.P, (∀ n, ¬ T.satellite (l n)) → ∀ n, diam (T.copy (T.pre l n)) ^ 2 ≤ θ ^ n * (A * diam (T.copy (T.pre l 0)) ^ 2) := by
  obtain ⟨κ, hκ, h⟩ := fat_primitive
  have hp := Real.pi_pos
  refine ⟨2 * Real.pi / κ / (1 + 2 * Real.pi / κ), 1 + 2 * Real.pi / κ, by positivity, by rw [div_lt_one (by positivity)]; linarith, fun l hl n => diam_sq_le_of_room hκ (fun n => (h l n (hl n)).room) n⟩

end

end MLC.Necklace
