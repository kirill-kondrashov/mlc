import MlcUnconditional.ArcWidth

/-!
# Arcs with many disjoint pieces in narrow families

For stage 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

* **`sq_mul_width_le`**: if every arc of `𝒯` contains `h` disjoint arcs, one of each family `𝒮 k`, then `h² W(𝒯) ≤ ∑ W(𝒮 k)`. This is `four_mul_width_le` for any number of pieces; the metric is the largest of the metrics.
* **`width_le_div`**: so if all `𝒮 k` have width at most `M`, then `W(𝒯) ≤ M / h`.
-/

open Set MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

open MLC.Foundations MLC.Research

variable {ι : Type*} [Fintype ι] {𝒯 : Set (Set ℂ)} {𝒮 : ι → Set (Set ℂ)}

/-- **Many arcs in one.** -/
theorem sq_mul_width_le (h : ∀ T ∈ 𝒯, IsArc T → ∃ S : ι → Set ℂ, (∀ k, S k ∈ 𝒮 k ∧ IsArc (S k) ∧ S k ⊆ T) ∧ Pairwise (Function.onFun Disjoint S)) : (Fintype.card ι : ℝ≥0∞) ^ 2 * width 𝒯 ≤ ∑ k, width (𝒮 k) := by
  classical
  rcases isEmpty_or_nonempty ι with h0 | h0
  · simp
  set n : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞) with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact_mod_cast Fintype.card_ne_zero
  have hnt : n ≠ ⊤ := ENNReal.natCast_ne_top _
  by_cases htop : ∃ k, width (𝒮 k) = ⊤
  · obtain ⟨k, hk⟩ := htop
    refine le_top.trans (le_of_eq ?_)
    exact (top_unique (hk ▸ Finset.single_le_sum (f := fun k => width (𝒮 k)) (fun _ _ => zero_le) (Finset.mem_univ k))).symm
  push Not at htop
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (ε : ℝ≥0∞) / n ≠ 0 := by simp [hε.ne', hnt]
  choose ρ hρ hl ha using fun k => exists_metric (htop k) hε2
  set R : ℂ → ℝ≥0∞ := fun z => ⨆ k, ρ k z with hR
  have hRm : Measurable R := Measurable.iSup hρ
  have hw : width 𝒯 ≤ n⁻¹ ^ 2 * rhoArea volume R := by
    refine width_le_of_metric hRm fun T hT hT' => ?_
    obtain ⟨S, hS, hd⟩ := h T hT hT'
    have hsum : n ≤ ∫⁻ z in T, R z ∂μH[1] := by
      calc n = ∑ _k : ι, (1 : ℝ≥0∞) := by simp [hn]
        _ ≤ ∑ k, ∫⁻ z in S k, R z ∂μH[1] := Finset.sum_le_sum fun k _ => (hl k (S k) (hS k).1 (hS k).2.1).trans (lintegral_mono fun z => le_iSup (fun k => ρ k z) k)
        _ = ∫⁻ z in ⋃ k, S k, R z ∂μH[1] := by rw [lintegral_iUnion (fun k => (hS k).2.1.measurable) hd, tsum_fintype]
        _ ≤ _ := lintegral_mono_set (iUnion_subset fun k => (hS k).2.2)
    calc (1 : ℝ≥0∞) = n⁻¹ * n := (ENNReal.inv_mul_cancel hn0 hnt).symm
      _ ≤ _ := by gcongr
  have harea : rhoArea volume R ≤ ∑ k, rhoArea volume (ρ k) := by
    simp only [rhoArea]
    rw [← lintegral_finsetSum _ fun k _ => (hρ k).pow_const 2]
    refine lintegral_mono fun z => ?_
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k => ρ k z)
    simp only [hR]
    rw [← hk]
    exact Finset.single_le_sum (f := fun k => ρ k z ^ 2) (fun _ _ => zero_le) (Finset.mem_univ k)
  calc n ^ 2 * width 𝒯 ≤ n ^ 2 * (n⁻¹ ^ 2 * rhoArea volume R) := by gcongr
    _ = rhoArea volume R := by rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hn0 hnt, one_pow, one_mul]
    _ ≤ ∑ k, rhoArea volume (ρ k) := harea
    _ ≤ ∑ k, (width (𝒮 k) + ε / n) := Finset.sum_le_sum fun k _ => ha k
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn, ENNReal.mul_div_cancel hn0 hnt]

/-- **Many zones make a family narrow.** -/
theorem width_le_div [Nonempty ι] {M : ℝ≥0∞} (hM : ∀ k, width (𝒮 k) ≤ M) (h : ∀ T ∈ 𝒯, IsArc T → ∃ S : ι → Set ℂ, (∀ k, S k ∈ 𝒮 k ∧ IsArc (S k) ∧ S k ⊆ T) ∧ Pairwise (Function.onFun Disjoint S)) : width 𝒯 ≤ M / Fintype.card ι := by
  have hn0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hnt : (Fintype.card ι : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h1 := (sq_mul_width_le h).trans (Finset.sum_le_sum fun k _ => hM k)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq, mul_assoc] at h1
  rw [ENNReal.le_div_iff_mul_le (.inl hn0) (.inl hnt), mul_comm]
  exact (ENNReal.mul_le_mul_iff_right hn0 hnt).1 h1

end MLC.Waves
