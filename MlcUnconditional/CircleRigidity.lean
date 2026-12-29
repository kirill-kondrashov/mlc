import Mathlib

/-!
# A homeomorphism of the circle that commutes with the doubling

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "Joining two conjugacies on a ring". No code of Kurik, no result of Jaswal.

* **`eq_id_of_doubling`**: a continuous map of the circle of degree `1`, given by its lift `t` to the line with `t 0 = 0`, is the identity if it commutes with `x ↦ 2 x`.
-/

open Filter Topology

namespace MLC.Qc

/-- **Rigidity of the doubling.** -/
theorem eq_id_of_doubling {t : ℝ → ℝ} (ht : Continuous t) (h0 : t 0 = 0) (h1 : ∀ x, t (x + 1) = t x + 1) (h2 : ∀ x, ∃ k : ℤ, t (2 * x) = 2 * t x + k) (x : ℝ) : t x = x := by
  -- the integer is `0`
  have h3 : ∀ x, t (2 * x) - 2 * t x = 0 := by
    have hc : Continuous fun x => t (2 * x) - 2 * t x := by fun_prop
    choose k hk using h2
    have hk' : ∀ x, t (2 * x) - 2 * t x = k x := fun x => by rw [hk]; ring
    have hkc : Continuous k := by
      rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
      exact hc.congr hk'
    intro x
    rw [hk', PreconnectedSpace.constant inferInstance hkc (y := 0), ← hk', mul_zero, h0]; simp
  -- the difference to the identity is bounded
  set e : ℝ → ℝ := fun x => t x - x with he
  have hp : Function.Periodic e 1 := fun x => by simp only [he, h1]; ring
  have hec : Continuous e := ht.sub continuous_id
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |e x| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hec.continuousOn
    refine ⟨C, fun x => ?_⟩
    obtain ⟨y, hy, e1⟩ := hp.exists_mem_Ico₀ one_pos x
    rw [e1]; exact hC y ⟨hy.1, hy.2.le⟩
  have hd : ∀ (n : ℕ) x, e (2 ^ n * x) = 2 ^ n * e x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      have h4 : ∀ y, e (2 * y) = 2 * e y := fun y => by have := h3 y; simp only [he]; linarith
      rw [pow_succ, show (2 : ℝ) ^ n * 2 * x = 2 * (2 ^ n * x) by ring, h4, ih]; ring
  have hle : ∀ n : ℕ, |e x| ≤ C * (1 / 2) ^ n := fun n => by
    have h5 := hC (2 ^ n * x)
    rw [hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)] at h5
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  have hl : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) atTop (𝓝 (C * 0)) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C
  have h6 : |e x| ≤ 0 := by simpa using ge_of_tendsto' hl hle
  have h7 := abs_nonpos_iff.1 h6
  simp only [he] at h7; linarith

end MLC.Qc
