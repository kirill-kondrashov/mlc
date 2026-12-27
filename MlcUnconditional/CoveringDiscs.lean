import Mathlib

/-!
# Discs that cover the upper half plane

For the second step to the Covering Lemma of Kahn and Lyubich (`docs/plans/covering_lemma.md`). This file imports only Mathlib.

* `ctr i`, `sz i`: for `i = (j, k)` the point `2^j (k + 1/2 + 3/2 I)` and the size `2^j`.
* `exists_disc`: the discs of radius `3/4 · sz i` about `ctr i` cover the upper half plane.
* **`encard_discs_le`**: every point is in at most `12` of the discs of radius `5/4 · sz i`.
* `tsum_lintegral_discs_le`: so the integrals over these discs have a sum of at most `12` times the integral.
-/

open Set MeasureTheory Complex Metric
open scoped ENNReal

namespace MLC.Covering

/-- The size of a disc. -/
noncomputable def sz (i : ℤ × ℤ) : ℝ := (2 : ℝ) ^ i.1

/-- The center of a disc. -/
noncomputable def ctr (i : ℤ × ℤ) : ℂ := ⟨sz i * (i.2 + 1 / 2), sz i * (3 / 2)⟩

lemma sz_pos (i : ℤ × ℤ) : 0 < sz i := by unfold sz; positivity

/-- The heights of the points in the large disc. -/
lemma im_mem {i : ℤ × ℤ} {z : ℂ} {r : ℝ} (h : dist z (ctr i) < r * sz i) : (3 / 2 - r) * sz i < z.im ∧ z.im < (3 / 2 + r) * sz i := by
  have h1 := (abs_im_le_norm (z - ctr i)).trans_lt (dist_eq_norm z _ ▸ h)
  rw [sub_im, abs_lt] at h1
  have h2 : (ctr i).im = sz i * (3 / 2) := rfl
  constructor <;> nlinarith [h1.1, h1.2]

lemma exists_disc {z : ℂ} (hz : 0 < z.im) : ∃ i, z ∈ ball (ctr i) (3 / 4 * sz i) := by
  set j := Int.log 2 z.im with hj
  have h1 : (2 : ℝ) ^ j ≤ z.im := by exact_mod_cast Int.zpow_log_le_self (by norm_num) hz
  have h2 : z.im < (2 : ℝ) ^ (j + 1) := by exact_mod_cast Int.lt_zpow_succ_log_self (by norm_num) z.im
  set q : ℝ := (2 : ℝ) ^ j with hq
  have hq0 : 0 < q := by positivity
  rw [zpow_add_one₀ (by norm_num)] at h2
  set k := ⌊z.re / q⌋ with hk
  have h3 : (k : ℝ) * q ≤ z.re := (le_div_iff₀ hq0).1 (Int.floor_le _)
  have h4 : z.re < (k + 1) * q := (div_lt_iff₀ hq0).1 (Int.lt_floor_add_one _)
  refine ⟨(j, k), ?_⟩
  have h5 : (z - ctr (j, k)).re = z.re - q * (k + 1 / 2) := rfl
  have h6 : (z - ctr (j, k)).im = z.im - q * (3 / 2) := rfl
  rw [mem_ball, dist_eq_norm, show sz (j, k) = q from rfl, ← sq_lt_sq₀ (norm_nonneg _) (by positivity), ← normSq_eq_norm_sq, normSq_apply, h5, h6]
  have h7 : |z.re - q * (k + 1 / 2)| ≤ q / 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h8 : |z.im - q * (3 / 2)| ≤ q / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h9 := mul_self_le_mul_self (abs_nonneg _) h7
  have h10 := mul_self_le_mul_self (abs_nonneg _) h8
  rw [abs_mul_abs_self] at h9 h10
  nlinarith [mul_pos hq0 hq0]

/-- **Every point is in at most `12` large discs.** -/
theorem encard_discs_le (z : ℂ) : {i : ℤ × ℤ | z ∈ ball (ctr i) (5 / 4 * sz i)}.encard ≤ 12 := by
  set A := {i : ℤ × ℤ | z ∈ ball (ctr i) (5 / 4 * sz i)}
  by_cases hz : 0 < z.im
  swap
  · have : A = ∅ := eq_empty_iff_forall_notMem.2 fun i hi => hz (by have h1 := (im_mem (r := 5 / 4) (mem_ball.1 hi)).1; have h2 := sz_pos i; norm_num at h1; linarith)
    rw [this]; simp
  set m := Int.log 2 z.im
  have h1 : (2 : ℝ) ^ m ≤ z.im := by exact_mod_cast Int.zpow_log_le_self (by norm_num) hz
  have h2 : z.im < (2 : ℝ) ^ (m + 1) := by exact_mod_cast Int.lt_zpow_succ_log_self (by norm_num) z.im
  let g : ℤ × ℤ → ℤ × ℤ := fun i => (i.1 - m, i.2 - ⌊z.re / sz i⌋)
  have hg : InjOn g A := by
    rintro ⟨j, k⟩ - ⟨j', k'⟩ - h
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    have e3 : j = j' := by simpa using e1
    subst e3
    exact Prod.ext rfl (by simpa [sz] using e2)
  have hsub : g '' A ⊆ ((Finset.Icc (-1) 2 ×ˢ Finset.Icc (-1) 1 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro _ ⟨⟨j, k⟩, hi, rfl⟩
    have hq := sz_pos (j, k)
    have hi' : dist z (ctr (j, k)) < 5 / 4 * sz (j, k) := mem_ball.1 hi
    obtain ⟨h3, h4⟩ := im_mem hi'
    norm_num at h3 h4
    have hqe : sz (j, k) = (2 : ℝ) ^ j := rfl
    have h5 : (2 : ℝ) ^ j < 2 ^ (m + 3) := by
      rw [show m + 3 = (m + 1) + 2 by ring, zpow_add₀ (by norm_num) (m + 1)]; norm_num; rw [← hqe]; linarith
    have h6 : (2 : ℝ) ^ (m - 2) < 2 ^ j := by
      rw [zpow_sub₀ (by norm_num)]; norm_num; rw [← hqe]; linarith
    have h7 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h5
    have h8 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h6
    have h9 := (abs_re_le_norm (z - ctr (j, k))).trans_lt (show ‖z - ctr (j, k)‖ < 5 / 4 * sz (j, k) by rw [← dist_eq_norm]; exact hi')
    have h10 : (z - ctr (j, k)).re = z.re - sz (j, k) * (k + 1 / 2) := rfl
    rw [h10, abs_lt] at h9
    have h11 := Int.floor_le (z.re / sz (j, k))
    have h12 := Int.lt_floor_add_one (z.re / sz (j, k))
    rw [le_div_iff₀ hq] at h11
    rw [div_lt_iff₀ hq] at h12
    have h13 : ((-2 : ℤ) : ℝ) < ((k - ⌊z.re / sz (j, k)⌋ : ℤ) : ℝ) := by
      push_cast; by_contra! h; nlinarith [h9.2, mul_le_mul_of_nonneg_right h hq.le]
    have h14 : ((k - ⌊z.re / sz (j, k)⌋ : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by
      push_cast; by_contra! h; nlinarith [h9.1, mul_le_mul_of_nonneg_right h hq.le]
    have h15 := Int.cast_lt.1 h13
    have h16 := Int.cast_lt.1 h14
    simp only [Finset.coe_product, Finset.coe_Icc, mem_prod, mem_Icc, g]
    omega
  rw [← hg.encard_image]
  refine (encard_le_encard hsub).trans ?_
  rw [encard_coe_eq_coe_finsetCard]
  exact le_of_eq (by decide)

/-- The integrals over the large discs. -/
lemma tsum_lintegral_discs_le {f : ℂ → ℝ≥0∞} (hf : Measurable f) : ∑' i, ∫⁻ z in ball (ctr i) (5 / 4 * sz i), f z ≤ 12 * ∫⁻ z, f z := by
  simp_rw [← lintegral_indicator measurableSet_ball]
  rw [← lintegral_tsum fun i => (hf.indicator measurableSet_ball).aemeasurable, ← lintegral_const_mul _ hf]
  refine lintegral_mono fun z => ?_
  have h1 : ∀ i, (ball (ctr i) (5 / 4 * sz i)).indicator f z = {i : ℤ × ℤ | z ∈ ball (ctr i) (5 / 4 * sz i)}.indicator (fun _ => f z) i := fun i => by
    simp only [indicator]; rfl
  simp_rw [h1]
  rw [← tsum_subtype, ENNReal.tsum_const, mul_comm]
  refine (mul_comm (f z) _).le.trans (mul_le_mul_left ?_ (f z))
  have := encard_discs_le z
  rw [← ENat.card_coe_set_eq] at this
  exact_mod_cast this

end MLC.Covering
