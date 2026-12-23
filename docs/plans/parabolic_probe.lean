import Mlc.Foundations.FDynSnailCross
import Mathlib
open Complex Filter Topology Set
/-!
Probe for `parabolic_parameters.md`; not a part of the build. Check: `lake env lean docs/plans/parabolic_probe.lean`.
-/

/-- Step P1 (the cusp): the inequality of Yoccoz with the trivial root of unity forces `Re λ > 1`; but the multiplier of `α` has `Re λ ≤ 1`. -/
theorem one_lt_re_exp_of_yoccoz {L : ℂ} (h0 : 0 < L.re) (h : ‖L‖ ^ 2 ≤ 2 * Real.log 2 * L.re) : 1 < (exp L).re := by
  have h1 : ‖L‖ ^ 2 = L.re ^ 2 + L.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h1] at h
  have h2 := Real.log_two_lt_d9
  have h3 : 1 - L.im ^ 2 / 2 ≤ Real.cos L.im := Real.one_sub_sq_div_two_le_cos
  have h4 : 1 + L.re + L.re ^ 2 / 2 ≤ Real.exp L.re := Real.quadratic_le_exp_of_nonneg h0.le
  have h5 : 1 - 0.7 * L.re + L.re ^ 2 / 2 ≤ Real.cos L.im := by nlinarith
  have h6 : 0 < 1 - 0.7 * L.re + L.re ^ 2 / 2 := by nlinarith [sq_nonneg (L.re - 0.7)]
  rw [Complex.exp_re]
  calc (1 : ℝ) < (1 + L.re + L.re ^ 2 / 2) * (1 - 0.7 * L.re + L.re ^ 2 / 2) := by nlinarith [pow_pos h0 2, pow_pos h0 3, pow_pos h0 4]
    _ ≤ _ := by gcongr

/-- Step S1 (the chord lemma): a curve that is invariant under the translation by `1` meets every horizontal translate of itself. So a ray whose turn
gives the root of unity `e^{2πip/q}` in lowest terms has the period `nq`, not a multiple of it. -/
theorem exists_chord {C : ℝ → ℂ} (hC : Continuous C) {T : ℝ} (hT : 0 < T) (hinv : ∀ s, C (s + T) = C s + 1) (r : ℝ) : ∃ s t, C s = C t + r := by
  have hper : Function.Periodic (fun s => (C s).im) T := fun s => by simp [hinv]
  have hk : ∀ (k : ℕ) (s : ℝ), C (s + k * T) = C s + k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro s; rw [show s + ((k + 1 : ℕ) : ℝ) * T = s + k * T + T by push_cast; ring, hinv, ih]; push_cast; ring
  have hcim : Continuous fun s => (C s).im := Complex.continuous_im.comp hC
  obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT.le) hcim.continuousOn (s := Icc 0 T)
  obtain ⟨b, -, hb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT.le) hcim.continuousOn (s := Icc 0 T)
  have hmin : ∀ s, (C a).im ≤ (C s).im := fun s => by
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ hT s
    exact (ha (Ico_subset_Icc_self hy)).trans_eq e.symm
  have hmax : ∀ s, (C s).im ≤ (C b).im := fun s => by
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ hT s
    exact e.trans_le (hb (Ico_subset_Icc_self hy))
  set A : ℝ → ℂ := fun t => C (a + t * (b - a)) + r with hA
  have hAc : Continuous A := by rw [hA]; fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc.image hAc : IsCompact (A '' Icc 0 1)).isBounded.exists_norm_le
  obtain ⟨k, hk1⟩ := exists_nat_gt (B + ‖C 0‖)
  have hAB : ∀ t ∈ Icc (0 : ℝ) 1, |(A t).re| ≤ B := fun t ht => (Complex.abs_re_le_norm _).trans (hB _ (mem_image_of_mem A ht))
  have h0 := abs_le.1 (Complex.abs_re_le_norm (C 0))
  have e0 : C (-(k * T)) = C 0 - k := by have := hk k (-(k * T)); rw [neg_add_cancel] at this; rw [this]; ring
  have e1 : C (k * T) = C 0 + k := by have := hk k 0; rwa [zero_add] at this
  obtain ⟨s, -, t, -, h⟩ := MLC.Quadratic.crossing_paths (σ := fun s => C (-(k * T) + s * (2 * (k * T)))) (A := A) (by fun_prop) hAc.continuousOn
    (fun t ht => by
      have h2 := abs_le.1 (hAB t ht)
      constructor
      · simp only [zero_mul, add_zero, e0, sub_re, natCast_re]; linarith
      · have h3 : (C 0 + k).re = (C 0).re + k := by simp
        rw [show -(k * T) + 1 * (2 * (k * T)) = k * T by ring, e1, h3]; linarith)
    (fun s _ => by constructor <;> simp [hA, hmin, hmax])
  exact ⟨_, _, h⟩

#print axioms one_lt_re_exp_of_yoccoz
#print axioms exists_chord
