import Mlc.Foundations.FDynRayIndiff

/-!
# Lifting a path ending at the critical value through `z ↦ z² + c`

A continuous path `R : [0, T] → ℂ` that avoids `c` before time `T` and ends at `c` lifts through `z ↦ z² + c`
from any preimage `z₀` of `R 0`; the lift ends at the critical point `0` (`exists_sqrt_lift`). The logarithm of
`R − c` is lifted on `[0, T)` (`exists_continuous_log_Ici`, reparametrised by `u ↦ T (1 - e^{-u})`), and the
square root of the endpoint is continuous because `‖Z‖² = ‖R − c‖`.
-/

open Complex Filter Topology Set

namespace MLC.Quadratic

noncomputable section

/-- **The square-root lift of a path to the critical value.** -/
theorem exists_sqrt_lift {R : ℝ → ℂ} {c z₀ : ℂ} {T : ℝ} (hT : 0 < T) (hR : ContinuousOn R (Icc 0 T))
    (hne : ∀ t ∈ Ico 0 T, R t ≠ c) (hend : R T = c) (hz₀ : z₀ ^ 2 + c = R 0) :
    ∃ Z : ℝ → ℂ, ContinuousOn Z (Icc 0 T) ∧ Z 0 = z₀ ∧ Z T = 0 ∧
      ∀ t ∈ Icc 0 T, Z t ^ 2 + c = R t := by
  set τ : ℝ → ℝ := fun u => T * (1 - Real.exp (-u)) with hτ
  have hτc : Continuous τ := by fun_prop
  have hτm : ∀ u ≥ 0, τ u ∈ Ico 0 T := by
    intro u hu
    have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := Real.exp_pos (-u)
    exact ⟨mul_nonneg hT.le (by linarith), by nlinarith⟩
  obtain ⟨P, hPc, hP⟩ := exists_continuous_log_Ici (p := fun u => R (τ u) - c) (t0 := 0)
    ((hR.comp hτc.continuousOn (fun u hu => Ico_subset_Icc_self (hτm u hu))).sub continuousOn_const)
    (fun u hu => sub_ne_zero.2 (hne _ (hτm u hu)))
  set υ : ℝ → ℝ := fun t => -Real.log (1 - t / T) with hυ
  have hυm : ∀ t ∈ Ico 0 T, 0 ≤ υ t ∧ τ (υ t) = t := by
    intro t ht
    have h1 : 0 < 1 - t / T := by
      rw [sub_pos, div_lt_one hT]; exact ht.2
    have h2 : 1 - t / T ≤ 1 := by
      have : 0 ≤ t / T := div_nonneg ht.1 hT.le
      linarith
    refine ⟨by simpa [hυ] using Real.log_nonpos h1.le h2, ?_⟩
    simp only [hτ, hυ, neg_neg, Real.exp_log h1]
    field_simp
    ring
  set Z₀ : ℝ → ℂ := fun t => Complex.exp (P (υ t) / 2) with hZ₀
  have hsq : ∀ t ∈ Ico 0 T, Z₀ t ^ 2 = R t - c := by
    intro t ht
    have : Z₀ t ^ 2 = Complex.exp (P (υ t)) := by
      rw [hZ₀]; simp only
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [this, hP _ (hυm t ht).1]
    simp only [(hυm t ht).2]
  have h0 : Z₀ 0 ^ 2 = z₀ ^ 2 := by
    rw [hsq 0 ⟨le_rfl, hT⟩]; linear_combination -hz₀
  obtain ⟨ε, hε, hεz⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ ε * Z₀ 0 = z₀ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h0 with h | h
    · exact ⟨1, by norm_num, by simp [h]⟩
    · exact ⟨-1, by norm_num, by simp [h]⟩
  refine ⟨fun t => if t < T then ε * Z₀ t else 0, ?_, ?_, ?_, ?_⟩
  · have hυc : ContinuousOn υ (Ico 0 T) := by
      refine (ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun t ht => ?_))
      have : 0 < 1 - t / T := by rw [sub_pos, div_lt_one hT]; exact ht.2
      exact this.ne'
    have hZc : ContinuousOn (fun t => ε * Z₀ t) (Ico 0 T) := by
      refine continuousOn_const.mul ?_
      have : ContinuousOn (fun t => P (υ t) / 2) (Ico 0 T) :=
        ((hPc.comp hυc (fun t ht => (hυm t ht).1)).div_const 2)
      exact Complex.continuous_exp.comp_continuousOn this
    intro t ht
    rcases ht.2.eq_or_lt with h | h
    · rw [h]
      have hsqn : ∀ s ∈ Icc 0 T, ‖(if s < T then ε * Z₀ s else 0)‖ = Real.sqrt ‖R s - c‖ := by
        intro s hs
        have hsn : ‖(if s < T then ε * Z₀ s else 0)‖ ^ 2 = ‖R s - c‖ := by
          rcases hs.2.eq_or_lt with e | e
          · simp [e, hend]
          · simp only [e, ite_true]
            rw [← norm_pow, mul_pow, hε, one_mul, hsq s ⟨hs.1, e⟩]
        rw [← hsn, Real.sqrt_sq (norm_nonneg _)]
      have hlim : Tendsto (fun s => Real.sqrt ‖R s - c‖) (𝓝[Icc 0 T] T) (𝓝 0) := by
        have h1 : Tendsto (fun s => R s - c) (𝓝[Icc 0 T] T) (𝓝 (R T - c)) :=
          (hR T ⟨hT.le, le_rfl⟩).sub tendsto_const_nhds
        have h2 := (Real.continuous_sqrt.tendsto _).comp (h1.norm)
        simpa [Function.comp_def, hend] using h2
      have hz : Tendsto (fun s => ‖(if s < T then ε * Z₀ s else 0)‖) (𝓝[Icc 0 T] T) (𝓝 0) :=
        hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (hsqn s hs).symm)
      have := tendsto_zero_iff_norm_tendsto_zero.2 hz
      show Tendsto _ _ (𝓝 (if T < T then ε * Z₀ T else 0))
      simpa using this
    · have hmem : Ico 0 T ∈ 𝓝[Icc 0 T] t := by
        have h2 : Icc 0 T ∩ Iio T ∈ 𝓝[Icc 0 T] t :=
          inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h))
        exact mem_of_superset h2 (fun x hx => ⟨hx.1.1, hx.2⟩)
      have hcw : ContinuousWithinAt (fun s => ε * Z₀ s) (Icc 0 T) t :=
        (hZc t ⟨ht.1, h⟩).mono_of_mem_nhdsWithin hmem
      refine hcw.congr_of_eventuallyEq ?_ (by simp [h])
      filter_upwards [hmem] with s hs
      simp [hs.2]
  · simp [hT, hεz]
  · simp
  · intro t ht
    rcases ht.2.eq_or_lt with e | e
    · rw [e]; simp [hend]
    · simp only [e, ite_true]
      rw [mul_pow, hε, one_mul, hsq t ⟨ht.1, e⟩]; ring

end

end MLC.Quadratic
