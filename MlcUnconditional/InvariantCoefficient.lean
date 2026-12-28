import MlcUnconditional.BeltramiLocal

/-!
# A map with few visits to the set where it is not holomorphic

For stage 9 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal; the measurable Riemann mapping theorem is that of `NoWanderingDomains` (Li and Luo).

* **`exists_invariant`**: a map that is holomorphic off a set `M`, which no orbit visits more than `N` times, preserves a coefficient, with a bound by `N` and the dilatation on `M`.
* **`exists_conjugacy`**: a map that preserves a coefficient and is a local diffeomorphism off a finite set is conjugate to an entire function.
-/

open MeasureTheory Set Filter Topology NoWanderingDomains
open scoped ComplexConjugate

namespace MLC.Qc

/-- The coefficient of `f ∘ G`, if `μ` is that of `f`. -/
noncomputable def pull (G : ℂ → ℂ) (μ : ℂ → ℂ) (z : ℂ) : ℂ := (dzbar G z + μ (G z) * conj (dz G z)) / (dz G z + μ (G z) * conj (dzbar G z))

/-- The loss in one step. -/
theorem one_sub_normSq_pull {a β ν : ℂ} {k : ℝ} (ha : a ≠ 0) (hk : ‖β‖ ≤ k * ‖a‖) (hk0 : 0 ≤ k) (hk1 : k < 1) (hν : ‖ν‖ < 1) :
    a + ν * conj β ≠ 0 ∧ (1 - k ^ 2) / 4 * (1 - ‖ν‖ ^ 2) ≤ 1 - ‖(β + ν * conj a) / (a + ν * conj β)‖ ^ 2 := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb : ‖β‖ < ‖a‖ := hk.trans_lt (by nlinarith)
  have h1 : ‖ν * conj β‖ ≤ ‖a‖ := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg ν, norm_nonneg β]
  have hne : a + ν * conj β ≠ 0 := by
    intro h
    have e : ‖a‖ = ‖ν * conj β‖ := by rw [eq_neg_of_add_eq_zero_left h, norm_neg]
    rw [norm_mul, Complex.norm_conj] at e
    nlinarith [norm_nonneg ν, norm_nonneg β]
  refine ⟨hne, ?_⟩
  have hD : 0 < ‖a + ν * conj β‖ := norm_pos_iff.mpr hne
  have hD2 : ‖a + ν * conj β‖ ≤ 2 * ‖a‖ := (norm_add_le _ _).trans (by linarith)
  have key : ‖a + ν * conj β‖ ^ 2 - ‖β + ν * conj a‖ ^ 2 = (‖a‖ ^ 2 - ‖β‖ ^ 2) * (1 - ‖ν‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have e : 1 - ‖(β + ν * conj a) / (a + ν * conj β)‖ ^ 2 = (‖a‖ ^ 2 - ‖β‖ ^ 2) * (1 - ‖ν‖ ^ 2) / ‖a + ν * conj β‖ ^ 2 := by
    rw [norm_div, div_pow, ← key]
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  have h2 : ‖a + ν * conj β‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 := by nlinarith
  have h3 : ‖β‖ ^ 2 ≤ k ^ 2 * ‖a‖ ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hk 2
  have h4 : 0 ≤ 1 - ‖ν‖ ^ 2 := by nlinarith [norm_nonneg ν]
  have h5 : 0 ≤ 1 - k ^ 2 := by nlinarith
  calc (1 - k ^ 2) / 4 * (1 - ‖ν‖ ^ 2) * ‖a + ν * conj β‖ ^ 2 ≤ (1 - k ^ 2) / 4 * (1 - ‖ν‖ ^ 2) * (4 * ‖a‖ ^ 2) := by gcongr
    _ = ((1 - k ^ 2) * ‖a‖ ^ 2) * (1 - ‖ν‖ ^ 2) := by ring
    _ ≤ _ := by gcongr; linarith

/-- The coefficients of the iterates of `G`. -/
noncomputable def coeffs (G : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => 0
  | n + 1 => pull G (coeffs G n)

open scoped Classical in
/-- **A map that is holomorphic off a set which no orbit visits more than `N` times preserves a Beltrami coefficient.** Its size is bounded by `N` and the dilatation of the map. -/
theorem exists_invariant {G : ℂ → ℂ} {M : Set ℂ} {N : ℕ} {k : ℝ} (hGm : Measurable G) (hG : Measurable (dz G)) (hG' : Measurable (dzbar G)) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hk : ∀ z ∈ M, dz G z ≠ 0 ∧ ‖dzbar G z‖ ≤ k * ‖dz G z‖) (hM : ∀ z ∉ M, dzbar G z = 0) (hN : ∀ z n, {i ∈ Finset.range n | G^[i] z ∈ M}.card ≤ N) :
    ∃ b : BeltramiCoeff, (∀ z, Preserves G b.μ z) ∧ (∀ z, ‖b.μ z‖ ^ 2 ≤ 1 - ((1 - k ^ 2) / 4) ^ N) ∧ ∀ z, (∀ i, G^[i] z ∉ M) → b.μ z = 0 := by
  set ρ := (1 - k ^ 2) / 4 with hρ
  have hρ0 : 0 < ρ := by have : k ^ 2 < 1 := by nlinarith
                         rw [hρ]; linarith
  have hρ1 : ρ ≤ 1 := by rw [hρ]; nlinarith
  have hcount : ∀ z n, {i ∈ Finset.range (n + 1) | G^[i] z ∈ M}.card = (if z ∈ M then 1 else 0) + {i ∈ Finset.range n | G^[i] (G z) ∈ M}.card := fun z n => by
    simp only [Finset.card_filter]
    rw [Finset.sum_range_succ', add_comm]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
    congr!
  -- the bound at every step
  have hb : ∀ n z, ρ ^ {i ∈ Finset.range n | G^[i] z ∈ M}.card ≤ 1 - ‖coeffs G n z‖ ^ 2 := by
    intro n
    induction n with
    | zero => intro z; simp [coeffs]
    | succ n ih =>
      intro z
      have hi := ih (G z)
      have hlt : ‖coeffs G n (G z)‖ < 1 := by
        have : 0 < ρ ^ {i ∈ Finset.range n | G^[i] (G z) ∈ M}.card := pow_pos hρ0 _
        nlinarith [norm_nonneg (coeffs G n (G z))]
      rw [hcount]
      by_cases hz : z ∈ M
      · rw [ite_eq_left hz, pow_add, pow_one]
        exact (mul_le_mul_of_nonneg_left hi hρ0.le).trans (one_sub_normSq_pull (hk z hz).1 (hk z hz).2 hk0 hk1 hlt).2
      · rw [ite_eq_right hz, zero_add]
        refine hi.trans ?_
        have : ‖coeffs G (n + 1) z‖ ≤ ‖coeffs G n (G z)‖ := by
          simp only [coeffs, pull, hM z hz, map_zero, mul_zero, add_zero, zero_add, norm_div, norm_mul, Complex.norm_conj]
          by_cases h0 : dz G z = 0
          · simp [h0]
          · rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h0)]
        nlinarith [norm_nonneg (coeffs G (n + 1) z)]
  -- the coefficients become constant
  have h0 : ∀ n z, (∀ i, G^[i] z ∉ M) → coeffs G n z = 0 := by
    intro n
    induction n with
    | zero => intro z _; rfl
    | succ n ih =>
      intro z hz
      have : coeffs G n (G z) = 0 := ih _ fun i => by simpa [Function.iterate_succ_apply] using hz (i + 1)
      simp [coeffs, pull, this, hM z (hz 0)]
  have hst : ∀ m z, (∀ i ≥ m, G^[i] z ∉ M) → ∀ n ≥ m, coeffs G n z = coeffs G m z := by
    intro m
    induction m with
    | zero => intro z hz n _; rw [h0 n z fun i => hz i (Nat.zero_le _), h0 0 z fun i => hz i (Nat.zero_le _)]
    | succ m ih =>
      intro z hz n hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have := ih (G z) (fun i hi => by simpa [Function.iterate_succ_apply] using hz (i + 1) (by omega)) n (by omega)
      simp only [coeffs, pull, this]
  have hex : ∀ z, ∃ m, ∀ i ≥ m, G^[i] z ∉ M := by
    intro z
    by_contra h
    push Not at h
    have hinf : {i | G^[i] z ∈ M}.Infinite := by
      rw [Set.infinite_iff_exists_gt]
      exact fun a => (h (a + 1)).imp fun i hi => ⟨hi.2, by omega⟩
    obtain ⟨t, ht, htc⟩ := hinf.exists_subset_card_eq (N + 1)
    have := (Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)), ht hi⟩ : t ⊆ {i ∈ Finset.range (t.sup id + 1) | G^[i] z ∈ M})).trans (hN z _)
    omega
  choose m hm using hex
  set μ : ℂ → ℂ := fun z => coeffs G (m z) z with hμ
  have hμe : ∀ z n, m z ≤ n → coeffs G n z = μ z := fun z n hn => hst (m z) z (hm z) n hn
  have hmeas : ∀ n, Measurable (coeffs G n) := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have hc : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
      exact (hG'.add ((ih.comp hGm).mul (hc.comp hG))).div (hG.add ((ih.comp hGm).mul (hc.comp hG')))
  have hμm : Measurable μ := measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr fun z => tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (m z)] with n hn using (hμe z n hn).symm))
  have hμb : ∀ z, ‖μ z‖ ^ 2 ≤ 1 - ρ ^ N := fun z => by
    have h1 := hb (m z) z
    have h2 : ρ ^ N ≤ ρ ^ {i ∈ Finset.range (m z) | G^[i] z ∈ M}.card := pow_le_pow_of_le_one hρ0.le hρ1 (hN z _)
    change ‖coeffs G (m z) z‖ ^ 2 ≤ _
    linarith
  have hρN : 0 < ρ ^ N := pow_pos hρ0 N
  have hρN1 : ρ ^ N ≤ 1 := pow_le_one₀ hρ0.le hρ1
  refine ⟨⟨μ, hμm, ?_⟩, fun z => ?_, hμb, fun z hz => h0 _ z hz⟩
  · refine lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound (C := √(1 - ρ ^ N)) (Eventually.of_forall fun z => Real.le_sqrt_of_sq_le (hμb z))) ?_
    rw [ENNReal.ofReal_lt_one, Real.sqrt_lt' one_pos]
    linarith
  · have e1 := hμe z (max (m z) (m (G z)) + 1) ((le_max_left _ _).trans (Nat.le_succ _))
    have e2 := hμe (G z) (max (m z) (m (G z))) (le_max_right _ _)
    have hlt : ‖μ (G z)‖ < 1 := by nlinarith [hμb (G z), norm_nonneg (μ (G z))]
    rw [Preserves]
    change μ z * _ = _
    rw [← e1]
    simp only [coeffs, pull, e2]
    by_cases hz : z ∈ M
    · exact div_mul_cancel₀ _ (one_sub_normSq_pull (hk z hz).1 (hk z hz).2 hk0 hk1 hlt).1
    · rw [hM z hz]
      by_cases ha : dz G z = 0
      · simp [ha]
      · simp [ha]

/-- **A map that preserves a coefficient is conjugate to an entire function**, if it is a local diffeomorphism off a finite set. -/
theorem exists_conjugacy {G : ℂ → ℂ} {b : BeltramiCoeff} {F : Set ℂ} (hG : Continuous G) (hF : F.Finite) (hd : ∀ z ∉ F, ContDiffAt ℝ 1 G z ∧ 0 < (fderiv ℝ G z).det) (hb : ∀ᵐ z, Preserves G b.μ z) :
    ∃ φ P : ℂ → ℂ, IsQCAnalytic φ b ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ Differentiable ℂ P ∧ ∀ z, φ (G z) = P (φ z) := by
  obtain ⟨φ, ⟨hφ, h0, h1⟩, -⟩ := mrmt_unique_normalized b
  set g : ℂ → ℂ := ⇑(hφ.1.1.homeomorph φ).symm with hg
  have hfg : ∀ w, φ (g w) = w := fun w => (hφ.1.1.homeomorph φ).apply_symm_apply w
  have hgf : ∀ z, g (φ z) = z := fun z => hφ.1.1.injective (hfg (φ z))
  have hgc : Continuous g := (hφ.1.1.homeomorph φ).continuous_symm
  have hP : Continuous (φ ∘ G ∘ g) := hφ.1.1.continuous.comp (hG.comp hgc)
  have hoff : ∀ w ∉ φ '' F, DifferentiableAt ℂ (φ ∘ G ∘ g) w := by
    intro w hw
    obtain ⟨a, c⟩ := hd (g w) fun h => hw ⟨g w, h, hfg w⟩
    have := differentiableAt_conj hφ hfg a c univ_mem (hb.mono fun z hz _ => hz)
    rwa [hfg] at this
  refine ⟨φ, φ ∘ G ∘ g, hφ, h0, h1, fun w => ?_, fun z => by simp [hgf]⟩
  have hfin : (φ '' F \ {w}).Finite := (hF.image φ).subset sdiff_subset
  have hU : (φ '' F \ {w})ᶜ ∈ 𝓝 w := hfin.isClosed.isOpen_compl.mem_nhds (by simp)
  exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU).mp ⟨fun v hv => (hoff v fun h => hv.1 ⟨h, hv.2⟩).differentiableWithinAt, hP.continuousAt⟩).differentiableAt hU

end MLC.Qc
