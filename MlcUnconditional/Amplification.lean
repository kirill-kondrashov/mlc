import MlcUnconditional.CoveringTowerDomains

/-!
# The vertical part of linear amplification

For stage 11 of `docs/plans/bounded_satellites.md`; Corollary "amplify" of `docs/independent`, Section 6. No code of Kurik, no result of Jaswal; the statement of linear amplification (`archive/preprint/v71/ch14_open.tex`) is Jaswal's, and only its vertical part is proved here.

* `cap Λ U`: the least energy of a test function in `U` that is `1` on `Λ`.
* **`sum_cap_le`**: `∑ cap (Λ 0 a) (V 0) ≤ C (p + B √((W + ∑ cap (Λ m a) (U m a)) (W + m)))`, where `W` is the capacity of all sets of the last level together.
* **`amplification`**: if the sets of the last level have capacity at most `w` in disjoint pieces, and after `m` steps back their capacities in the whole domain are together at least `ε p w`, and `w ≥ C / ε`, then `ε² p w ≤ C B² (W + m)`. So `W` is at least a multiple of `p w`, up to `m`; no constant depends on `p`.
-/

open Set MeasureTheory Complex
open scoped ENNReal

namespace MLC.Covering

/-- The least energy of a test function in `U` that is `1` on `Λ`. -/
noncomputable def cap (Λ U : Set ℂ) : ℝ≥0∞ := ⨅ (h : ℂ → ℝ) (_ : TestIn U h ∧ ∀ z ∈ Λ, h z = 1), energy h

lemma cap_le {Λ U : Set ℂ} {h : ℂ → ℝ} (h1 : TestIn U h) (h2 : ∀ z ∈ Λ, h z = 1) : cap Λ U ≤ energy h := iInf₂_le h ⟨h1, h2⟩

lemma exists_test_of_cap_lt {Λ U : Set ℂ} {c : ℝ≥0∞} (h : cap Λ U < c) : ∃ u : ℂ → ℝ, TestIn U u ∧ (∀ z ∈ Λ, u z = 1) ∧ energy u < c := by
  obtain ⟨u, hu⟩ := iInf_lt_iff.1 h
  obtain ⟨⟨h1, h2⟩, h3⟩ := iInf_lt_iff.1 hu
  exact ⟨u, h1, h2, h3⟩

/-- A smaller set or a larger domain has a smaller capacity. -/
lemma cap_mono {Λ Λ' U U' : Set ℂ} (h1 : Λ ⊆ Λ') (h2 : U' ⊆ U) : cap Λ U ≤ cap Λ' U' :=
  le_iInf₂ fun _ hu => cap_le ⟨hu.1.smooth, hu.1.compact, hu.1.sub.trans h2, hu.1.nonneg, hu.1.le_one⟩ fun z hz => hu.2 z (h1 hz)

/-- **Both laws in one step, for capacities.** `W` and `w a` are upper bounds, not necessarily the capacities. -/
theorem sum_cap_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ι : Type) [Fintype ι] (m : ℕ) (V : ℕ → Set ℂ) (φ g : ℕ → ℂ → ℂ) (U : ℕ → ι → Set ℂ) (d : ℕ → ι → ℕ), Discs m V φ g U d → ∀ (Λ : ℕ → ι → Set ℂ) (B : ℕ),
    (∀ k ≤ m, ∀ a, Λ k a ⊆ U k a) → (∀ k < m, ∀ a, MapsTo (g k) (Λ k a) (Λ (k + 1) a)) → (∀ a, IsPreconnected (Λ 0 a)) → (∀ a, (Λ 0 a).Nonempty) → (∀ a, ∀ k ≤ m, ∏ j ∈ Finset.range k, d j a ≤ B) →
    ∀ (W : ℝ≥0∞) (w : ι → ℝ≥0∞), cap (⋃ a, Λ m a) (V m) < W → (∀ a, cap (Λ m a) (U m a) < w a) →
    ∑ a, cap (Λ 0 a) (V 0) ≤ C * (Fintype.card ι + B * ((W + ∑ a, w a) * (W + m)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, H⟩ := exists_tests_domains
  refine ⟨C, hC, fun ι _ m V φ g U d D Λ B hΛ hΛm hΛc hΛn hB W w hW hw => ?_⟩
  obtain ⟨v, hv, hv1, hvW⟩ := exists_test_of_cap_lt hW
  choose β hβ hβ1 hβw using fun a => exists_test_of_cap_lt (hw a)
  obtain ⟨h, h1, h2⟩ := H ι m V φ g U d D Λ v β B hΛ hΛm hΛc hΛn hv hβ (fun a z hz => hv1 z (mem_iUnion_of_mem a hz)) hβ1 hB
  refine (Finset.sum_le_sum fun a _ => cap_le (h1 a).1 (h1 a).2).trans (h2.trans ?_)
  gcongr with a
  exact (hβw a).le

/-- **The vertical part of linear amplification.** -/
theorem amplification : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (m : ℕ) (V : ℕ → Set ℂ) (φ g : ℕ → ℂ → ℂ) (U : ℕ → ι → Set ℂ) (d : ℕ → ι → ℕ), Discs m V φ g U d → ∀ (Λ : ℕ → ι → Set ℂ) (B : ℕ),
    (∀ k ≤ m, ∀ a, Λ k a ⊆ U k a) → (∀ k < m, ∀ a, MapsTo (g k) (Λ k a) (Λ (k + 1) a)) → (∀ a, IsPreconnected (Λ 0 a)) → (∀ a, (Λ 0 a).Nonempty) → (∀ a, ∀ k ≤ m, ∏ j ∈ Finset.range k, d j a ≤ B) →
    ∀ W w ε : ℝ, 0 ≤ W → 0 < ε → ε ≤ 1 → C / ε ≤ w → cap (⋃ a, Λ m a) (V m) < ENNReal.ofReal W → (∀ a, cap (Λ m a) (U m a) < ENNReal.ofReal w) →
    ENNReal.ofReal (ε * ((Fintype.card ι : ℝ) * w)) ≤ ∑ a, cap (Λ 0 a) (V 0) → ε ^ 2 * ((Fintype.card ι : ℝ) * w) ≤ C * B ^ 2 * (W + m) := by
  obtain ⟨C₀, hC₀, H⟩ := sum_cap_le
  set c : ℝ := C₀.toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  refine ⟨8 * c ^ 2 + 2 * c + 1, by positivity, fun ι _ m V φ g U d D Λ B hΛ hΛm hΛc hΛn hB W w ε hW hε hε1 hw hWc hwc hsum => ?_⟩
  set C : ℝ := 8 * c ^ 2 + 2 * c + 1 with hC
  have hC1 : 1 ≤ C := by rw [hC]; nlinarith [sq_nonneg c]
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  set P : ℝ := (Fintype.card ι : ℝ) with hP
  have hP0 : 0 ≤ P := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  rcases isEmpty_or_nonempty ι with h0 | h0
  · rw [show P = 0 by rw [hP, Fintype.card_eq_zero]; simp]
    have : 0 ≤ C * B ^ 2 * (W + m) := by positivity
    simpa using this
  have hB1 : (1 : ℝ) ≤ B := by
    have := hB (Classical.arbitrary ι) 0 (Nat.zero_le _)
    rw [Finset.range_zero, Finset.prod_empty] at this
    exact_mod_cast this
  have hB2 : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB1
  rcases le_total (P * w) W with h1 | h1
  · -- the capacity of all sets is already large
    have h2 : ε ^ 2 * (P * w) ≤ 1 * (P * w) := mul_le_mul_of_nonneg_right (pow_le_one₀ hε.le hε1) (by positivity)
    have h3 : 1 * (W + m) ≤ C * B ^ 2 * (W + m) := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hC1 hB2) (by positivity)
    linarith
  -- the inequality in real numbers
  set R : ℝ := (W + P * w) * (W + m) with hR
  have hR0 : 0 ≤ R := by positivity
  have h2 : ε * (P * w) ≤ c * (P + B * √R) := by
    have h3 := hsum.trans (H ι m V φ g U d D Λ B hΛ hΛm hΛc hΛn hB (ENNReal.ofReal W) (fun _ => ENNReal.ofReal w) hWc hwc)
    have e : C₀ * ((Fintype.card ι : ℝ≥0∞) + B * ((ENNReal.ofReal W + ∑ _a : ι, ENNReal.ofReal w) * (ENNReal.ofReal W + m)) ^ (1 / 2 : ℝ)) = ENNReal.ofReal (c * (P + B * √R)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hc0, hc, ENNReal.ofReal_toReal hC₀, ENNReal.ofReal_add hP0 (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hR0 (by norm_num), hR, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hW (by positivity), ENNReal.ofReal_add hW hm0, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [e] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have h3 : c * P ≤ ε * (P * w) / 2 := by
    have h4 : 2 * c ≤ ε * w := by
      have := (div_le_iff₀ hε).1 hw
      nlinarith [sq_nonneg c]
    nlinarith
  have h4 : ε * (P * w) ≤ 2 * c * B * √R := by nlinarith
  have h5 : R ≤ 2 * (P * w) * (W + m) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hPw : 0 < P * w := by
    have : 0 < P := by rw [hP]; exact_mod_cast Fintype.card_pos
    positivity
  have h6 : (ε * (P * w)) ^ 2 ≤ 8 * c ^ 2 * B ^ 2 * (W + m) * (P * w) := by
    calc (ε * (P * w)) ^ 2 ≤ (2 * c * B * √R) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      _ = 4 * c ^ 2 * B ^ 2 * √R ^ 2 := by ring
      _ = 4 * c ^ 2 * B ^ 2 * R := by rw [Real.sq_sqrt hR0]
      _ ≤ 4 * c ^ 2 * B ^ 2 * (2 * (P * w) * (W + m)) := by gcongr
      _ = _ := by ring
  have h7 : ε ^ 2 * (P * w) ≤ 8 * c ^ 2 * B ^ 2 * (W + m) := le_of_mul_le_mul_right (by nlinarith) hPw
  refine h7.trans ?_
  have h8 : 0 ≤ (2 * c + 1) * B ^ 2 * (W + m) := by positivity
  rw [hC]; nlinarith

end MLC.Covering
