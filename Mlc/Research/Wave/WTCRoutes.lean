import Mlc.Research.Wave.WTCRecord
/-!
# Constants of the contraction: comparison, threshold coupling, and super-exponential growth

This module treats the dependence of the exponential bound of the Teichmüller contraction on the
data, in the abstract model of `WTCRecord.lean`.

* **Comparison** (`expGrowth_of_comparison`, `tailExp_of_comparison`). A bounded comparison
  `W'_k ≤ λ W_k + c` of two towers with the same relative periods transfers the exponential
  bound, and the tail bound: this is all that "the pseudo-Siegel degeneration equals the
  quadratic-like one up to a bounded factor at the levels that need no regularization" has to supply
  for the bounded-type tails.
* **Coupling of the constants** (`exists_threshold_of_sublinear`,
  `aPrioriBounds_of_capFamily_tailFamily`). If the cap is available for every jump factor `C` with a
  period threshold `P₀(C)`, and the tail base at the period `P` is `Δ(P)`, the sharp tail form
  (`aPrioriBounds_of_recordCap_tailExp_at`) needs one `C ≥ 2` with `Δ(P₀(C)) < C`; a sublinear
  composition `Δ(P₀(C)) ≤ θ C + η`, `θ < 1`, provides it. This is the precise content of the question
  how the published `Δ_p̄` grows with `p̄`: only its growth relative to the threshold function of the
  cap matters, and no uniformity in the period is needed otherwise.
* **Super-exponential growth** (`not_isBigO_pow_of_unbounded`, `exists_prod_gt_pow`). If the
  one-step bound of the contraction is a nondecreasing unbounded function `Δ(p)` of the relative
  period and the periods of the tower tend to infinity, the resulting bound
  `w₀ ∏_{k<n} Δ(rel k)` exceeds every exponential: the argument of the survey cannot prove an
  exponential bound along such a tower, which is the reason the cap on the jumps is needed there.

The widths are abstract positive numbers; nothing here defines a modulus.
-/

namespace MLC.Research.WTC

open Finset MLC.Research

noncomputable section

/-! ### Comparison of two towers -/

/-- **A bounded comparison transfers the exponential bound.** -/
theorem expGrowth_of_comparison {T T' : WidthTower} {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (h : ∀ k, T'.width k ≤ lam * T.width k + c) (hexp : T.ExpGrowth) : T'.ExpGrowth := by
  obtain ⟨A, Δ, hΔ, hA⟩ := hexp
  have hΔ1 : 1 ≤ max Δ 1 := le_max_right _ _
  have hΔ0 : 0 < max Δ 1 := lt_of_lt_of_le one_pos hΔ1
  have hA0 : 0 ≤ A := by
    have h1 := hA 0
    have h2 := T.width_pos 0
    simp only [pow_zero, mul_one] at h1
    linarith
  refine ⟨lam * A + c, max Δ 1, hΔ0, fun k => ?_⟩
  have h1 : T.width k ≤ A * max Δ 1 ^ k :=
    (hA k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ.le (le_max_left _ _) k) hA0)
  have h2 : (1 : ℝ) ≤ max Δ 1 ^ k := one_le_pow₀ hΔ1
  calc T'.width k ≤ lam * T.width k + c := h k
    _ ≤ lam * (A * max Δ 1 ^ k) + c * max Δ 1 ^ k := by
        have := mul_le_mul_of_nonneg_left h1 hlam
        have h3 : c ≤ c * max Δ 1 ^ k := by nlinarith
        linarith
    _ = (lam * A + c) * max Δ 1 ^ k := by ring

/-- **A bounded comparison transfers the tail bound**, for towers with the same relative
periods. -/
theorem tailExp_of_comparison {T T' : WidthTower} {P₀ : ℕ} {lam c : ℝ} (hrel : ∀ k, T'.rel k = T.rel k)
    (hlam : 0 ≤ lam) (hc : 0 ≤ c) (h : ∀ k, T'.width k ≤ lam * T.width k + c)
    (hT : TailExpGrowth T P₀) : TailExpGrowth T' P₀ := by
  obtain ⟨Δ, hΔ, hA⟩ := hT
  have hΔ1 : 1 ≤ max Δ 1 := le_max_right _ _
  have hΔ0 : 0 < max Δ 1 := lt_of_lt_of_le one_pos hΔ1
  refine ⟨max Δ 1, hΔ0, fun m hm => ?_⟩
  obtain ⟨A, hAm⟩ := hA m (fun k hk => by rw [← hrel k]; exact hm k hk)
  have hA0 : 0 ≤ A := by
    have h1 := hAm 0
    have h2 := T.width_pos (m + 0)
    simp only [pow_zero, mul_one] at h1
    linarith
  refine ⟨lam * A + c, fun j => ?_⟩
  have h1 : T.width (m + j) ≤ A * max Δ 1 ^ j :=
    (hAm j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ.le (le_max_left _ _) j) hA0)
  have h2 : (1 : ℝ) ≤ max Δ 1 ^ j := one_le_pow₀ hΔ1
  calc T'.width (m + j) ≤ lam * T.width (m + j) + c := h (m + j)
    _ ≤ lam * (A * max Δ 1 ^ j) + c * max Δ 1 ^ j := by
        have := mul_le_mul_of_nonneg_left h1 hlam
        have h3 : c ≤ c * max Δ 1 ^ j := by nlinarith
        linarith
    _ = (lam * A + c) * max Δ 1 ^ j := by ring

/-! ### The coupling `Δ(P₀(C)) < C` -/

/-- A sublinear composition of the tail base and the period threshold of the cap has a jump factor
at which the base is below the factor. -/
theorem exists_threshold_of_sublinear {Δfn P₀fn : ℝ → ℝ} {θ η : ℝ} (hθ : θ < 1)
    (h : ∀ C : ℝ, 2 ≤ C → Δfn (P₀fn C) ≤ θ * C + η) :
    ∃ C₁ : ℝ, 2 ≤ C₁ ∧ ∀ C : ℝ, C₁ ≤ C → Δfn (P₀fn C) < C := by
  refine ⟨max 2 (|η| / (1 - θ) + 1), le_max_left _ _, fun C hC => ?_⟩
  have h2 : 2 ≤ C := (le_max_left _ _).trans hC
  have h3 : |η| / (1 - θ) + 1 ≤ C := (le_max_right _ _).trans hC
  have hθ' : 0 < 1 - θ := by linarith
  have h4 : |η| < (1 - θ) * C := by
    have : |η| / (1 - θ) < C := by linarith
    rwa [div_lt_iff₀ hθ', mul_comm] at this
  have h5 := h C h2
  have h6 : η ≤ |η| := le_abs_self η
  nlinarith

/-- **A priori bounds from families of constants.** Suppose that for every jump factor `C ≥ 2` the
cap at the records of period above `P₀ C` holds with a ceiling `B₀ C`, that the halving dichotomy
holds at every factor, that the tail bound at the period `P` has the base `Δ P > 0`, and that
some `C ≥ 2` has `Δ (P₀ C) < C`. Then the degeneration is bounded. The only coupling between the
growth of the tail bases and of the thresholds is this inequality. -/
theorem aPrioriBounds_of_capFamily_tailFamily {T : WidthTower} {P₀ : ℝ → ℕ} {B₀ Δ : ℝ → ℝ}
    (hcap : ∀ C : ℝ, 2 ≤ C → LargePeriodRecordCap T (P₀ C) C (B₀ C))
    (hD : ∀ C : ℝ, 0 < C → HalvingDichotomy T C) (hΔ : ∀ C : ℝ, 0 < Δ C)
    (htail : ∀ C : ℝ, ∀ m, (∀ k, m ≤ k → T.rel k ≤ P₀ C) →
      ∃ A : ℝ, ∀ j, T.width (m + j) ≤ A * Δ C ^ j)
    (hC : ∃ C : ℝ, 2 ≤ C ∧ Δ C < C) : T.APrioriBounds := by
  obtain ⟨C, hC2, hΔC⟩ := hC
  exact aPrioriBounds_of_recordCap_tailExp_at hC2 (hΔ C) hΔC (hcap C hC2) (hD C (by linarith))
    (htail C)

/-! ### Super-exponential growth of the bound for an unbounded one-step displacement -/

/-- **The constants of the contraction may be taken nondecreasing in the bound `p̄`**: every
`Δ : ℕ → ℝ` has the nondecreasing majorant `p ↦ ∑_{q ≤ p} |Δ q|`. A tower of type `p̄` is a tower of
type `p̄ + 1`, so the constant `Δ_{p̄+1}` serves `p̄` as well. -/
theorem exists_monotone_envelope (Δ : ℕ → ℝ) : ∃ Δ' : ℕ → ℝ, Monotone Δ' ∧ ∀ p, Δ p ≤ Δ' p := by
  refine ⟨fun p => ∑ q ∈ range (p + 1), |Δ q|, ?_, fun p => ?_⟩
  · intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab))
      (fun _ _ _ => abs_nonneg _)
  · calc Δ p ≤ |Δ p| := le_abs_self _
      _ ≤ ∑ q ∈ range (p + 1), |Δ q| :=
          Finset.single_le_sum (f := fun q => |Δ q|) (fun _ _ => abs_nonneg _)
            (mem_range.mpr (Nat.lt_succ_self p))

/-- If the factors tend to infinity, their product beats every exponential. -/
theorem exists_prod_gt_pow {f : ℕ → ℝ} (hpos : ∀ k, 0 < f k) (hlim : ∀ b : ℝ, ∃ N : ℕ, ∀ k, N ≤ k → b < f k)
    (b A : ℝ) (hb : 0 < b) : ∃ n : ℕ, A * b ^ n < ∏ k ∈ range n, f k := by
  obtain ⟨N, hN⟩ := hlim (2 * b)
  set c : ℝ := ∏ k ∈ range N, f k with hc
  have hcpos : 0 < c := Finset.prod_pos fun k _ => hpos k
  -- `∏_{k<N+j} f k ≥ c (2b)^j`
  have h1 : ∀ j : ℕ, c * (2 * b) ^ j ≤ ∏ k ∈ range (N + j), f k := by
    intro j
    induction j with
    | zero => simp [hc]
    | succ j ih =>
      rw [← add_assoc, Finset.prod_range_succ]
      calc c * (2 * b) ^ (j + 1) = (c * (2 * b) ^ j) * (2 * b) := by ring
        _ ≤ (∏ k ∈ range (N + j), f k) * f (N + j) :=
            mul_le_mul ih (hN (N + j) (by omega)).le (by positivity)
              (Finset.prod_nonneg fun k _ => (hpos k).le)
  -- the geometric ratio `2` eventually beats `A b^N / c`
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (A * b ^ N / c) (by norm_num : (1 : ℝ) < 2)
  refine ⟨N + j, ?_⟩
  have h2 : A * b ^ N < c * 2 ^ j := by
    rw [div_lt_iff₀ hcpos] at hj
    linarith
  have hbj : 0 < b ^ j := pow_pos hb j
  calc A * b ^ (N + j) = (A * b ^ N) * b ^ j := by ring
    _ < (c * 2 ^ j) * b ^ j := mul_lt_mul_of_pos_right h2 hbj
    _ = c * (2 * b) ^ j := by rw [mul_pow]; ring
    _ ≤ ∏ k ∈ range (N + j), f k := h1 j

/-- **The product of a nondecreasing unbounded one-step bound over a tower of unbounded periods
beats every exponential.** If `Δ` is positive, nondecreasing and unbounded and `rel k → ∞`, then
`w₀ ∏_{k<n} Δ(rel k)` is not `O(b^n)` for any `b`. -/
theorem not_isBigO_pow_of_unbounded {Δ : ℕ → ℝ} (hpos : ∀ p, 0 < Δ p) (hmono : Monotone Δ)
    (hunb : ∀ b : ℝ, ∃ p, b < Δ p) {rel : ℕ → ℕ} (hrel : ∀ P : ℕ, ∃ N, ∀ k, N ≤ k → P < rel k)
    (b A : ℝ) (hb : 0 < b) : ∃ n : ℕ, A * b ^ n < ∏ k ∈ range n, Δ (rel k) := by
  refine exists_prod_gt_pow (f := fun k => Δ (rel k)) (fun k => hpos _) (fun b' => ?_) b A hb
  obtain ⟨p, hp⟩ := hunb b'
  obtain ⟨N, hN⟩ := hrel p
  exact ⟨N, fun k hk => lt_of_lt_of_le hp (hmono (hN k hk).le)⟩

end

end MLC.Research.WTC
