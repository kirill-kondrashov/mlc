import Mlc.Research.RealPrimitive
import Mlc.Research.RootNotTip

/-!
# Lemma T at infinitely many primitive roots that are not real

Let `x₁` be the landing point of the parameter rays `9/56`, `11/56`, `15/56`, a branch point in the `1/3`-limb. The pair `(11/56, 15/56)` satisfies the
conditions of `PullBase` (`x1_pullBase`): over its wake the rays `1/7`, `2/7`, `4/7` land together at a repelling fixed point `α`, and the rays `11/14`,
`1/14` land at `-α`. For `n ≥ 4` its pull-backs by `n` doublings converge to the angles `(2^{n-2} - 1)/(2^n - 1)`, `2^{n-2}/(2^n - 1)` near `1/4`
(`quarterPull_pull`).

* **`nonempty_parameterRealization_quarter_primitive`**: for every `n ≥ 4` the parameter rays of these two angles land at one parameter `c₀`, not real, the
  root of a primitive component of period `n`, and Lemma T holds there. The case `n = 4` has the angles `1/5`, `4/15`.
* `infinite_complex_primitive`: these are infinitely many parameters.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

variable {c α : ℂ} {n : ℕ}

/-! ## The pair `(11/56, 15/56)` -/

lemma offSector_x1 : OffSector (11 / 56) (15 / 56) := by
  -- `2^j · t` is `t`, `2t`, `4t` or a multiple of `8`
  have key : ∀ t : ℤ, (t = 11 ∨ t = 15) → ∀ (j : ℕ) (l : ℤ),
      ¬ ((11 / 56 : ℝ) < 2 ^ j * (t / 56) + l ∧ (2 : ℝ) ^ j * (t / 56) + l < 15 / 56) := by
    rintro t ht j l ⟨h1, h2⟩
    have e1 : (11 : ℝ) < ((2 ^ j * t + 56 * l : ℤ) : ℝ) := by push_cast; linarith
    have e2 : ((2 ^ j * t + 56 * l : ℤ) : ℝ) < 15 := by push_cast; linarith
    have e1 : 11 < 2 ^ j * t + 56 * l := by exact_mod_cast e1
    have e2 : 2 ^ j * t + 56 * l < 15 := by exact_mod_cast e2
    by_cases hj : j < 3
    · interval_cases j <;> rcases ht with rfl | rfl <;> omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = 3 + i := ⟨j - 3, by omega⟩
      rw [pow_add, mul_assoc] at e1 e2
      generalize (2 : ℤ) ^ i * t = u at e1 e2
      omega
  exact fun j l => ⟨by simpa using key 11 (Or.inl rfl) j l, by simpa using key 15 (Or.inr rfl) j l⟩

/-- The rays `11/56`, `15/56` fall on `α` after three steps. -/
lemma SeventhsAt.tailLands_x1 (h : SeventhsAt c α) : TailLands c (11 / 56) (15 / 56) 3 3 :=
  ⟨α, tendsto_dynRay_add_int 1 (by norm_num) h.land₄, tendsto_dynRay_add_int 2 (by norm_num) h.land₁, h.repelling₃⟩

/-- The landing point of the ray `11/56` is not periodic. -/
lemma SeventhsAt.not_periodic_x1 (hc : c ∈ MandelbrotSet) (h : SeventhsAt c α) {w : ℂ} (hw : Lands c (11 / 56) w) {p : ℕ} (hp : 1 ≤ p) :
    (fc c)^[p] w ≠ w := by
  intro e
  have h1 : (fc c)^[2] w = -α := tendsto_nhds_unique (hw.iterate hc 2) (tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc h.land₂ 0))
  have h2 : (fc c)^[3] w = α := tendsto_nhds_unique (hw.iterate hc 3) (tendsto_dynRay_add_int 1 (by norm_num) h.land₄)
  have h3 : (fc c)^[p * 3] w = w := by rw [Function.iterate_mul]; exact Function.iterate_fixed e 3
  have h4 : (fc c)^[p * 3] w = α := by
    rw [show p * 3 = (p * 3 - 3) + 3 by omega, Function.iterate_add_apply, h2]
    exact Function.iterate_fixed h.fixed _
  rw [h3.symm.trans h4, Function.iterate_fixed h.fixed] at h1
  exact h.ne_zero (self_eq_neg.1 h1)

/-- The data of the pair `(11/56, 15/56)` over its wake. -/
theorem x1_pullBase {a b : ℕ → ℝ} (ha : a 0 = 11 / 56) (hb : b 0 = 15 / 56) : ∃ x₁, PullBase 3 3 a b x₁ := by
  obtain ⟨r₀, hr, l₁, l₂⟩ := sevenths_land_together
  obtain ⟨x₁, -, m₁, m₂, m₃, -⟩ := nonempty_parameterRealization_x1
  have hne : x₁ ≠ r₀ := fun e => x1_ne_root hr l₁ l₂ (e ▸ m₁)
  have hsub : wake (11 / 56) (15 / 56) x₁ ⊆ wake (1 / 7) (2 / 7) r₀ :=
    wake_subset_wake l₁ l₂ m₂ m₃ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have H : ∀ c ∈ MandelbrotSet, c ∈ closure (wake (11 / 56) (15 / 56) x₁) → ∃ α, SeventhsAt c α := by
    intro c hc hcl
    refine (sideIn_sevenths_of_mem_wake hr l₁ l₂ hc ?_).1
    by_cases h : c ∈ wake (11 / 56) (15 / 56) x₁
    · exact hsub h
    · have ho := isOpen_wake m₂ m₃
      have hfr : c ∈ frontier (wake (11 / 56) (15 / 56) x₁) := ho.frontier_eq ▸ ⟨hcl, h⟩
      obtain rfl : c = x₁ := frontier_wake_inter_mandelbrot m₂ m₃ ⟨hfr, hc⟩
      exact mem_wake_of_tendsto l₁ l₂ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ m₂ hne
  have A : ChainAngles (11 / 56) (15 / 56) 2 1 3 := ⟨by norm_num, by norm_num, by norm_num, ⟨11, by norm_num⟩, ⟨15, by norm_num⟩⟩
  refine ⟨x₁, by rw [ha]; exact m₂, by rw [hb]; exact m₃, ?_, ?_, ?_⟩
  · rw [ha, hb]
    intro c hc hcl
    obtain ⟨α, h⟩ := H c hc hcl
    exact h.tailLands_x1
  · rw [ha, hb]
    intro c hc hcW
    refine (chain_of_wake_of_off A offSector_x1 m₂ m₃ (fun c hc hcW => ?_) (fun i h1 h2 => ⟨1, ?_⟩) hc hcW).2.2
    · obtain ⟨α, h⟩ := H c hc (subset_closure hcW)
      exact ⟨-α, α, tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc h.land₂ 0), tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc h.land₄ 0),
        tendsto_dynRay_add_int 1 (by norm_num) h.land₄, tendsto_dynRay_add_int 2 (by norm_num) h.land₁, h.repelling₃⟩
    · interval_cases i <;> norm_num
  · rw [ha, hb]
    intro c hc hcW w hw p hp
    obtain ⟨α, h⟩ := H c hc (subset_closure hcW)
    exact h.not_periodic_x1 hc hw hp

/-! ## The angles -/

/-- `(2^{n-2} - 1)/(2^n - 1)`. -/
def quarterL (n : ℕ) : ℝ := (2 ^ (n - 2) - 1) / (2 ^ n - 1)

/-- `2^{n-2}/(2^n - 1)`. -/
def quarterR (n : ℕ) : ℝ := 2 ^ (n - 2) / (2 ^ n - 1)

/-- The pull-backs of `11/56` by `n` doublings to `quarterL n`. -/
def quarterA (n k : ℕ) : ℝ := quarterL n - (quarterL n - 11 / 56) / (2 ^ n) ^ k

/-- The pull-backs of `15/56` by `n` doublings to `quarterR n`. -/
def quarterB (n k : ℕ) : ℝ := quarterR n - (quarterR n - 15 / 56) / (2 ^ n) ^ k

lemma quarterA_zero (n : ℕ) : quarterA n 0 = 11 / 56 := by simp [quarterA]

lemma quarterB_zero (n : ℕ) : quarterB n 0 = 15 / 56 := by simp [quarterB]

section Angles

variable (hn : 4 ≤ n)
include hn

lemma two_pow_pred_two : (2 : ℝ) ^ n = 4 * 2 ^ (n - 2) := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega

lemma four_le_pow_pred_two : (4 : ℝ) ≤ 2 ^ (n - 2) := by
  have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ n - 2 by omega)
  linarith

lemma quarterL_per : (2 : ℝ) ^ n * quarterL n = quarterL n + ((2 ^ (n - 2) - 1 : ℤ) : ℝ) := by
  have h1 := two_pow_pred_two hn
  have h2 := four_le_pow_pred_two hn
  have h3 : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
  unfold quarterL; push_cast; field_simp; ring

lemma quarterR_per : (2 : ℝ) ^ n * quarterR n = quarterR n + ((2 ^ (n - 2) - 1 + 1 : ℤ) : ℝ) := by
  have h1 := two_pow_pred_two hn
  have h2 := four_le_pow_pred_two hn
  have h3 : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
  unfold quarterR; push_cast; field_simp; ring

lemma quarterA_rec (k : ℕ) : (2 : ℝ) ^ n * quarterA n (k + 1) = quarterA n k + ((2 ^ (n - 2) - 1 : ℤ) : ℝ) := by
  have h2 : (2 : ℝ) ^ n * ((quarterL n - 11 / 56) / (2 ^ n) ^ (k + 1)) = (quarterL n - 11 / 56) / (2 ^ n) ^ k := by
    rw [pow_succ ((2 : ℝ) ^ n)]; field_simp
  unfold quarterA
  rw [mul_sub, h2, quarterL_per hn]; ring

lemma quarterB_rec (k : ℕ) : (2 : ℝ) ^ n * quarterB n (k + 1) = quarterB n k + ((2 ^ (n - 2) - 1 + 1 : ℤ) : ℝ) := by
  have h2 : (2 : ℝ) ^ n * ((quarterR n - 15 / 56) / (2 ^ n) ^ (k + 1)) = (quarterR n - 15 / 56) / (2 ^ n) ^ k := by
    rw [pow_succ ((2 : ℝ) ^ n)]; field_simp
  unfold quarterB
  rw [mul_sub, h2, quarterR_per hn]; ring

theorem quarterPull_limit : PullLimit n (quarterA n) (quarterB n) (quarterL n) (quarterR n) (2 ^ (n - 2) - 1) := by
  have h1 := two_pow_pred_two hn
  have h2 := four_le_pow_pred_two hn
  have h3 : (0 : ℝ) < 2 ^ n - 1 := by linarith
  refine ⟨quarterL_per hn, quarterR_per hn, ?_, ?_, ?_⟩
  · rw [quarterA_zero, quarterL, div_lt_div_iff₀ (by norm_num) h3]; linarith
  · rw [quarterL, quarterR, div_lt_div_iff_of_pos_right h3]; linarith
  · rw [quarterB_zero, quarterR, div_lt_div_iff₀ h3 (by norm_num)]; linarith

theorem quarterPull_pull : PairPull n 3 3 (quarterA n) (quarterB n) (2 ^ (n - 2) - 1) := by
  have h1 := two_pow_pred_two hn
  have h2 := four_le_pow_pred_two hn
  have hA := quarterA_rec hn 0
  have hB := quarterB_rec hn 0
  rw [quarterA_zero] at hA
  rw [quarterB_zero] at hB
  push_cast at hA hB
  refine ⟨by omega, by norm_num, ?_, ?_, ?_, ?_, quarterA_rec hn, quarterB_rec hn, ⟨11, ?_⟩, ⟨15, ?_⟩, fun i hi hin => ?_, ?_⟩
  · rw [quarterA_zero, quarterB_zero]; norm_num
  · rw [quarterA_zero, quarterB_zero]; norm_num
  · rw [quarterA_zero]
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h) (show (0 : ℝ) ≤ 2 ^ n by positivity)]
  · rw [quarterB_zero]
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h) (show (0 : ℝ) ≤ 2 ^ n by positivity)]
  · rw [quarterA_zero]; norm_num
  · rw [quarterB_zero]; norm_num
  · rw [quarterA_zero, quarterB_zero]
    -- `2^n a_1 = 2^{n-2} - 45/56`, `2^n b_1 = 2^{n-2} + 15/56`
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have eA : quarterA n (0 + 1) = 1 / 4 - 45 / 56 / 2 ^ n := by field_simp; linarith
    have eB : quarterB n (0 + 1) = 1 / 4 + 15 / 56 / 2 ^ n := by field_simp; linarith
    rw [zero_add] at eA eB
    rw [eA, eB]
    rcases hi.eq_or_lt with rfl | hi2
    · have h3 : (1 : ℝ) / 2 ^ n ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have e1 : (45 / 56 / 2 ^ n : ℝ) = 45 / 56 * (1 / 2 ^ n) := by ring
      have e2 : (15 / 56 / 2 ^ n : ℝ) = 15 / 56 * (1 / 2 ^ n) := by ring
      rw [e1, e2]
      exact ⟨1, by push_cast; linarith, by push_cast; linarith⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      have h3 : (2 : ℝ) ^ (j + 2) / 2 ^ n ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hp (by norm_num), one_mul, ← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : (0 : ℝ) < 2 ^ (j + 2) / 2 ^ n := by positivity
      have e1 : (2 : ℝ) ^ (j + 2) * (1 / 4 - 45 / 56 / 2 ^ n) = 2 ^ j - 45 / 56 * (2 ^ (j + 2) / 2 ^ n) := by ring
      have e2 : (2 : ℝ) ^ (j + 2) * (1 / 4 + 15 / 56 / 2 ^ n) = 2 ^ j + 15 / 56 * (2 ^ (j + 2) / 2 ^ n) := by ring
      rw [e1, e2]
      exact ⟨2 ^ j, by push_cast; linarith, by push_cast; linarith⟩
  · rw [quarterA_zero, quarterB_zero]; exact offSector_x1

/-- The equations of the two angles in integers. -/
lemma quarter_mul : 4 * ((2 : ℝ) ^ n - 1) * quarterL n = 2 ^ n - 4 ∧ 4 * ((2 : ℝ) ^ n - 1) * quarterR n = 2 ^ n := by
  have h1 := two_pow_pred_two hn
  have h2 := four_le_pow_pred_two hn
  have h3 : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
  unfold quarterL quarterR
  exact ⟨by field_simp; linarith, by field_simp; linarith⟩

/-- The powers of `2` below `2^n`: the last one, or at most a quarter. -/
lemma pow_mod_cases (i : ℕ) : (1 : ℤ) ≤ 2 ^ (i % n) ∧ (16 : ℤ) ≤ 2 ^ n ∧ ((2 : ℤ) * 2 ^ (i % n) = 2 ^ n ∨ (4 : ℤ) * 2 ^ (i % n) ≤ 2 ^ n) := by
  have h := Nat.mod_lt i (show 0 < n by omega)
  refine ⟨one_le_pow₀ (by norm_num), by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hn, ?_⟩
  by_cases e : i % n + 1 = n
  · exact Or.inl (by rw [← pow_succ', e])
  · refine Or.inr ?_
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma quarterL_exact (i : ℕ) (h : ∃ j : ℤ, (2 : ℝ) ^ i * quarterL n = quarterL n + j) : n ∣ i := by
  obtain ⟨j, hj⟩ := h
  have h1 : ((2 : ℝ) ^ i - 1) * (2 ^ n - 4) = 4 * (2 ^ n - 1) * j := by
    linear_combination 4 * ((2 : ℝ) ^ n - 1) * hj - ((2 : ℝ) ^ i - 1) * (quarter_mul hn).1
  have h2 : ((2 : ℤ) ^ i - 1) * (2 ^ n - 4) = 4 * (2 ^ n - 1) * j := by exact_mod_cast h1
  have h3 : (2 ^ n - 1 : ℤ) ∣ 3 * (2 ^ i - 1) := ⟨2 ^ i - 1 - 4 * j, by linear_combination -h2⟩
  obtain ⟨t, ht⟩ : (2 ^ n - 1 : ℤ) ∣ 3 * (2 ^ (i % n) - 1) := by
    have := dvd_sub h3 ((dvd_pow_sub_pow_mod (n := n) i).mul_left 3)
    rwa [show (3 * (2 ^ i - 1) - 3 * (2 ^ i - 2 ^ (i % n)) : ℤ) = 3 * (2 ^ (i % n) - 1) by ring] at this
  obtain ⟨g1, g2, g3⟩ := pow_mod_cases hn i
  have h5 : (2 ^ (i % n) - 1 : ℤ) = 0 := by
    rcases g3 with g3 | g3
    · -- `3 (2^{n-1} - 1)` is between one and two times `2^n - 1`
      exfalso
      have t1 : 1 < t := by by_contra h; nlinarith [not_lt.1 h]
      nlinarith
    · have t1 : t < 1 := by by_contra h; nlinarith [not_lt.1 h]
      nlinarith
  by_contra h6
  have h7 : 1 ≤ i % n := Nat.pos_of_ne_zero fun h => h6 (Nat.dvd_of_mod_eq_zero h)
  have h8 : (2 : ℤ) ≤ 2 ^ (i % n) := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) h7
  linarith

lemma quarterR_not_orbit (j : ℕ) (l : ℤ) : quarterR n ≠ 2 ^ j * quarterL n + l := by
  intro h
  obtain ⟨m1, m2⟩ := quarter_mul hn
  have h1 : (2 : ℝ) ^ n = 2 ^ j * (2 ^ n - 4) + 4 * (2 ^ n - 1) * l := by
    linear_combination 4 * ((2 : ℝ) ^ n - 1) * h + (2 : ℝ) ^ j * m1 - m2
  have h2 : (2 : ℤ) ^ n = 2 ^ j * (2 ^ n - 4) + 4 * (2 ^ n - 1) * l := by exact_mod_cast h1
  have h3 : (2 ^ n - 1 : ℤ) ∣ 3 * 2 ^ j + 1 := ⟨2 ^ j + 4 * l - 1, by linear_combination h2⟩
  obtain ⟨t, ht⟩ : (2 ^ n - 1 : ℤ) ∣ 3 * 2 ^ (j % n) + 1 := by
    have := dvd_sub h3 ((dvd_pow_sub_pow_mod (n := n) j).mul_left 3)
    rwa [show (3 * 2 ^ j + 1 - 3 * (2 ^ j - 2 ^ (j % n)) : ℤ) = 3 * 2 ^ (j % n) + 1 by ring] at this
  obtain ⟨g1, g2, g3⟩ := pow_mod_cases hn j
  have t0 : 0 < t := by by_contra h; nlinarith [not_lt.1 h]
  rcases g3 with g3 | g3
  · have t1 : 1 < t := by by_contra h; nlinarith [not_lt.1 h]
    nlinarith
  · nlinarith

/-! ## The roots -/

/-- **Lemma T at a primitive root of period `n` that is not real**, for every `n ≥ 4`: the parameter rays `(2^{n-2} - 1)/(2^n - 1)` and
`2^{n-2}/(2^n - 1)` land there. -/
theorem nonempty_parameterRealization_quarter_primitive : ∃ c₀ : ℂ, Tendsto (paraRay ((2 ^ (n - 2) - 1) / (2 ^ n - 1))) (𝓝[>] 1) (𝓝 c₀) ∧
    Tendsto (paraRay (2 ^ (n - 2) / (2 ^ n - 1))) (𝓝[>] 1) (𝓝 c₀) ∧ conj c₀ ≠ c₀ ∧
    (∃ z₀, Function.minimalPeriod (fc c₀) z₀ = n ∧ deriv ((fc c₀)^[n]) z₀ = 1) ∧
    ∀ β : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet c₀ β) := by
  obtain ⟨x₁, B⟩ := x1_pullBase (quarterA_zero n) (quarterB_zero n)
  have P := quarterPull_pull hn
  have T := quarterPull_limit hn
  obtain ⟨c₀, h₁, h₂, hz, hT⟩ := B.nonempty_parameterRealization P T (quarterL_exact hn) (quarterR_not_orbit hn)
  refine ⟨c₀, h₁, h₂, fun hc => ?_, hz, hT⟩
  -- the parameter ray `1 - θ` would land at `c₀` too, but it is not in the wake of `x₁`
  obtain ⟨x, hx, W⟩ := B.exists_nest P
  have h3 := T.left
  have h4 := T.lt.trans T.right
  have h5 := paraRay_one_sub_tendsto h₁
  rw [hc] at h5
  refine not_mem_wake_of_tendsto_opposite (W.land_left 0) (W.land_right 0) (P.lt_k 0) (P.len_k 0) ?_ h5 (W.mem_wake P T h₁ 0)
  rw [quarterA_zero] at h3 ⊢
  rw [quarterB_zero] at h4 ⊢
  exact ⟨by linarith, by linarith⟩

end Angles

/-- **Lemma T holds at infinitely many roots of primitive components that are not real.** -/
theorem infinite_complex_primitive : {c₀ : ℂ | conj c₀ ≠ c₀ ∧ (∃ n, 4 ≤ n ∧ ∃ z₀, Function.minimalPeriod (fc c₀) z₀ = n ∧ deriv ((fc c₀)^[n]) z₀ = 1) ∧
    ∀ β : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet c₀ β)}.Infinite := by
  choose c _ _ hne hz hT using fun k : ℕ => nonempty_parameterRealization_quarter_primitive (n := k + 4) (by omega)
  refine Set.infinite_of_injective_forall_mem (f := c) (fun k k' e => ?_) fun k => ⟨hne k, ⟨k + 4, by omega, hz k⟩, hT k⟩
  obtain ⟨z, h1, h2⟩ := hz k
  obtain ⟨z', h1', h2'⟩ := hz k'
  rw [← e] at h1' h2'
  have := period_unique (by omega) (by omega) h1 h2 h1' h2'
  omega

end

end MLC.Quadratic
