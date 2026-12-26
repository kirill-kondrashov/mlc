import Mlc.Research.OddNest

/-!
# A primitive root with the winding `5`

The angles `13/31`, `18/31` have the period `5`, and `2⁵ · 13/31 = 13/31 + 13`, `2⁵ · 18/31 = 18/31 + 18`. So the winding is `5`, and the structure
`PairPull`, which asks for the winding `1`, does not apply.

* `PairAngles.of_lt`: the conditions of `PairAngles` on all images follow from the ones on the images before the repetition.
* `pair_five_twelfths`, `pair_thirteen`: `(5/12, 7/12)` and `(13/31, 18/31)` are characteristic pairs of angles.
* `thirteen_oddPull`: the pull-backs of the first pair along the second one satisfy `OddPull`.
* **`nonempty_parameterRealization_thirteen`**: the parameter rays `13/31`, `18/31` land at one parameter, the root of a primitive component of period `5`,
  and Lemma T holds there.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-- **The conditions of `PairAngles` on finitely many images are sufficient.** -/
theorem PairAngles.of_lt {a b : ℝ} {k p : ℕ} (hp : 1 ≤ p) (lt : a < b) (len : b < a + 1) (h₁ : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * a) = 2 ^ k * a + m)
    (h₂ : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * b) = 2 ^ k * b + m)
    (off : ∀ j < k + p, ∀ l : ℤ, ¬ (a < 2 ^ j * a + l ∧ 2 ^ j * a + l < b) ∧ ¬ (a < 2 ^ j * b + l ∧ 2 ^ j * b + l < b))
    (half : ∀ φ, a < φ → φ < b → ∀ i < k + p, SameHalf φ (2 ^ i * a) (2 ^ i * b)) : PairAngles a b k p := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨m', hm'⟩ := h₂
  -- each image is one of the first ones, up to an integer
  have red : ∀ i : ℕ, ∃ j < k + p, ∃ s t : ℤ, (2 : ℝ) ^ i * a = 2 ^ j * a + s ∧ (2 : ℝ) ^ i * b = 2 ^ j * b + t := fun i => by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases lt_or_ge i (k + p) with h | h
      · exact ⟨i, h, 0, 0, by simp, by simp⟩
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le h
        obtain ⟨j, hj, s, t, h1, h2⟩ := ih (k + i') (by omega)
        refine ⟨j, hj, s + 2 ^ i' * m, t + 2 ^ i' * m', ?_, ?_⟩
        · rw [pow_add] at h1; push_cast; rw [pow_add, pow_add]; linear_combination h1 + (2 : ℝ) ^ i' * hm
        · rw [pow_add] at h2; push_cast; rw [pow_add, pow_add]; linear_combination h2 + (2 : ℝ) ^ i' * hm'
  refine ⟨hp, lt, len, ⟨m, hm⟩, ⟨m', hm'⟩, fun i l => ?_, fun φ h1 h2 i => ?_⟩
  · obtain ⟨j, hj, s, t, e1, e2⟩ := red i
    have g1 := (off j hj (s + l)).1
    have g2 := (off j hj (t + l)).2
    push_cast at g1 g2
    rw [e1, e2, add_assoc, add_assoc]
    exact ⟨g1, g2⟩
  · obtain ⟨j, hj, s, t, e1, e2⟩ := red i
    rw [e1, e2]
    exact (half φ h1 h2 j hj).add_int s t

/-- No integer is strictly between two reals of one unit interval between integers. -/
lemma false_of_int_between {l : ℤ} (t : ℤ) (h1 : (t : ℝ) < l) (h2 : (l : ℝ) < t + 1) : False := by
  have h1 : t < l := by exact_mod_cast h1
  have h2 : l < t + 1 := by exact_mod_cast h2
  omega

lemma pair_five_twelfths : PairAngles (5 / 12) (7 / 12) 2 2 := by
  refine .of_lt (by norm_num) (by norm_num) (by norm_num) ⟨5, by norm_num⟩ ⟨7, by norm_num⟩ (fun j hj l => ?_) fun φ h1 h2 i hi => ?_
  · interval_cases j
    · exact ⟨fun h => false_of_int_between 0 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]),
        fun h => false_of_int_between (-1) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])⟩
    · exact ⟨fun h => false_of_int_between (-1) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]),
        fun h => false_of_int_between (-1) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])⟩
    · exact ⟨fun h => false_of_int_between (-2) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]),
        fun h => false_of_int_between (-2) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])⟩
    · exact ⟨fun h => false_of_int_between (-3) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]),
        fun h => false_of_int_between (-5) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])⟩
  · interval_cases i
    · exact ⟨0, 0, 0, Or.inl rfl, ⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨0, 0, 1 / 2, Or.inr rfl, ⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨-1, -2, 0, Or.inl rfl, ⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨-3, -4, 0, Or.inl rfl, ⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; linarith, by push_cast; linarith⟩

/-- An integer between two consecutive multiples of `31`. -/
lemma off_thirty_one {N : ℕ} {x : ℝ} (hx : x = N / 31) (hN : ∀ l : ℤ, ¬ (13 < N + 31 * l ∧ N + 31 * l < 18)) (l : ℤ) :
    ¬ ((13 / 31 : ℝ) < x + l ∧ x + l < 18 / 31) := by
  rintro ⟨h1, h2⟩
  subst hx
  have h1 : ((13 : ℤ) : ℝ) < ((N + 31 * l : ℤ) : ℝ) := by push_cast; linarith
  have h2 : ((N + 31 * l : ℤ) : ℝ) < ((18 : ℤ) : ℝ) := by push_cast; linarith
  exact hN l ⟨Int.cast_lt.1 h1, Int.cast_lt.1 h2⟩

lemma pair_thirteen : PairAngles (13 / 31) (18 / 31) 0 5 := by
  refine .of_lt (by norm_num) (by norm_num) (by norm_num) ⟨13, by norm_num⟩ ⟨18, by norm_num⟩ (fun j hj l => ?_) fun φ h1 h2 i hi => ?_
  · refine ⟨off_thirty_one (N := 2 ^ j * 13) (by push_cast; ring) (fun l => ?_) l, off_thirty_one (N := 2 ^ j * 18) (by push_cast; ring) (fun l => ?_) l⟩
    all_goals interval_cases j <;> norm_num <;> omega
  · interval_cases i
    · exact ⟨0, 0, 0, Or.inl rfl, ⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨0, 0, 1 / 2, Or.inr rfl, ⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨-1, -2, 0, Or.inl rfl, ⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨-3, -4, 0, Or.inl rfl, ⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨-6, -9, 0, Or.inl rfl, ⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; linarith, by push_cast; linarith⟩

/-- The pull-backs of `5/12` along `13/31`. -/
def thirteenA (k : ℕ) : ℝ := 13 / 31 - 1 / (372 * 32 ^ k)

/-- The pull-backs of `7/12` along `18/31`. -/
def thirteenB (k : ℕ) : ℝ := 18 / 31 + 1 / (372 * 32 ^ k)

theorem thirteen_oddPull : OddPull 5 2 2 thirteenA thirteenB (13 / 31) (18 / 31) 13 18 := by
  have a0 : thirteenA 0 = 5 / 12 := by norm_num [thirteenA]
  have b0 : thirteenB 0 = 7 / 12 := by norm_num [thirteenB]
  have a1 : thirteenA 1 = 13 / 31 - 1 / 11904 := by norm_num [thirteenA]
  have b1 : thirteenB 1 = 18 / 31 + 1 / 11904 := by norm_num [thirteenB]
  refine ⟨by rw [a0, b0]; exact pair_five_twelfths, pair_thirteen, by rw [a0]; norm_num, by rw [b0]; norm_num, fun k => ?_, fun k => ?_, by norm_num,
    by norm_num, fun j h1 h2 x hx hx' l => ?_, fun j h1 h2 x hx hx' l => ?_⟩
  · unfold thirteenA; rw [pow_succ]; push_cast; field_simp; ring
  · unfold thirteenB; rw [pow_succ]; push_cast; field_simp; ring
  · rw [a0, b0]
    rw [a1] at hx
    interval_cases j
    · exact fun h => false_of_int_between (-1) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])
    · exact fun h => false_of_int_between (-2) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])
    · exact fun h => false_of_int_between (-3) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])
    · exact fun h => false_of_int_between (-7) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])
  · rw [a0, b0]
    rw [b1] at hx'
    interval_cases j
    · exact fun h => false_of_int_between (-1) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])
    · exact fun h => false_of_int_between (-2) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])
    · exact fun h => false_of_int_between (-5) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])
    · exact fun h => false_of_int_between (-9) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])

/-- The powers of `2` modulo `31`. -/
lemma two_pow_mod (i : ℕ) : ∃ t : ℤ, (2 : ℤ) ^ i = 2 ^ (i % 5) + 31 * t := by
  have h : (2 : ℤ) ^ i ≡ 2 ^ (i % 5) [ZMOD 31] := by
    conv_lhs => rw [← Nat.div_add_mod i 5, pow_add, pow_mul]
    simpa using ((show (2 : ℤ) ^ 5 ≡ 1 [ZMOD 31] by decide).pow (i / 5)).mul_right (2 ^ (i % 5))
  obtain ⟨t, ht⟩ := h.symm.dvd
  exact ⟨t, by linarith⟩

lemma thirteen_exact (i : ℕ) (h : ∃ j : ℤ, (2 : ℝ) ^ i * (13 / 31) = 13 / 31 + j) : 5 ∣ i := by
  obtain ⟨j, hj⟩ := h
  have e : (2 : ℤ) ^ i * 13 = 13 + 31 * j := by
    have : ((2 ^ i * 13 : ℤ) : ℝ) = ((13 + 31 * j : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨t, ht⟩ := two_pow_mod i
  rw [ht] at e
  refine Nat.dvd_of_mod_eq_zero ?_
  have := Nat.mod_lt i (show 0 < 5 by norm_num)
  interval_cases i % 5 <;> omega

lemma thirteen_not_orbit (j : ℕ) (l : ℤ) : (18 / 31 : ℝ) ≠ 2 ^ j * (13 / 31) + l := by
  intro h
  have e : (18 : ℤ) = 2 ^ j * 13 + 31 * l := by
    have : ((18 : ℤ) : ℝ) = ((2 ^ j * 13 + 31 * l : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨t, ht⟩ := two_pow_mod j
  rw [ht] at e
  have := Nat.mod_lt j (show 0 < 5 by norm_num)
  interval_cases j % 5 <;> omega

/-- **Lemma T at the landing point of the parameter rays `13/31`, `18/31`**, the root of a primitive component of period `5`. The winding is `5`. -/
theorem nonempty_parameterRealization_thirteen : ∃ c₀, Tendsto (paraRay (13 / 31)) (𝓝[>] 1) (𝓝 c₀) ∧ Tendsto (paraRay (18 / 31)) (𝓝[>] 1) (𝓝 c₀) ∧
    (∃ z₀, Function.minimalPeriod (fc c₀) z₀ = 5 ∧ deriv ((fc c₀)^[5]) z₀ = 1) ∧
    ∀ β : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet c₀ β) :=
  thirteen_oddPull.nonempty_parameterRealization_of_angles thirteen_exact thirteen_not_orbit

end

end MLC.Quadratic
