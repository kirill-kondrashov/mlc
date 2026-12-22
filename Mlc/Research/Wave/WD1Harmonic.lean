import Mlc.Research.HarmonicSums

/-!
# The arithmetic of harmonic sums behind the series and parallel laws

The extremal widths of families in series combine by the harmonic sum
`x ⊕ y = (1/x + 1/y)⁻¹` (resistances in series), and those in parallel by the ordinary sum.
The arithmetic of the Quasi-Additivity Law (Kahn–Lyubich, Ann. of Math. 169 (2009)), of the domination
calculus of Kahn (arXiv:math/0609045, Appendix B) and of the valuation of
Kahn–Kapiamba–Lyubich (arXiv:2606.27272, §2) reduces to five inequalities, proved here for finite
families of positive reals with no extremal length involved:

* `hsum_mul_sq_sum_le`: `(⊕ w_j) (∑ a_j)² ≤ ∑ w_j a_j²` (Kahn, Lemma 10.1; the "energy" form of the
  harmonic sum, Cauchy–Schwarz);
* `sum_hsum_le_hsum_sum`: `∑_i ⊕_j v_ij ≤ ⊕_j ∑_i v_ij` (interchange of the arithmetic and the
  harmonic sum, Kahn, Lemma `sum-hsum`);
* `hsum_add_le`: `⊕ (x_i + b_i) ≤ ⊕ x_i + ∑ b_i` (Kahn, Lemma `minus b`: the harmonic sum is
  `1`-Lipschitz in every argument);
* `sum_sq_add_sq_le`: `a_i² + b_i² ≤ c_i²` for all `i` implies `(∑ a)² + (∑ b)² ≤ (∑ c)²`
  (Kahn–Kapiamba–Lyubich, the lemma before Theorem `value`);
* `qa_arith_four_thirds`: the Quasi-Additivity inequality `(∑ a_i)² ≤ (4/3) b_0 ∑ b_i` (the theorem
  `harmonic_sums_sq_le` of `Mlc/Research/HarmonicSums.lean`), and `four_thirds_sharp`, which proves
  that the constant `4/3` cannot be lowered.

The module also records the two numerical steps that finish the Quasi-Additivity Law once its
rectangles are counted (`qa_conclusion`, `buffer_loss`). It proves arithmetic only: the extremal
length statements that the published proofs feed into these inequalities (the series law for
rectangles, the buffers, the counting of routes) are not formalized.
-/

namespace MLC.Research.WD1

open Finset

noncomputable section

/-- The harmonic sum `⊕_{i ∈ s} v i = (∑_{i ∈ s} 1 / v i)⁻¹`: the extremal width of families
in series. -/
def hsum {ι : Type*} (s : Finset ι) (v : ι → ℝ) : ℝ := (∑ i ∈ s, 1 / v i)⁻¹

/-- The harmonic sum of two numbers. -/
def oplus (x y : ℝ) : ℝ := (1 / x + 1 / y)⁻¹

section Basic

variable {ι : Type*} {s : Finset ι} {v : ι → ℝ}

theorem hsum_pos (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) : 0 < hsum s v := by
  unfold hsum
  have : 0 < ∑ i ∈ s, 1 / v i := Finset.sum_pos (fun i hi => one_div_pos.2 (hv i hi)) hs
  positivity

theorem hsum_le_self (hv : ∀ i ∈ s, 0 < v i) {i : ι} (hi : i ∈ s) : hsum s v ≤ v i := by
  unfold hsum
  have h1 : 1 / v i ≤ ∑ j ∈ s, 1 / v j :=
    Finset.single_le_sum (f := fun j => 1 / v j) (fun j hj => (one_div_pos.2 (hv j hj)).le) hi
  have h2 : 0 < 1 / v i := one_div_pos.2 (hv i hi)
  calc (∑ j ∈ s, 1 / v j)⁻¹ ≤ (1 / v i)⁻¹ := inv_anti₀ h2 h1
    _ = v i := by simp

theorem sum_inv_mul_hsum (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) :
    (∑ i ∈ s, 1 / v i) * hsum s v = 1 := by
  have : 0 < ∑ i ∈ s, 1 / v i := Finset.sum_pos (fun i hi => one_div_pos.2 (hv i hi)) hs
  unfold hsum
  field_simp

end Basic

/-- `z ≤ x ⊕ y` exactly when `1/x + 1/y ≤ 1/z` (positive `x`, `y`, `z`): the form in which the
series law enters the Quasi-Additivity arithmetic. -/
theorem le_oplus_iff {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    z ≤ oplus x y ↔ 1 / x + 1 / y ≤ 1 / z := by
  unfold oplus
  have hpos : 0 < 1 / x + 1 / y := by positivity
  rw [le_inv_comm₀ hz hpos, one_div z]

section Energy

variable {ι : Type*} {s : Finset ι}

/-- **The energy form of the harmonic sum** (Kahn, Lemma 10.1; Kahn–Kapiamba–Lyubich, Lemma
`harmonic and geometric sum`): `(⊕ w_j) (∑ a_j)² ≤ ∑ w_j a_j²`. It is Cauchy–Schwarz. -/
theorem hsum_mul_sq_sum_le (w a : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) :
    hsum s w * (∑ i ∈ s, a i) ^ 2 ≤ ∑ i ∈ s, w i * a i ^ 2 := by
  have h := Finset.sq_sum_div_le_sum_sq_div s a (g := fun i => 1 / w i) (fun i hi => one_div_pos.2 (hw i hi))
  have e1 : (∑ i ∈ s, a i) ^ 2 / ∑ i ∈ s, 1 / w i = hsum s w * (∑ i ∈ s, a i) ^ 2 := by
    unfold hsum
    rw [div_eq_mul_inv, mul_comm]
  have e2 : ∀ i ∈ s, a i ^ 2 / (1 / w i) = w i * a i ^ 2 := fun i _ => by
    rw [div_div_eq_mul_div, div_one]
    ring
  rw [e1, Finset.sum_congr rfl e2] at h
  exact h

/-- Weights realizing the harmonic sum: `w_j = H / x_j` has `∑ w_j = 1` and `∑ w_j² x_j = H`. -/
theorem sum_optWeight (hs : s.Nonempty) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 < x i) :
    ∑ i ∈ s, hsum s x / x i = 1 ∧ ∑ i ∈ s, (hsum s x / x i) ^ 2 * x i = hsum s x := by
  have hH := hsum_pos hs hx
  have hinv := sum_inv_mul_hsum hs hx
  constructor
  · calc ∑ i ∈ s, hsum s x / x i = hsum s x * ∑ i ∈ s, 1 / x i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 1 := by rw [mul_comm]; exact hinv
  · calc ∑ i ∈ s, (hsum s x / x i) ^ 2 * x i = ∑ i ∈ s, hsum s x ^ 2 * (1 / x i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have := (hx i hi).ne'
          field_simp
      _ = hsum s x ^ 2 * ∑ i ∈ s, 1 / x i := by rw [Finset.mul_sum]
      _ = hsum s x * ((∑ i ∈ s, 1 / x i) * hsum s x) := by ring
      _ = hsum s x := by rw [hinv, mul_one]

/-- **Interchange of the arithmetic and the harmonic sum** (Kahn, Lemma `sum-hsum`):
`∑_i ⊕_j v_{ij} ≤ ⊕_j ∑_i v_{ij}` for positive `v`. -/
theorem sum_hsum_le_hsum_sum {κ : Type*} (I : Finset κ) (J : Finset ι) (hJ : J.Nonempty)
    (v : κ → ι → ℝ) (hv : ∀ i ∈ I, ∀ j ∈ J, 0 < v i j) (hI : I.Nonempty) :
    ∑ i ∈ I, hsum J (v i) ≤ hsum J (fun j => ∑ i ∈ I, v i j) := by
  set X : ι → ℝ := fun j => ∑ i ∈ I, v i j with hX
  have hXpos : ∀ j ∈ J, 0 < X j := fun j hj => Finset.sum_pos (fun i hi => hv i hi j hj) hI
  obtain ⟨hw1, hw2⟩ := sum_optWeight hJ hXpos
  set w : ι → ℝ := fun j => hsum J X / X j with hw
  have hwnn : ∀ j ∈ J, 0 ≤ w j := fun j hj => (div_pos (hsum_pos hJ hXpos) (hXpos j hj)).le
  have hstep : ∀ i ∈ I, hsum J (v i) ≤ ∑ j ∈ J, v i j * w j ^ 2 := fun i hi => by
    have h := hsum_mul_sq_sum_le (s := J) (v i) w (fun j hj => hv i hi j hj)
    have : (∑ j ∈ J, w j) ^ 2 = 1 := by rw [show (∑ j ∈ J, w j) = 1 from hw1]; norm_num
    rw [this, mul_one] at h
    simpa only [mul_comm] using h.trans_eq (Finset.sum_congr rfl fun j _ => by ring)
  calc ∑ i ∈ I, hsum J (v i) ≤ ∑ i ∈ I, ∑ j ∈ J, v i j * w j ^ 2 := Finset.sum_le_sum hstep
    _ = ∑ j ∈ J, w j ^ 2 * X j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        show ∑ i ∈ I, v i j * w j ^ 2 = w j ^ 2 * ∑ i ∈ I, v i j
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = hsum J X := hw2

/-- **The harmonic sum is `1`-Lipschitz** (Kahn, Lemma `minus b`): `⊕ (x_i + b_i) ≤ ⊕ x_i + ∑ b_i`
for positive `x` and nonnegative `b`. -/
theorem hsum_add_le (hs : s.Nonempty) {x b : ι → ℝ} (hx : ∀ i ∈ s, 0 < x i)
    (hb : ∀ i ∈ s, 0 ≤ b i) : hsum s (fun i => x i + b i) ≤ hsum s x + ∑ i ∈ s, b i := by
  obtain ⟨hw1, hw2⟩ := sum_optWeight hs hx
  set w : ι → ℝ := fun i => hsum s x / x i with hw
  have hxb : ∀ i ∈ s, 0 < x i + b i := fun i hi => add_pos_of_pos_of_nonneg (hx i hi) (hb i hi)
  have h := hsum_mul_sq_sum_le (s := s) (fun i => x i + b i) w (fun i hi => hxb i hi)
  have h1 : (∑ i ∈ s, w i) ^ 2 = 1 := by rw [show (∑ i ∈ s, w i) = 1 from hw1]; norm_num
  rw [h1, mul_one] at h
  have hwle : ∀ i ∈ s, w i ^ 2 ≤ 1 := fun i hi => by
    have hHpos := hsum_pos hs hx
    have hle : hsum s x / x i ≤ 1 := (div_le_one (hx i hi)).2 (hsum_le_self hx hi)
    have hnn : 0 ≤ hsum s x / x i := (div_pos hHpos (hx i hi)).le
    nlinarith
  calc hsum s (fun i => x i + b i) ≤ ∑ i ∈ s, (x i + b i) * w i ^ 2 := h
    _ = ∑ i ∈ s, w i ^ 2 * x i + ∑ i ∈ s, w i ^ 2 * b i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ hsum s x + ∑ i ∈ s, b i := by
        have hle : ∑ i ∈ s, w i ^ 2 * b i ≤ ∑ i ∈ s, b i := Finset.sum_le_sum fun i hi => by
          calc w i ^ 2 * b i ≤ 1 * b i := mul_le_mul_of_nonneg_right (hwle i hi) (hb i hi)
            _ = b i := one_mul _
        rw [hw2]
        linarith

end Energy

/-- **Summation of Pythagorean inequalities** (Kahn–Kapiamba–Lyubich, the lemma before
Theorem `value`): if `a_i² + b_i² ≤ c_i²` with `c_i ≥ 0`, then
`(∑ a_i)² + (∑ b_i)² ≤ (∑ c_i)²`. -/
theorem sum_sq_add_sq_le {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (h : ∀ i ∈ s, a i ^ 2 + b i ^ 2 ≤ c i ^ 2) :
    (∑ i ∈ s, a i) ^ 2 + (∑ i ∈ s, b i) ^ 2 ≤ (∑ i ∈ s, c i) ^ 2 := by
  have pair : ∀ i ∈ s, ∀ j ∈ s, a i * a j + b i * b j ≤ c i * c j := fun i hi j hj => by
    have hsq : (a i * a j + b i * b j) ^ 2 ≤ (c i * c j) ^ 2 := by
      calc (a i * a j + b i * b j) ^ 2 ≤ (a i ^ 2 + b i ^ 2) * (a j ^ 2 + b j ^ 2) := by
            nlinarith [sq_nonneg (a i * b j - a j * b i)]
        _ ≤ c i ^ 2 * c j ^ 2 :=
            mul_le_mul (h i hi) (h j hj) (by positivity) (by positivity)
        _ = (c i * c j) ^ 2 := by ring
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (mul_nonneg (hc i hi) (hc j hj)))
  calc (∑ i ∈ s, a i) ^ 2 + (∑ i ∈ s, b i) ^ 2
      = ∑ i ∈ s, ∑ j ∈ s, (a i * a j + b i * b j) := by
        rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => pair i hi j hj
    _ = (∑ i ∈ s, c i) ^ 2 := by rw [sq, Finset.sum_mul_sum]

/-! ### The Quasi-Additivity inequality and its sharp constant -/

/-- **The arithmetic of the Quasi-Additivity Law** (Kahn–Lyubich, Lemma `harmonic sums`): if
`1/a_i + 1/b_{i+1} ≤ 1/a_{i+1}` (that is `a_{i+1} ≤ a_i ⊕ b_{i+1}`, see `le_oplus_iff`) for
`i < n`, all terms are positive and `a_0 = b_0`, then `(∑_{i ≤ n} a_i)² ≤ (4/3) b_0 ∑_{i ≤ n} b_i`.
This is `harmonic_sums_sq_le` of `Mlc/Research/HarmonicSums.lean`. -/
theorem qa_arith_four_thirds (n : ℕ) (a b : ℕ → ℝ) (ha : ∀ i ≤ n, 0 < a i)
    (hb : ∀ i ≤ n, 0 < b i) (h0 : a 0 = b 0)
    (hstep : ∀ i < n, 1 / a i + 1 / b (i + 1) ≤ 1 / a (i + 1)) :
    (∑ i ∈ range (n + 1), a i) ^ 2 ≤ 4 / 3 * b 0 * ∑ i ∈ range (n + 1), b i :=
  MLC.Research.harmonic_sums_sq_le n a b ha hb h0 hstep

/-- The extremal sequences: `a_i = 2^{-i}`, `b_0 = 1`, `b_i = 2^{1-i}` (`i ≥ 1`); `a_{i+1}` is
exactly `a_i ⊕ b_{i+1}`. -/
def extA (i : ℕ) : ℝ := (1 / 2) ^ i

def extB (i : ℕ) : ℝ := if i = 0 then 1 else (1 / 2) ^ (i - 1)

theorem sum_extA (n : ℕ) : ∑ i ∈ range (n + 1), extA i = 2 - (1 / 2) ^ n := by
  induction n with
  | zero => norm_num [extA]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [extA]
    ring

theorem sum_extB (n : ℕ) : ∑ i ∈ range (n + 1), extB i = 3 - 2 * (1 / 2) ^ n := by
  induction n with
  | zero => norm_num [extB]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [extB, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    ring

/-- **The constant `4/3` of the Quasi-Additivity inequality is sharp**: for every `c < 4/3` there
are `n` and sequences satisfying the hypotheses of `qa_arith_four_thirds` with
`(∑ a_i)² > c · b_0 ∑ b_i`. -/
theorem four_thirds_sharp {c : ℝ} (hc : c < 4 / 3) :
    ∃ (n : ℕ) (a b : ℕ → ℝ), (∀ i ≤ n, 0 < a i) ∧ (∀ i ≤ n, 0 < b i) ∧ a 0 = b 0 ∧
      (∀ i < n, 1 / a i + 1 / b (i + 1) ≤ 1 / a (i + 1)) ∧
      c * b 0 * ∑ i ∈ range (n + 1), b i < (∑ i ∈ range (n + 1), a i) ^ 2 := by
  have hε : 0 < (4 - 3 * c) / (4 - 2 * c) := div_pos (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, extA, extB, fun i _ => by simp only [extA]; positivity,
    fun i _ => ?_, by simp [extA, extB], fun i _ => ?_, ?_⟩
  · simp only [extB]
    split_ifs <;> positivity
  · have h1 : extB (i + 1) = (1 / 2) ^ i := by simp [extB]
    have hp : (0 : ℝ) < (1 / 2) ^ i := by positivity
    show 1 / (1 / 2 : ℝ) ^ i + 1 / extB (i + 1) ≤ 1 / (1 / 2 : ℝ) ^ (i + 1)
    rw [h1, pow_succ]
    apply le_of_eq
    field_simp
    ring
  · rw [sum_extA, sum_extB]
    simp only [extB, ite_true, mul_one]
    set t : ℝ := (1 / 2) ^ n with ht
    have ht0 : 0 < t := by positivity
    have : t * (4 - 2 * c) < 4 - 3 * c := by
      have := (lt_div_iff₀ (by linarith : 0 < 4 - 2 * c)).1 hn
      linarith
    nlinarith [sq_nonneg t]

/-- **The Quasi-Additivity inequality with its optimal constant.** The inequality of
`qa_arith_four_thirds` holds, and no smaller constant than `4/3` does. -/
theorem qa_arith_optimal :
    (∀ (n : ℕ) (a b : ℕ → ℝ), (∀ i ≤ n, 0 < a i) → (∀ i ≤ n, 0 < b i) → a 0 = b 0 →
      (∀ i < n, 1 / a i + 1 / b (i + 1) ≤ 1 / a (i + 1)) →
        (∑ i ∈ range (n + 1), a i) ^ 2 ≤ 4 / 3 * b 0 * ∑ i ∈ range (n + 1), b i) ∧
    (∀ c : ℝ, c < 4 / 3 → ∃ (n : ℕ) (a b : ℕ → ℝ), (∀ i ≤ n, 0 < a i) ∧ (∀ i ≤ n, 0 < b i) ∧
      a 0 = b 0 ∧ (∀ i < n, 1 / a i + 1 / b (i + 1) ≤ 1 / a (i + 1)) ∧
      c * b 0 * ∑ i ∈ range (n + 1), b i < (∑ i ∈ range (n + 1), a i) ^ 2) :=
  ⟨fun n a b ha hb h0 hs => qa_arith_four_thirds n a b ha hb h0 hs, fun _ hc => four_thirds_sharp hc⟩

/-! ### The two numerical steps that close the Quasi-Additivity Law -/

/-- Once the rectangles are counted, the Quasi-Additivity Law ends with
`(1 - δ)² Y² ≤ (4/3) X Z`; for `δ = 1/6` this gives `Y² ≤ 2 X Z`. -/
theorem qa_conclusion {X Y Z : ℝ} (h : (5 / 6) ^ 2 * Y ^ 2 ≤ 4 / 3 * X * Z) :
    Y ^ 2 ≤ 2 * X * Z := by
  nlinarith [sq_nonneg Y]

/-- The buffers: removing two buffers of width `4` from each of `s` rectangles loses at most
`8 s` of the total width `Y`; if `Y ≥ 48 s` what remains is at least `(5/6) Y`. -/
theorem buffer_loss {Y a s : ℝ} (hY : 48 * s ≤ Y) (ha : Y - 8 * s ≤ a) :
    5 / 6 * Y ≤ a := by linarith

end

end MLC.Research.WD1
