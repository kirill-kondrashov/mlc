import Mlc.Research.PairTransfer

/-!
# The pull-backs of a characteristic pair, for any winding

Let `θ < θ'` be periodic angles, `2ⁿθ = θ + m`, `2ⁿθ' = θ' + m'`, and let `a_0 < θ`, `θ' < b_0`, `2ⁿ a_{k+1} = a_k + m`, `2ⁿ b_{k+1} = b_k + m'`. The
structure `PairPull` asks for `m' = m + 1`, which is false for many primitive roots, for example `13/31`, `18/31` with `m' = m + 5`. Here `m'` is any
number (`OddPull`), and the pull-back is a statement on angles only: no dynamical ray is used.

* `PairAngles.odd`: for a characteristic pair of periodic angles `m' - m` is odd.
* **`OddPull.pairAngles`**: if `(a_0, b_0)` and `(θ, θ')` are characteristic pairs (`PairAngles`), and the images of the intervals `[a_1, θ]`, `[θ', b_1]`
  under `1, …, n - 1` doublings do not meet `(a_0, b_0)` modulo `1`, then every `(a_k, b_k)` is a characteristic pair.
* **`OddPull.exists_roots`**: so the parameter rays `a_k`, `b_k` land together at `x_k`, the parameter rays `θ`, `θ'` land together at `c₀`, the wakes
  decrease, and the dynamical rays land together, with `c` inside, over each of these wakes.

By hand: no source was used. No improvement on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {a b θ θ' : ℝ} {k p n : ℕ} {m m' : ℤ}

/-! ## Halves of the circle -/

lemma SameHalf.add_int {φ x y : ℝ} (h : SameHalf φ x y) (i j : ℤ) : SameHalf φ (x + i) (y + j) := by
  obtain ⟨k, l, κ, hκ, ⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨k - i, l - j, κ, hκ, ⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; linarith, by push_cast; linarith⟩

/-- `x` is in the half `κ` of the circle cut by `φ/2`, `φ/2 + 1/2`. -/
def InHalf (φ κ x : ℝ) : Prop := ∃ k : ℤ, φ / 2 < x + k - κ ∧ x + k - κ < φ / 2 + 1 / 2

/-- **Moving a point and the cut.** If the doubles of the points between `x` and `x'` do not meet `(A, B)` modulo `1`, and `φ₀`, `φ` are in `(A, B)`, then
`x'` is in the same half for `φ` as `x` for `φ₀`. -/
lemma InHalf.move {A B φ₀ φ κ x x' : ℝ} (hκ : κ = 0 ∨ κ = 1 / 2) (h0 : A < φ₀ ∧ φ₀ < B) (h1 : A < φ ∧ φ < B)
    (H : ∀ y ∈ uIcc x x', ∀ l : ℤ, ¬ (A < 2 * y + l ∧ 2 * y + l < B)) (h : InHalf φ₀ κ x) : InHalf φ κ x' := by
  obtain ⟨k, k1, k2⟩ := h
  obtain ⟨e, he⟩ : ∃ e : ℤ, 2 * κ = e := by rcases hκ with rfl | rfl; exacts [⟨0, by simp⟩, ⟨1, by norm_num⟩]
  have f1 : ∀ y ∈ uIcc x x', ¬ (A < 2 * (y + k - κ) ∧ 2 * (y + k - κ) < B) := fun y hy h => H y hy (2 * k - e) (by
    push_cast; rw [← he]; constructor <;> linarith [h.1, h.2])
  have f2 : ∀ y ∈ uIcc x x', ¬ (A < 2 * (y + k - κ) - 1 ∧ 2 * (y + k - κ) - 1 < B) := fun y hy h => H y hy (2 * k - e - 1) (by
    push_cast; rw [← he]; constructor <;> linarith [h.1, h.2])
  have g1 : φ / 2 < x + k - κ := by
    by_contra h; exact f1 x left_mem_uIcc ⟨by linarith, by linarith⟩
  have g2 : x + k - κ < φ / 2 + 1 / 2 := by
    by_contra h; exact f2 x left_mem_uIcc ⟨by linarith, by linarith⟩
  refine ⟨k, ?_, ?_⟩
  · by_contra h
    exact f1 (φ / 2 - k + κ) (mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)) ⟨by linarith, by linarith⟩
  · by_contra h
    exact f2 (φ / 2 + 1 / 2 - k + κ) (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)) ⟨by linarith, by linarith⟩

lemma two_mul_pow_pred (hn : 1 ≤ n) : (2 : ℝ) * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ']; congr 1; omega

/-- **The winding of a characteristic pair of periodic angles is odd.** -/
theorem PairAngles.odd (P : PairAngles θ θ' 0 n) (hθ : (2 : ℝ) ^ n * θ = θ + m) (hθ' : (2 : ℝ) ^ n * θ' = θ' + m') : ∃ s : ℤ, m' = m + 2 * s + 1 := by
  have h12 := P.lt
  have h21 := P.len
  obtain ⟨k, l, κ, hκ, ⟨h1, h2⟩, h3, h4⟩ := P.half ((θ + θ') / 2) (by linarith) (by linarith) (n - 1)
  obtain ⟨e, he⟩ : ∃ e : ℤ, 2 * κ = e := by rcases hκ with rfl | rfl; exacts [⟨0, by simp⟩, ⟨1, by norm_num⟩]
  have e2 := two_mul_pow_pred P.hp
  have x1 : (2 : ℝ) ^ (n - 1) * θ = (θ + m) / 2 := by linear_combination (1 / 2 : ℝ) * hθ + (θ / 2) * e2
  have x2 : (2 : ℝ) ^ (n - 1) * θ' = (θ' + m') / 2 := by linear_combination (1 / 2 : ℝ) * hθ' + (θ' / 2) * e2
  rw [x1] at h1 h2
  rw [x2] at h3 h4
  have i1 : ((0 : ℤ) : ℝ) < (m + 2 * k - e : ℤ) := by push_cast; rw [← he]; linarith
  have i2 : ((m + 2 * k - e : ℤ) : ℝ) < (2 : ℤ) := by push_cast; rw [← he]; linarith
  have i3 : ((-1 : ℤ) : ℝ) < (m' + 2 * l - e : ℤ) := by push_cast; rw [← he]; linarith
  have i4 : ((m' + 2 * l - e : ℤ) : ℝ) < (1 : ℤ) := by push_cast; rw [← he]; linarith
  have i1 := Int.cast_lt.1 i1
  have i2 := Int.cast_lt.1 i2
  have i3 := Int.cast_lt.1 i3
  have i4 := Int.cast_lt.1 i4
  exact ⟨k - l - 1, by omega⟩

/-! ## The pull-backs -/

/-- The pull-backs `(a_k, b_k)` of a characteristic pair `(a_0, b_0)` along a characteristic pair `(θ, θ')` of periodic angles. -/
structure OddPull (n r q : ℕ) (a b : ℕ → ℝ) (θ θ' : ℝ) (m m' : ℤ) : Prop where
  base : PairAngles (a 0) (b 0) r q
  lim : PairAngles θ θ' 0 n
  left : a 0 < θ
  right : θ' < b 0
  rec_left : ∀ k, (2 : ℝ) ^ n * a (k + 1) = a k + m
  rec_right : ∀ k, (2 : ℝ) ^ n * b (k + 1) = b k + m'
  per : (2 : ℝ) ^ n * θ = θ + m
  per' : (2 : ℝ) ^ n * θ' = θ' + m'
  gap_left : ∀ j, 1 ≤ j → j < n → ∀ x, a 1 ≤ x → x ≤ θ → ∀ l : ℤ, ¬ (a 0 < 2 ^ j * x + l ∧ 2 ^ j * x + l < b 0)
  gap_right : ∀ j, 1 ≤ j → j < n → ∀ x, θ' ≤ x → x ≤ b 1 → ∀ l : ℤ, ¬ (a 0 < 2 ^ j * x + l ∧ 2 ^ j * x + l < b 0)

namespace OddPull

variable {r q : ℕ} {a b : ℕ → ℝ} (D : OddPull n r q a b θ θ' m m')
include D

lemma two_le : (2 : ℝ) ≤ 2 ^ n := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) D.lim.hp

lemma left_k (k : ℕ) : a k < θ := by
  induction k with
  | zero => exact D.left
  | succ k ih =>
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h) (by linarith [D.two_le] : (0 : ℝ) ≤ 2 ^ n), D.rec_left k, D.per]

lemma right_k (k : ℕ) : θ' < b k := by
  induction k with
  | zero => exact D.right
  | succ k ih =>
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h) (by linarith [D.two_le] : (0 : ℝ) ≤ 2 ^ n), D.rec_right k, D.per']

lemma step_left (k : ℕ) : a k < a (k + 1) := by nlinarith [D.rec_left k, D.per, D.two_le, D.left_k (k + 1)]

lemma step_right (k : ℕ) : b (k + 1) < b k := by nlinarith [D.rec_right k, D.per', D.two_le, D.right_k (k + 1)]

lemma a_mono : StrictMono a := strictMono_nat_of_lt_succ D.step_left

lemma b_anti : StrictAnti b := strictAnti_nat_of_succ_lt D.step_right

lemma lt_k (k : ℕ) : a k < b k := (D.left_k k).trans (D.lim.lt.trans (D.right_k k))

lemma len_k (k : ℕ) : b k < a k + 1 := by
  linarith [D.base.len, D.a_mono.monotone (Nat.zero_le k), D.b_anti.antitone (Nat.zero_le k)]

/-- `n` doublings map the pair `k + 1` to the pair `k`. -/
lemma pow_add_left (k i : ℕ) : (2 : ℝ) ^ (n + i) * a (k + 1) = 2 ^ i * a k + ((2 ^ i * m : ℤ) : ℝ) := by
  push_cast; rw [pow_add]; linear_combination (2 : ℝ) ^ i * D.rec_left k

lemma pow_add_right (k i : ℕ) : (2 : ℝ) ^ (n + i) * b (k + 1) = 2 ^ i * b k + ((2 ^ i * m' : ℤ) : ℝ) := by
  push_cast; rw [pow_add]; linear_combination (2 : ℝ) ^ i * D.rec_right k

/-- **One itinerary for the pair `k + 1`**, from the one of the pair `k`. -/
lemma half_succ {k : ℕ} (h : ∀ φ, a k < φ → φ < b k → ∀ i : ℕ, SameHalf φ (2 ^ i * a k) (2 ^ i * b k)) {φ : ℝ} (h1 : a (k + 1) < φ)
    (h2 : φ < b (k + 1)) (i : ℕ) : SameHalf φ (2 ^ i * a (k + 1)) (2 ^ i * b (k + 1)) := by
  have ha := D.step_left k
  have hb := D.step_right k
  rcases lt_trichotomy (i + 1) n with hi | hi | hi
  · -- the ends move from `θ`, `θ'` without meeting the cut
    have h12 := D.lim.lt
    have a0 : a 0 ≤ a (k + 1) := D.a_mono.monotone (Nat.zero_le _)
    have b0 : b (k + 1) ≤ b 0 := D.b_anti.antitone (Nat.zero_le _)
    have a1 : a 1 ≤ a (k + 1) := D.a_mono.monotone (by omega)
    have b1 : b (k + 1) ≤ b 1 := D.b_anti.antitone (by omega)
    have hpos : (0 : ℝ) < 2 ^ i := by positivity
    have m0 : a 0 < (θ + θ') / 2 ∧ (θ + θ') / 2 < b 0 := ⟨by linarith [D.left], by linarith [D.right]⟩
    obtain ⟨s, t, κ, hκ, hs, ht⟩ := D.lim.half ((θ + θ') / 2) (by linarith) (by linarith) i
    have hdiv : ∀ y : ℝ, 2 * y = 2 ^ (i + 1) * (y / 2 ^ i) := fun y => by rw [pow_succ]; field_simp
    obtain ⟨s', hs'⟩ := InHalf.move (φ := φ) (x' := 2 ^ i * a (k + 1)) hκ m0 ⟨by linarith, by linarith⟩ (fun y hy l => by
      rw [uIcc_of_ge (mul_le_mul_of_nonneg_left (D.left_k _).le hpos.le)] at hy
      rw [hdiv]
      exact D.gap_left (i + 1) (by omega) hi _ (a1.trans ((le_div_iff₀' hpos).2 hy.1)) ((div_le_iff₀' hpos).2 hy.2) l) ⟨s, hs⟩
    obtain ⟨t', ht'⟩ := InHalf.move (φ := φ) (x' := 2 ^ i * b (k + 1)) hκ m0 ⟨by linarith, by linarith⟩ (fun y hy l => by
      rw [uIcc_of_le (mul_le_mul_of_nonneg_left (D.right_k _).le hpos.le)] at hy
      rw [hdiv]
      exact D.gap_right (i + 1) (by omega) hi _ ((le_div_iff₀' hpos).2 hy.1) (((div_le_iff₀' hpos).2 hy.2).trans b1) l) ⟨t, ht⟩
    exact ⟨s', t', κ, hκ, hs', ht'⟩
  · -- the last pair is `(b_k/2, (a_k + 1)/2)`, as the winding is odd
    obtain ⟨s, hs⟩ := D.lim.odd D.per D.per'
    have e2 := two_mul_pow_pred D.lim.hp
    obtain rfl : i = n - 1 := by omega
    have x1 : (2 : ℝ) ^ (n - 1) * a (k + 1) = (a k + m) / 2 := by linear_combination (1 / 2 : ℝ) * D.rec_left k + (a (k + 1) / 2) * e2
    have x2 : (2 : ℝ) ^ (n - 1) * b (k + 1) = (b k + m') / 2 := by linear_combination (1 / 2 : ℝ) * D.rec_right k + (b (k + 1) / 2) * e2
    have hlen := D.len_k k
    rw [x1, x2, hs]
    rcases Int.even_or_odd' m with ⟨t, rfl | rfl⟩
    · exact ⟨-t + 1, -t - s, 1 / 2, Or.inr rfl, ⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨-t, -t - s - 1, 0, Or.inl rfl, ⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; linarith, by push_cast; linarith⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
    rw [D.pow_add_left, D.pow_add_right]
    exact (h φ (ha.trans h1) (h2.trans hb) j).add_int _ _

lemma off_succ {k : ℕ} (h : OffSector (a k) (b k)) : OffSector (a (k + 1)) (b (k + 1)) := by
  have hlt := D.lt_k (k + 1)
  have hlen := D.len_k (k + 1)
  have a0 : a 0 ≤ a (k + 1) := D.a_mono.monotone (Nat.zero_le _)
  have b0 : b (k + 1) ≤ b 0 := D.b_anti.antitone (Nat.zero_le _)
  intro j l
  rcases Nat.lt_or_ge j n with hj | hj
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [pow_zero, one_mul, one_mul]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : ((0 : ℤ) : ℝ) < l := by push_cast; linarith
        have h4 : (l : ℝ) < (1 : ℤ) := by push_cast; linarith
        have h3 := Int.cast_lt.1 h3
        have h4 := Int.cast_lt.1 h4
        omega
      · rintro ⟨h1, h2⟩
        have h3 : ((-1 : ℤ) : ℝ) < l := by push_cast; linarith
        have h4 : (l : ℝ) < (0 : ℤ) := by push_cast; linarith
        have h3 := Int.cast_lt.1 h3
        have h4 := Int.cast_lt.1 h4
        omega
    · exact ⟨fun h => D.gap_left j hj0 hj _ (D.a_mono.monotone (show 1 ≤ k + 1 by omega)) (D.left_k _).le l ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h => D.gap_right j hj0 hj _ (D.right_k _).le (D.b_anti.antitone (show 1 ≤ k + 1 by omega)) l ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have ha := D.step_left k
    have hb := D.step_right k
    rw [D.pow_add_left, D.pow_add_right, add_assoc, add_assoc, ← Int.cast_add, ← Int.cast_add]
    exact ⟨fun h' => (h i _).1 ⟨ha.trans h'.1, h'.2.trans hb⟩, fun h' => (h i _).2 ⟨ha.trans h'.1, h'.2.trans hb⟩⟩

/-- **Every pull-back is a characteristic pair.** -/
theorem pairAngles (k : ℕ) : PairAngles (a k) (b k) (n * k + r) q := by
  induction k with
  | zero => simpa using D.base
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih.per₁
    obtain ⟨t, ht⟩ := ih.per₂
    have e : n * (k + 1) + r = n + (n * k + r) := by ring
    refine ⟨ih.hp, D.lt_k _, D.len_k _, ?_, ?_, D.off_succ ih.off, fun φ h1 h2 i => D.half_succ ih.half h1 h2 i⟩
    · refine ⟨s + (2 ^ q - 1) * 2 ^ (n * k + r) * m, ?_⟩
      rw [e, D.pow_add_left]; push_cast; linear_combination hs
    · refine ⟨t + (2 ^ q - 1) * 2 ^ (n * k + r) * m', ?_⟩
      rw [e, D.pow_add_right]; push_cast; linear_combination ht

/-- **The parameter rays of all the pairs land together, and the wakes decrease**, for any winding. -/
theorem exists_roots : ∃ (x : ℕ → ℂ) (c₀ : ℂ), (∀ k, Tendsto (paraRay (a k)) (𝓝[>] 1) (𝓝 (x k)) ∧ Tendsto (paraRay (b k)) (𝓝[>] 1) (𝓝 (x k))) ∧
    (Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c₀) ∧ Tendsto (paraRay θ') (𝓝[>] 1) (𝓝 c₀)) ∧
    (∀ k, wake (a (k + 1)) (b (k + 1)) (x (k + 1)) ⊆ wake (a k) (b k) (x k)) ∧ (∀ k, wake θ θ' c₀ ⊆ wake (a k) (b k) (x k)) ∧
    (∀ k, ∀ c ∈ MandelbrotSet, c ∈ wake (a k) (b k) (x k) →
      SideIn (a k) (b k) (a k) (b k) c ∧ SideData (a k) (b k) c ∧ TailLands c (a k) (b k) (n * k + r) q) ∧
    ∀ c ∈ MandelbrotSet, c ∈ wake θ θ' c₀ → SideIn θ θ' θ θ' c ∧ SideData θ θ' c ∧ TailLands c θ θ' 0 n := by
  choose x hx using fun k => (D.pairAngles k).land_together
  obtain ⟨c₀, h₁, h₂⟩ := D.lim.land_together
  exact ⟨x, c₀, hx, ⟨h₁, h₂⟩, fun k => wake_subset_wake (hx k).1 (hx k).2 (hx (k + 1)).1 (hx (k + 1)).2 (D.lt_k _) (D.step_left k) (D.step_right k)
      (D.len_k k), fun k => wake_subset_wake (hx k).1 (hx k).2 h₁ h₂ D.lim.lt (D.left_k k) (D.right_k k) (D.len_k k),
    fun k c hc hcW => (D.pairAngles k).data_of_mem_wake (hx k).1 (hx k).2 hc hcW, fun c hc hcW => D.lim.data_of_mem_wake h₁ h₂ hc hcW⟩

end OddPull

end

end MLC.Quadratic
