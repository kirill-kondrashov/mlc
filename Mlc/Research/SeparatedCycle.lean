import Mlc.Research.CyclePullback

/-!
# Lemma T at a primitive root whose cycle is separated by rational pairs

Let `f_c`, `c ∈ M`, have a cycle of the exact period `n ≥ 2` with the multiplier `1`. Suppose that pairs of rational rays that fall on repelling cycles
separate any two points of the cycle, and that a ray fixed by `n` doublings lands at a point of the cycle.

* `Return.pairAngles_limits`: the pull-back `(x, y')` of the characteristic pair `(a, b)` (`exists_return`) gives the fixed angles `θ < θ'` of `n` doublings. The
  winding `m' - m` is odd, as the ends `x`, `y'` have one itinerary; so `θ < θ'`, and `(θ, θ')` is a characteristic pair (`PairAngles`). Neither the landing
  points of `θ`, `θ'` nor Montel's theorem are used here.
* `Return.ray_eq`: a ray fixed by `n` doublings that lands at `ζ` is the ray `θ` or `θ'`, and then `a < θ` and `θ' < b`.
* **`Return.oddPull`**: so the data `OddPull` hold.
* **`nonempty_parameterRealization_of_separated`**: `c` is the common landing point of the parameter rays `θ`, `θ'`, and Lemma T holds at `c`. For the first claim
  let the parameter ray `2^j t`, `j < n`, land at `c` (`exists_paraRay_lands_of_parabolic`); `c` is in the wake of `(a, b)`, and `2^j t` is not in `(a, b)`
  for `j ≥ 1`, so `j = 0`.

By hand: the local connectivity of `M` at these parameters is classical (Schleicher, <https://arxiv.org/abs/math/9902155>); the proof here is another one.
No improvement on the literature. The two hypotheses are classical theorems and are not proved here.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c ζ : ℂ} {N n : ℕ} {a b x y x' y' θ θ' t : ℝ} {v w w' : ℂ} {m m' : ℤ}

/-- `i` doublings of an angle fixed by `n` doublings, modulo `n`. -/
lemma exists_pow_mod (h : (2 : ℝ) ^ n * t = t + m) (i : ℕ) : ∃ l : ℤ, (2 : ℝ) ^ i * t = 2 ^ (i % n) * t + l := by
  obtain ⟨l, hl⟩ := exists_period_mul ⟨m, h⟩ (i / n)
  refine ⟨2 ^ (i % n) * l, ?_⟩
  have e : (2 : ℝ) ^ i = 2 ^ (i % n) * 2 ^ (n * (i / n)) := by rw [← pow_add, Nat.mod_add_div]
  rw [e, mul_assoc, hl]; push_cast; ring

lemma not_int_between {p q : ℝ} (h1 : p < q) (h2 : q < p + 1) (l : ℤ) (h : q = p + l) : False := by
  have e1 : (0 : ℝ) < l := by linarith
  have e2 : (l : ℝ) < 1 := by linarith
  have e1 : 0 < l := by exact_mod_cast e1
  have e2 : l < 1 := by exact_mod_cast e2
  omega

/-- The ends of an arc are not in the arc modulo `1`. -/
lemma not_mem_self {p q s : ℝ} (h2 : q < p + 1) (hs : s = p ∨ s = q) (l : ℤ) : ¬ (p < s + l ∧ s + l < q) := by
  rintro ⟨h3, h4⟩
  rcases hs with rfl | rfl
  · exact not_int_between h3 (by linarith) l rfl
  · exact not_int_between (p := s + l) (q := s) h4 (by linarith) (-l) (by push_cast; ring)

/-- If a rational ray lands together with a ray fixed by `n` doublings, it is fixed by `n` doublings. -/
lemma fixed_of_lands_together (hc : c ∈ MandelbrotSet) (P : RegPt c ζ) (hn : 1 ≤ n) {s s' : ℝ} (R : RepPair c a b v) (hs : s = a ∨ s = b)
    (hs' : Lands c s' v) (hfix : ∃ j : ℤ, (2 : ℝ) ^ n * s' = s' + j) : ∃ j : ℤ, (2 : ℝ) ^ n * s = s + j := by
  obtain ⟨j, hj⟩ := id hfix
  have hz := iterate_fixed_of_landing hc hj hs'
  have h0 := R.iterate_ne_zero hc P
  have hl : Lands c s v := by rcases hs with rfl | rfl; exacts [R.left, R.right]
  obtain ⟨k, p, l, l', hp, e1, e2, -⟩ := R.rep
  obtain ⟨Q, hQ, i, hi⟩ : ∃ Q : ℕ, 1 ≤ Q ∧ ∃ l : ℤ, (2 : ℝ) ^ Q * s = s + l := by
    rcases hs with rfl | rfl
    · exact per_of_lands_periodic hc hp e1 hl hn hz h0
    · exact per_of_lands_periodic hc hp e2 hl hn hz h0
  have A := rayPortrait_of_cycle hc hn hQ hz (by
    rw [Ne, MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff]; rintro ⟨i, -, h⟩; exact h0 i h)
  refine A.fixed_of_fixed (w := v) (w' := v) ⟨0, rfl⟩ ⟨0, rfl⟩ (t := s') (s := s) ⟨exists_period_mul hfix Q, hs'⟩ ⟨?_, hl⟩ hfix
  rw [mul_comm n Q]; exact exists_period_mul ⟨i, hi⟩ n

/-- A pair `(θ, θ')` of angles in the arcs of a return, fixed by `n` doublings. -/
structure Limits (n : ℕ) (x y x' y' θ θ' : ℝ) (m m' : ℤ) : Prop where
  per : (2 : ℝ) ^ n * θ = θ + m
  per' : (2 : ℝ) ^ n * θ' = θ' + m'
  h₁ : x ≤ θ
  h₂ : θ < y
  h₃ : x' < θ'
  h₄ : θ' ≤ y'

/-- The pull-backs of `s` under `n` doublings, towards the fixed angle `ϑ`. -/
def backSeq (n : ℕ) (ϑ s : ℝ) (k : ℕ) : ℝ := ϑ - (ϑ - s) / 2 ^ (n * k)

lemma backSeq_zero (ϑ s : ℝ) : backSeq n ϑ s 0 = s := by simp [backSeq]

lemma backSeq_succ {ϑ s : ℝ} {M : ℤ} (h : (2 : ℝ) ^ n * ϑ = ϑ + M) (k : ℕ) :
    (2 : ℝ) ^ n * backSeq n ϑ s (k + 1) = backSeq n ϑ s k + M := by
  have h1 : (2 : ℝ) ^ (n * k) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  unfold backSeq
  rw [mul_add, mul_one, pow_add, mul_sub, h]
  field_simp; ring

namespace Return

variable (T : Return c ζ n a b x y x' y' w w' m m') (hn : 1 ≤ n)
include T hn

lemma exists_limits : ∃ θ θ', Limits n x y x' y' θ θ' m m' := by
  have h2 : (2 : ℝ) ≤ 2 ^ n := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have h0 : (0 : ℝ) < 2 ^ n - 1 := by linarith
  have g1 := T.h₁
  have g2 := T.h₂
  have g3 := T.h₃
  have g4 := T.h₄
  have g5 := T.cut.lt
  have key : ∀ m : ℤ, (2 : ℝ) ^ n * (m / (2 ^ n - 1)) = m / (2 ^ n - 1) + m := fun m => by field_simp; ring
  refine ⟨m / (2 ^ n - 1), m' / (2 ^ n - 1), key m, key m', ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ h0]; linarith [T.ex]
  · rw [div_lt_iff₀ h0]; linarith [T.ey]
  · rw [lt_div_iff₀ h0]; linarith [T.ex']
  · rw [div_le_iff₀ h0]; linarith [T.ey']

variable (hc : c ∈ MandelbrotSet) (P : RegPt c ζ) (R : RepPair c a b v) (O : OffSector a b)
include hc P R O

omit hn hc P in
/-- The pull-back is a characteristic pair. -/
lemma offSector : OffSector x y' := by
  have g1 := T.h₁
  have g2 := T.h₂
  have g3 := T.h₃
  have g4 := T.h₄
  have g5 := T.cut.lt
  have hba := R.len
  intro j l
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [pow_zero, one_mul, one_mul]
    exact ⟨not_mem_self (by linarith) (Or.inl rfl) l, not_mem_self (by linarith) (Or.inr rfl) l⟩
  rcases Nat.lt_or_ge j n with hj | hj
  · exact ⟨fun h => T.gap j hj0 hj x (Or.inl ⟨le_rfl, g2.le⟩) l ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => T.gap j hj0 hj y' (Or.inr ⟨g3.le, le_rfl⟩) l ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h1 := (O i (2 ^ i * m + l)).1
    have h2 := (O i (2 ^ i * m' + l)).2
    push_cast at h1 h2
    have e1 : (2 : ℝ) ^ (n + i) * x = 2 ^ i * a + 2 ^ i * m := by rw [pow_add]; linear_combination (2 : ℝ) ^ i * T.ex
    have e2 : (2 : ℝ) ^ (n + i) * y' = 2 ^ i * b + 2 ^ i * m' := by rw [pow_add]; linear_combination (2 : ℝ) ^ i * T.ey'
    rw [e1, e2]
    exact ⟨fun h => h1 ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => h2 ⟨by linarith [h.1], by linarith [h.2]⟩⟩

variable (hs : PtSide (psiU c) x y' w' c)
include hs

omit hn in
/-- One itinerary for the ends of the pull-back. -/
lemma half {φ : ℝ} (h1 : x < φ) (h2 : φ < y') (i : ℕ) : SameHalf φ (2 ^ i * x) (2 ^ i * y') :=
  sameHalf_of_side hc T.outer.left T.outer.right hs (T.offSector R O) (T.outer.iterate_ne_zero hc P) h1 h2 i

/-- **The winding is odd.** -/
lemma odd : ∃ s : ℤ, m' = m + 2 * s + 1 := by
  have g1 := T.h₁
  have g2 := T.h₂
  have g3 := T.h₃
  have g4 := T.h₄
  have g5 := T.cut.lt
  have hba := R.len
  obtain ⟨k, l, κ, hκ, ⟨h1, h2⟩, h3, h4⟩ := T.half hc P R O hs (φ := (x + y') / 2) (by linarith) (by linarith) (n - 1)
  obtain ⟨e, he⟩ : ∃ e : ℤ, 2 * κ = e := by rcases hκ with rfl | rfl; exacts [⟨0, by simp⟩, ⟨1, by norm_num⟩]
  have e2 := two_mul_pow_pred hn
  have x1 : (2 : ℝ) ^ (n - 1) * x = (a + m) / 2 := by linear_combination (1 / 2 : ℝ) * T.ex + (x / 2) * e2
  have x2 : (2 : ℝ) ^ (n - 1) * y' = (b + m') / 2 := by linear_combination (1 / 2 : ℝ) * T.ey' + (y' / 2) * e2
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

/-- **The limit pair is a characteristic pair.** -/
theorem pairAngles_limits (L : Limits n x y x' y' θ θ' m m') : PairAngles θ θ' 0 n := by
  have g1 := T.h₁
  have g2 := T.h₂
  have g3 := T.h₃
  have g4 := T.h₄
  have g5 := T.cut.lt
  have hba := R.len
  have l1 := L.h₁
  have l2 := L.h₂
  have l3 := L.h₃
  have l4 := L.h₄
  have hlt : θ < θ' := by linarith
  have off : ∀ j, 1 ≤ j → j < n → ∀ s, s = θ ∨ s = θ' → ∀ l : ℤ, ¬ (θ < 2 ^ j * s + l ∧ 2 ^ j * s + l < θ') := by
    intro j hj hjn s hs l h
    refine T.gap j hj hjn s ?_ l ⟨by linarith [h.1], by linarith [h.2]⟩
    rcases hs with rfl | rfl
    · exact Or.inl ⟨l1, l2.le⟩
    · exact Or.inr ⟨l3.le, l4⟩
  have offs : ∀ s M, s = θ ∨ s = θ' → (2 : ℝ) ^ n * s = s + (M : ℤ) → ∀ (j : ℕ) (l : ℤ), ¬ (θ < 2 ^ j * s + l ∧ 2 ^ j * s + l < θ') := by
    intro s M hs hM j l
    obtain ⟨i, hi⟩ := exists_pow_mod hM j
    rw [hi, add_assoc, ← Int.cast_add]
    rcases Nat.eq_zero_or_pos (j % n) with h0 | h0
    · rw [h0, pow_zero, one_mul]; exact not_mem_self (by linarith) hs _
    · exact off _ h0 (Nat.mod_lt _ hn) s hs _
  refine ⟨hn, hlt, by linarith, ⟨m, by simpa using L.per⟩, ⟨m', by simpa using L.per'⟩,
    fun j l => ⟨offs θ m (Or.inl rfl) L.per j l, offs θ' m' (Or.inr rfl) L.per' j l⟩, fun φ h1 h2 i => ?_⟩
  -- one itinerary
  have small : ∀ r < n, SameHalf φ (2 ^ r * θ) (2 ^ r * θ') := by
    intro r hr
    rcases Nat.lt_or_ge (r + 1) n with hr1 | hr1
    · have hpos : (0 : ℝ) < 2 ^ r := by positivity
      have hφ : a < φ ∧ φ < b := ⟨by linarith, by linarith⟩
      obtain ⟨k, l, κ, hκ, hk, hl⟩ := T.half hc P R O hs (φ := φ) (by linarith) (by linarith) r
      have hdiv : ∀ y : ℝ, 2 * y = 2 ^ (r + 1) * (y / 2 ^ r) := fun y => by rw [pow_succ]; field_simp
      obtain ⟨k', hk'⟩ := InHalf.move (φ := φ) (x' := 2 ^ r * θ) hκ hφ hφ (fun z hz l => by
        rw [uIcc_of_le (mul_le_mul_of_nonneg_left l1 hpos.le)] at hz
        rw [hdiv]
        exact T.gap (r + 1) (by omega) hr1 _ (Or.inl ⟨(le_div_iff₀' hpos).2 hz.1, ((div_le_iff₀' hpos).2 hz.2).trans l2.le⟩) l) ⟨k, hk⟩
      obtain ⟨l', hl'⟩ := InHalf.move (φ := φ) (x' := 2 ^ r * θ') hκ hφ hφ (fun z hz l => by
        rw [uIcc_of_ge (mul_le_mul_of_nonneg_left l4 hpos.le)] at hz
        rw [hdiv]
        exact T.gap (r + 1) (by omega) hr1 _ (Or.inr ⟨l3.le.trans ((le_div_iff₀' hpos).2 hz.1), (div_le_iff₀' hpos).2 hz.2⟩) l) ⟨l, hl⟩
      exact ⟨k', l', κ, hκ, hk', hl'⟩
    · obtain ⟨s, hs⟩ := T.odd hn hc P R O hs
      have e2 := two_mul_pow_pred hn
      obtain rfl : r = n - 1 := by omega
      have x1 : (2 : ℝ) ^ (n - 1) * θ = (θ + m) / 2 := by linear_combination (1 / 2 : ℝ) * L.per + (θ / 2) * e2
      have x2 : (2 : ℝ) ^ (n - 1) * θ' = (θ' + m') / 2 := by linear_combination (1 / 2 : ℝ) * L.per' + (θ' / 2) * e2
      rw [x1, x2, hs]
      rcases Int.even_or_odd' m with ⟨u, rfl | rfl⟩
      · exact ⟨-u + 1, -u - s, 1 / 2, Or.inr rfl, ⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨-u, -u - s - 1, 0, Or.inl rfl, ⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨j, hj⟩ := exists_pow_mod L.per i
  obtain ⟨j', hj'⟩ := exists_pow_mod L.per' i
  rw [hj, hj']
  exact (small _ (Nat.mod_lt _ hn)).add_int j j'

omit O hs in
/-- **The rays at `ζ`**: a ray fixed by `n` doublings that lands at `ζ` is `θ` or `θ'`, and the pull-backs converge strictly. -/
theorem ray_eq (L : Limits n x y x' y' θ θ' m m') (ht : ∃ l : ℤ, (2 : ℝ) ^ n * t = t + l) (hl : Lands c t ζ) :
    a < θ ∧ θ' < b ∧ ∃ k : ℤ, t + k = θ ∨ t + k = θ' := by
  have g1 := T.h₁
  have g2 := T.h₂
  have g3 := T.h₃
  have g4 := T.h₄
  have g5 := T.cut.lt
  have hba := R.len
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h21 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have hB : Reg c ζ := P.reg 0
  have out : ∀ {p q s : ℝ} {u : ℂ}, RepPair c p q u → ¬ PtSide (psiU c) p q u ζ → Lands c s ζ → ¬ (p ≤ s ∧ s ≤ q) := by
    rintro p q s u Q h hs ⟨h3, h4⟩
    have hne : ζ ≠ u := fun e => Q.not_reg hc (e ▸ hB)
    rcases h3.eq_or_lt with rfl | h3
    · exact hne (tendsto_nhds_unique hs Q.left)
    rcases h4.eq_or_lt with rfl | h4
    · exact hne (tendsto_nhds_unique hs Q.right)
    exact h ((isInvBottcher_psiU hc).ptSide_of_landing Q.len (tendsto_extRay_of_dynRay Q.left) h3 h4 (tendsto_extRay_of_dynRay hs) hne)
  obtain ⟨l, hl'⟩ := ht
  obtain ⟨k, k1, k2⟩ : ∃ k : ℤ, x < t + k ∧ t + k ≤ x + 1 := by
    refine ⟨⌊x - t⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (x - t), Int.floor_le (x - t)]
  have hk := hl.add_int k
  set s := t + k with hs
  have hper : (2 : ℝ) ^ n * s = s + ((l + (2 ^ n - 1) * k : ℤ) : ℝ) := by rw [hs]; push_cast; linear_combination hl'
  have o1 := out T.cut T.not_cut hk
  have o2 := out T.outer.opp (T.outer.not_both hc T.mem) hk
  -- a fixed angle in an arc
  have fixd : ∀ {p q ϑ : ℝ} {M : ℤ}, (2 : ℝ) ^ n * p = a + M → (2 : ℝ) ^ n * q = b + M → (2 : ℝ) ^ n * ϑ = ϑ + M → a ≤ p → q ≤ b → p < s → s < q →
      s = ϑ := by
    intro p q ϑ M h3 h4 h5 h6 h7 h8 h9
    have h10 := mul_lt_mul_of_pos_left h8 h2
    have h11 := mul_lt_mul_of_pos_left h9 h2
    have e : l + (2 ^ n - 1) * k = M := by
      have e1 : ((l + (2 ^ n - 1) * k : ℤ) : ℝ) < ((M + 1 : ℤ) : ℝ) := by push_cast at hper ⊢; linarith
      have e2 : ((M - 1 : ℤ) : ℝ) < ((l + (2 ^ n - 1) * k : ℤ) : ℝ) := by push_cast at hper ⊢; linarith
      have e1 := Int.cast_lt.1 e1
      have e2 := Int.cast_lt.1 e2
      omega
    rw [e] at hper
    have h12 : ((2 : ℝ) ^ n - 1) * (s - ϑ) = 0 := by linear_combination hper - h5
    rcases mul_eq_zero.1 h12 with h | h <;> linarith
  by_cases c1 : s < y
  · have e := fixd T.ex T.ey L.per g1 (by linarith) k1 c1
    have hxθ : x < θ := e ▸ k1
    refine ⟨by linarith, lt_of_le_of_ne (L.h₄.trans g4) fun h => ?_, k, Or.inl e⟩
    have e1 : y' = b := le_antisymm g4 (h ▸ L.h₄)
    have hw := T.outer
    rw [e1] at hw
    have e2 : w' = v := tendsto_nhds_unique hw.right R.right
    obtain ⟨j, hj⟩ := fixed_of_lands_together hc P hn hw (Or.inl rfl) (hw.right) ⟨m', by rw [← h]; exact L.per'⟩
    have hax : a < x := lt_of_le_of_ne g1 fun h => by
      have h3 := T.ex
      rw [← h] at h3 hxθ
      have h4 : ((2 : ℝ) ^ n - 1) * (a - θ) = 0 := by linear_combination h3 - L.per
      rcases mul_eq_zero.1 h4 with h | h <;> linarith
    exact not_int_between hax (by linarith) (m - j) (by push_cast; linarith [T.ex])
  · have c2 : x' < s := by by_contra h; exact o1 ⟨not_lt.1 c1, not_lt.1 h⟩
    have c3 : s < y' := by by_contra h; exact o2 ⟨not_lt.1 h, k2⟩
    have e := fixd T.ex' T.ey' L.per' (by linarith) g4 c2 c3
    have hyθ : θ' < y' := e ▸ c3
    refine ⟨lt_of_le_of_ne (g1.trans L.h₁) fun h => ?_, by linarith, k, Or.inr e⟩
    have e1 : x = a := le_antisymm (h ▸ L.h₁) g1
    have hw := T.outer
    rw [e1] at hw
    obtain ⟨j, hj⟩ := fixed_of_lands_together hc P hn hw (Or.inr rfl) (hw.left) ⟨m, by rw [h]; exact L.per⟩
    have hby : y' < b := lt_of_le_of_ne g4 fun h => by
      have h3 := T.ey'
      rw [h] at h3 hyθ
      have h4 : ((2 : ℝ) ^ n - 1) * (b - θ') = 0 := by linear_combination h3 - L.per'
      rcases mul_eq_zero.1 h4 with h | h <;> linarith
    exact not_int_between hby (by linarith) (j - m') (by push_cast; linarith [T.ey'])

/-- **The data of the theorem on angles.** -/
theorem oddPull (L : Limits n x y x' y' θ θ' m m') (h1 : a < θ) (h2 : θ' < b) {k q : ℕ} (B : PairAngles a b k q) :
    OddPull n k q (backSeq n θ a) (backSeq n θ' b) θ θ' m m' := by
  have h0 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have e1 : backSeq n θ a 1 = x := mul_left_cancel₀ h0 (by rw [backSeq_succ L.per, backSeq_zero, T.ex])
  have e2 : backSeq n θ' b 1 = y' := mul_left_cancel₀ h0 (by rw [backSeq_succ L.per', backSeq_zero, T.ey'])
  refine ⟨by rwa [backSeq_zero, backSeq_zero], T.pairAngles_limits hn hc P R O hs L, by rwa [backSeq_zero], by rwa [backSeq_zero],
    backSeq_succ L.per, backSeq_succ L.per', L.per, L.per', fun j hj hjn s hs1 hs2 l => ?_, fun j hj hjn s hs1 hs2 l => ?_⟩
  · rw [e1] at hs1; rw [backSeq_zero, backSeq_zero]
    exact T.gap j hj hjn s (Or.inl ⟨hs1, hs2.trans L.h₂.le⟩) l
  · rw [e2] at hs2; rw [backSeq_zero, backSeq_zero]
    exact T.gap j hj hjn s (Or.inr ⟨L.h₃.le.trans hs1, hs2⟩) l

end Return

/-! ## The theorem -/

/-- A characteristic repelling pair of `f_c` is a characteristic pair of angles, and `c` is in its wake. -/
lemma RepPair.pairAngles (hc : c ∈ MandelbrotSet) (P : RegPt c ζ) (R : RepPair c a b v) (O : OffSector a b) (hs : PtSide (psiU c) a b v c) :
    ∃ k q, PairAngles a b k q ∧ ∀ y, Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y) → Tendsto (paraRay b) (𝓝[>] 1) (𝓝 y) → c ∈ wake a b y := by
  obtain ⟨k, q, l, l', hq, e1, e2, hr⟩ := R.rep
  have B : PairAngles a b k q := ⟨hq, R.lt, R.len, ⟨l, e1⟩, ⟨l', e2⟩, O, fun φ h1 h2 i =>
    sameHalf_of_side hc R.left R.right hs O (R.iterate_ne_zero hc P) h1 h2 i⟩
  refine ⟨k, q, B, fun y h1 h2 => B.mem_wake_of_sideIn h1 h2 hc ⟨_, v, R.left.iterate hc k, hr, R.left, fun j _ => R.iterate_ne_value hc P j⟩
    ⟨_, v, R.right.iterate hc k, hr, R.right, fun j _ => R.iterate_ne_value hc P j⟩ ?_⟩
  exact sideIn_iff_ptSide.2 ⟨v, tendsto_extRay_of_dynRay R.left, tendsto_extRay_of_dynRay R.right, hs⟩

/-- **Small connected neighbourhoods at a primitive root**, if its cycle is separated by repelling pairs and a ray of the period `n` lands at `ζ`. -/
theorem CycleClasses.exists_open_connected (C : CycleClasses c ζ n) (P : ParaPt c ζ n) (hc : c ∈ MandelbrotSet) (ht : ∃ l : ℤ, (2 : ℝ) ^ n * t = t + l)
    (hl : Lands c t ζ) {ε : ℝ} (hε : 0 < ε) : ∃ U : Set ℂ, IsOpen U ∧ c ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball c ε := by
  have hn := P.pos
  obtain ⟨a, b, v, R, hS, O⟩ := C.exists_outer_charPair hc
  obtain ⟨x, y, x', y', w, w', m, m', T⟩ := exists_return C hc R hS O
  obtain ⟨θ, θ', L⟩ := T.exists_limits hn
  obtain ⟨h1, h2, k, hk⟩ := T.ray_eq hn hc C.reg R L ht hl
  obtain ⟨r, q, B, hwake⟩ := R.pairAngles hc C.reg O ((C.val _ _ _ R).2 hS.1)
  have D := T.oddPull hn hc C.reg R O ((C.val _ _ _ T.outer).2 T.mem) L h1 h2 B
  have hlt := D.lim.lt
  have hlen := D.lim.len
  have gθ : ∀ j, 1 ≤ j → j < n → ∀ l : ℤ, ¬ (a < 2 ^ j * θ + l ∧ 2 ^ j * θ + l < b) := fun j hj hjn => T.gap j hj hjn θ (Or.inl ⟨L.h₁, L.h₂.le⟩)
  have gθ' : ∀ j, 1 ≤ j → j < n → ∀ l : ℤ, ¬ (a < 2 ^ j * θ' + l ∧ 2 ^ j * θ' + l < b) := fun j hj hjn => T.gap j hj hjn θ' (Or.inr ⟨L.h₃.le, L.h₄⟩)
  have hex : ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → n ∣ i := by
    rintro i ⟨j, hj⟩
    obtain ⟨l, hl⟩ := exists_pow_mod L.per i
    by_contra hni
    refine gθ (i % n) (Nat.pos_of_ne_zero fun h => hni (Nat.dvd_of_mod_eq_zero h)) (Nat.mod_lt _ hn) (l - j) ?_
    have e : 2 ^ (i % n) * θ + ((l - j : ℤ) : ℝ) = θ := by push_cast; linarith
    rw [e]; exact ⟨h1, by linarith⟩
  have horb : ∀ (j : ℕ) (l : ℤ), θ' ≠ 2 ^ j * θ + l := by
    intro j l h
    obtain ⟨i, hi⟩ := exists_pow_mod L.per j
    rcases Nat.eq_zero_or_pos (j % n) with h0 | h0
    · rw [h0, pow_zero, one_mul] at hi
      exact not_int_between hlt hlen (i + l) (by rw [h, hi]; push_cast; ring)
    · refine gθ (j % n) h0 (Nat.mod_lt _ hn) (i + l) ?_
      have e : 2 ^ (j % n) * θ + ((i + l : ℤ) : ℝ) = θ' := by rw [h, hi]; push_cast; ring
      rw [e]; exact ⟨by linarith, h2⟩
  obtain ⟨X, c₁, hx, hlim, -⟩ := D.exists_roots
  -- the parameter ray `t` lands at `c`
  have hx0 := hx 0
  rw [backSeq_zero, backSeq_zero] at hx0
  have hcW := hwake _ hx0.1 hx0.2
  obtain ⟨l, hl'⟩ := ht
  obtain ⟨j, hjn, hj⟩ := exists_paraRay_lands_of_parabolic hc hn hl' hl P.mult
  have hj0 : j = 0 := by
    by_contra hj0
    refine not_mem_wake_of_not_sector hx0.1 hx0.2 R.lt R.len (φ := 2 ^ j * t) (fun l h => ?_) hj hcW
    have e : ∀ ϑ, t + k = ϑ → 2 ^ j * ϑ + ((l - 2 ^ j * k : ℤ) : ℝ) = 2 ^ j * t + l := fun ϑ h => by rw [← h]; push_cast; ring
    rcases hk with hk | hk
    · exact gθ j (by omega) hjn (l - 2 ^ j * k) (by rwa [e _ hk])
    · exact gθ' j (by omega) hjn (l - 2 ^ j * k) (by rwa [e _ hk])
  rw [hj0, pow_zero, one_mul] at hj
  have hck := tendsto_paraRay_add_int k hj
  have hcc : c = c₁ := by
    rcases hk with hk | hk <;> rw [hk] at hck
    · exact tendsto_nhds_unique hck hlim.1
    · exact tendsto_nhds_unique hck hlim.2
  subst hcc
  exact D.exists_open_connected ⟨fun k => (hx k).1, fun k => (hx k).2, hlim.1, hlim.2⟩ hex horb hε

/-- The points `f^i(z₀)`, `f^j(z₀)` of a cycle of the exact period `n` are equal if and only if `i ≡ j` modulo `n`. -/
lemma iterate_eq_iff_modEq {z₀ : ℂ} (hn : 1 ≤ n) (hmin : Function.minimalPeriod (fc c) z₀ = n) (i j : ℕ) :
    (fc c)^[i] z₀ = (fc c)^[j] z₀ ↔ i ≡ j [MOD n] := by
  have h : ∀ i, (fc c)^[i % n] z₀ = (fc c)^[i] z₀ := fun i => by rw [← hmin]; exact Function.iterate_mod_minimalPeriod_eq
  constructor
  · intro e
    refine Function.iterate_injOn_Iio_minimalPeriod (f := fc c) (x := z₀) ?_ ?_ (by simpa only [h] using e)
    · rw [hmin]; exact Nat.mod_lt _ hn
    · rw [hmin]; exact Nat.mod_lt _ hn
  · intro e; rw [← h i, ← h j, e]

/-- **Lemma T at a primitive root whose cycle is separated.** Let `f_c`, `c ∈ M`, have a point `z₀` of the exact period `n ≥ 2` with the multiplier `1`. Suppose
that a ray fixed by `n` doublings lands at `z₀`, and that any two points of the cycle are separated by a pair of rational rays that falls on a repelling
cycle. Then Lemma T holds at `c`. -/
theorem nonempty_parameterRealization_of_separated {z₀ : ℂ} (hc : c ∈ MandelbrotSet) (hn : 2 ≤ n) (hmin : Function.minimalPeriod (fc c) z₀ = n)
    (hd : deriv ((fc c)^[n]) z₀ = 1) (hray : ∃ φ : ℝ, (∃ l : ℤ, (2 : ℝ) ^ n * φ = φ + l) ∧ Lands c φ z₀)
    (hsep : ∀ i j : ℕ, (fc c)^[i] z₀ ≠ (fc c)^[j] z₀ →
      ∃ a b v, RepPair c a b v ∧ PtSide (psiU c) a b v ((fc c)^[i] z₀) ∧ ¬ PtSide (psiU c) a b v ((fc c)^[j] z₀)) (β : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c β) := by
  have hn1 : 1 ≤ n := by omega
  have hz : (fc c)^[n] z₀ = z₀ := by rw [← hmin]; exact Function.iterate_minimalPeriod
  have hd0 : deriv ((fc c)^[n]) z₀ ≠ 0 := by rw [hd]; exact one_ne_zero
  obtain ⟨i₀, hi₀⟩ := exists_value_point hc ⟨hn1, hz, hd⟩
  obtain ⟨φ, ⟨l, hl⟩, hφ⟩ := hray
  have hmod : ∀ i j, i + i₀ ≡ j + i₀ [MOD n] ↔ i ≡ j [MOD n] := fun i j => ⟨Nat.ModEq.add_right_cancel' i₀, Nat.ModEq.add_right i₀⟩
  have P : ParaPt c ((fc c)^[i₀] z₀) n := ⟨hn1, iterate_cycle hz i₀, by rw [deriv_iterate_cycle hn1 hz hd0, hd]⟩
  have C : CycleClasses c ((fc c)^[i₀] z₀) n := by
    refine ⟨P.regPt, hi₀, hn, fun i j hij => ?_, fun i j hij a b v _ h => ?_⟩
    · obtain ⟨a, b, v, h⟩ := hsep (i + i₀) (j + i₀) fun h => hij ((hmod i j).1 ((iterate_eq_iff_modEq hn1 hmin _ _).1 h))
      rw [Function.iterate_add_apply, Function.iterate_add_apply] at h
      exact ⟨a, b, v, h⟩
    · have := (iterate_eq_iff_modEq hn1 hmin _ _).2 ((hmod i j).2 hij)
      rw [Function.iterate_add_apply, Function.iterate_add_apply] at this
      rwa [← this]
  exact MLC.Research.nonempty_parameterRealization_of_openBasis (fun ε hε => C.exists_open_connected P hc (t := 2 ^ i₀ * φ)
    ⟨2 ^ i₀ * l, by push_cast; linear_combination (2 : ℝ) ^ i₀ * hl⟩ (hφ.iterate hc i₀) hε) β

end

end MLC.Quadratic
