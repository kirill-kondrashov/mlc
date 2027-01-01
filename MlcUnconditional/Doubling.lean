import Mathlib

/-!
# Angle doubling along a cycle of unlinked sets

`A 0, …, A (q-1)` are sets of angles (subsets of `ℝ`, invariant under `x ↦ x + 1`). They are pairwise disjoint and unlinked, doubling maps `A j` into `A (j+1)`, and `A (q-1)` contains both halves of every angle of `A 0`.
This is what the pieces of a puzzle on the critical orbit of a map `z² + c` of renormalization period `q` give, with `A 0` at the critical value.

**`Cycle.exists_short_gap`**: of three angles of `A 0` that are again in `A 0` after `q` doublings, two are at a distance `≤ 2^{-(q-1)}`. **`Cycle.exists_two_centers`**: so all these angles are near one of two.

The proof. (1) `A 0` is the shortest of the sets (`exists_wide`), so no other set is behind a short chord of `A 0` (`not_mem_short`). (2) Of the three gaps of three angles of `A (q-1)` one contains no other set: the doubled gaps would lie on one side of
all chords of `A 0`, and such a gap has only two halves (`not_three`). (3) A gap that contains another set has this property also after a doubling. So one of the three gaps never contains `A (q-1)`, and its length doubles `q - 1` times.

Only Mathlib is used. Searched in Mathlib and Tau Ceti for laminations and unlinked sets of angles: nothing.
-/

open Set

namespace MLC.Doubling

/-- **A cycle of unlinked sets of angles.** -/
structure Cycle (q : ℕ) (A : ℕ → Set ℝ) : Prop where
  per : ∀ j x, x ∈ A j → ∀ k : ℤ, x + k ∈ A j
  dbl : ∀ j x, j + 1 < q → x ∈ A j → 2 * x ∈ A (j + 1)
  unl : ∀ i j, i < q → j < q → i ≠ j → ∀ x ∈ A j, ∀ y ∈ A j, ∀ u ∈ A i, ∀ v ∈ A i, x < u → u < y → y < v → v < x + 1 → False
  disj : ∀ i j, i < q → j < q → i ≠ j → ∀ x ∈ A i, x ∉ A j
  half : ∀ x, 2 * x ∈ A 0 → x ∈ A (q - 1)

variable {q : ℕ} {A : ℕ → Set ℝ}

/-- A representative in `[a, a + 1)`. -/
lemma exists_shift (x a : ℝ) : ∃ k : ℤ, a ≤ x + k ∧ x + k < a + 1 :=
  ⟨-⌊x - a⌋, by push_cast; linarith [Int.floor_le (x - a)], by push_cast; linarith [Int.lt_floor_add_one (x - a)]⟩

namespace Cycle

lemma half' (H : Cycle q A) {x : ℝ} (hx : x ∈ A 0) (i : ℤ) : (x + i) / 2 ∈ A (q - 1) :=
  H.half _ (by rw [mul_div_cancel₀ _ (two_ne_zero)]; exact H.per 0 x hx i)

/-- The angles of `A 0` are in the doubled long gap. -/
lemma win (H : Cycle q A) {m : ℕ} (hm : m + 1 < q) {u v x : ℝ} (hu : u ∈ A m) (hv : v ∈ A m) (_huv : u < v) (h2 : v - u ≤ 1 / 2) (hx : x ∈ A 0) :
    ∃ i : ℤ, 2 * v < x + i ∧ x + i < 2 * u + 1 := by
  have hD : ∀ p ∈ A (q - 1), p ∉ A m := fun p hp => H.disj (q - 1) m (by omega) (by omega) (by omega) p hp
  refine ⟨⌊2 * v - x⌋ + 1, by push_cast; linarith [Int.lt_floor_add_one (2 * v - x)], ?_⟩
  set i := ⌊2 * v - x⌋ + 1 with hi
  have h3 : 2 * v < x + i := by rw [hi]; push_cast; linarith [Int.lt_floor_add_one (2 * v - x)]
  have h4 : x + i ≤ 2 * v + 1 := by rw [hi]; push_cast; linarith [Int.floor_le (2 * v - x)]
  have a1 := H.half' hx i
  have a2 := H.half' hx (i - 1)
  by_contra hcon
  push Not at hcon
  have b1 : (x + i) / 2 ≠ u + 1 := fun e => hD _ a1 (by rw [e]; simpa using H.per m u hu 1)
  have b2 : (x + (i - 1 : ℤ)) / 2 ≠ v := fun e => hD _ a2 (by rw [e]; exact hv)
  have b3 : (x + (i - 1 : ℤ)) / 2 ≠ u := fun e => hD _ a2 (by rw [e]; exact hu)
  push_cast at a2 b2 b3
  have c1 : (x + i) / 2 < u + 1 := lt_of_le_of_ne (by linarith) b1
  have c2 : (x + (i - 1)) / 2 < v := lt_of_le_of_ne (by linarith) b2
  have c3 : u < (x + (i - 1)) / 2 := lt_of_le_of_ne (by linarith) (Ne.symm b3)
  exact H.unl (q - 1) m (by omega) (by omega) (by omega) u hu v hv _ a2 _ a1 c3 c2 (by linarith) c1

/-- **`A 0` is the shortest set**: every other set, up to `A (q-2)`, has a pair at least as wide as a given pair of `A 0`. -/
lemma exists_wide (H : Cycle q A) {x y : ℝ} (hx : x ∈ A 0) (hy : y ∈ A 0) (hxy : x < y) (h2 : y - x ≤ 1 / 2) :
    ∀ m, m + 1 < q → ∃ u ∈ A m, ∃ v ∈ A m, y - x ≤ v - u ∧ v - u ≤ 1 / 2 := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨x, hx, y, hy, le_rfl, h2⟩
  | succ m ih =>
    intro hm
    obtain ⟨u, hu, v, hv, h3, h4⟩ := ih (by omega)
    have du := H.dbl m u (by omega) hu
    have dv := H.dbl m v (by omega) hv
    rcases le_total (2 * (v - u)) (1 / 2) with h5 | h5
    · exact ⟨_, du, _, dv, by linarith, by linarith⟩
    · obtain ⟨i, i1, i2⟩ := H.win (by omega) hu hv (by linarith) h4 hx
      obtain ⟨k, k1, k2⟩ := H.win (by omega) hu hv (by linarith) h4 hy
      refine ⟨_, dv, _, by simpa using H.per _ _ du 1, ?_, by linarith⟩
      have e1 : (k : ℝ) - i < 1 := by linarith
      have e2 : (-1 : ℝ) < k - i := by linarith
      have e3 : k = i := by
        have f1 : k - i < 1 := by exact_mod_cast e1
        have f2 : -1 < k - i := by exact_mod_cast e2
        omega
      subst e3
      linarith

/-- **No other set is behind a short chord of `A 0`.** -/
lemma not_mem_short (H : Cycle q A) {x y w : ℝ} (hx : x ∈ A 0) (hy : y ∈ A 0) (h2 : y - x ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m) (hmq : m < q) (hw : w ∈ A m)
    (h3 : x < w) (h4 : w < y) : False := by
  have key : ∀ p ∈ A m, ∃ k : ℤ, x < p + k ∧ p + k < y := fun p hp => by
    obtain ⟨k, k1, k2⟩ := exists_shift p x
    have hp' := H.per m p hp k
    have hn := H.disj m 0 hmq (by omega) (by omega) _ hp'
    refine ⟨k, lt_of_le_of_ne k1 fun e => hn (e ▸ hx), ?_⟩
    by_contra hcon
    push Not at hcon
    exact H.unl m 0 hmq (by omega) (by omega) x hx y hy w hw _ hp' h3 h4 (lt_of_le_of_ne hcon fun e => hn (e ▸ hy)) k2
  rcases Nat.lt_or_ge (m + 1) q with h | h
  · obtain ⟨u, hu, v, hv, h5, h6⟩ := H.exists_wide hx hy (h3.trans h4) h2 m h
    obtain ⟨i, i1, i2⟩ := key u hu
    obtain ⟨k, k1, k2⟩ := key v hv
    have e1 : (k : ℝ) - i < 1 := by linarith
    have e2 : (-1 : ℝ) < k - i := by linarith
    have e3 : k = i := by
      have f1 : k - i < 1 := by exact_mod_cast e1
      have f2 : -1 < k - i := by exact_mod_cast e2
      omega
    subst e3
    linarith
  · obtain rfl : m = q - 1 := by omega
    obtain ⟨i, i1, i2⟩ := H.win (m := 0) (by omega) hx hy (h3.trans h4) h2 hx
    exact H.unl (q - 1) 0 hmq (by omega) (by omega) x hx y hy w hw _ (H.half' hx i) h3 h4 (by linarith) (by linarith)

/-- All other sets are on one side of every chord of `A 0`. -/
lemma one_side (H : Cycle q A) {x y w w' : ℝ} (hx : x ∈ A 0) (hy : y ∈ A 0) {m m' : ℕ} (hm : 1 ≤ m) (hmq : m < q) (hm' : 1 ≤ m') (hmq' : m' < q)
    (hw : w ∈ A m) (hw' : w' ∈ A m') (h1 : x < w) (h2 : w < y) (h3 : y < w') (h4 : w' < x + 1) : False := by
  rcases le_total (y - x) (1 / 2) with h | h
  · exact H.not_mem_short hx hy h hm hmq hw h1 h2
  · exact H.not_mem_short hy (by simpa using H.per 0 x hx 1) (by linarith) hm' hmq' hw' h3 h4

/-- Two angles of other sets are joined, up to an integer, by an interval without angles of `A 0`. -/
lemma exists_free (H : Cycle q A) {v w : ℝ} {m m' : ℕ} (hm : 1 ≤ m) (hmq : m < q) (hm' : 1 ≤ m') (hmq' : m' < q) (hv : v ∈ A m) (hw : w ∈ A m') :
    ∃ n : ℤ, ∀ p ∈ uIcc v (w + n), p ∉ A 0 := by
  obtain ⟨n, n1, n2⟩ := exists_shift w v
  have hvn := H.disj m 0 hmq (by omega) (by omega) v hv
  have hwn : ∀ k : ℤ, w + k ∉ A 0 := fun k => H.disj m' 0 hmq' (by omega) (by omega) _ (H.per m' w hw k)
  by_cases h1 : ∀ p ∈ uIcc v (w + n), p ∉ A 0
  · exact ⟨n, h1⟩
  refine ⟨n - 1, fun r hr hr0 => ?_⟩
  push Not at h1
  obtain ⟨p, hp, hp0⟩ := h1
  have hwn1 := hwn (n - 1)
  push_cast at hr hwn1
  rw [uIcc_of_le n1] at hp
  rw [uIcc_of_ge (by linarith)] at hr
  have a1 : v < p := lt_of_le_of_ne hp.1 fun e => hvn (e ▸ hp0)
  have a2 : p < w + n := lt_of_le_of_ne hp.2 fun e => hwn n (e ▸ hp0)
  have a3 : r < v := lt_of_le_of_ne hr.2 fun e => hvn (e ▸ hr0)
  have a4 : w + (n - 1) < r := lt_of_le_of_ne hr.1 fun e => hwn1 (e ▸ hr0)
  exact H.one_side hr0 hp0 hm hmq hm' hmq' hv (H.per m' w hw n) a3 a1 a2 (by linarith)

/-- **Not all three gaps of three angles of `A (q-1)` contain other sets.** -/
lemma not_three (H : Cycle q A) {a b c u₁ u₂ u₃ : ℝ} (ha : 2 * a ∈ A 0) (hb : 2 * b ∈ A 0) (hc : 2 * c ∈ A 0) {l₁ l₂ l₃ : ℕ} (h₁ : l₁ + 1 < q) (h₂ : l₂ + 1 < q)
    (h₃ : l₃ + 1 < q) (hu₁ : u₁ ∈ A l₁) (hu₂ : u₂ ∈ A l₂) (hu₃ : u₃ ∈ A l₃) (a1 : a < u₁) (a2 : u₁ < b) (a3 : b < u₂) (a4 : u₂ < c) (a5 : c < u₃) (a6 : u₃ < a + 1) :
    False := by
  have hB : ∀ {p : ℝ}, 2 * p ∈ A 0 → ∀ k : ℤ, 2 * (p + k / 2) ∈ A 0 := fun {p} hp k => by
    have := H.per 0 _ hp k
    rwa [show 2 * (p + k / 2) = 2 * p + k by ring]
  have key : ∀ {u w : ℝ} {l l' : ℕ}, l + 1 < q → l' + 1 < q → u ∈ A l → w ∈ A l' → ∃ n : ℤ, ∀ p ∈ uIcc u (w + n / 2), 2 * p ∉ A 0 := fun {u w l l'} hl hl' hu hw => by
    obtain ⟨n, hn⟩ := H.exists_free (by omega) (by omega) (by omega) (by omega) (H.dbl l u hl hu) (H.dbl l' w hl' hw)
    refine ⟨n, fun p hp => hn _ ?_⟩
    rcases le_total u (w + n / 2) with h | h
    · rw [uIcc_of_le h] at hp; rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    · rw [uIcc_of_ge h] at hp; rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  -- an integer shift does not join two different gaps
  have sep : ∀ {u w s t : ℝ}, 2 * s ∈ A 0 → 2 * t ∈ A 0 → u < s → s < w → w - 1 < t → t < u → ∀ k : ℤ, ¬ ∀ p ∈ uIcc u (w + k), 2 * p ∉ A 0 :=
    fun {u w s t} hs ht s1 s2 t1 t2 k hk => by
      rcases le_or_gt 0 k with h | h
      · have h' : (0 : ℝ) ≤ k := by exact_mod_cast h
        exact hk s (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩) hs
      · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        exact hk t (by rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith, by linarith⟩) ht
  obtain ⟨n, hn⟩ := key h₁ h₂ hu₁ hu₂
  obtain ⟨m, hm⟩ := key h₁ h₃ hu₁ hu₃
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact sep hb ha a2 a3 (by linarith) a1 k (by have e : ((2 * k : ℤ) : ℝ) / 2 = k := by push_cast; ring
                                                 rwa [e] at hn)
  rcases Int.even_or_odd' m with ⟨k', rfl | rfl⟩
  · exact sep hb ha a2 (by linarith) (by linarith) a1 k' (by have e : ((2 * k' : ℤ) : ℝ) / 2 = k' := by push_cast; ring
                                                             rwa [e] at hm)
  refine sep hc hb a4 a5 (by linarith) a3 (k' - k) fun p hp hp0 => ?_
  have h5 := hB hp0 (2 * k + 1)
  have h6 : p + ((2 * k + 1 : ℤ) : ℝ) / 2 ∈ uIcc (u₂ + ((2 * k + 1 : ℤ) : ℝ) / 2) (u₃ + ((2 * k' + 1 : ℤ) : ℝ) / 2) := by
    push_cast at hp ⊢
    rcases le_total u₂ (u₃ + ((k' : ℝ) - k)) with h | h
    · rw [uIcc_of_le h] at hp; rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    · rw [uIcc_of_ge h] at hp; rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := u₁) h6 with h7 | h7
  · exact hn _ (by rwa [uIcc_comm]) h5
  · exact hm _ h7 h5

/-- No other set than `A j` has an angle in `(x, y)`. -/
def Free (q : ℕ) (A : ℕ → Set ℝ) (j : ℕ) (x y : ℝ) : Prop := ∀ l < q, l ≠ j → ∀ u ∈ A l, x < u → u < y → False

lemma Free.shift (H : Cycle q A) {j : ℕ} {x y : ℝ} (h : Free q A j x y) (k : ℤ) : Free q A j (x + k) (y + k) := fun l hl hj u hu h1 h2 =>
  h l hl hj (u + (-k : ℤ)) (H.per l u hu _) (by push_cast; linarith) (by push_cast; linarith)

/-- The step of the induction, if `A (q-1)` is in the third gap. -/
lemma step (H : Cycle q A) {i : ℕ} (hi : i + 1 < q)
    (ih : ∀ x ∈ A (q - 1 - i), ∀ y ∈ A (q - 1 - i), ∀ z ∈ A (q - 1 - i), 2 ^ (i + 1) * x ∈ A 0 → 2 ^ (i + 1) * y ∈ A 0 → 2 ^ (i + 1) * z ∈ A 0 → x < y → y < z → z < x + 1 →
      (y - x ≤ 1 / 2 ^ i ∧ Free q A (q - 1 - i) x y) ∨ (z - y ≤ 1 / 2 ^ i ∧ Free q A (q - 1 - i) y z) ∨ (x + 1 - z ≤ 1 / 2 ^ i ∧ Free q A (q - 1 - i) z (x + 1)))
    {x y z d : ℝ} (hx : x ∈ A (q - 1 - (i + 1))) (hy : y ∈ A (q - 1 - (i + 1))) (hz : z ∈ A (q - 1 - (i + 1))) (hx' : 2 ^ (i + 2) * x ∈ A 0) (hy' : 2 ^ (i + 2) * y ∈ A 0)
    (hz' : 2 ^ (i + 2) * z ∈ A 0) (h1 : x < y) (h2 : y < z) (hd : d ∈ A (q - 1)) (h3 : z < d) (h4 : d < x + 1) :
    (y - x ≤ 1 / 2 ^ (i + 1) ∧ Free q A (q - 1 - (i + 1)) x y) ∨ (z - y ≤ 1 / 2 ^ (i + 1) ∧ Free q A (q - 1 - (i + 1)) y z) := by
  set j := q - 1 - (i + 1) with hj
  have hj1 : q - 1 - i = j + 1 := by omega
  rw [hj1] at ih
  have hjq : j + 1 < q := by omega
  have noD : ∀ u ∈ A (q - 1), x < u → u < z → False := fun u hu u1 u2 =>
    H.unl (q - 1) j (by omega) (by omega) (by omega) x hx z hz u hu d hd u1 u2 h3 h4
  have h5 : z - x ≤ 1 / 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨k, k1, k2⟩ := H.win hjq hz (by simpa using H.per j x hx 1) (by linarith) (by linarith) hx'
    have := H.half' hx' (k - 2)
    push_cast at this
    exact noD _ this (by linarith) (by linarith)
  obtain ⟨k, k1, k2⟩ := H.win hjq hx hz (by linarith) h5 hx'
  have hp : ∀ t : ℝ, (2 : ℝ) ^ (i + 1) * (2 * t) = 2 ^ (i + 2) * t := fun t => by ring
  have hlen : (1 : ℝ) / 2 ^ (i + 1) = 1 / 2 ^ i / 2 := by rw [pow_succ]; field_simp
  have back : ∀ {s t : ℝ}, x ≤ s → t ≤ z → Free q A (j + 1) (2 * s) (2 * t) → Free q A j s t := fun {s t} hs ht h l hl hlj u hu u1 u2 => by
    rcases Nat.lt_or_ge (l + 1) q with h6 | h6
    · exact h (l + 1) h6 (by omega) _ (H.dbl l u h6 hu) (by linarith) (by linarith)
    · obtain rfl : l = q - 1 := by omega
      exact noD u hu (by linarith) (by linarith)
  rcases ih _ (H.dbl j x hjq hx) _ (H.dbl j y hjq hy) _ (H.dbl j z hjq hz) (by rwa [hp]) (by rwa [hp]) (by rwa [hp]) (by linarith) (by linarith) (by linarith) with h | h | h
  · exact .inl ⟨by rw [hlen]; linarith [h.1], back le_rfl h2.le h.2⟩
  · exact .inr ⟨by rw [hlen]; linarith [h.1], back h1.le le_rfl h.2⟩
  · exact (h.2 0 (by omega) (by omega) _ (H.per 0 _ hx' k) (by linarith) (by linarith)).elim

/-- **One of the three gaps contains no other set, and it is short.** -/
theorem exists_gap (H : Cycle q A) : ∀ i < q, ∀ x ∈ A (q - 1 - i), ∀ y ∈ A (q - 1 - i), ∀ z ∈ A (q - 1 - i), 2 ^ (i + 1) * x ∈ A 0 → 2 ^ (i + 1) * y ∈ A 0 →
    2 ^ (i + 1) * z ∈ A 0 → x < y → y < z → z < x + 1 →
      (y - x ≤ 1 / 2 ^ i ∧ Free q A (q - 1 - i) x y) ∨ (z - y ≤ 1 / 2 ^ i ∧ Free q A (q - 1 - i) y z) ∨ (x + 1 - z ≤ 1 / 2 ^ i ∧ Free q A (q - 1 - i) z (x + 1)) := by
  intro i
  induction i with
  | zero =>
    intro hq x _ y _ z _ hx' hy' hz' h1 h2 h3
    simp only [zero_add, pow_one] at hx' hy' hz'
    by_contra hcon
    simp only [pow_zero, div_one, Nat.sub_zero, not_or, not_and, Free, not_forall] at hcon
    obtain ⟨⟨l₁, a1, a2, u₁, a3, a4, a5, -⟩, ⟨l₂, b1, b2, u₂, b3, b4, b5, -⟩, l₃, c1, c2, u₃, c3, c4, c5, -⟩ :=
      And.intro (hcon.1 (by linarith)) (And.intro (hcon.2.1 (by linarith)) (hcon.2.2 (by linarith)))
    exact H.not_three hx' hy' hz' (by omega) (by omega) (by omega) a3 b3 c3 a4 a5 b4 b5 c4 c5
  | succ i ih =>
    intro hi x hx y hy z hz hx' hy' hz' h1 h2 h3
    have ih := ih (by omega)
    have hD : ∀ p ∈ A (q - 1), p ∉ A (q - 1 - (i + 1)) := fun p hp => H.disj (q - 1) _ (by omega) (by omega) (by omega) p hp
    have sh : ∀ {t : ℝ}, t ∈ A (q - 1 - (i + 1)) → t + 1 ∈ A (q - 1 - (i + 1)) := fun {t} ht => by simpa using H.per _ t ht 1
    have sh' : ∀ {t : ℝ}, 2 ^ (i + 2) * t ∈ A 0 → 2 ^ (i + 2) * (t + 1) ∈ A 0 := fun {t} ht => by
      have := H.per _ _ ht (2 ^ (i + 2))
      push_cast at this
      rwa [show (2 : ℝ) ^ (i + 2) * (t + 1) = 2 ^ (i + 2) * t + 2 ^ (i + 2) by ring]
    obtain ⟨k, k1, k2⟩ := exists_shift ((2 ^ (i + 2) * x + (0 : ℤ)) / 2) x
    have hd := H.per _ _ (H.half' hx' 0) k
    generalize (2 ^ (i + 2) * x + ((0 : ℤ) : ℝ)) / 2 + k = d at hd k1 k2
    have n1 : x < d := lt_of_le_of_ne k1 fun e => hD _ hd (e ▸ hx)
    have hd1 : d + 1 ∈ A (q - 1) := by simpa using H.per _ d hd 1
    rcases lt_trichotomy d y with h | h | h
    · rcases H.step hi ih hy hz (sh hx) hy' hz' (sh' hx') h2 h3 hd1 (by linarith) (by linarith) with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · exact (hD _ hd (h ▸ hy)).elim
    rcases lt_trichotomy d z with h' | h' | h'
    · rcases H.step hi ih hz (sh hx) (sh hy) hz' (sh' hx') (sh' hy') h3 (by linarith) hd1 (by linarith) (by linarith) with h | h
      · exact .inr (.inr h)
      · refine .inl ⟨by linarith [h.1], ?_⟩
        have := h.2.shift H (-1)
        push_cast at this
        simpa using this
    · exact (hD _ hd (h' ▸ hz)).elim
    · rcases H.step hi ih hx hy hz hx' hy' hz' h1 h2 hd h' k2 with h | h
      · exact .inl h
      · exact .inr (.inl h)

/-- **Of three angles of `A 0` that return to `A 0`, two are near each other.** -/
theorem exists_short_gap (H : Cycle q A) (hq : 1 ≤ q) {x y z : ℝ} (hx : x ∈ A 0) (hy : y ∈ A 0) (hz : z ∈ A 0) (hx' : 2 ^ q * x ∈ A 0) (hy' : 2 ^ q * y ∈ A 0) (hz' : 2 ^ q * z ∈ A 0)
    (h1 : x < y) (h2 : y < z) (h3 : z < x + 1) : y - x ≤ 1 / 2 ^ (q - 1) ∨ z - y ≤ 1 / 2 ^ (q - 1) ∨ x + 1 - z ≤ 1 / 2 ^ (q - 1) := by
  have h := H.exists_gap (q - 1) (by omega)
  rw [Nat.sub_self, Nat.sub_add_cancel hq] at h
  rcases h x hx y hy z hz hx' hy' hz' h1 h2 h3 with h | h | h
  exacts [.inl h.1, .inr (.inl h.1), .inr (.inr h.1)]

/-- **All angles of `A 0` that return to `A 0` are near one of two angles.** -/
theorem exists_two_centers (H : Cycle q A) (hq : 1 ≤ q) :
    ∃ a b : ℝ, ∀ x ∈ A 0, 2 ^ q * x ∈ A 0 → ∃ k : ℤ, |x + k - a| ≤ 1 / 2 ^ (q - 1) ∨ |x + k - b| ≤ 1 / 2 ^ (q - 1) := by
  set δ : ℝ := 1 / 2 ^ (q - 1) with hδ
  have hδ0 : 0 < δ := by positivity
  by_cases h0 : ∃ a ∈ A 0, 2 ^ q * a ∈ A 0
  swap
  · exact ⟨0, 0, fun x hx hx' => (h0 ⟨x, hx, hx'⟩).elim⟩
  obtain ⟨a, ha, ha'⟩ := h0
  by_cases h1 : ∀ x ∈ A 0, 2 ^ q * x ∈ A 0 → ∃ k : ℤ, |x + k - a| ≤ δ
  · exact ⟨a, a, fun x hx hx' => (h1 x hx hx').imp fun _ h => .inl h⟩
  push Not at h1
  obtain ⟨b₀, hb₀, hb₀', hb⟩ := h1
  have sh : ∀ {t : ℝ}, 2 ^ q * t ∈ A 0 → ∀ k : ℤ, 2 ^ q * (t + k) ∈ A 0 := fun {t} ht k => by
    have := H.per _ _ ht (2 ^ q * k)
    push_cast at this
    rwa [show (2 : ℝ) ^ q * (t + k) = 2 ^ q * t + 2 ^ q * k by ring]
  obtain ⟨n, n1, n2⟩ := exists_shift b₀ a
  have b1 := hb n
  have b2 := hb (n - 1)
  have hbA := H.per _ _ hb₀ n
  have hbA' := sh hb₀' n
  push_cast at b2
  rw [show b₀ + ((n : ℝ) - 1) - a = b₀ + n - 1 - a by ring] at b2
  generalize b₀ + (n : ℝ) = b at *
  rw [abs_of_nonneg (by linarith)] at b1
  rw [abs_of_nonpos (by linarith)] at b2
  refine ⟨a, b, fun x hx hx' => ?_⟩
  obtain ⟨k, k1, k2⟩ := exists_shift x a
  have hxA := H.per _ _ hx k
  have hxA' := sh hx' k
  rcases k1.eq_or_lt with e | k1
  · exact ⟨k, .inl (by rw [← e, sub_self, abs_zero]; exact hδ0.le)⟩
  rcases lt_trichotomy (x + k) b with h | h | h
  · rcases H.exists_short_gap hq ha hxA hbA ha' hxA' hbA' k1 h n2 with h' | h' | h'
    · exact ⟨k, .inl (by rw [abs_of_pos (by linarith)]; exact h')⟩
    · exact ⟨k, .inr (by rw [abs_of_neg (by linarith)]; linarith)⟩
    · linarith
  · exact ⟨k, .inr (by rw [h, sub_self, abs_zero]; exact hδ0.le)⟩
  · rcases H.exists_short_gap hq ha hbA hxA ha' hbA' hxA' (by linarith) h k2 with h' | h' | h'
    · linarith
    · exact ⟨k, .inr (by rw [abs_of_pos (by linarith)]; exact h')⟩
    · exact ⟨k - 1, .inl (by push_cast; rw [abs_of_neg (by linarith)]; linarith)⟩

end Cycle

end MLC.Doubling
