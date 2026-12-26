import Mlc.Foundations.FDynThreeOrbits

/-!
# If one ray at a cycle is fixed by the first return, all are

Combinatorics of finite sets of angles, continued from `FDynOneOrbit.lean`. The doubling maps the gaps between neighbours at `w` to the gaps at `f w`
(`GapPortrait.gap_image`), so the first return maps the right neighbour of an angle to the right neighbour of its image. **If one angle is fixed by `n`
doublings modulo `1`, its neighbour is fixed, and so are all angles at the cycle** (`RayPortrait.fixed_of_fixed`; Milnor, *Periodic orbits, external rays and
the Mandelbrot set*, <https://arxiv.org/abs/math/9905169>, Section 2).
-/

namespace MLC.Quadratic

variable {P : Type*} {f : P → P} {S : Set P} {A : P → Set ℝ} {n N : ℕ}

namespace GapPortrait

variable (h : GapPortrait f S A n N)
include h

/-- The image of a gap is a gap. -/
lemma gap_image {w : P} (hw : w ∈ S) {a b : ℝ} (hg : IsGap (A w) a b) (hb : b < a + 1) :
    ∃ m : ℤ, IsGap (A (f w)) (2 * a) (2 * b - m) ∧ 2 * b - m < 2 * a + 1 := by
  rcases lt_trichotomy (b - a) (1 / 2) with h1 | h1 | h1
  · exact ⟨0, by simpa using h.gap_double hw hg h1, by push_cast; linarith⟩
  · exact (h.anti w hw w hw a hg.1 (by rw [← h1, add_sub_cancel]; exact hg.2.1)).elim
  · exact ⟨1, by simpa using h.gap_long hw hg h1, by push_cast; linarith⟩

lemma gap_iterate {w : P} (hw : w ∈ S) {a b : ℝ} (hg : IsGap (A w) a b) (hb : b < a + 1) (k : ℕ) :
    ∃ m : ℤ, IsGap (A (f^[k] w)) (2 ^ k * a) (2 ^ k * b - m) ∧ 2 ^ k * b - m < 2 ^ k * a + 1 := by
  induction k with
  | zero => exact ⟨0, by simpa using hg, by simpa using hb⟩
  | succ k ih =>
    obtain ⟨m, h1, h2⟩ := ih
    obtain ⟨l, h3, h4⟩ := h.gap_image (h.iterate_mem hw k) h1 h2
    refine ⟨2 * m + l, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', show (2 : ℝ) ^ (k + 1) * a = 2 * (2 ^ k * a) by ring,
        show (2 : ℝ) ^ (k + 1) * b - ((2 * m + l : ℤ) : ℝ) = 2 * (2 ^ k * b - m) - l by push_cast; ring]
      exact h3
    · push_cast; rw [pow_succ]; linarith

/-- The right neighbour of a fixed angle is fixed. -/
lemma next_fixed {w : P} (hw : w ∈ S) {a b : ℝ} (hg : IsGap (A w) a b) (hb : b < a + 1) (ha : ∃ j : ℤ, (2 : ℝ) ^ n * a = a + j) :
    ∃ j : ℤ, (2 : ℝ) ^ n * b = b + j := by
  obtain ⟨j, hj⟩ := ha
  obtain ⟨m, h1, -⟩ := h.gap_iterate hw hg hb n
  rw [h.iter w hw, hj] at h1
  exact ⟨j + m, by push_cast; linarith [h1.unique (h.gap_add_int hg j)]⟩

/-- All angles at the point are fixed. -/
lemma fixed_at {w : P} (hw : w ∈ S) {s : ℝ} (hs : s ∈ A w) (l : ℕ) : ∀ t ∈ A w, (∃ j : ℤ, (2 : ℝ) ^ n * t = t + j) → t ≤ s →
    ((2 : ℝ) ^ N - 1) * (s - t) ≤ l → ∃ j : ℤ, (2 : ℝ) ^ n * s = s + j := by
  have hN := h.one_lt_pow
  induction l with
  | zero =>
    intro t _ hj hts hl
    have : s = t := by push_cast at hl; nlinarith
    rwa [this]
  | succ l ih =>
    intro t ht hj hts hl
    rcases hts.eq_or_lt with rfl | hts
    · exact hj
    obtain ⟨b, hg, hb⟩ := h.exists_gap hw ht
    obtain ⟨i, hi⟩ := h.exists_nat ht hg.2.1 hg.2.2.1
    have h1 : (0 : ℝ) < i := by rw [← hi]; exact mul_pos (by linarith) (by linarith [hg.2.2.1])
    have h2 : (1 : ℝ) ≤ i := by exact_mod_cast (by exact_mod_cast h1 : 0 < i)
    refine ih b hg.2.1 (h.next_fixed hw hg hb hj) (hg.2.2.2 s hs hts) ?_
    push_cast at hl
    linarith [show ((2 : ℝ) ^ N - 1) * (s - b) = (2 ^ N - 1) * (s - t) - (2 ^ N - 1) * (b - t) by ring]

end GapPortrait

/-- **If one ray at the cycle is fixed by `n` doublings, all are.** -/
theorem RayPortrait.fixed_of_fixed (h : RayPortrait f S A n N) {w w' : P} (hw : w ∈ S) (hw' : w' ∈ S) {t s : ℝ} (ht : t ∈ A w) (hs : s ∈ A w')
    (hj : ∃ j : ℤ, (2 : ℝ) ^ n * t = t + j) : ∃ j : ℤ, (2 : ℝ) ^ n * s = s + j := by
  obtain ⟨i, rfl⟩ := h.reach w hw w' hw'
  have h1 := h.pow_mem hw ht i
  have h2 : ∃ j : ℤ, (2 : ℝ) ^ n * (2 ^ i * t) = 2 ^ i * t + j := by
    obtain ⟨j, hj⟩ := hj
    exact ⟨2 ^ i * j, by push_cast; linear_combination (2 : ℝ) ^ i * hj⟩
  by_cases hne : ∃ m : ℤ, s = 2 ^ i * t + m
  · obtain ⟨m, rfl⟩ := hne
    obtain ⟨j, hj⟩ := h2
    exact ⟨j + 2 ^ n * m - m, by push_cast; linear_combination hj⟩
  push Not at hne
  have g := h.gapPortrait hw' h1 hs hne
  -- a translate of the fixed angle on the left of `s`
  set k := ⌊s - 2 ^ i * t⌋ with hk
  have h3 := Int.floor_le (s - 2 ^ i * t)
  obtain ⟨l, hl⟩ := exists_nat_ge (((2 : ℝ) ^ N - 1) * (s - (2 ^ i * t + k)))
  refine g.fixed_at hw' hs l _ (h.add_int _ _ h1 k) ?_ (by linarith) hl
  obtain ⟨j, hj⟩ := h2
  exact ⟨j + 2 ^ n * k - k, by push_cast; linear_combination hj⟩

end MLC.Quadratic
