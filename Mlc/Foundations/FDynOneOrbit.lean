import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The rays at a cycle that rotates are one orbit of the doubling

Combinatorics of finite sets of angles (Milnor, *Periodic orbits, external rays and the Mandelbrot set*, <https://arxiv.org/abs/math/9905169>, Lemma 2.7;
the proof here is another one). `A w` is the set of the real angles `t` of the rays at the point `w` of a cycle `S` of `f`, with `A w + 1 = A w`. In
`RayPortrait` it is assumed that doubling maps `A w` onto `A (f w)` modulo `1`, that all angles are fixed by `N` doublings, and that sets at different
points are not linked, also after a half turn (`-w` is the landing point of `A w + 1/2`). In `Portrait` no angle is fixed by `n` doublings, where `f^n = id`
on `S`; in `GapPortrait` there are at least two angles at each point.

**`Portrait.one_orbit`: then all the angles are one orbit of the doubling modulo `1`.**

Proof. A gap `(a, b)` of `A w` shorter than `1/2` is mapped to the gap `(2a, 2b)` of `A (f w)`, a longer one to `(2a, 2b - 1)`. So the shortest gap in
an orbit of gaps is the image of a gap longer than `1/2` (`GapPortrait.exists_shortest`). Take two orbits of angles, and the shortest gaps `S₁`, `S₂` that
start at them. If they are at one point, they are the images of one gap, as only one gap is longer than `1/2`. If not, one of them, say `S₂`, contains the
angles at the point of `S₁` (`RayPortrait.length_lt`). The second orbit has two angles there, so a gap that starts at one of them is shorter than `S₂`.
-/

namespace MLC.Quadratic

variable {P : Type*} {f : P → P} {S : Set P} {A : P → Set ℝ} {n N : ℕ}

/-- The angles of the rays at a cycle, as sets of real numbers. The rays may be fixed by `n` doublings. -/
structure RayPortrait (f : P → P) (S : Set P) (A : P → Set ℝ) (n N : ℕ) : Prop where
  pos : 1 ≤ N
  dvd : n ∣ N
  maps : ∀ w ∈ S, f w ∈ S
  inj : ∀ w ∈ S, ∀ w' ∈ S, f w = f w' → w = w'
  reach : ∀ w ∈ S, ∀ w' ∈ S, ∃ i : ℕ, f^[i] w = w'
  iter : ∀ w ∈ S, f^[n] w = w
  add_int : ∀ w, ∀ t ∈ A w, ∀ m : ℤ, t + m ∈ A w
  double : ∀ w ∈ S, ∀ t ∈ A w, 2 * t ∈ A (f w)
  surj : ∀ w ∈ S, ∀ y ∈ A (f w), ∃ x ∈ A w, ∃ m : ℤ, y = 2 * x + m
  period : ∀ w, ∀ t ∈ A w, ∃ j : ℤ, (2 : ℝ) ^ N * t = t + j
  disj : ∀ w ∈ S, ∀ w' ∈ S, w ≠ w' → ∀ t ∈ A w, t ∉ A w'
  anti : ∀ w ∈ S, ∀ w' ∈ S, ∀ t ∈ A w, t + 1 / 2 ∉ A w'
  unlinked : ∀ w ∈ S, ∀ w' ∈ S, w ≠ w' → ∀ t₁ ∈ A w, ∀ t₂ ∈ A w, t₂ < t₁ + 1 → ∀ s ∈ A w', t₁ < s → s < t₂ →
    ∀ s' ∈ A w', ∃ k : ℤ, t₁ < s' + k ∧ s' + k < t₂
  unlinked_half : ∀ w ∈ S, ∀ w' ∈ S, ∀ t₁ ∈ A w, ∀ t₂ ∈ A w, t₂ < t₁ + 1 → ∀ s ∈ A w', t₁ < s + 1 / 2 → s + 1 / 2 < t₂ →
    ∀ s' ∈ A w', ∃ k : ℤ, t₁ < s' + 1 / 2 + k ∧ s' + 1 / 2 + k < t₂

/-- A portrait with at least two rays at each point. -/
structure GapPortrait (f : P → P) (S : Set P) (A : P → Set ℝ) (n N : ℕ) : Prop extends RayPortrait f S A n N where
  two : ∀ w ∈ S, ∀ t ∈ A w, ∃ s ∈ A w, t < s ∧ s < t + 1

/-- A portrait that rotates: no ray is fixed by `n` doublings. -/
structure Portrait (f : P → P) (S : Set P) (A : P → Set ℝ) (n N : ℕ) : Prop extends RayPortrait f S A n N where
  rotates : ∀ w ∈ S, ∀ t ∈ A w, ∀ j : ℤ, (2 : ℝ) ^ n * t ≠ t + j

/-- `(a, b)` is a gap of `B`. -/
def IsGap (B : Set ℝ) (a b : ℝ) : Prop := a ∈ B ∧ b ∈ B ∧ a < b ∧ ∀ t ∈ B, a < t → b ≤ t

lemma IsGap.unique {B : Set ℝ} {a b b' : ℝ} (h : IsGap B a b) (h' : IsGap B a b') : b = b' :=
  le_antisymm (h.2.2.2 _ h'.2.1 h'.2.2.1) (h'.2.2.2 _ h.2.1 h.2.2.1)

namespace RayPortrait

variable (h : RayPortrait f S A n N)
include h

lemma iterate_mem {w : P} (hw : w ∈ S) (k : ℕ) : f^[k] w ∈ S := by
  induction k with
  | zero => exact hw
  | succ k ih => rw [Function.iterate_succ_apply']; exact h.maps _ ih

lemma pow_mem {w : P} (hw : w ∈ S) {t : ℝ} (ht : t ∈ A w) (k : ℕ) : (2 : ℝ) ^ k * t ∈ A (f^[k] w) := by
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]; exact h.double _ (h.iterate_mem hw k) _ ih

lemma iter_N {w : P} (hw : w ∈ S) : f^[N] w = w := by
  obtain ⟨k, hk⟩ := h.dvd
  rw [hk, Function.iterate_mul]; exact Function.iterate_fixed (h.iter w hw) k

lemma sub_int {w : P} {t : ℝ} (ht : t ∈ A w) (m : ℤ) : t - m ∈ A w := by
  have := h.add_int w t ht (-m); rwa [Int.cast_neg, ← sub_eq_add_neg] at this

lemma gap_add_int {w : P} {a b : ℝ} (hg : IsGap (A w) a b) (m : ℤ) : IsGap (A w) (a + m) (b + m) :=
  ⟨h.add_int w _ hg.1 m, h.add_int w _ hg.2.1 m, by linarith [hg.2.2.1], fun t ht h1 => by
    linarith [hg.2.2.2 _ (h.sub_int ht m) (by linarith)]⟩

lemma one_lt_pow : (1 : ℝ) < 2 ^ N := one_lt_pow₀ (by norm_num) (by have := h.pos; omega)

/-- The differences of the angles are multiples of `1 / (2^N - 1)`. -/
lemma exists_nat {w : P} {a b : ℝ} (ha : a ∈ A w) (hb : b ∈ A w) (hab : a < b) : ∃ l : ℕ, ((2 : ℝ) ^ N - 1) * (b - a) = l := by
  obtain ⟨i, hi⟩ := h.period w a ha
  obtain ⟨j, hj⟩ := h.period w b hb
  have h1 : ((2 : ℝ) ^ N - 1) * (b - a) = ((j - i : ℤ) : ℝ) := by push_cast; linarith
  have h2 : (0 : ℝ) < ((j - i : ℤ) : ℝ) := by rw [← h1]; exact mul_pos (by linarith [h.one_lt_pow]) (by linarith)
  have h3 : 0 < j - i := by exact_mod_cast h2
  refine ⟨(j - i).toNat, ?_⟩
  rw [h1]
  exact_mod_cast (Int.toNat_of_nonneg h3.le).symm

/-- A short gap is doubled. -/
lemma gap_double {w : P} (hw : w ∈ S) {a b : ℝ} (hg : IsGap (A w) a b) (hb : b - a < 1 / 2) : IsGap (A (f w)) (2 * a) (2 * b) := by
  refine ⟨h.double w hw _ hg.1, h.double w hw _ hg.2.1, by linarith [hg.2.2.1], fun y hy h1 => ?_⟩
  by_contra h2
  push Not at h2
  obtain ⟨x, hx, m, rfl⟩ := h.surj w hw y hy
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩ <;> push_cast at h1 h2
  · linarith [hg.2.2.2 _ (h.add_int w x hx k) (by linarith)]
  · obtain ⟨j, h3, h4⟩ := h.unlinked_half w hw w hw a hg.1 b hg.2.1 (by linarith) (x + k) (h.add_int w x hx k) (by linarith) (by linarith) a hg.1
    have h5 : (-1 : ℝ) < j := by linarith
    have h6 : (j : ℝ) < 0 := by linarith
    have h5' : -1 < j := by exact_mod_cast h5
    have h6' : j < 0 := by exact_mod_cast h6
    omega

/-- The image of a long gap. -/
lemma gap_long {w : P} (hw : w ∈ S) {a b : ℝ} (hg : IsGap (A w) a b) (hb : 1 / 2 < b - a) : IsGap (A (f w)) (2 * a) (2 * b - 1) := by
  refine ⟨h.double w hw _ hg.1, by simpa using h.sub_int (h.double w hw _ hg.2.1) 1, by linarith, fun y hy h1 => ?_⟩
  by_contra h2
  push Not at h2
  obtain ⟨x, hx, m, rfl⟩ := h.surj w hw y hy
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩ <;> push_cast at h1 h2
  · linarith [hg.2.2.2 _ (h.add_int w x hx k) (by linarith)]
  · have := hg.2.2.2 _ (h.add_int w x hx (k + 1)) (by push_cast; linarith)
    push_cast at this; linarith

/-- Let `(a, b)`, `(a', b')` be the long gaps at `v ≠ v'`. If the image of the first one does not contain the image of an angle at `v'`, the angles at `v'`
are in a shorter arc than those at `v`. -/
lemma length_lt {v v' : P} (hv : v ∈ S) (hv' : v' ∈ S) (hne : v ≠ v') {a b a' b' : ℝ} (hg : IsGap (A v) a b) (hg' : IsGap (A v') a' b')
    (h1 : 1 / 2 < b - a) (h1' : 1 / 2 < b' - a') (h2 : b < a + 1) (h2' : b' < a' + 1) {t : ℝ} (ht : t ∈ A v')
    (hno : ∀ m : ℤ, 2 * a < 2 * t + m → ¬ 2 * t + m < 2 * b - 1) : a' + 1 - b' < a + 1 - b := by
  have ha1 : a + 1 ∈ A v := by simpa using h.add_int v a hg.1 1
  have ha1' : a' + 1 ∈ A v' := by simpa using h.add_int v' a' hg'.1 1
  -- both ends are in the arc
  have key : ∀ u : ℝ, (∀ s' ∈ A v', ∃ k : ℤ, b < s' + u + k ∧ s' + u + k < a + 1) → a' + 1 - b' < a + 1 - b := fun u hu => by
    obtain ⟨k, h3, h4⟩ := hu _ hg'.2.1
    obtain ⟨k', h5, h6⟩ := hu _ ha1'
    have h7 : (-1 : ℝ) < ((k' - k : ℤ) : ℝ) := by push_cast; linarith
    have h8 : ((k' - k : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h7' : -1 < k' - k := by exact_mod_cast h7
    have h8' : k' - k < 1 := by exact_mod_cast h8
    obtain rfl : k' = k := by omega
    linarith
  -- the lift of `t` in `(a, a + 1)`
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, a < t + m ∧ t + m < a + 1 := by
    refine ⟨-⌊t - a⌋, ?_, by push_cast; linarith [Int.lt_floor_add_one (t - a)]⟩
    refine lt_of_le_of_ne (by push_cast; linarith [Int.floor_le (t - a)]) fun e => ?_
    exact h.disj v hv v' hv' hne a hg.1 (e ▸ h.add_int v' t ht _)
  have htm := h.add_int v' t ht m
  have n1 : t + m ≠ b := fun e => h.disj v hv v' hv' hne b hg.2.1 (e ▸ htm)
  have n2 : t + m + 1 / 2 ≠ b := fun e => h.anti v' hv' v hv _ htm (e ▸ hg.2.1)
  have n3 : t + m + 1 / 2 ≠ a + 1 := fun e => h.anti v' hv' v hv _ htm (e ▸ ha1)
  have c1 := hno (2 * m) (by push_cast; linarith)
  have c2 := hno (2 * m - 1)
  push_cast at c1 c2
  have c1' : b < t + m + 1 / 2 := lt_of_le_of_ne (by linarith) n2.symm
  rcases lt_or_gt_of_ne n1 with h5 | h5
  · have h6 : t + m + 1 / 2 < a + 1 := lt_of_le_of_ne (by by_contra h7; exact c2 (by linarith) (by linarith)) n3
    exact key (1 / 2) (h.unlinked_half v hv v' hv' b hg.2.1 (a + 1) ha1 (by linarith [hg.2.2.1]) _ htm c1' h6)
  · exact key 0 fun s' hs' => by simpa using h.unlinked v hv v' hv' hne b hg.2.1 (a + 1) ha1 (by linarith [hg.2.2.1]) _ htm h5 hm2 s' hs'

/-- Two gaps longer than `1/2` at one point start at the same angle modulo `1`. -/
lemma long_unique {w : P} {a b a' b' : ℝ} (hg : IsGap (A w) a b) (hg' : IsGap (A w) a' b') (h1 : 1 / 2 < b - a) (h1' : 1 / 2 < b' - a') :
    ∃ m : ℤ, a' = a + m := by
  by_contra hno
  push Not at hno
  have hf := Int.floor_le (a' - a)
  have hf' := Int.lt_floor_add_one (a' - a)
  have h3 : a < a' - ⌊a' - a⌋ := lt_of_le_of_ne (by linarith) fun e => hno ⌊a' - a⌋ (by linarith)
  have h4 := hg.2.2.2 _ (h.sub_int hg'.1 _) h3
  have h5 := hg'.2.2.2 _ (h.add_int _ _ hg.1 (⌊a' - a⌋ + 1)) (by push_cast; linarith)
  push_cast at h5
  linarith

/-- `N i` doublings fix an angle modulo `1`. -/
lemma period_mul {w : P} {t : ℝ} (ht : t ∈ A w) (i : ℕ) : ∃ j : ℤ, (2 : ℝ) ^ (N * i) * t = t + j := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨l, hl⟩ := h.period _ _ ht
    refine ⟨l + 2 ^ N * j, ?_⟩
    rw [Nat.mul_succ, pow_add]
    push_cast
    linear_combination (2 : ℝ) ^ N * hj + hl

/-- If the orbits of `θ` and `φ` meet, `φ` is in the orbit of `θ`. -/
lemma orbit_of_meet {w' : P} {θ φ : ℝ} (hφ : φ ∈ A w') {k l : ℕ} {m : ℤ} (hm : (2 : ℝ) ^ l * φ = 2 ^ k * θ + m) :
    ∃ (j : ℕ) (m : ℤ), φ = 2 ^ j * θ + m := by
  obtain ⟨j, hj⟩ := h.period_mul hφ l
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := h.pos; omega⟩
  refine ⟨M * l + k, 2 ^ (M * l) * m - j, ?_⟩
  rw [show (M + 1) * l = M * l + l by ring, pow_add, mul_assoc, hm] at hj
  rw [pow_add]; push_cast; linarith

end RayPortrait

namespace GapPortrait

variable (h : GapPortrait f S A n N)
include h

/-- Every angle is the left end of a gap. -/
lemma exists_gap {w : P} (hw : w ∈ S) {t : ℝ} (ht : t ∈ A w) : ∃ b, IsGap (A w) t b ∧ b < t + 1 := by
  classical
  obtain ⟨s, hs, h1, h2⟩ := h.two w hw t ht
  have hex : ∃ l : ℕ, ∃ b ∈ A w, t < b ∧ ((2 : ℝ) ^ N - 1) * (b - t) = l := by
    obtain ⟨l, hl⟩ := h.exists_nat ht hs h1
    exact ⟨l, s, hs, h1, hl⟩
  obtain ⟨b, hb, h3, h4⟩ := Nat.find_spec hex
  have hmin : ∀ x ∈ A w, t < x → b ≤ x := fun x hx h5 => by
    obtain ⟨l, hl⟩ := h.exists_nat ht hx h5
    have h6 : ((Nat.find hex : ℕ) : ℝ) ≤ l := by exact_mod_cast Nat.find_min' hex ⟨x, hx, h5, hl⟩
    rw [← h4, ← hl] at h6
    have := le_of_mul_le_mul_left h6 (by linarith [h.one_lt_pow])
    linarith
  exact ⟨b, ⟨ht, hb, h3, hmin⟩, (hmin s hs h1).trans_lt h2⟩

/-- **The shortest gap that starts in the orbit of `θ` is the image of a gap longer than `1/2`.** -/
lemma exists_shortest {w : P} (hw : w ∈ S) {θ : ℝ} (hθ : θ ∈ A w) : ∃ (k : ℕ) (b : ℝ), IsGap (A (f^[k] w)) (2 ^ k * θ) b ∧
    1 / 2 < b - 2 ^ k * θ ∧ b < 2 ^ k * θ + 1 ∧
    ∀ (i : ℕ) (m : ℤ) (y : ℝ), IsGap (A (f^[i] w)) (2 ^ i * θ + m) y → 2 * (b - 2 ^ k * θ) - 1 ≤ y - (2 ^ i * θ + m) := by
  classical
  have hex : ∃ l : ℕ, ∃ (i : ℕ) (y : ℝ), IsGap (A (f^[i] w)) (2 ^ i * θ) y ∧ ((2 : ℝ) ^ N - 1) * (y - 2 ^ i * θ) = l := by
    obtain ⟨b, hb, -⟩ := h.exists_gap hw hθ
    obtain ⟨l, hl⟩ := h.exists_nat hb.1 hb.2.1 hb.2.2.1
    exact ⟨l, 0, b, by simpa using hb, by simpa using hl⟩
  obtain ⟨i, y, hy, hl⟩ := Nat.find_spec hex
  have hN := h.one_lt_pow
  have hmin : ∀ (i' : ℕ) (y' : ℝ), IsGap (A (f^[i'] w)) (2 ^ i' * θ) y' → y - 2 ^ i * θ ≤ y' - 2 ^ i' * θ := fun i' y' hy' => by
    obtain ⟨l, hl'⟩ := h.exists_nat hy'.1 hy'.2.1 hy'.2.2.1
    have h6 : ((Nat.find hex : ℕ) : ℝ) ≤ l := by exact_mod_cast Nat.find_min' hex ⟨i', y', hy', hl'⟩
    rw [← hl, ← hl'] at h6
    exact le_of_mul_le_mul_left h6 (by linarith)
  -- the gap before it
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := h.pos; omega⟩
  obtain ⟨j, hj⟩ := h.period _ _ hy.1
  have hkS := h.iterate_mem hw (i + M)
  obtain ⟨b, hb, hb1⟩ := h.exists_gap hkS (h.pow_mem hw hθ (i + M))
  have hpt : f (f^[i + M] w) = f^[i] w := by
    rw [← Function.iterate_succ_apply' f, show (i + M).succ = M + 1 + i by omega, Function.iterate_add_apply, h.iter_N (h.iterate_mem hw i)]
  have e2 : 2 * ((2 : ℝ) ^ (i + M) * θ) = 2 ^ i * θ + j := by rw [← hj]; ring
  have hy' := h.gap_add_int hy j
  have hlong : 1 / 2 < b - 2 ^ (i + M) * θ := by
    by_contra h3
    push Not at h3
    rcases h3.lt_or_eq with h3 | h3
    · have h4 := h.gap_double hkS hb h3
      rw [hpt, e2] at h4
      have h5 := h4.unique hy'
      have h6 := hmin _ _ hb
      linarith [hb.2.2.1]
    · refine h.anti _ hkS _ hkS _ hb.1 ?_
      rw [← h3, add_sub_cancel]; exact hb.2.1
  have h4 := h.gap_long hkS hb hlong
  rw [hpt, e2] at h4
  have h5 := h4.unique hy'
  refine ⟨i + M, b, hb, hlong, hb1, fun i' m y' hy2 => ?_⟩
  have h6 := h.gap_add_int hy2 (-m)
  rw [Int.cast_neg, add_neg_cancel_right] at h6
  linarith [hmin i' _ h6]

end GapPortrait

namespace Portrait

variable (h : Portrait f S A n N)
include h

/-- A second angle at the same point. -/
lemma exists_between {w : P} (hw : w ∈ S) {t : ℝ} (ht : t ∈ A w) : ∃ s ∈ A w, t < s ∧ s < t + 1 := by
  have h1 := h.pow_mem hw ht n
  rw [h.iter w hw] at h1
  refine ⟨_, h.sub_int h1 ⌊(2 : ℝ) ^ n * t - t⌋, ?_, by linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * t - t)]⟩
  refine lt_of_le_of_ne (by linarith [Int.floor_le ((2 : ℝ) ^ n * t - t)]) fun e => h.rotates w hw t ht ⌊(2 : ℝ) ^ n * t - t⌋ (by linarith)

lemma gap : GapPortrait f S A n N := ⟨h.toRayPortrait, fun _ hw _ ht => h.exists_between hw ht⟩

/-- The shortest gap `(2a, 2b - 1)` of the orbit of `φ` does not contain an angle at another point. -/
lemma not_inside {v v' w : P} (hv : v ∈ S) (hv' : v' ∈ S) (hne : v ≠ v') (hw : w ∈ S) {φ : ℝ} (hφ : φ ∈ A w) {a b : ℝ} (hg : IsGap (A v') a b)
    (h1 : 1 / 2 < b - a) (h2 : b < a + 1)
    (hmin : ∀ (i : ℕ) (m : ℤ) (y : ℝ), IsGap (A (f^[i] w)) (2 ^ i * φ + m) y → 2 * (b - a) - 1 ≤ y - (2 ^ i * φ + m))
    {t : ℝ} (ht : t ∈ A v) (m : ℤ) (h3 : 2 * a < 2 * t + m) (h4 : 2 * t + m < 2 * b - 1) : False := by
  have hS := h.maps v hv
  have hg2 := h.gap_long hv' hg h1
  have hall := h.unlinked _ (h.maps v' hv') _ hS (fun e => hne (h.inj v' hv' v hv e).symm) _ hg2.1 _ hg2.2.1 (by linarith) _
    (h.add_int _ _ (h.double v hv t ht) m) h3 h4
  -- two angles of the orbit at `f v`
  obtain ⟨r, hr⟩ := h.reach w hw _ hS
  have p0 := h.pow_mem hw hφ r
  have p1 := h.pow_mem hw hφ (r + n)
  have hrn : f^[r + n] w = f v := by rw [Function.iterate_add_apply, h.iter w hw, hr]
  rw [hr] at p0
  rw [hrn] at p1
  obtain ⟨k, a1, a2⟩ := hall _ p0
  obtain ⟨k', b1, b2⟩ := hall _ p1
  -- a gap that starts at the left one
  have key : ∀ (i : ℕ) (j : ℤ) (y : ℝ), f^[i] w = f v → 2 * a < 2 ^ i * φ + j → 2 ^ i * φ + j < y → y < 2 * b - 1 → 2 ^ i * φ ∈ A (f v) → y ∈ A (f v) →
      False := fun i j y hi g1 g2 g3 g4 g5 => by
    obtain ⟨x, hx, -⟩ := h.gap.exists_gap hS (h.add_int _ _ g4 j)
    have g6 := hx.2.2.2 y g5 g2
    rw [← hi] at hx
    linarith [hmin i j x hx]
  rcases lt_trichotomy ((2 : ℝ) ^ r * φ + k) (2 ^ (r + n) * φ + k') with g | g | g
  · exact key r k _ hr a1 g b2 p0 (h.add_int _ _ p1 k')
  · refine h.rotates _ hS _ p0 (k - k') ?_
    rw [pow_add] at g; push_cast; linarith
  · exact key (r + n) k' _ hrn b1 g a2 p1 (h.add_int _ _ p0 k)

/-- **All the angles are one orbit of the doubling.** -/
theorem one_orbit {w w' : P} (hw : w ∈ S) (hw' : w' ∈ S) {θ φ : ℝ} (hθ : θ ∈ A w) (hφ : φ ∈ A w') : ∃ (j : ℕ) (m : ℤ), φ = 2 ^ j * θ + m := by
  obtain ⟨k, b, hg, h1, h2, hmin⟩ := h.gap.exists_shortest hw hθ
  obtain ⟨l, b', hg', h1', h2', hmin'⟩ := h.gap.exists_shortest hw' hφ
  have hv := h.iterate_mem hw k
  have hv' := h.iterate_mem hw' l
  by_cases hne : f^[k] w = f^[l] w'
  · -- one gap is longer than `1/2`
    rw [← hne] at hg'
    obtain ⟨m, hm⟩ := h.long_unique hg hg' h1 h1'
    exact h.orbit_of_meet hφ hm
  · exfalso
    obtain ⟨t, ht, hno⟩ : ∃ t ∈ A (f^[l] w'), ∀ m : ℤ, 2 * (2 ^ k * θ) < 2 * t + m → ¬ 2 * t + m < 2 * b - 1 :=
      ⟨_, hg'.1, fun m g1 g2 => h.not_inside hv' hv (Ne.symm hne) hw hθ hg h1 h2 hmin hg'.1 m g1 g2⟩
    have e1 := h.length_lt hv hv' hne hg hg' h1 h1' h2 h2' ht hno
    have e2 := h.length_lt hv' hv (Ne.symm hne) hg' hg h1' h1 h2' h2 hg.1 fun m g1 g2 =>
      h.not_inside hv hv' hne hw' hφ hg' h1' h2' hmin' hg.1 m g1 g2
    linarith

end Portrait

end MLC.Quadratic
