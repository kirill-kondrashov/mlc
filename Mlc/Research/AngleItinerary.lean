import Mathlib

/-!
# Itineraries of angles with respect to a diameter

Let `θ` be an angle that is not periodic under doubling. The diameter `θ/2`, `θ/2 + 1/2` cuts the circle into two halves; the **bit** of an
angle `x` is its half, and the itinerary of `x` is the sequence of the bits of `2^n x`. This file has only real numbers, no dynamics in `ℂ`.

* `gb θ b`, `G θ w`: the inverse branches of doubling as strictly increasing maps `ℝ → ℝ` that commute with `x ↦ x + 1`.
* `step_spec`: one step along the itinerary of `x`; a point `a` of the other half is replaced by `θ`.
* **`exists_periodic_of_loop`**: if a branch maps an interval into itself, the closed interval contains a periodic angle with the periodic
  itinerary of the branch.
* `period_of_same`: an eventually periodic angle with the itinerary of a periodic angle `x` has the period of `x`.
-/

open Filter Topology Set

namespace MLC.Quadratic.Itin

noncomputable section

variable {θ : ℝ}

/-- The half of `x`: the parity of `⌊2x - θ⌋`. -/
def bit (θ x : ℝ) : ℤ := ⌊2 * x - θ⌋ % 2

/-- The inverse branch of doubling with values in the half `b`. -/
def gb (θ : ℝ) (b : ℤ) (T : ℝ) : ℝ := (T + ⌊T - θ⌋ + b) / 2

/-- The inverse branch of a word. -/
def G (θ : ℝ) : List ℤ → ℝ → ℝ
  | [], T => T
  | b :: w, T => gb θ b (G θ w T)

/-- The itinerary of `x` starts with the word. -/
def Starts (θ : ℝ) : List ℤ → ℝ → Prop
  | [], _ => True
  | b :: w, x => bit θ x = b % 2 ∧ Starts θ w (2 * x)

/-- Equal itineraries. -/
def Same (θ x y : ℝ) : Prop := ∀ n : ℕ, bit θ (2 ^ n * x) = bit θ (2 ^ n * y)

/-- The orbit of `x` does not meet `θ` after the time `0`. -/
def Off (θ x : ℝ) : Prop := ∀ (n : ℕ) (k : ℤ), 2 ^ (n + 1) * x ≠ θ + k

/-- Equal modulo `1`. -/
def Cong (x y : ℝ) : Prop := ∃ k : ℤ, x = y + k

/-- The power of a word. -/
def pw (w : List ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => w ++ pw w n

/-! ## Congruence -/

lemma Cong.refl (x : ℝ) : Cong x x := ⟨0, by simp⟩

lemma Cong.symm {x y : ℝ} (h : Cong x y) : Cong y x := by
  obtain ⟨k, rfl⟩ := h; exact ⟨-k, by push_cast; ring⟩

lemma Cong.trans {x y z : ℝ} (h : Cong x y) (h' : Cong y z) : Cong x z := by
  obtain ⟨k, rfl⟩ := h; obtain ⟨l, rfl⟩ := h'; exact ⟨l + k, by push_cast; ring⟩

lemma Cong.mul_pow {x y : ℝ} (h : Cong x y) (n : ℕ) : Cong (2 ^ n * x) (2 ^ n * y) := by
  obtain ⟨k, rfl⟩ := h; exact ⟨2 ^ n * k, by push_cast; ring⟩

lemma Cong.two_mul {x y : ℝ} (h : Cong x y) : Cong (2 * x) (2 * y) := by simpa using h.mul_pow 1

lemma cong_add_int (x : ℝ) (k : ℤ) : Cong (x + k) x := ⟨k, rfl⟩

/-- Two congruent numbers in an open interval of length `1` are equal. -/
lemma Cong.eq_of_mem {x y a : ℝ} (h : Cong x y) (hx : x ∈ Ioo a (a + 1)) (hy : y ∈ Ioo a (a + 1)) : x = y := by
  obtain ⟨k, rfl⟩ := h
  have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hx.2, hy.1]
  have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hx.1, hy.2]
  have h1 := Int.cast_lt.1 h1
  have h2 := Int.cast_lt.1 h2
  have : k = 0 := by omega
  simp [this]

lemma Cong.per_pow {x : ℝ} {q : ℕ} (h : Cong (2 ^ q * x) x) (n : ℕ) : Cong (2 ^ (q * n) * x) x := by
  induction n with
  | zero => simpa using Cong.refl x
  | succ n ih =>
    have := (ih.mul_pow q).trans h
    rwa [← mul_assoc, ← pow_add, show q + q * n = q * (n + 1) by ring] at this

/-! ## Bits -/

lemma bit_mod (θ x : ℝ) : bit θ x % 2 = bit θ x := by unfold bit; omega

lemma floor_two_mul_add (θ x : ℝ) (m : ℤ) : ⌊2 * (x + m) - θ⌋ = ⌊2 * x - θ⌋ + 2 * m := by
  rw [show 2 * (x + m) - θ = 2 * x - θ + ((2 * m : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast]

lemma Cong.bit {x y : ℝ} (h : Cong x y) : bit θ x = bit θ y := by
  obtain ⟨k, rfl⟩ := h
  unfold Itin.bit; rw [floor_two_mul_add]; omega

lemma Cong.starts {x y : ℝ} (h : Cong x y) {w : List ℤ} (hw : Starts θ w x) : Starts θ w y := by
  induction w generalizing x y with
  | nil => trivial
  | cons b w ih => exact ⟨by rw [← h.bit]; exact hw.1, ih h.two_mul hw.2⟩

lemma Cong.same {x y : ℝ} (h : Cong x y) : Same θ x y := fun n => (h.mul_pow n).bit

lemma Same.refl (x : ℝ) : Same θ x x := fun _ => rfl

lemma Same.symm {x y : ℝ} (h : Same θ x y) : Same θ y x := fun n => (h n).symm

lemma Same.trans {x y z : ℝ} (h : Same θ x y) (h' : Same θ y z) : Same θ x z := fun n => (h n).trans (h' n)

lemma Same.mul_pow {x y : ℝ} (h : Same θ x y) (k : ℕ) : Same θ (2 ^ k * x) (2 ^ k * y) := fun n => by
  rw [← mul_assoc, ← mul_assoc, ← pow_add]; exact h _

lemma Same.two_mul {x y : ℝ} (h : Same θ x y) : Same θ (2 * x) (2 * y) := by simpa using h.mul_pow 1

lemma same_of_bit {x y : ℝ} (h0 : bit θ x = bit θ y) (h : Same θ (2 * x) (2 * y)) : Same θ x y := by
  intro n
  cases n with
  | zero => simpa using h0
  | succ n => rw [pow_succ, mul_assoc, mul_assoc]; exact h n

lemma Same.starts {x y : ℝ} (h : Same θ x y) {w : List ℤ} (hw : Starts θ w x) : Starts θ w y := by
  induction w generalizing x y with
  | nil => trivial
  | cons b w ih => exact ⟨by have := h 0; simp only [pow_zero, one_mul] at this; rw [← this]; exact hw.1, ih h.two_mul hw.2⟩

lemma starts_append {w w' : List ℤ} {x : ℝ} : Starts θ (w ++ w') x ↔ Starts θ w x ∧ Starts θ w' (2 ^ w.length * x) := by
  induction w generalizing x with
  | nil => simp [Starts]
  | cons b w ih =>
    simp only [List.cons_append, Starts, ih, List.length_cons, pow_succ, mul_assoc, and_assoc]

lemma starts_bits {w : List ℤ} {x y : ℝ} (hx : Starts θ w x) (hy : Starts θ w y) {n : ℕ} (hn : n < w.length) :
    bit θ (2 ^ n * x) = bit θ (2 ^ n * y) := by
  induction w generalizing x y n with
  | nil => simp at hn
  | cons b w ih =>
    cases n with
    | zero => simpa using hx.1.trans hy.1.symm
    | succ n =>
      rw [pow_succ, mul_assoc, mul_assoc]
      exact ih hx.2 hy.2 (by simpa using hn)

lemma same_of_starts {w : List ℤ} {x y : ℝ} (hx : Starts θ w x) (hy : Starts θ w y)
    (h : Same θ (2 ^ w.length * x) (2 ^ w.length * y)) : Same θ x y := by
  intro n
  rcases lt_or_ge n w.length with hn | hn
  · exact starts_bits hx hy hn
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := h m
    rwa [← mul_assoc, ← mul_assoc, ← pow_add, add_comm m] at this

/-! ## The branches -/

lemma two_mul_gb (b : ℤ) (T : ℝ) : 2 * gb θ b T = T + ((⌊T - θ⌋ + b : ℤ) : ℝ) := by unfold gb; push_cast; ring

lemma floor_gb (b : ℤ) (T : ℝ) : ⌊2 * gb θ b T - θ⌋ = 2 * ⌊T - θ⌋ + b := by
  rw [two_mul_gb, show T + ((⌊T - θ⌋ + b : ℤ) : ℝ) - θ = T - θ + ((⌊T - θ⌋ + b : ℤ) : ℝ) by ring, Int.floor_add_intCast]; ring

lemma bit_gb (b : ℤ) (T : ℝ) : bit θ (gb θ b T) = b % 2 := by unfold bit; rw [floor_gb]; omega

lemma gb_strictMono (θ : ℝ) (b : ℤ) : StrictMono (gb θ b) := fun x y h => by
  have h1 : (⌊x - θ⌋ : ℝ) ≤ ⌊y - θ⌋ := by exact_mod_cast Int.floor_mono (by linarith)
  unfold gb; linarith

lemma gb_add_int (b : ℤ) (T : ℝ) (m : ℤ) : gb θ b (T + m) = gb θ b T + m := by
  unfold gb
  rw [show T + (m : ℝ) - θ = T - θ + m by ring, Int.floor_add_intCast]; push_cast; ring

lemma G_strictMono (θ : ℝ) (w : List ℤ) : StrictMono (G θ w) := by
  induction w with
  | nil => exact strictMono_id
  | cons b w ih => exact (gb_strictMono θ b).comp ih

lemma G_add_int (w : List ℤ) (T : ℝ) (m : ℤ) : G θ w (T + m) = G θ w T + m := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [G, ih, gb_add_int]

lemma G_add_one (w : List ℤ) (T : ℝ) : G θ w (T + 1) = G θ w T + 1 := by simpa using G_add_int (θ := θ) w T 1

lemma G_append (w w' : List ℤ) (T : ℝ) : G θ (w ++ w') T = G θ w (G θ w' T) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append, G, ih]

lemma pow_G (w : List ℤ) (T : ℝ) : Cong (2 ^ w.length * G θ w T) T := by
  induction w with
  | nil => simpa [G] using Cong.refl T
  | cons b w ih =>
    have h : Cong (2 * gb θ b (G θ w T)) (G θ w T) := ⟨_, two_mul_gb _ _⟩
    have := (h.mul_pow w.length).trans ih
    rwa [← mul_assoc, ← pow_succ] at this

lemma starts_G (w : List ℤ) (T : ℝ) : Starts θ w (G θ w T) := by
  induction w with
  | nil => trivial
  | cons b w ih => exact ⟨bit_gb _ _, Cong.starts (Cong.symm ⟨_, two_mul_gb _ _⟩) ih⟩

lemma same_G {t t' : ℝ} (h : Same θ t t') (w : List ℤ) : Same θ (G θ w t) (G θ w t') :=
  same_of_starts (starts_G _ _) (starts_G _ _) (((pow_G w t).same.trans h).trans (pow_G w t').symm.same)

/-! ## Powers of a word -/

lemma pw_length (w : List ℤ) (n : ℕ) : (pw w n).length = n * w.length := by
  induction n with
  | zero => simp [pw]
  | succ n ih => simp only [pw, List.length_append, ih]; ring

lemma pw_add (w : List ℤ) (m n : ℕ) : pw w (m + n) = pw w m ++ pw w n := by
  induction m with
  | zero => simp [pw]
  | succ m ih => rw [show m + 1 + n = m + n + 1 by ring]; simp only [pw, ih, List.append_assoc]

lemma starts_pw {w : List ℤ} {x : ℝ} (h : Starts θ w x) (hx : Cong (2 ^ w.length * x) x) (n : ℕ) : Starts θ (pw w n) x := by
  induction n with
  | zero => trivial
  | succ n ih => exact starts_append.2 ⟨h, hx.symm.starts ih⟩

lemma same_of_pw {w : List ℤ} (hw : w ≠ []) {x y : ℝ} (hx : ∀ n, Starts θ (pw w n) x) (hy : ∀ n, Starts θ (pw w n) y) : Same θ x y :=
  fun n => starts_bits (hx (n + 1)) (hy (n + 1)) (by
    rw [pw_length]
    have : 1 ≤ w.length := List.length_pos_iff.2 hw
    nlinarith)

/-! ## Angles that do not meet `θ` -/

lemma Off.cong {x y : ℝ} (h : Off θ x) (hxy : Cong x y) : Off θ y := by
  rintro n k e
  obtain ⟨l, hl⟩ := (hxy.mul_pow (n + 1))
  exact h n (k + l) (by rw [hl, e]; push_cast; ring)

lemma Off.two_mul {x : ℝ} (h : Off θ x) : Off θ (2 * x) := fun n k e => h (n + 1) k (by rw [← e]; ring)

lemma Off.mul_pow {x : ℝ} (h : Off θ x) (m : ℕ) : Off θ (2 ^ m * x) := fun n k e => h (n + m) k (by rw [← e]; ring)

/-- A periodic angle does not meet `θ`, which is not periodic. -/
lemma off_of_periodic (hθ : Off θ θ) {x : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : Cong (2 ^ q * x) x) : Off θ x := by
  intro n k e
  have h1 : Cong (2 ^ (n + 1) * x) θ := ⟨k, e⟩
  have h2 := hx.mul_pow (n + 1)
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (n + 1)), mul_assoc] at h2
  obtain ⟨l, hl⟩ := ((h1.symm.mul_pow q).trans h2).trans h1
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  exact hθ r l hl

lemma Off.cast_ne {x : ℝ} (h : Off θ x) (k : ℤ) : 2 * x - θ ≠ k := fun e => h 0 k (by simp only [zero_add, pow_one]; linarith)

lemma bit_eventually_eq {t : ℝ} (ht : Off θ t) {T : ℕ → ℝ} (hT : Tendsto T atTop (𝓝 t)) : ∀ᶠ n in atTop, bit θ (T n) = bit θ t := by
  have h1 : (⌊2 * t - θ⌋ : ℝ) < 2 * t - θ := lt_of_le_of_ne (Int.floor_le _) (ht.cast_ne _).symm
  have h2 := Int.lt_floor_add_one (2 * t - θ)
  have h3 : Tendsto (fun n => 2 * T n - θ) atTop (𝓝 (2 * t - θ)) := (hT.const_mul 2).sub_const θ
  filter_upwards [h3.eventually (lt_mem_nhds h1), h3.eventually (gt_mem_nhds h2)] with n g1 g2
  have : ⌊2 * T n - θ⌋ = ⌊2 * t - θ⌋ := Int.floor_eq_iff.2 ⟨g1.le, g2⟩
  unfold bit; rw [this]

lemma starts_of_tendsto {w : List ℤ} {t : ℝ} (ht : Off θ t) {T : ℕ → ℝ} (hT : Tendsto T atTop (𝓝 t))
    (h : ∀ᶠ n in atTop, Starts θ w (T n)) : Starts θ w t := by
  induction w generalizing t T with
  | nil => trivial
  | cons b w ih =>
    refine ⟨?_, ih ht.two_mul (hT.const_mul 2) (h.mono fun n hn => hn.2)⟩
    obtain ⟨n, h1, h2⟩ := (h.and (bit_eventually_eq ht hT)).exists
    rw [← h2]; exact h1.1

/-! ## Loops -/

/-- **A branch that maps an interval into itself has a periodic angle in the closed interval.** -/
theorem exists_periodic_of_loop (hθ : Off θ θ) {w : List ℤ} (hw : w ≠ []) {x y : ℝ} (hxy : x < y) {m : ℤ}
    (hG : ∀ T ∈ Ioo x y, G θ w T + m ∈ Ioo x y) : ∃ t ∈ Icc x y, Cong (2 ^ w.length * t) t ∧ ∀ n, Starts θ (pw w n) t := by
  set F : ℝ → ℝ := fun T => G θ w T + m with hF
  have hFm : Monotone F := fun a b h => by simp only [hF]; linarith [(G_strictMono θ w).monotone h]
  set T : ℕ → ℝ := fun n => F^[n] ((x + y) / 2) with hTdef
  have hTs : ∀ n, T (n + 1) = F (T n) := fun n => Function.iterate_succ_apply' _ _ _
  have hTI : ∀ n, T n ∈ Ioo x y := by
    intro n
    induction n with
    | zero => exact ⟨by show x < (x + y) / 2; linarith, by show (x + y) / 2 < y; linarith⟩
    | succ n ih => rw [hTs]; exact hG _ ih
  obtain ⟨t, ht⟩ : ∃ t, Tendsto T atTop (𝓝 t) := by
    rcases le_total ((x + y) / 2) (F ((x + y) / 2)) with h | h
    · exact ⟨_, tendsto_atTop_ciSup (hFm.monotone_iterate_of_le_map h) ⟨y, by rintro _ ⟨n, rfl⟩; exact (hTI n).2.le⟩⟩
    · exact ⟨_, tendsto_atTop_ciInf (hFm.antitone_iterate_of_map_le h) ⟨x, by rintro _ ⟨n, rfl⟩; exact (hTI n).1.le⟩⟩
  have hstep : ∀ n, Cong (2 ^ w.length * T (n + 1)) (T n) := fun n => by
    rw [hTs]; exact ((cong_add_int _ m).mul_pow _).trans (pow_G _ _)
  have hper : Cong (2 ^ w.length * t) t := by
    have h1 : Tendsto (fun n => 2 ^ w.length * T (n + 1) - T n) atTop (𝓝 (2 ^ w.length * t - t)) :=
      ((ht.comp (tendsto_add_atTop_nat 1)).const_mul _).sub ht
    have h2 := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto h1 (Eventually.of_forall fun n => by
      obtain ⟨k, hk⟩ := hstep n
      exact ⟨k, by rw [hk]; ring⟩)
    obtain ⟨k, hk⟩ := h2
    exact ⟨k, by rw [hk]; ring⟩
  have hstart : ∀ n i, Starts θ (pw w n) (T (n + i)) := by
    intro n
    induction n with
    | zero => intro i; trivial
    | succ n ih =>
      intro i
      have e : n + 1 + i = n + i + 1 := by ring
      rw [e]
      refine starts_append.2 ⟨?_, (hstep _).symm.starts (ih i)⟩
      rw [hTs]; exact (cong_add_int _ m).symm.starts (starts_G _ _)
  have hoff := off_of_periodic hθ (List.length_pos_iff.2 hw) hper
  refine ⟨t, ⟨ge_of_tendsto' ht fun n => (hTI n).1.le, le_of_tendsto' ht fun n => (hTI n).2.le⟩, hper, fun n => ?_⟩
  refine starts_of_tendsto hoff ht ?_
  filter_upwards [eventually_ge_atTop n] with j hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact hstart n i

/-! ## One step along an itinerary -/

/-- The lift of `2x` with `gb (bit x) (up x) = x`. -/
def up (θ x : ℝ) : ℝ := 2 * x - ((⌊2 * x - θ⌋ / 2 + bit θ x : ℤ) : ℝ)

lemma cong_up (x : ℝ) : Cong (up θ x) (2 * x) := ⟨-(⌊2 * x - θ⌋ / 2 + bit θ x), by unfold up; push_cast; ring⟩

lemma floor_up (x : ℝ) : ⌊up θ x - θ⌋ = ⌊2 * x - θ⌋ / 2 := by
  unfold up
  rw [show 2 * x - ((⌊2 * x - θ⌋ / 2 + bit θ x : ℤ) : ℝ) - θ = 2 * x - θ - ((⌊2 * x - θ⌋ / 2 + bit θ x : ℤ) : ℝ) by ring,
    Int.floor_sub_intCast]
  unfold bit; omega

lemma gb_up (x : ℝ) : gb θ (bit θ x) (up θ x) = x := by
  unfold gb; rw [floor_up]; unfold up; push_cast; ring

/-- The image of `a` by the step along `x`: `2a` on the side of `x`, and `θ` on the other side. -/
def stepPt (θ x a : ℝ) : ℝ := open scoped Classical in if bit θ a = bit θ x then up θ a else θ + ⌊up θ x - θ⌋ + 1

lemma stepPt_same {x a : ℝ} (h : bit θ a = bit θ x) : stepPt θ x a = up θ a := by unfold stepPt; simp [h]

lemma stepPt_ne {x a : ℝ} (h : bit θ a ≠ bit θ x) : stepPt θ x a = θ + ⌊up θ x - θ⌋ + 1 := by unfold stepPt; simp [h]

/-- **The step along `x`.** -/
theorem step_spec {x a : ℝ} (hx : Off θ x) (ha : a ∈ Ioo x (x + 1)) : stepPt θ x a ∈ Ioo (up θ x) (up θ x + 1) ∧
    (∀ T ∈ Ioo (up θ x) (stepPt θ x a), gb θ (bit θ x) T ∈ Ioo x a) ∧
      ∀ T ∈ Ioo (stepPt θ x a) (up θ x + 1), gb θ (bit θ x) T ∈ Ioo a (x + 1) := by
  have hm := gb_strictMono θ (bit θ x)
  have e0 := gb_up (θ := θ) x
  have e1 : gb θ (bit θ x) (up θ x + 1) = x + 1 := by have := gb_add_int (θ := θ) (bit θ x) (up θ x) 1; push_cast at this; rw [this, e0]
  by_cases h : bit θ a = bit θ x
  · rw [stepPt_same h]
    have e2 : gb θ (bit θ x) (up θ a) = a := by rw [← h]; exact gb_up a
    refine ⟨⟨hm.lt_iff_lt.1 (by rw [e0, e2]; exact ha.1), hm.lt_iff_lt.1 (by rw [e1, e2]; exact ha.2)⟩, fun T hT => ?_, fun T hT => ?_⟩
    · have h1 := hm hT.1; have h2 := hm hT.2; rw [e0] at h1; rw [e2] at h2; exact ⟨h1, h2⟩
    · have h1 := hm hT.1; have h2 := hm hT.2; rw [e2] at h1; rw [e1] at h2; exact ⟨h1, h2⟩
  · rw [stepPt_ne h]
    set n := ⌊up θ x - θ⌋ with hn
    have hn' : n = ⌊2 * x - θ⌋ / 2 := floor_up x
    have hfx : ⌊2 * x - θ⌋ = 2 * n + bit θ x := by rw [hn']; unfold bit; omega
    have h1 : (n : ℝ) < up θ x - θ := by
      refine lt_of_le_of_ne (Int.floor_le _) fun e => ?_
      obtain ⟨k, hk⟩ := cong_up (θ := θ) x
      exact hx.cast_ne (n - k) (by push_cast; linarith)
    have h2 : up θ x - θ < n + 1 := Int.lt_floor_add_one _
    refine ⟨⟨by linarith, by linarith⟩, fun T hT => ?_, fun T hT => ?_⟩
    · have g1 := hm hT.1
      rw [e0] at g1
      refine ⟨g1, ?_⟩
      by_contra hcon
      push Not at hcon
      have f1 : ⌊T - θ⌋ = n := Int.floor_eq_iff.2 ⟨by linarith [hT.1], by linarith [hT.2]⟩
      have f2 := floor_gb (θ := θ) (bit θ x) T
      have f3 : ⌊2 * x - θ⌋ ≤ ⌊2 * a - θ⌋ := Int.floor_mono (by linarith [ha.1])
      have f4 : ⌊2 * a - θ⌋ ≤ ⌊2 * gb θ (bit θ x) T - θ⌋ := Int.floor_mono (by linarith)
      rw [f2, f1] at f4
      exact h (by unfold bit; rw [show ⌊2 * a - θ⌋ = ⌊2 * x - θ⌋ by omega])
    · have g1 := hm hT.2
      rw [e1] at g1
      refine ⟨?_, g1⟩
      by_contra hcon
      push Not at hcon
      have f1 : ⌊T - θ⌋ = n + 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [hT.1], by push_cast; linarith [hT.2]⟩
      have f2 := floor_gb (θ := θ) (bit θ x) T
      have f3 : ⌊2 * a - θ⌋ ≤ ⌊2 * x - θ⌋ + 2 := by
        have := floor_two_mul_add θ x 1
        push_cast at this
        rw [show ⌊2 * x - θ⌋ + 2 = ⌊2 * (x + 1) - θ⌋ by rw [this]]
        exact Int.floor_mono (by linarith [ha.2])
      have f4 : ⌊2 * gb θ (bit θ x) T - θ⌋ ≤ ⌊2 * a - θ⌋ := Int.floor_mono (by linarith)
      rw [f2, f1] at f4
      exact h (by unfold bit; rw [show ⌊2 * a - θ⌋ = ⌊2 * x - θ⌋ + 2 by omega, Int.add_emod_right])

lemma stepPt_mono {x a b : ℝ} (hx : Off θ x) (ha : a ∈ Ioo x (x + 1)) (hb : b ∈ Ioo x (x + 1)) (hab : a ≤ b) :
    stepPt θ x a ≤ stepPt θ x b := by
  obtain ⟨a1, a2, a3⟩ := step_spec hx ha
  obtain ⟨b1, b2, b3⟩ := step_spec hx hb
  by_contra hcon
  push Not at hcon
  by_cases h : bit θ a = bit θ x
  · have h1 := b3 _ ⟨hcon, a1.2⟩
    rw [stepPt_same h, ← h, gb_up] at h1
    linarith [h1.1]
  · by_cases h' : bit θ b = bit θ x
    · have h1 := a2 _ ⟨b1.1, hcon⟩
      rw [stepPt_same h', ← h', gb_up] at h1
      linarith [h1.2]
    · rw [stepPt_ne h, stepPt_ne h'] at hcon; exact lt_irrefl _ hcon

lemma up_lt_up {x y : ℝ} (h : bit θ x = bit θ y) (hxy : x < y) : up θ x < up θ y :=
  (gb_strictMono θ (bit θ x)).lt_iff_lt.1 (by rw [gb_up, h, gb_up]; exact hxy)

lemma up_add_int (x : ℝ) (m : ℤ) : up θ (x + m) = up θ x + m := by
  apply (gb_strictMono θ (bit θ x)).injective
  rw [gb_add_int, gb_up, ← (cong_add_int x m).bit (θ := θ), gb_up]

/-! ## Finite orbits -/

/-- The orbit of `x` under doubling is finite. -/
def FinOrb (x : ℝ) : Prop := ∃ k p : ℕ, 1 ≤ p ∧ Cong (2 ^ (k + p) * x) (2 ^ k * x)

lemma FinOrb.finite {x : ℝ} (h : FinOrb x) : (range fun n : ℕ => Int.fract (2 ^ n * x)).Finite := by
  obtain ⟨k, p, hp, hx⟩ := h
  refine ((Finset.range (k + p)).finite_toSet.image fun n : ℕ => Int.fract ((2 : ℝ) ^ n * x)).subset ?_
  rintro _ ⟨n, rfl⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n (k + p) with hn | hn
    · exact ⟨n, by simpa using hn, rfl⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h1 : Cong (2 ^ (k + p + m) * x) (2 ^ (k + m) * x) := by
        have := hx.mul_pow m
        rwa [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, show m + (k + p) = k + p + m by ring, add_comm m] at this
      obtain ⟨l, hl⟩ := h1
      have e : Int.fract ((2 : ℝ) ^ (k + p + m) * x) = Int.fract (2 ^ (k + m) * x) := by rw [hl, Int.fract_add_intCast]
      show Int.fract _ ∈ _
      rw [e]
      exact ih _ (by omega)

lemma cong_of_fract {x y : ℝ} (h : Int.fract x = Int.fract y) : Cong x y := by
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 h
  exact ⟨z, by linarith⟩

lemma Cong.fract {x y : ℝ} (h : Cong x y) : Int.fract x = Int.fract y := by
  obtain ⟨k, rfl⟩ := h; exact Int.fract_add_intCast _ _

lemma FinOrb.of_periodic {x : ℝ} {q : ℕ} (hq : 1 ≤ q) (h : Cong (2 ^ q * x) x) : FinOrb x := ⟨0, q, hq, by simpa using h⟩

lemma cong_up_iterate (n : ℕ) (x : ℝ) : Cong ((up θ)^[n] x) (2 ^ n * x) := by
  induction n with
  | zero => simpa using Cong.refl x
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have := (cong_up (θ := θ) ((up θ)^[n] x)).trans ih.two_mul
    rwa [← mul_assoc] at this

/-- **An angle with the itinerary of a periodic angle has its period.** -/
theorem period_of_same {x t : ℝ} {q : ℕ} (hx : Cong (2 ^ q * x) x) (ht : FinOrb t) (h : Same θ t x) :
    Cong (2 ^ q * t) t := by
  have hlt : ∀ n, ∀ u v : ℝ, Same θ u v → u < v → (up θ)^[n] u < (up θ)^[n] v := by
    intro n
    induction n with
    | zero => intro u v _ h; exact h
    | succ n ih =>
      intro u v h huv
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      refine ih _ _ (((cong_up u).same.trans h.two_mul).trans (cong_up v).symm.same) (up_lt_up ?_ huv)
      simpa using h 0
  have hadd : ∀ n (u : ℝ) (m : ℤ), (up θ)^[n] (u + m) = (up θ)^[n] u + m := by
    intro n
    induction n with
    | zero => intro u m; rfl
    | succ n ih => intro u m; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, up_add_int, ih]
  -- normalize `t` to `[x, x + 1)`
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (up θ)^[q] x = x + m := (cong_up_iterate q x).trans hx
  set Ψ : ℝ → ℝ := fun u => (up θ)^[q] u - m with hΨ
  have hΨc : ∀ u, Cong (Ψ u) (2 ^ q * u) := fun u => Cong.trans ⟨-m, by simp only [hΨ]; push_cast; ring⟩ (cong_up_iterate q u)
  have hΨx : Ψ x = x := by simp only [hΨ]; rw [hm]; ring
  have hΨx1 : Ψ (x + 1) = x + 1 := by
    simp only [hΨ]; have := hadd q x 1; push_cast at this; rw [this, hm]; ring
  have hΨs : ∀ u, Same θ u x → Same θ (Ψ u) x := fun u hu => ((hΨc u).same.trans (hu.mul_pow q)).trans hx.same
  have hΨlt : ∀ u v, Same θ u x → Same θ v x → u < v → Ψ u < Ψ v := fun u v hu hv huv => by
    have := hlt q u v (hu.trans hv.symm) huv
    simp only [hΨ]; linarith
  obtain ⟨u, hu, hut⟩ : ∃ u ∈ Ico x (x + 1), Cong u t := by
    refine ⟨x + Int.fract (t - x), ⟨by linarith [Int.fract_nonneg (t - x)], by linarith [Int.fract_lt_one (t - x)]⟩, -⌊t - x⌋, ?_⟩
    unfold Int.fract; push_cast; ring
  have hus : Same θ u x := hut.same.trans h
  suffices hfix : Ψ u = u by
    have h1 := hΨc u
    rw [hfix] at h1
    exact ((hut.symm.mul_pow q).trans h1.symm).trans hut
  rcases eq_or_lt_of_le hu.1 with e | hxu
  · rw [← e]; exact hΨx
  by_contra hne
  set U : ℕ → ℝ := fun n => Ψ^[n] u with hUdef
  have hUs : ∀ n, U (n + 1) = Ψ (U n) := fun n => Function.iterate_succ_apply' _ _ _
  have hx1 : Same θ (x + 1) x := by simpa using (cong_add_int x 1).same (θ := θ)
  have hU : ∀ n, U n ∈ Ioo x (x + 1) ∧ Same θ (U n) x ∧ Cong (U n) (2 ^ (q * n) * t) := by
    intro n
    induction n with
    | zero => exact ⟨⟨hxu, hu.2⟩, hus, by simpa [hUdef] using hut⟩
    | succ n ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      rw [hUs]
      refine ⟨⟨?_, ?_⟩, hΨs _ i2, ?_⟩
      · have := hΨlt _ _ (Same.refl x) i2 i1.1; rwa [hΨx] at this
      · have := hΨlt _ _ i2 hx1 i1.2; rwa [hΨx1] at this
      · have := (hΨc (U n)).trans (i3.mul_pow q)
        rwa [← mul_assoc, ← pow_add, show q + q * n = q * (n + 1) by ring] at this
  have hinj : Function.Injective U := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · refine (strictAnti_nat_of_succ_lt fun n => ?_).injective
      induction n with
      | zero => exact hl
      | succ n ih => rw [hUs (n + 1)]; nth_rw 2 [hUs n]; exact hΨlt _ _ (hU _).2.1 (hU _).2.1 ih
    · refine (strictMono_nat_of_lt_succ fun n => ?_).injective
      induction n with
      | zero => exact hl
      | succ n ih => rw [hUs (n + 1)]; nth_rw 1 [hUs n]; exact hΨlt _ _ (hU _).2.1 (hU _).2.1 ih
  obtain ⟨i, -, j, -, hij, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ => Int.fract (U n))
    (t := range fun n : ℕ => Int.fract ((2 : ℝ) ^ n * t)) (fun n _ => ⟨q * n, ((hU n).2.2.fract).symm⟩) ht.finite
  exact hij (hinj ((cong_of_fract e).eq_of_mem (hU i).1 (hU j).1))

end

end MLC.Quadratic.Itin
