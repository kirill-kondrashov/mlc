import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Orbits with given blocks of letters, by nested intervals of parameters

Let `y x n` be an orbit that depends on the parameter `x ∈ J`, and `b x > 0` a point such that `±b x` is mapped to `-b x`. The letter of a point is `A` left
of `-b x`, `B` right of `b x`, and `C` between them. Every sequence of blocks `C A` and `C A B` occurs at some parameter, after the letters `A B B`. The
theory of Milnor and Thurston is not used.

It is used twice: for the critical orbit of `f` (`YoccozExample.lean`) and for that of `f³` near the copy of period `3` (`RealThreeOrbit.lean`).

* `exists_first_hit`, `exists_crossing`: the intermediate value theorem in the form that is used.
* `BlockFamily J y b`: the hypotheses; `BlockFamily.Itin`, `BlockFamily.exists_itin`: the letters in the closed parts, and the existence of `x`.
* `BlockFamily.Itin.separated`: some letter of `y (n + j)` differs from that of `y n`.
* `BlockFamily.Itin.injective`: the orbit is infinite, if both blocks occur often enough.
* `BlockFamily.Itin.unique`: `x` determines the sequence. **`BlockFamily.not_countable`**: so there are uncountably many such parameters.
-/

open Filter Topology Set

namespace MLC.Quadratic

noncomputable section

/-! ## The intermediate value theorem -/

/-- The first point of the way from `u` to `v` where `h = a`. -/
lemma exists_first_hit {h : ℝ → ℝ} {u v a : ℝ} (hc : ContinuousOn h (uIcc u v)) (hu : a ≤ h u) (hv : h v ≤ a) :
    ∃ w ∈ uIcc u v, h w = a ∧ ∀ c ∈ uIcc u w, a ≤ h c := by
  set φ : ℝ → ℝ := fun t => u + t * (v - u) with hφ
  have hφc : Continuous φ := by fun_prop
  have hφm : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ uIcc u v := fun t ht => by
    rw [← segment_eq_uIcc, segment_eq_image']; exact ⟨t, ht, by simp [hφ]⟩
  have hg : ContinuousOn (fun t => h (φ t)) (Icc 0 1) := hc.comp hφc.continuousOn hφm
  have hZ : IsCompact (Icc (0 : ℝ) 1 ∩ (fun t => h (φ t)) ⁻¹' Iic a) :=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t₀, ⟨ht₀, h1⟩, hmin⟩ := hZ.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [hφ] using hv⟩
  have h2 : ∀ t ∈ Icc (0 : ℝ) t₀, a ≤ h (φ t) := fun t ht => by
    by_contra hcon
    push Not at hcon
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans ht₀.2⟩
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc' ht.1 (hg.mono (Icc_subset_Icc_right ht1.2)) (show a ∈ Icc (h (φ t)) (h (φ 0)) from
      ⟨hcon.le, by simpa [hφ] using hu⟩)
    have h3 := hmin ⟨⟨hr.1, hr.2.trans ht1.2⟩, (show h (φ r) ≤ a from e.le)⟩
    have : r = t := le_antisymm hr.2 (ht.2.trans h3)
    rw [this] at e; exact hcon.ne e
  refine ⟨φ t₀, hφm t₀ ht₀, le_antisymm h1 (h2 t₀ ⟨ht₀.1, le_rfl⟩), fun c hc' => ?_⟩
  rw [← segment_eq_uIcc, segment_eq_image'] at hc'
  obtain ⟨r, hr, rfl⟩ := hc'
  have := h2 (r * t₀) ⟨mul_nonneg hr.1 ht₀.1, mul_le_of_le_one_left ht₀.1 hr.2⟩
  convert this using 2
  simp only [hφ, smul_eq_mul]; ring

/-- A part of the interval on which `h` goes from `0` to `1` and stays in `[0, 1]`. -/
lemma exists_crossing {h : ℝ → ℝ} {u v : ℝ} (hc : ContinuousOn h (uIcc u v)) (hu : 1 ≤ h u) (hv : h v ≤ 0) :
    ∃ u' v', uIcc u' v' ⊆ uIcc u v ∧ h u' = 0 ∧ h v' = 1 ∧ ∀ c ∈ uIcc u' v', 0 ≤ h c ∧ h c ≤ 1 := by
  obtain ⟨w, hw, e, h1⟩ := exists_first_hit hc (zero_le_one.trans hu) hv
  have hsub : uIcc w u ⊆ uIcc u v := uIcc_subset_uIcc hw left_mem_uIcc
  obtain ⟨w', hw', e', h2⟩ := exists_first_hit (h := fun c => -h c) (u := w) (v := u) (a := -1) (hc.mono hsub).neg (by rw [e]; norm_num) (by linarith)
  have hsub' : uIcc w w' ⊆ uIcc w u := uIcc_subset_uIcc left_mem_uIcc hw'
  exact ⟨w, w', hsub'.trans hsub, e, by linarith, fun c hc => ⟨h1 c (by rw [uIcc_comm]; exact hsub' hc), by linarith [h2 c hc]⟩⟩

/-! ## The sequences -/

/-- The time of the start of the block `n`. -/
def blockTime (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 4
  | n + 1 => blockTime s n + 2 + (s n).toNat

lemma add_two_le_blockTime (s : ℕ → Bool) (n : ℕ) : blockTime s n + 2 ≤ blockTime s (n + 1) := Nat.le_add_right _ _

lemma le_blockTime (s : ℕ → Bool) (n : ℕ) : n + 4 ≤ blockTime s n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => have := add_two_le_blockTime s n; omega

/-- Every time from `4` on is in a block. -/
lemma exists_block (s : ℕ → Bool) (i : ℕ) :
    ∃ n, 4 + i = blockTime s n ∨ 4 + i = blockTime s n + 1 ∨ (s n = true ∧ 4 + i = blockTime s n + 2) := by
  induction i with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨n, h | h | ⟨hs, h⟩⟩ := ih
    · exact ⟨n, Or.inr (Or.inl (by omega))⟩
    · cases hs : s n with
      | false => exact ⟨n + 1, Or.inl (by simp only [blockTime, hs, Bool.toNat_false]; omega)⟩
      | true => exact ⟨n, Or.inr (Or.inr ⟨hs, by omega⟩)⟩
    · exact ⟨n + 1, Or.inl (by simp only [blockTime, hs, Bool.toNat_true]; omega)⟩

/-- The sequence with `1` at the places `2^(2k + t_k)`. -/
def sparse (t : ℕ → Bool) (n : ℕ) : Bool := by
  classical exact decide (∃ k, n = 2 ^ (2 * k + (t k).toNat))

lemma sparse_iff (t : ℕ → Bool) (n : ℕ) : sparse t n = true ↔ ∃ k, n = 2 ^ (2 * k + (t k).toNat) := by simp [sparse]

lemma sparse_often (t : ℕ → Bool) (X : ℕ) : ∃ n, X ≤ n ∧ sparse t n = true :=
  ⟨2 ^ (2 * X + (t X).toNat), by have := Nat.lt_two_pow_self (n := 2 * X + (t X).toNat); omega, (sparse_iff _ _).2 ⟨X, rfl⟩⟩

lemma sparse_run (t : ℕ → Bool) (L X : ℕ) : ∃ n, X ≤ n ∧ ∀ i < L, sparse t (n + i) = false := by
  have h1 := Nat.lt_two_pow_self (n := L + X)
  refine ⟨2 ^ (L + X) + 1, by omega, fun i hi => ?_⟩
  rw [← Bool.not_eq_true, sparse_iff]
  rintro ⟨k, hk⟩
  have h2 : L + X < 2 * k + (t k).toNat := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by omega)
  have h3 : 2 * k + (t k).toNat < L + X + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by rw [pow_succ]; omega)
  omega

lemma sparse_injective : Function.Injective sparse := by
  intro t t' e
  funext k
  have h1 : sparse t' (2 ^ (2 * k + (t k).toNat)) = true := by rw [← e]; exact (sparse_iff _ _).2 ⟨k, rfl⟩
  obtain ⟨k', hk'⟩ := (sparse_iff _ _).1 h1
  have h2 := Nat.pow_right_injective le_rfl hk'
  have b1 := Bool.toNat_lt (t k)
  have b2 := Bool.toNat_lt (t' k')
  obtain rfl : k = k' := by omega
  have h3 : (t k).toNat = (t' k).toNat := by omega
  revert h3
  cases t k <;> cases t' k <;> simp

/-! ## The families -/

/-- An orbit `y x n`, `y x 0 = 0`, for the parameters `x ∈ J`, and the point `b x`, with the letters `A B B` at the times `1`, `2`, `3`. -/
structure BlockFamily (J : Set ℝ) (y : ℝ → ℕ → ℝ) (b : ℝ → ℝ) : Prop where
  cont : ∀ n, Continuous fun x => y x n
  contb : ContinuousOn b J
  pos : ∀ {x}, x ∈ J → 0 < b x
  zero : ∀ x, y x 0 = 0
  next : ∀ {x}, x ∈ J → ∀ {m n}, y x m = y x n → y x (m + 1) = y x (n + 1)
  fix : ∀ {x}, x ∈ J → ∀ {n}, y x n = b x ∨ y x n = -b x → y x (n + 1) = -b x
  left : ∀ {x}, x ∈ J → ∀ {n}, 0 ≤ y x n → y x n < b x → y x (n + 1) < -b x
  two : ∀ {x}, x ∈ J → b x ≤ y x 2
  three : ∀ {x}, x ∈ J → b x ≤ y x 3

namespace BlockFamily

variable {J : Set ℝ} {y : ℝ → ℕ → ℝ} {b : ℝ → ℝ}

/-- On the interval between `u` and `v` the point `y k` goes from `0` to `b` and stays in `[0, b]`. -/
def Stage (J : Set ℝ) (y : ℝ → ℕ → ℝ) (b : ℝ → ℝ) (k : ℕ) (q : ℝ × ℝ) : Prop :=
  uIcc q.1 q.2 ⊆ J ∧ y q.1 k = 0 ∧ y q.2 k = b q.2 ∧ ∀ c ∈ uIcc q.1 q.2, 0 ≤ y c k ∧ y c k ≤ b c

/-- The crossing lemma for `y k`. -/
lemma exists_stage (F : BlockFamily J y b) {k : ℕ} {u v : ℝ} (hJ : uIcc u v ⊆ J) (hu : b u ≤ y u k) (hv : y v k ≤ 0) :
    ∃ q, Stage J y b k q ∧ uIcc q.1 q.2 ⊆ uIcc u v := by
  have hc : ContinuousOn (fun c => y c k / b c) (uIcc u v) :=
    (F.cont k).continuousOn.div (F.contb.mono hJ) fun c hc => (F.pos (hJ hc)).ne'
  obtain ⟨u', v', hsub, e1, e2, h⟩ := exists_crossing hc ((one_le_div (F.pos (hJ left_mem_uIcc))).2 hu)
    (div_nonpos_of_nonpos_of_nonneg hv (F.pos (hJ right_mem_uIcc)).le)
  have hp : ∀ c ∈ uIcc u' v', 0 < b c := fun c hc => F.pos (hJ (hsub hc))
  refine ⟨(u', v'), ⟨hsub.trans hJ, ?_, ?_, fun c hc => ?_⟩, hsub⟩
  · exact (div_eq_zero_iff.1 e1).resolve_right (hp _ left_mem_uIcc).ne'
  · exact (div_eq_one_iff_eq (hp _ right_mem_uIcc).ne').1 e2
  · obtain ⟨h1, h2⟩ := h c hc
    exact ⟨by have := mul_nonneg h1 (hp c hc).le; rwa [div_mul_cancel₀ _ (hp c hc).ne'] at this, (div_le_one (hp c hc)).1 h2⟩

/-- **One block**, `C A` or `C A B`. -/
lemma exists_stage_step (F : BlockFamily J y b) {k : ℕ} {q : ℝ × ℝ} (h : Stage J y b k q) (d : Bool) :
    ∃ q', Stage J y b (k + 2 + d.toNat) q' ∧ uIcc q'.1 q'.2 ⊆ uIcc q.1 q.2 ∧ (d = true → ∀ c ∈ uIcc q'.1 q'.2, b c ≤ y c (k + 2)) := by
  obtain ⟨hJ, h0, h1, -⟩ := h
  have hu := hJ left_mem_uIcc
  have hv := hJ right_mem_uIcc
  have e1 : y q.1 (k + 2) = y q.1 2 := F.next hu (F.next hu (h0.trans (F.zero _).symm))
  have e2 : y q.2 (k + 2) = -b q.2 := F.fix hv (Or.inr (F.fix hv (Or.inl h1)))
  cases d with
  | false =>
    obtain ⟨q', h2, h3⟩ := F.exists_stage (k := k + 2) hJ (by rw [e1]; exact F.two hu) (by rw [e2]; linarith [F.pos hv])
    exact ⟨q', h2, h3, fun h => by simp at h⟩
  | true =>
    have hc : ContinuousOn (fun c => y c (k + 2) - b c) (uIcc q.1 q.2) := (F.cont _).continuousOn.sub (F.contb.mono hJ)
    obtain ⟨w, hw, e3, h3⟩ := exists_first_hit (a := 0) hc (by rw [e1]; linarith [F.two hu]) (by rw [e2]; linarith [F.pos hv])
    have hsub : uIcc q.1 w ⊆ uIcc q.1 q.2 := uIcc_subset_uIcc left_mem_uIcc hw
    obtain ⟨q', h4, h5⟩ := F.exists_stage (k := k + 3) (hsub.trans hJ) (by rw [F.next hu e1]; exact F.three hu) (by
        rw [F.fix (hJ hw) (Or.inl (sub_eq_zero.1 e3))]; linarith [F.pos (hJ hw)])
    exact ⟨q', h4, h5.trans hsub, fun _ c hc => by linarith [h3 c (h5 hc)]⟩

/-- **The itinerary** `A B B`, then the blocks `C A` and `C A B`, in the closed parts. -/
structure Itin (J : Set ℝ) (y : ℝ → ℕ → ℝ) (b : ℝ → ℝ) (s : ℕ → Bool) (x : ℝ) : Prop where
  mem : x ∈ J
  C : ∀ n, 0 ≤ y x (blockTime s n) ∧ y x (blockTime s n) ≤ b x
  B : ∀ n, s n = true → b x ≤ y x (blockTime s n + 2)

/-- **Every sequence of blocks occurs.** -/
theorem exists_itin (F : BlockFamily J y b) (h₀ : ∃ q, Stage J y b 4 q) (s : ℕ → Bool) : ∃ x, Itin J y b s x := by
  obtain ⟨q₀, hq₀⟩ := h₀
  choose next h1 h2 h3 using fun (n : ℕ) (q : {q : ℝ × ℝ // Stage J y b (blockTime s n) q}) => F.exists_stage_step q.2 (s n)
  let g : ∀ n, {q : ℝ × ℝ // Stage J y b (blockTime s n) q} := fun n => Nat.rec ⟨q₀, hq₀⟩ (fun n q => ⟨next n q, h1 n q⟩) n
  obtain ⟨x, hx⟩ : (⋂ n, uIcc (g n).1.1 (g n).1.2).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun n => h2 n (g n)) (fun n => nonempty_uIcc) isCompact_uIcc
      fun n => isCompact_uIcc.isClosed
  rw [mem_iInter] at hx
  exact ⟨x, (g 0).2.1 (hx 0), fun n => (g n).2.2.2.2 x (hx n), fun n hn => h3 n (g n) hn x (hx (n + 1))⟩

namespace Itin

variable {s s' : ℕ → Bool} {x : ℝ}

/-- The orbit misses `-b`. -/
lemma ne_neg (F : BlockFamily J y b) (h : Itin J y b s x) (n : ℕ) : y x n ≠ -b x := fun e => by
  have key : ∀ i, y x (n + i) = -b x := fun i => by
    induction i with
    | zero => exact e
    | succ i ih => exact F.fix h.mem (Or.inr ih)
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show n ≤ blockTime s n by have := le_blockTime s n; omega)
  have h1 := (h.C n).1
  rw [hi, key] at h1
  linarith [F.pos h.mem]

lemma ne_pos (F : BlockFamily J y b) (h : Itin J y b s x) (n : ℕ) : y x n ≠ b x := fun e => h.ne_neg F (n + 1) (F.fix h.mem (Or.inl e))

lemma lt_C (F : BlockFamily J y b) (h : Itin J y b s x) (n : ℕ) : y x (blockTime s n) < b x := lt_of_le_of_ne (h.C n).2 (h.ne_pos F _)

lemma lt_A (F : BlockFamily J y b) (h : Itin J y b s x) (n : ℕ) : y x (blockTime s n + 1) < -b x := F.left h.mem (h.C n).1 (h.lt_C F n)

lemma lt_B (F : BlockFamily J y b) (h : Itin J y b s x) {n : ℕ} (hn : s n = true) : b x < y x (blockTime s n + 2) :=
  lt_of_le_of_ne (h.B n hn) (h.ne_pos F _).symm

lemma lt_two (F : BlockFamily J y b) (h : Itin J y b s x) : b x < y x 2 := lt_of_le_of_ne (F.two h.mem) (h.ne_pos F _).symm

lemma lt_three (F : BlockFamily J y b) (h : Itin J y b s x) : b x < y x 3 := lt_of_le_of_ne (F.three h.mem) (h.ne_pos F _).symm

lemma lt_one (F : BlockFamily J y b) (h : Itin J y b s x) : y x 1 < -b x := F.left h.mem (F.zero x).ge (by rw [F.zero]; exact F.pos h.mem)

/-- **Some letter differs from the letter `j` steps later**: `B B` does not occur in the blocks. -/
theorem separated (F : BlockFamily J y b) (h : Itin J y b s x) {j : ℕ} (hj : 1 ≤ j) :
    ∃ i, ¬ ((y x i < -b x ↔ y x (i + j) < -b x) ∧ (b x < y x i ↔ b x < y x (i + j))) := by
  have hb := F.pos h.mem
  by_contra hcon
  push Not at hcon
  -- `y j` has the letter `C`, `y (j + 2)` and `y (j + 3)` have the letter `B`
  have h0 : ¬ y x j < -b x ∧ ¬ b x < y x j := by
    have := hcon 0
    rw [zero_add, F.zero] at this
    exact ⟨fun h' => by linarith [this.1.2 h'], fun h' => by linarith [this.2.2 h']⟩
  have h2 := (hcon 2).2.1 (h.lt_two F)
  have h3 := (hcon 3).2.1 (h.lt_three F)
  rcases Nat.lt_or_ge j 4 with hj4 | hj4
  · interval_cases j
    · exact h0.1 (h.lt_one F)
    · exact h0.2 (h.lt_two F)
    · exact h0.2 (h.lt_three F)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj4
    obtain ⟨n, e | e | ⟨hn, e⟩⟩ := exists_block s i
    · rw [e] at h2 h3
      have h4 := h.lt_C F (n + 1)
      cases hn : s n with
      | false =>
        rw [show blockTime s (n + 1) = 2 + blockTime s n by simp only [blockTime, hn, Bool.toNat_false]; omega] at h4
        linarith
      | true =>
        rw [show blockTime s (n + 1) = 3 + blockTime s n by simp only [blockTime, hn, Bool.toNat_true]; omega] at h4
        linarith
    · exact h0.1 (by rw [e]; exact h.lt_A F n)
    · exact h0.2 (by rw [e]; exact h.lt_B F hn)

/-- **The orbit is infinite**, if `C A B` occurs infinitely often and there are arbitrarily long runs of `C A`. -/
theorem injective (F : BlockFamily J y b) (h : Itin J y b s x) (hs : ∀ X, ∃ n, X ≤ n ∧ s n = true)
    (hrun : ∀ L X, ∃ n, X ≤ n ∧ ∀ i < L, s (n + i) = false) : Function.Injective (y x) := by
  intro a c hac
  by_contra hne
  wlog hlt : a < c generalizing a c
  · exact this hac.symm (Ne.symm hne) (by omega)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hper : ∀ i, y x (a + i + (p + 1)) = y x (a + i) := fun i => by
    induction i with
    | zero => exact hac.symm
    | succ i ih =>
      rw [show a + (i + 1) + (p + 1) = (a + i + (p + 1)) + 1 by omega]
      exact F.next h.mem ih
  -- the letter `B` at a time `j ≥ a`, and at all `j + k (p + 1)`
  obtain ⟨n₀, hn₀, hB⟩ := hs a
  obtain ⟨i₀, hi₀⟩ := Nat.exists_eq_add_of_le (show a ≤ blockTime s n₀ + 2 by have := le_blockTime s n₀; omega)
  have hBk : ∀ k, b x < y x (a + i₀ + k * (p + 1)) := fun k => by
    induction k with
    | zero => rw [zero_mul, add_zero, ← hi₀]; exact h.lt_B F hB
    | succ k ih => rw [show a + i₀ + (k + 1) * (p + 1) = a + (i₀ + k * (p + 1)) + (p + 1) by ring, hper, ← add_assoc]; exact ih
  -- a long run of `C A`
  obtain ⟨n, hn, hr⟩ := hrun (p + 1) (a + i₀)
  have ht : ∀ i ≤ p + 1, blockTime s (n + i) = blockTime s n + 2 * i := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      show blockTime s (n + i) + 2 + (s (n + i)).toNat = _
      rw [ih (by omega), hr i (by omega), Bool.toNat_false]; ring
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show a + i₀ ≤ blockTime s n by have := le_blockTime s n; omega)
  -- the time `a + i₀ + (j / (p + 1) + 1) (p + 1)` is in the run
  have h1 := Nat.div_add_mod j (p + 1)
  have h2 := Nat.mod_lt j (show 0 < p + 1 by omega)
  set k := j / (p + 1)
  obtain ⟨t, ht1, ht2⟩ : ∃ t, t ≤ p + 1 ∧ a + i₀ + (k + 1) * (p + 1) = blockTime s n + t :=
    ⟨p + 1 - j % (p + 1), Nat.sub_le _ _, by rw [hj, add_mul, one_mul, mul_comm k]; omega⟩
  have h3 := hBk (k + 1)
  rw [ht2] at h3
  rcases Nat.even_or_odd' t with ⟨i, hi | hi⟩
  · have h4 := h.lt_C F (n + i)
    rw [ht i (by omega), ← hi] at h4
    linarith
  · have h4 := h.lt_A F (n + i)
    rw [ht i (by omega), add_assoc, ← hi] at h4
    linarith [F.pos h.mem]

/-- The parameter determines the sequence of the blocks. -/
theorem unique (F : BlockFamily J y b) (h : Itin J y b s x) (h' : Itin J y b s' x) : s = s' := by
  have key : ∀ {s s' : ℕ → Bool}, Itin J y b s x → Itin J y b s' x → ∀ n, blockTime s n = blockTime s' n → s n = true → s' n = true := by
    intro s s' h h' n e hn
    by_contra hn'
    have h1 := h.lt_B F hn
    have h2 := h'.lt_C F (n + 1)
    rw [show blockTime s' (n + 1) = blockTime s n + 2 by simp only [blockTime, Bool.eq_false_of_not_eq_true hn', Bool.toNat_false, e]] at h2
    linarith
  have hb : ∀ n, blockTime s n = blockTime s' n → s n = s' n := fun n e =>
    Bool.eq_iff_iff.2 ⟨key h h' n e, key h' h n e.symm⟩
  have ht : ∀ n, blockTime s n = blockTime s' n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [blockTime, ih, hb n ih]
  exact funext fun n => hb n (ht n)

end Itin

/-- **A set that contains the parameters of all the sequences, in which both blocks occur often enough, is not countable.** -/
theorem not_countable (F : BlockFamily J y b) (h₀ : ∃ q, Stage J y b 4 q) {S : Set ℝ}
    (hS : ∀ s x, (∀ X, ∃ n, X ≤ n ∧ s n = true) → (∀ L X, ∃ n, X ≤ n ∧ ∀ i < L, s (n + i) = false) → Itin J y b s x → x ∈ S) : ¬ S.Countable := by
  intro hc
  choose x hx using F.exists_itin h₀
  have hinj : Function.Injective fun t => x (sparse t) := fun t t' e => by
    have e' : x (sparse t) = x (sparse t') := e
    exact sparse_injective ((hx (sparse t)).unique F (e' ▸ hx (sparse t')))
  have h1 : (range fun t => x (sparse t)).Countable := hc.mono (by
    rintro _ ⟨t, rfl⟩
    exact hS _ _ (sparse_often t) (sparse_run t) (hx _))
  have : Countable (ℕ → Bool) := by
    have := h1.to_subtype
    exact (rangeFactorization_injective.2 hinj).countable
  -- the diagonal argument
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg fun n => !(g n n)
  have := congrFun hn n
  simp at this

end BlockFamily

end

end MLC.Quadratic
