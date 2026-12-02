import Mlc.Research.RecordArgument
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The third alternative and the record levels

Dudko's §4.3 proves, at a level whose degeneration is large, one of three alternatives (Dudko–Lyubich,
arXiv:2309.02107, §1.3.2 and the proof of Theorem 7.1; Kahn–Kapiamba–Lyubich, arXiv:2606.27272,
§1.3):

* **(i) amplification**, `c p W_{k+n} − A p ≤ W_k`;
* **(ii) jump**, `C W_{k+n} ≤ W_{k+n+1}`;
* **(iii) wave at the shallow level**, `C W_{k+n} ≤ W_{k+n−1}` (the Wave Lemma makes the previous
  level more degenerate), which the Record Argument excludes: at a record level (no earlier level is
  more degenerate) it is impossible for `C > 1`.

The programme (`WidthTower.LinearDichotomy`) states only (i) and (ii), at every pair of levels.
The earlier tree of the problems (node D.3.4) says that this is a loss: at non-record levels the
linear dichotomy might fail although the record-level trichotomy holds. This module shows that it
is not a loss.

* **`not_wave_of_isRecord`**: at a record level the third alternative is impossible for `C > 1`
  (D.3.4).
* **`linearDichotomy_of_recordTrichotomy`**: if for every `C` the trichotomy with the linear error
  holds at the record levels, then the linear dichotomy holds at all pairs of levels. Proof: a
  bounded tower satisfies the linear dichotomy with `c = 1` and `A = sup W`
  (`APrioriBounds.linearDichotomy`); an unbounded tower has a first record level above the
  threshold `2A/c` (which the amplification cannot reach, and the wave cannot reach), at which the
  trichotomy forces a jump, and the next level is again a record above the threshold; so from that
  level on every level jumps, and the finitely many earlier levels are absorbed by the error.
* **`linearDichotomy_iff_recordTrichotomy`**: the two statements are equivalent.
* **`aPrioriBounds_of_recordTrichotomy`**: with a jump cap, the record-level trichotomy gives a
  priori bounds (the shape of the proof of the a priori bounds of Dudko–Lyubich).

The module is about widths only; it does not prove that the dynamics satisfies any alternative.
-/

namespace MLC.Research.WD2

open MLC.Research Finset

noncomputable section

/-- `m` is a record level of the tower `T`: no earlier level has a larger degeneration. -/
def IsRecord (T : WidthTower) (m : ℕ) : Prop := ∀ j < m, T.width j ≤ T.width m

/-- The third alternative (iii) at the level `m`: the degeneration of the previous level is at
least `C` times that of the level `m`. -/
def Wave (T : WidthTower) (C : ℝ) (m : ℕ) : Prop :=
  ∃ j, m = j + 1 ∧ C * T.width m ≤ T.width j

/-- **The trichotomy of §4.3 at the record levels**, with the additive error `A p` linear in the
period: at every pair of levels `k`, `k + n` such that `k + n` is a record, the amplification, the
jump by `C`, or the wave. -/
def RecordTrichotomy (T : WidthTower) (C c A : ℝ) : Prop :=
  ∀ k n, IsRecord T (k + n) →
    T.Amplifies c (fun p => A * p) k n ∨ T.Jumps C (k + n) ∨ Wave T C (k + n)

/-- **The third alternative is impossible at a record** for `C > 1`. -/
theorem not_wave_of_isRecord {T : WidthTower} {C : ℝ} {m : ℕ} (hC : 1 < C)
    (hr : IsRecord T m) : ¬ Wave T C m := by
  rintro ⟨j, hj, h⟩
  have h1 : T.width j ≤ T.width m := hr j (by omega)
  have h2 := T.width_pos m
  nlinarith

/-- The linear dichotomy gives the record-level trichotomy with the same constants: the third
alternative is not needed. -/
theorem recordTrichotomy_of_linearDichotomy {T : WidthTower} (h : T.LinearDichotomy) {C : ℝ}
    (hC : 0 < C) : ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧ RecordTrichotomy T C c A := by
  obtain ⟨c, hc, A, hA, hamp⟩ := h C hC
  exact ⟨c, A, hc, hA, fun k n _ => (hamp k n).elim Or.inl fun hj => Or.inr (Or.inl hj)⟩

/-- **At a record above the threshold the trichotomy forces a jump.** Let `c 2^{n₀} ≥ 2`. A record
level `m ≥ n₀` with `W_m > 2A/c` jumps by `C ≥ 2`: the amplification at the distance `n₀` would
give `2 W_m ≤ W_{m−n₀} + 2A/c ≤ W_m + 2A/c`, and the wave is excluded at a record. -/
theorem jumps_of_record {T : WidthTower} {C c A : ℝ} (hC : 2 ≤ C)
    (htri : RecordTrichotomy T C c A) {n₀ m : ℕ} (hn₀ : 2 ≤ c * 2 ^ n₀) (hm : n₀ ≤ m)
    (hr : IsRecord T m) (hW : 2 * A / c < T.width m) : T.Jumps C m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + n₀ := ⟨m - n₀, by omega⟩
  rcases htri k n₀ hr with h | h | h
  · exfalso
    have h1 := T.two_mul_le_of_amplifies hn₀ h
    have h2 : T.width k ≤ T.width (k + n₀) := by
      rcases Nat.eq_zero_or_pos n₀ with h0 | h0
      · subst h0
        simp
      · exact hr k (by omega)
    linarith
  · exact h
  · exact absurd h (not_wave_of_isRecord (by linarith) hr)

/-- **The record-level trichotomy gives the linear dichotomy.** If for every `C > 0` there are
`c > 0` and `A ≥ 0` such that the trichotomy with the error `A p` holds at all record levels, then
the linear dichotomy holds at all pairs of levels. -/
theorem linearDichotomy_of_recordTrichotomy (T : WidthTower)
    (h : ∀ C : ℝ, 0 < C → ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧ RecordTrichotomy T C c A) :
    T.LinearDichotomy := by
  intro C hC
  by_cases hb : T.APrioriBounds
  · exact hb.linearDichotomy C hC
  obtain ⟨c, A, hc, hA, htri⟩ := h (max C 2) (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hC2 : 2 ≤ max C 2 := le_max_right _ _
  obtain ⟨n₀, -, hn₀⟩ := WidthTower.exists_two_le_mul_two_pow hc
  set L : ℝ := max (2 * A / c) (∑ j ∈ range n₀, T.width j) with hL
  have hunb : ∃ m, L < T.width m := by
    by_contra hcon
    push_neg at hcon
    exact hb ⟨L, hcon⟩
  classical
  set ms : ℕ := Nat.find hunb with hms
  have hmsL : L < T.width ms := Nat.find_spec hunb
  have hbelow : ∀ j < ms, T.width j ≤ L := fun j hj => not_lt.1 (Nat.find_min hunb hj)
  have hrec0 : IsRecord T ms := fun j hj => (hbelow j hj).trans hmsL.le
  have hn₀ms : n₀ ≤ ms := by
    by_contra hlt
    push_neg at hlt
    have h1 : T.width ms ≤ ∑ j ∈ range n₀, T.width j :=
      Finset.single_le_sum (f := fun j => T.width j) (fun j _ => (T.width_pos j).le)
        (Finset.mem_range.2 hlt)
    have h2 : (∑ j ∈ range n₀, T.width j) ≤ L := le_max_right _ _
    linarith
  have hT : 2 * A / c ≤ L := le_max_left _ _
  -- from the first record above the threshold on, every level is a record that jumps
  have key : ∀ t : ℕ, IsRecord T (ms + t) ∧ L < T.width (ms + t) := by
    intro t
    induction t with
    | zero => exact ⟨hrec0, hmsL⟩
    | succ t ih =>
      obtain ⟨hr, hW⟩ := ih
      have hj : T.Jumps (max C 2) (ms + t) :=
        jumps_of_record hC2 htri hn₀ (by omega) hr (lt_of_le_of_lt hT hW)
      unfold WidthTower.Jumps at hj
      have hpos := T.width_pos (ms + t)
      have h1 : T.width (ms + t) < T.width (ms + t + 1) := by nlinarith
      refine ⟨fun j hj' => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 (by omega : j < ms + t + 1) with hlt | heq
        · exact (hr j hlt).trans h1.le
        · rw [heq]; exact h1.le
      · have : ms + (t + 1) = ms + t + 1 := by ring
        rw [this]
        linarith
  refine ⟨1, one_pos, ∑ j ∈ range ms, T.width j,
    Finset.sum_nonneg fun j _ => (T.width_pos j).le, fun k n => ?_⟩
  by_cases hkn : k + n < ms
  · left
    have h1 : T.width (k + n) ≤ ∑ j ∈ range ms, T.width j :=
      Finset.single_le_sum (f := fun j => T.width j) (fun j _ => (T.width_pos j).le)
        (Finset.mem_range.2 hkn)
    have hp : (0 : ℝ) ≤ (T.period k n : ℝ) := Nat.cast_nonneg _
    have hwk := T.width_pos k
    unfold WidthTower.Amplifies
    simp only
    nlinarith [mul_nonneg hp (sub_nonneg.2 h1)]
  · right
    obtain ⟨t, ht⟩ : ∃ t, k + n = ms + t := ⟨k + n - ms, by omega⟩
    have hr := key t
    have hj : T.Jumps (max C 2) (ms + t) :=
      jumps_of_record hC2 htri hn₀ (by omega) hr.1 (lt_of_le_of_lt hT hr.2)
    rw [ht]
    unfold WidthTower.Jumps at hj ⊢
    have hpos := T.width_pos (ms + t)
    calc C * T.width (ms + t) ≤ max C 2 * T.width (ms + t) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
      _ ≤ T.width (ms + t + 1) := hj

/-- **The linear dichotomy is the record-level trichotomy.** The restriction to the record levels
and the third alternative cost nothing: the two statements are equivalent for every tower. -/
theorem linearDichotomy_iff_recordTrichotomy (T : WidthTower) :
    T.LinearDichotomy ↔
      ∀ C : ℝ, 0 < C → ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧ RecordTrichotomy T C c A :=
  ⟨fun h _ hC => recordTrichotomy_of_linearDichotomy h hC, linearDichotomy_of_recordTrichotomy T⟩

/-- **A priori bounds from the record-level trichotomy and a jump cap.** -/
theorem aPrioriBounds_of_recordTrichotomy (T : WidthTower) {C₀ B₀ : ℝ} (hC : 0 < C₀)
    (hJ : T.JumpCap C₀ B₀)
    (h : ∀ C : ℝ, 0 < C → ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧ RecordTrichotomy T C c A) :
    T.APrioriBounds :=
  T.aPrioriBounds_of_jumpCap hC hJ (linearDichotomy_of_recordTrichotomy T h)

end

end MLC.Research.WD2
