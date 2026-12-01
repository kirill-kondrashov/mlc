import Mlc.Research.RecordArgument

/-!
# The deep-doubling lemma and its minimal hypotheses (node G.3.2.1)

Route B of the problem tree (Dudko–Lyubich, arXiv:2210.09280, §1.6, Remark 1.8) closes the neutral
proof by an inductive argument that goes in the direction *opposite* to Kahn's: high degeneration
`K ≥ 𝐊` at a level forces a degeneration `≥ 2 K` at a deeper level, and the iteration contradicts
the qualitative finiteness of the Siegel disk. This module proves, for real sequences and for the
towers of `Mlc/Research/Degeneration.lean`, the abstract lemma and its variants.

* `lt_of_forwardDoubling`: if `w` is bounded and every level with `w m ≥ K` is followed by a level
  with `w n ≥ 2 w m`, then `w m < K` for all `m`. The factor `2` may be replaced by any `λ > 1`
  (`lt_of_forwardAmplification`). The constant `K` depends on the hypothesis only, and not on the
  qualitative bound: `family_lt_of_forwardDoubling`.
* Under forward doubling, boundedness is equivalent to the bound `K`
  (`aPrioriBounds_iff_lt_of_forwardDoubling`): the tower is either bounded with the absolute
  constant, or unbounded.
* Qualitative finiteness cannot be dropped (`exists_unbounded_forwardDoubling`), but it can be
  replaced by an exponential growth bound whose base is below the doubling rate per window
  (`lt_of_doubling_window_expBound`), or by the backward amplification of Kahn's record argument
  (`lt_of_forward_and_backward`).
* The neutral proof does not use the doubling at every level: the doubling with an absolute
  threshold holds on the tail of the tower, and the levels of the prefix (arbitrarily large
  partial quotients) are handled by an induction from deep to shallow levels
  (`lt_of_tail_and_persistence`, `lt_of_tail_doubling_persistence`).

What is not modelled: where the doubling comes from (the Snake-Lair and Calibration Lemmas of
the neutral case, the satellite amplification of problem node G.3.1.4.4) and where the qualitative
finiteness comes from. Nothing here is a statement about moduli.
-/

namespace MLC.Research.WG2

open Finset

noncomputable section

/-- Forward amplification by the factor `lam` above the threshold `K`: every level with value at
least `K` is followed by a deeper level whose value is at least `lam` times as large. -/
def ForwardAmplification (w : ℕ → ℝ) (K lam : ℝ) : Prop :=
  ∀ m, K ≤ w m → ∃ n, m < n ∧ lam * w m ≤ w n

/-- Forward doubling: the case of the factor `2`, the statement of node G.3.2.1. -/
def ForwardDoubling (w : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ m, K ≤ w m → ∃ n, m < n ∧ 2 * w m ≤ w n

theorem forwardDoubling_iff (w : ℕ → ℝ) (K : ℝ) :
    ForwardDoubling w K ↔ ForwardAmplification w K 2 := Iff.rfl

/-- Iterating the forward amplification `j` times multiplies the value by `lam ^ j`. -/
theorem ForwardAmplification.iterate {w : ℕ → ℝ} {K lam : ℝ} (hK : 0 < K) (hlam : 1 ≤ lam)
    (h : ForwardAmplification w K lam) (j : ℕ) {m : ℕ} (hm : K ≤ w m) :
    ∃ n, lam ^ j * w m ≤ w n := by
  induction j generalizing m with
  | zero => exact ⟨m, by simp⟩
  | succ j ih =>
    obtain ⟨n', -, hn'⟩ := h m hm
    have hw : 0 < w m := lt_of_lt_of_le hK hm
    have h1 : K ≤ w n' := by
      calc K ≤ w m := hm
        _ ≤ lam * w m := by nlinarith
        _ ≤ w n' := hn'
    obtain ⟨n, hn⟩ := ih h1
    refine ⟨n, ?_⟩
    have hl : 0 ≤ lam ^ j := pow_nonneg (by linarith) j
    calc lam ^ (j + 1) * w m = lam ^ j * (lam * w m) := by ring
      _ ≤ lam ^ j * w n' := mul_le_mul_of_nonneg_left hn' hl
      _ ≤ w n := hn

/-- **The deep-doubling lemma, with any amplification factor.** A bounded sequence in which every
value `≥ K` is followed by a deeper value at least `lam > 1` times as large stays below `K`. -/
theorem lt_of_forwardAmplification {w : ℕ → ℝ} {K lam : ℝ} (hK : 0 < K) (hlam : 1 < lam)
    (hb : ∃ B, ∀ n, w n ≤ B) (h : ForwardAmplification w K lam) : ∀ m, w m < K := by
  intro m
  by_contra hm
  push_neg at hm
  obtain ⟨B, hB⟩ := hb
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B / K) hlam
  obtain ⟨n, hn⟩ := h.iterate hK hlam.le j hm
  have hl : 0 ≤ lam ^ j := pow_nonneg (by linarith) j
  have h1 : lam ^ j * K ≤ lam ^ j * w m := mul_le_mul_of_nonneg_left hm hl
  have h2 : B < lam ^ j * K := by
    rw [div_lt_iff₀ hK] at hj
    exact hj
  linarith [hB n]

/-- **Node G.3.2.1 (the deep-doubling lemma).** Let `w n > 0` be bounded, let `K > 0`, and suppose
that `w m ≥ K` implies `w n ≥ 2 w m` for some `n > m`. Then `w m < K` for all `m`. -/
theorem lt_of_forwardDoubling {w : ℕ → ℝ} {K : ℝ} (hK : 0 < K) (hb : ∃ B, ∀ n, w n ≤ B)
    (h : ForwardDoubling w K) : ∀ m, w m < K :=
  lt_of_forwardAmplification hK (by norm_num) hb h

/-- **The uniform version.** If every sequence of a family is bounded (each by its own bound) and
satisfies the forward doubling with the same `K`, then every value of every sequence is below `K`:
the constant is independent of the sequence and of its qualitative bound. -/
theorem family_lt_of_forwardDoubling {ι : Type*} (w : ι → ℕ → ℝ) {K : ℝ} (hK : 0 < K)
    (hb : ∀ i, ∃ B, ∀ n, w i n ≤ B) (hd : ∀ i, ForwardDoubling (w i) K) :
    ∀ i m, w i m < K :=
  fun i => lt_of_forwardDoubling hK (hb i) (hd i)

/-- The deep-doubling lemma for the degeneration tower of `Mlc/Research/Degeneration.lean`. -/
theorem tower_width_lt_of_forwardDoubling (T : WidthTower) {K : ℝ} (hK : 0 < K)
    (hb : T.APrioriBounds) (h : ForwardDoubling T.width K) : ∀ m, T.width m < K :=
  lt_of_forwardDoubling hK hb h

/-- Under forward doubling at `K` a tower is bounded if and only if all its levels are below `K`:
the alternative is bounded with the absolute constant `K`, or unbounded. -/
theorem aPrioriBounds_iff_lt_of_forwardDoubling (T : WidthTower) {K : ℝ} (hK : 0 < K)
    (h : ForwardDoubling T.width K) : T.APrioriBounds ↔ ∀ m, T.width m < K :=
  ⟨fun hb => lt_of_forwardDoubling hK hb h, fun hlt => ⟨K, fun m => (hlt m).le⟩⟩

/-- The tower with relative periods `2` and widths `2 ^ k`. -/
def doublingTower : WidthTower where
  rel := fun _ => 2
  two_le := fun _ => le_rfl
  kind := fun _ => LevelKind.satellite
  width := fun k => 2 ^ k
  width_pos := fun k => by positivity

/-- **Qualitative finiteness cannot be dropped.** The tower of widths `2 ^ k` satisfies the forward
doubling at every threshold `K` (the next level doubles) and is unbounded: the doubling alone is
consistent with unbounded degeneration, which is why Route B needs a closure step. -/
theorem exists_unbounded_forwardDoubling (K : ℝ) :
    ∃ T : WidthTower, ForwardDoubling T.width K ∧ ¬ T.APrioriBounds := by
  refine ⟨doublingTower, fun m _ => ⟨m + 1, Nat.lt_succ_self m, ?_⟩, ?_⟩
  · show 2 * (2 : ℝ) ^ m ≤ 2 ^ (m + 1)
    rw [pow_succ]
    linarith
  · rintro ⟨B, hB⟩
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
    have := hB j
    change (2 : ℝ) ^ j ≤ B at this
    linarith

/-- **Qualitative finiteness replaced by an exponential growth bound.** If the amplification by the
factor `lam` occurs within a window of `N` levels, and the sequence grows at most like `A Δ ^ k`
with `Δ ^ N < lam`, then the sequence stays below `K`, with no qualitative bound assumed. For `N = 1`
this is the record argument for bounded relative periods
(`WidthTower.aPrioriBounds_of_expGrowth`, where a jump by `C > Δ` at a record excludes the
growth bound). -/
theorem lt_of_doubling_window_expBound {w : ℕ → ℝ} {K lam A Δ : ℝ} {N : ℕ} (hK : 0 < K)
    (hlam : 1 ≤ lam) (hΔ : 1 ≤ Δ) (hrate : Δ ^ N < lam) (hw : ∀ k, w k ≤ A * Δ ^ k)
    (h : ∀ m, K ≤ w m → ∃ n, m < n ∧ n ≤ m + N ∧ lam * w m ≤ w n) : ∀ m, w m < K := by
  have iter : ∀ j m, K ≤ w m → ∃ n, n ≤ m + j * N ∧ lam ^ j * w m ≤ w n := by
    intro j
    induction j with
    | zero => intro m _; exact ⟨m, by simp, by simp⟩
    | succ j ih =>
      intro m hm
      obtain ⟨n', -, hn'N, hn'⟩ := h m hm
      have hw0 : 0 < w m := lt_of_lt_of_le hK hm
      have h1 : K ≤ w n' := by
        calc K ≤ w m := hm
          _ ≤ lam * w m := by nlinarith
          _ ≤ w n' := hn'
      obtain ⟨n, hnN, hn⟩ := ih n' h1
      refine ⟨n, ?_, ?_⟩
      · calc n ≤ n' + j * N := hnN
          _ ≤ m + N + j * N := by omega
          _ = m + (j + 1) * N := by ring
      · have hl : 0 ≤ lam ^ j := pow_nonneg (by linarith) j
        calc lam ^ (j + 1) * w m = lam ^ j * (lam * w m) := by ring
          _ ≤ lam ^ j * w n' := mul_le_mul_of_nonneg_left hn' hl
          _ ≤ w n := hn
  intro m
  by_contra hm
  push_neg at hm
  have hΔ0 : 0 < Δ := by linarith
  have hΔN : 0 < Δ ^ N := pow_pos hΔ0 N
  have hr : 1 < lam / Δ ^ N := by
    rw [one_lt_div hΔN]
    exact hrate
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (A * Δ ^ m / K) hr
  obtain ⟨n, hnN, hn⟩ := iter j m hm
  have hl : 0 ≤ lam ^ j := pow_nonneg (by linarith) j
  have h1 : lam ^ j * K ≤ lam ^ j * w m := mul_le_mul_of_nonneg_left hm hl
  have hA : 0 < A := by
    have h0 := hw m
    have hp : 0 < Δ ^ m := pow_pos hΔ0 m
    by_contra hneg
    push_neg at hneg
    nlinarith
  have h2 : w n ≤ A * Δ ^ (m + j * N) :=
    (hw n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΔ hnN) hA.le)
  have h3 : (lam / Δ ^ N) ^ j * K ≤ A * Δ ^ m := by
    have e : lam ^ j * K ≤ A * Δ ^ (m + j * N) := by linarith
    have e2 : Δ ^ (m + j * N) = Δ ^ m * (Δ ^ N) ^ j := by rw [pow_add, pow_mul']
    have hΔj : 0 < (Δ ^ N) ^ j := pow_pos hΔN j
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hΔj]
    calc lam ^ j * K ≤ A * Δ ^ (m + j * N) := e
      _ = A * Δ ^ m * (Δ ^ N) ^ j := by rw [e2]; ring
  have h4 : A * Δ ^ m < (lam / Δ ^ N) ^ j * K := by
    rw [div_lt_iff₀ hK] at hj
    exact hj
  linarith

/-- **Qualitative finiteness replaced by the backward amplification of the record argument.** The
backward doubling `∀ n ≥ N, w n > C → ∃ m ∈ [n - N, n), 2 w n ≤ w m` (Kahn's "bad now, worse
earlier") already bounds the sequence (`bounded_of_exists_double_window`); together with the forward
doubling at the absolute threshold `K` it gives the bound `K`, with no qualitative hypothesis. The
backward half supplies the finiteness and may have thresholds that depend on the tower, the forward
half supplies the absolute constant. -/
theorem lt_of_forward_and_backward {w : ℕ → ℝ} {K : ℝ} (hK : 0 < K) (N : ℕ) (C : ℝ)
    (hC : 0 ≤ C)
    (hback : ∀ n, N ≤ n → C < w n → ∃ m, n - N ≤ m ∧ m < n ∧ 2 * w n ≤ w m)
    (hfwd : ForwardDoubling w K) : ∀ m, w m < K :=
  lt_of_forwardDoubling hK (bounded_of_exists_double_window w N C hC hback) hfwd

/-- **Induction from deep to shallow levels.** If the values are below `K` from the level `N` on, and
every value `≥ K` at a level is followed by a value `≥ K` at a deeper level (persistence of a
violation), then all values are below `K`. This is the abstract form of the induction of
Dudko–Lyubich (arXiv:2210.09280, Lemma 10.3) through the levels `m < N` that precede the golden-mean
tail: a violation at level `m` would persist to the deeper levels, where it is excluded. -/
theorem lt_of_tail_and_persistence {w : ℕ → ℝ} {K : ℝ} (N : ℕ) (htail : ∀ m, N ≤ m → w m < K)
    (hpers : ∀ m, K ≤ w m → ∃ n, m < n ∧ K ≤ w n) : ∀ m, w m < K := by
  have key : ∀ j m, N ≤ m + j → w m < K := by
    intro j
    induction j with
    | zero => intro m hm; exact htail m (by omega)
    | succ j ih =>
      intro m hm
      by_contra h
      push_neg at h
      obtain ⟨n, hmn, hn⟩ := hpers m h
      exact absurd (ih n (by omega)) (not_lt.2 hn)
  intro m
  exact key N m (by omega)

/-- **The neutral architecture of the absolute bound.** A bounded sequence with the forward doubling at
the threshold `K` from the level `N` on (the tail) and the persistence of a violation of `K` at the
levels below `N` (the prefix) stays below `K` at all levels. The threshold `N` may depend on the
sequence; `K` does not. -/
theorem lt_of_tail_doubling_persistence {w : ℕ → ℝ} {K : ℝ} (hK : 0 < K) (N : ℕ)
    (hb : ∃ B, ∀ n, w n ≤ B)
    (hdouble : ∀ m, N ≤ m → K ≤ w m → ∃ n, m < n ∧ 2 * w m ≤ w n)
    (hpers : ∀ m, m < N → K ≤ w m → ∃ n, m < n ∧ K ≤ w n) : ∀ m, w m < K := by
  have htail : ∀ m, N ≤ m → w m < K := by
    have h := lt_of_forwardDoubling (w := fun i => w (N + i)) hK
      (by obtain ⟨B, hB⟩ := hb; exact ⟨B, fun n => hB _⟩)
      (fun m hm => by
        obtain ⟨n, hmn, hn⟩ := hdouble (N + m) (by omega) hm
        refine ⟨n - N, by omega, ?_⟩
        have e : N + (n - N) = n := by omega
        show 2 * w (N + m) ≤ w (N + (n - N))
        rw [e]
        exact hn)
    intro m hm
    have e : N + (m - N) = m := by omega
    have := h (m - N)
    simpa only [e] using this
  refine lt_of_tail_and_persistence N htail (fun m hm => ?_)
  by_cases hmN : m < N
  · exact hpers m hmN hm
  · push_neg at hmN
    obtain ⟨n, hmn, hn⟩ := hdouble m hmN hm
    exact ⟨n, hmn, by linarith⟩

end

end MLC.Research.WG2
