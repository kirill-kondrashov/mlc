import Mlc.Research.RecordArgument

/-!
# The satellite pull-off alternative and the order of choice of its constants

Dudko–Lyubich (arXiv:2309.02107, §7, proof of Theorem 7.1) prove a priori bounds for all
infinitely renormalizable maps of bounded type by this scheme, which the survey (arXiv:2512.24171,
§4.3) summarises as "either (i) or (ii)". Fix the bound `p̄` of the relative periods. Choose `δ`
so small that `C_δ ≫ Δ_{p̄}` (the base of the Teichmüller contraction, Proposition 2.7), then the
depth `n ≫_{p̄, δ} 1` and the threshold `K ≫_{p̄, δ, n} 1`. Then, for a level `m` with
`W_m > K`: either (I) `W_{m - n} ≥ 2 W_m` or (II) `W_{m + 1} ≥ C_δ W_m`. The alternative (I) is
excluded at a record level, and the alternative (II) propagates, so `W_{m + j} ≥ C_δ^j W_m`, which
contradicts the bound `W_k = O(Δ^k)`.

This module formalizes that logic on a `WidthTower` of `Mlc/Research/Degeneration.lean`:

* `PullOff T n K₀ C`: the alternative (I) or (II) at all levels `m ≥ n` with `W_m > K₀`;
  `PullOffs T`: for every jump factor `C` there are `n` and `K₀`.
* `record_chain`: the record propagation (the alternative (I) is impossible at a record, the
  alternative (II) makes the next level a record).
* `aPrioriBounds_of_pullOff_expGrowth` and `aPrioriBounds_of_pullOff_cDelta`: bounded type. The
  exponential bound and a pull-off with a jump factor above its base give the bounds; the second form
  chooses `δ` from the base with `exists_delta_for_constant`.
* `aPrioriBounds_of_pullOffs_cap`: unbounded type. The pull-off alternatives with constants that do
  not depend on the relative periods, a cap on the jumps at the levels of relative period above `P₀`
  (Lemma G) and infinitely many such levels give the bounds, with no contraction at all.
* `pullOffs_of_linearDichotomy`: the linear dichotomy (Lemma D) gives the pull-off alternatives, so
  `PullOffs` is not stronger than Lemma D.
* `pullOffs_not_enough`: pull-off alternatives for every jump factor, with constants independent of
  the periods, together with the Teichmüller contraction and the linear dichotomy, do not give a
  priori bounds, and the degeneration is not exponentially bounded. This is the point at which the
  proof of Theorem 7.1 stops for unbounded relative periods: the base `Δ_{p̄}` of the contraction
  depends on the period bound `p̄`, so the factor `C_δ` cannot be chosen first; the cap G replaces
  the exponential bound.

Not proved: that the dynamical alternatives (I) and (II) hold, with constants independent of the
periods, for a satellite flower; the module models the widths only.
-/

namespace MLC.Research.WG1

open Finset MLC.Research

noncomputable section

/-- **The pull-off alternative** at the depth `n`, the threshold `K₀` and the jump factor `C`: at
every level `m ≥ n` with degeneration above `K₀`, either the level `m - n` has at least twice the
degeneration (alternative (I): vertical amplification, or a wave at the shallower level), or the
degeneration jumps by `C` at the level `m` (alternative (II): the purple family
`G ∖ G′` of width `C_δ W(G)` is the degeneration of the deeper level). -/
def PullOff (T : MLC.Research.WidthTower) (n : ℕ) (K₀ C : ℝ) : Prop :=
  ∀ m, n ≤ m → K₀ < T.width m → 2 * T.width m ≤ T.width (m - n) ∨ T.Jumps C m

/-- **The pull-off alternatives for every jump factor.** The depth `n` and the threshold `K₀` depend
on the factor `C = C_δ` (the choice of `δ` comes first) and on nothing else; in the source they also
depend on the bound `p̄` of the relative periods. -/
def PullOffs (T : MLC.Research.WidthTower) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ (n : ℕ) (K₀ : ℝ), PullOff T n K₀ C

/-- **Record propagation.** Let `m` be a level that exceeds `M` and all earlier levels, with
`m ≥ n`. If at every such record level `m'` the alternative (II) holds with `C ≥ 2` and the level
satisfies a property `Q`, then every later level is a record with the property `Q`, and
`W_{m + j} ≥ C^j W_m`. -/
theorem record_chain (w : ℕ → ℝ) (hpos : ∀ i, 0 < w i) {M C : ℝ} {n m : ℕ} (hC : 2 ≤ C)
    (Q : ℕ → Prop)
    (hstep : ∀ m', n ≤ m' → M < w m' → (∀ i < m', w i < w m') → Q m' ∧ C * w m' ≤ w (m' + 1))
    (hn : n ≤ m) (hM : M < w m) (hrec : ∀ i < m, w i < w m) :
    ∀ j : ℕ, Q (m + j) ∧ n ≤ m + j ∧ M < w (m + j) ∧ (∀ i < m + j, w i < w (m + j)) ∧
      C ^ j * w m ≤ w (m + j) := by
  intro j
  induction j with
  | zero =>
    obtain ⟨hQ, -⟩ := hstep m hn hM hrec
    exact ⟨by simpa using hQ, by simpa using hn, by simpa using hM, by simpa using hrec, by simp⟩
  | succ j ih =>
    obtain ⟨-, hn', hM', hrec', hgrow⟩ := ih
    obtain ⟨-, hjump⟩ := hstep (m + j) hn' hM' hrec'
    have hwpos : 0 < w (m + j) := hpos _
    have hlt : w (m + j) < w (m + j + 1) := by nlinarith
    have e : m + (j + 1) = m + j + 1 := by omega
    rw [e]
    have hrec'' : ∀ i < m + j + 1, w i < w (m + j + 1) := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact lt_trans (hrec' i h) hlt
      · rw [h]; exact hlt
    have hM'' : M < w (m + j + 1) := lt_trans hM' hlt
    obtain ⟨hQ'', -⟩ := hstep (m + j + 1) (by omega) hM'' hrec''
    refine ⟨hQ'', by omega, hM'', hrec'', ?_⟩
    calc C ^ (j + 1) * w m = C * (C ^ j * w m) := by ring
      _ ≤ C * w (m + j) := mul_le_mul_of_nonneg_left hgrow (by linarith)
      _ ≤ w (m + j + 1) := hjump

/-- At a record level, the first alternative of the pull-off is impossible. -/
theorem pullOff_jumps_at_record (T : MLC.Research.WidthTower) {n : ℕ} {K₀ C : ℝ}
    (h : PullOff T n K₀ C) {m : ℕ} (hn : n ≤ m) (hK : K₀ < T.width m)
    (hrec : ∀ i < m, T.width i < T.width m) : T.Jumps C m := by
  rcases h m hn hK with h1 | h1
  · exfalso
    have hw := T.width_pos m
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp only [Nat.sub_zero] at h1
      linarith
    · have := hrec (m - n) (by omega)
      linarith
  · exact h1

/-- The pull-off alternative for a jump factor holds for every smaller jump factor. -/
theorem PullOff.mono {T : MLC.Research.WidthTower} {n : ℕ} {K₀ C C' : ℝ} (h : PullOff T n K₀ C')
    (hC : C ≤ C') : PullOff T n K₀ C := by
  intro m hm hK
  rcases h m hm hK with h1 | h1
  · exact Or.inl h1
  · right
    have hw := T.width_pos m
    unfold MLC.Research.WidthTower.Jumps at h1 ⊢
    nlinarith

/-- **The pull-off alternatives for the factors `C_δ = (1 - δ)/δ` are the pull-off alternatives for
every factor.** If for every `δ ∈ (0, 1)` the alternative holds for the jump factor `(1 - δ)/δ` of
estimate (4.6), with `n` and `K₀` depending on `δ`, then `PullOffs T`: given `C`, take `δ = 1/(|C| + 2)`,
for which `C_δ ≥ C`. -/
theorem pullOffs_of_cDelta (T : MLC.Research.WidthTower)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ (n : ℕ) (K₀ : ℝ), PullOff T n K₀ ((1 - δ) / δ)) :
    PullOffs T := by
  intro C _
  have hδ0 : 0 < 1 / (|C| + 2) := by positivity
  have hδ1 : 1 / (|C| + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [abs_nonneg C]
  obtain ⟨n, K₀, hP⟩ := h _ hδ0 hδ1
  refine ⟨n, K₀, hP.mono ?_⟩
  have e : (1 - 1 / (|C| + 2)) / (1 / (|C| + 2)) = |C| + 1 := by
    field_simp
    ring
  rw [e]
  linarith [le_abs_self C]

/-- The first level that exceeds `M`, when the tower is unbounded. -/
theorem exists_first_record (T : MLC.Research.WidthTower) (M : ℝ) (hunb : ¬ T.APrioriBounds) :
    ∃ m, M < T.width m ∧ ∀ i < m, T.width i ≤ M := by
  have hunb' : ∃ k, M < T.width k := by
    by_contra h
    push_neg at h
    exact hunb ⟨M, h⟩
  classical
  refine ⟨Nat.find hunb', Nat.find_spec hunb', fun i hi => ?_⟩
  have := Nat.find_min hunb' hi
  push_neg at this
  exact this

/-- **A priori bounds from the pull-off alternative and the exponential bound** (bounded type, the
proof of Theorem 7.1 of Dudko–Lyubich in the model of widths). If the degeneration is bounded by
`A Δ^k` (the published Teichmüller contraction, Proposition 2.7) and the pull-off alternative holds
with a jump factor `C ≥ 2` that exceeds `Δ`, the tower has a priori bounds. -/
theorem aPrioriBounds_of_pullOff_expGrowth (T : MLC.Research.WidthTower) {n : ℕ} {K₀ C A Δ : ℝ}
    (hΔ : 0 < Δ) (hbound : ∀ k, T.width k ≤ A * Δ ^ k) (hC2 : 2 ≤ C) (hCΔ : Δ < C)
    (h : PullOff T n K₀ C) : T.APrioriBounds := by
  by_contra hunb
  set M : ℝ := max K₀ (∑ j ∈ range n, |T.width j|) with hMdef
  obtain ⟨m, hm, hbelow⟩ := exists_first_record T M hunb
  have hmn : n ≤ m := by
    by_contra hlt
    push_neg at hlt
    have h1 : |T.width m| ≤ ∑ j ∈ range n, |T.width j| :=
      Finset.single_le_sum (f := fun j => |T.width j|) (fun j _ => abs_nonneg _)
        (mem_range.mpr hlt)
    have h2 : ∑ j ∈ range n, |T.width j| ≤ M := le_max_right _ _
    have h3 : T.width m ≤ |T.width m| := le_abs_self _
    linarith
  have hrec : ∀ i < m, T.width i < T.width m := fun i hi => lt_of_le_of_lt (hbelow i hi) hm
  have hK₀M : K₀ ≤ M := le_max_left _ _
  have key := record_chain T.width T.width_pos hC2 (n := n) (M := M) (m := m) (fun _ => True)
    (fun m' hn' hM' hrec' =>
      ⟨trivial, pullOff_jumps_at_record T h hn' (lt_of_le_of_lt hK₀M hM') hrec'⟩)
    hmn hm hrec
  have hr : 1 < C / Δ := by
    rw [one_lt_div hΔ]
    exact hCΔ
  have hWm : 0 < T.width m := T.width_pos m
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (A * Δ ^ m / T.width m) hr
  obtain ⟨-, -, -, -, h6⟩ := key j
  have h8 := hbound (m + j)
  have hΔj : 0 < Δ ^ j := pow_pos hΔ j
  rw [div_pow, div_lt_div_iff₀ hWm hΔj] at hj
  have e : Δ ^ (m + j) = Δ ^ m * Δ ^ j := pow_add _ _ _
  rw [e] at h8
  have e2 : A * (Δ ^ m * Δ ^ j) = A * Δ ^ m * Δ ^ j := by ring
  linarith

/-- **The order of choice, explicitly** (bounded type). Let the degeneration be bounded by `A Δ^k`
and let the pull-off alternative hold for the jump factor `(1 - δ)/δ = C_δ` of estimate (4.6)
for every `δ ∈ (0, 1)`, with the depth `n` and the threshold `K₀` chosen after `δ`. Then `δ` is chosen
from `Δ` (so that `C_δ ≥ Δ + 2`), then `n` and `K₀`, and the tower has a priori bounds. -/
theorem aPrioriBounds_of_pullOff_cDelta (T : MLC.Research.WidthTower) {A Δ : ℝ} (hΔ : 0 < Δ)
    (hbound : ∀ k, T.width k ≤ A * Δ ^ k)
    (hδ : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ (n : ℕ) (K₀ : ℝ),
      PullOff T n K₀ ((1 - δ) / δ)) : T.APrioriBounds := by
  obtain ⟨δ, hδ0, hδ1, hΔδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Δ + 2 ≤ (1 - δ) / δ := by
    refine ⟨1 / (|Δ + 2| + 2), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith [abs_nonneg (Δ + 2)]
    · have h : (1 - 1 / (|Δ + 2| + 2)) / (1 / (|Δ + 2| + 2)) = |Δ + 2| + 1 := by
        field_simp
        ring
      rw [h]
      linarith [le_abs_self (Δ + 2)]
  obtain ⟨n, K₀, h⟩ := hδ δ hδ0 hδ1
  exact aPrioriBounds_of_pullOff_expGrowth T hΔ hbound (by linarith) (by linarith) h

/-- **A priori bounds from the pull-off alternatives and a cap, with no contraction** (unbounded
type). If the pull-off alternatives hold for every jump factor with constants that do not depend on
the relative periods, the jumps are capped at the levels of relative period above `P₀` (Lemma G),
and such levels occur arbitrarily deep, the tower has a priori bounds. At a record level the
alternative (I) is impossible, the alternative (II) is a jump, the cap forbids a jump at a large
period, so the record level has period at most `P₀`, and the next level is a record again: all later
levels have period at most `P₀`, which contradicts the supply of large levels. -/
theorem aPrioriBounds_of_pullOffs_cap (T : MLC.Research.WidthTower) {P₀ : ℕ} {C₀ B₀ : ℝ}
    (_hC₀ : 0 < C₀) (hPO : PullOffs T) (hL : T.LargePeriodJumpCap P₀ C₀ B₀)
    (hU : ∀ N : ℕ, ∃ k, N ≤ k ∧ P₀ < T.rel k) : T.APrioriBounds := by
  set C : ℝ := max C₀ 2 with hCdef
  have hC2 : 2 ≤ C := le_max_right _ _
  have hCC₀ : C₀ ≤ C := le_max_left _ _
  have hCpos : 0 < C := by linarith
  obtain ⟨n, K₀, h⟩ := hPO C hCpos
  by_contra hunb
  set M : ℝ := max (max K₀ (B₀ / C)) (∑ j ∈ range n, |T.width j|) with hMdef
  obtain ⟨m, hm, hbelow⟩ := exists_first_record T M hunb
  have hmn : n ≤ m := by
    by_contra hlt
    push_neg at hlt
    have h1 : |T.width m| ≤ ∑ j ∈ range n, |T.width j| :=
      Finset.single_le_sum (f := fun j => |T.width j|) (fun j _ => abs_nonneg _)
        (mem_range.mpr hlt)
    have h2 : ∑ j ∈ range n, |T.width j| ≤ M := le_max_right _ _
    have h3 : T.width m ≤ |T.width m| := le_abs_self _
    linarith
  have hrec : ∀ i < m, T.width i < T.width m := fun i hi => lt_of_le_of_lt (hbelow i hi) hm
  have hK₀M : K₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hBM : B₀ / C ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have key := record_chain T.width T.width_pos hC2 (n := n) (M := M) (m := m)
    (fun m' => T.rel m' ≤ P₀)
    (fun m' hn' hM' hrec' => by
      have hjump := pullOff_jumps_at_record T h hn' (lt_of_le_of_lt hK₀M hM') hrec'
      refine ⟨?_, hjump⟩
      by_contra hbig
      push_neg at hbig
      have hw := T.width_pos m'
      have hJ₀ : T.Jumps C₀ m' := by
        unfold MLC.Research.WidthTower.Jumps at hjump ⊢
        have := mul_le_mul_of_nonneg_right hCC₀ hw.le
        linarith
      have hcap := hL m' hbig hJ₀
      unfold MLC.Research.WidthTower.Jumps at hjump
      have h4 : C * T.width m' ≤ B₀ := le_trans hjump hcap
      have h5 : T.width m' ≤ B₀ / C := by
        rw [le_div_iff₀ hCpos, mul_comm]
        exact h4
      linarith)
    hmn hm hrec
  obtain ⟨k, hk, hkP⟩ := hU m
  have h1 := (key (k - m)).1
  rw [show m + (k - m) = k by omega] at h1
  omega

/-- **A priori bounds from the pull-off alternatives, the contraction at small periods and the cap at
large periods.** The order of choice of the survey, with the cap in place of the exponential bound.
Let `Δ` be the factor of the one-step Teichmüller contraction at the relative periods up to `P₀`,
and `C₀, B₀` the data of the cap at the periods above `P₀`. Choose `C = max C₀ (Δ + 1)` (so that
`C ≥ 2` after enlarging `Δ` by `1`; this is the choice of `δ`), then the depth `n` and the threshold
`K₀` of the pull-off for the jump factor `C`. At a record level the alternative (I) is impossible and
the alternative (II) is a jump by `C`: at a small period it contradicts the contraction, at a large
period it contradicts the cap. No supply of large levels is needed. -/
theorem aPrioriBounds_of_pullOffs_tails (T : MLC.Research.WidthTower) {P₀ : ℕ} {C₀ B₀ Δ : ℝ}
    (hPO : PullOffs T) (hΔ : ∀ k, T.rel k ≤ P₀ → T.width (k + 1) ≤ Δ * T.width k)
    (hL : T.LargePeriodJumpCap P₀ C₀ B₀) : T.APrioriBounds := by
  set C : ℝ := max (max C₀ (Δ + 1)) 2 with hCdef
  have hC2 : 2 ≤ C := le_max_right _ _
  have hCC₀ : C₀ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCΔ : Δ + 1 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCpos : 0 < C := by linarith
  obtain ⟨n, K₀, h⟩ := hPO C hCpos
  by_contra hunb
  set M : ℝ := max (max K₀ (B₀ / C)) (∑ j ∈ range n, |T.width j|) with hMdef
  obtain ⟨m, hm, hbelow⟩ := exists_first_record T M hunb
  have hmn : n ≤ m := by
    by_contra hlt
    push_neg at hlt
    have h1 : |T.width m| ≤ ∑ j ∈ range n, |T.width j| :=
      Finset.single_le_sum (f := fun j => |T.width j|) (fun j _ => abs_nonneg _)
        (mem_range.mpr hlt)
    have h2 : ∑ j ∈ range n, |T.width j| ≤ M := le_max_right _ _
    have h3 : T.width m ≤ |T.width m| := le_abs_self _
    linarith
  have hrec : ∀ i < m, T.width i < T.width m := fun i hi => lt_of_le_of_lt (hbelow i hi) hm
  have hK₀M : K₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hBM : B₀ / C ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hjump := pullOff_jumps_at_record T h hmn (lt_of_le_of_lt hK₀M hm) hrec
  have hw := T.width_pos m
  unfold MLC.Research.WidthTower.Jumps at hjump
  by_cases hsmall : T.rel m ≤ P₀
  · have h1 := hΔ m hsmall
    nlinarith
  · push_neg at hsmall
    have hJ₀ : T.Jumps C₀ m := by
      unfold MLC.Research.WidthTower.Jumps
      have := mul_le_mul_of_nonneg_right hCC₀ hw.le
      linarith
    have hcap := hL m hsmall hJ₀
    have h4 : C * T.width m ≤ B₀ := le_trans hjump hcap
    have h5 : T.width m ≤ B₀ / C := by
      rw [le_div_iff₀ hCpos, mul_comm]
      exact h4
    linarith

/-- **Lemma D gives the pull-off alternatives.** The linear dichotomy, with the additive error `A p`
linear in the period, gives for every jump factor `C` a depth `n` (with `c 2^n ≥ 4`) and a threshold
`K₀ = 2 A / c` such that a level with degeneration above `K₀` has either an earlier level at distance
`n` with at least twice the degeneration, or a jump by `C`. So `PullOffs` is implied by Lemma D. -/
theorem pullOffs_of_linearDichotomy (T : MLC.Research.WidthTower) (hD : T.LinearDichotomy) :
    PullOffs T := by
  intro C hC
  obtain ⟨c, hc, A, hA, hE⟩ := hD C hC
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 / c) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, 2 * A / c, fun m hmn hK => ?_⟩
  have hk : m - n + n = m := Nat.sub_add_cancel hmn
  have hw := T.width_pos m
  have hp : (2 : ℝ) ^ n ≤ (T.period (m - n) n : ℝ) := by
    exact_mod_cast T.two_pow_le_period (m - n) n
  have hp0 : 0 < (T.period (m - n) n : ℝ) := lt_of_lt_of_le (by positivity) hp
  have hcp : 4 ≤ c * (T.period (m - n) n : ℝ) := by
    have h1 : 4 < c * 2 ^ n := by
      rw [div_lt_iff₀ hc] at hn
      linarith
    calc (4 : ℝ) ≤ c * 2 ^ n := h1.le
      _ ≤ c * (T.period (m - n) n : ℝ) := mul_le_mul_of_nonneg_left hp hc.le
  rcases hE (m - n) n with h | h
  · left
    unfold MLC.Research.WidthTower.Amplifies at h
    rw [hk] at h
    have hcw : 2 * A < c * T.width m := by
      rw [div_lt_iff₀ hc] at hK
      linarith
    have h2 : (T.period (m - n) n : ℝ) * A ≤ (T.period (m - n) n : ℝ) * (c * T.width m / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hp0.le
    have h3 : 2 * T.width m ≤ (T.period (m - n) n : ℝ) * (c * T.width m / 2) := by
      have : 4 * T.width m ≤ c * (T.period (m - n) n : ℝ) * T.width m :=
        mul_le_mul_of_nonneg_right hcp hw.le
      nlinarith
    simp only at h
    nlinarith
  · right
    rw [hk] at h
    exact h

/-- **No exponential bound for the tower of widths `(k + 1)!`.** -/
theorem factTower_not_expGrowth : ¬ MLC.Research.WidthTower.factTower.ExpGrowth := by
  rintro ⟨A, Δ, hΔ, h⟩
  have hA : 1 ≤ A := by
    have h0 := h 0
    simpa [MLC.Research.WidthTower.factTower] using h0
  have hA0 : 0 < A := by linarith
  have ht : Filter.Tendsto (fun k : ℕ => Δ ^ (k + 1) / ((k + 1).factorial : ℝ)) Filter.atTop
      (nhds 0) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop Δ).comp (Filter.tendsto_add_atTop_nat 1)
  have hpos : 0 < Δ / A := by positivity
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
  have hfk : ((k + 1).factorial : ℝ) ≤ A * Δ ^ k := by
    have := h k
    simpa [MLC.Research.WidthTower.factTower] using this
  have hfpos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hlow : Δ / A ≤ Δ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    rw [div_le_div_iff₀ hA0 hfpos]
    calc Δ * ((k + 1).factorial : ℝ) ≤ Δ * (A * Δ ^ k) := mul_le_mul_of_nonneg_left hfk hΔ.le
      _ = Δ ^ (k + 1) * A := by ring
  linarith

/-- **Pull-off alternatives for every jump factor do not give a priori bounds without a uniform
contraction.** The tower of relative periods `k + 2` and widths `(k + 1)!` satisfies the pull-off
alternatives for every jump factor (with constants that depend on the factor only), the
one-step Teichmüller contraction at each bound of the relative periods and the linear dichotomy;
its degeneration is not exponentially bounded and it has no a priori bounds. The jump cap G
is the hypothesis that replaces the exponential bound
(`aPrioriBounds_of_pullOffs_cap`). -/
theorem pullOffs_not_enough :
    ∃ T : MLC.Research.WidthTower, PullOffs T ∧ T.Teichmuller ∧ T.LinearDichotomy ∧
      ¬ T.ExpGrowth ∧ ¬ T.APrioriBounds :=
  ⟨MLC.Research.WidthTower.factTower,
    pullOffs_of_linearDichotomy _ MLC.Research.WidthTower.factTower_linearDichotomy,
    MLC.Research.WidthTower.factTower_teichmuller,
    MLC.Research.WidthTower.factTower_linearDichotomy, factTower_not_expGrowth,
    MLC.Research.WidthTower.factTower_not_bounded⟩

end

end MLC.Research.WG1
