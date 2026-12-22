import Mlc.Research.RecordArgument

/-!
# Uniform a priori bounds along a finite chain of levels

The virtual levels of Problem 4.4 form a *finite* chain `M(0) ⊋ M(1) ⊋ ⋯ ⊋ M(n+1)` (Dudko,
arXiv:2512.24171, §4.5), whose length `n + 1` is unbounded in the first subcase. An a priori bound
for the chain has to be uniform in the length. `Mlc/Research/RecordArgument.lean` proves the a priori
bounds of an *infinite* tower; the recursion there stops a chain of jumps by a contradiction with an
exponential bound `W_k ≤ A Δ^k` that holds at every level, and the bound `M` that it gives does not
depend on `A` and `Δ`. For a chain that does not extend by the same lemmas (below the level `M(n+1)`
begin the actual levels, where other lemmas act) the absolute exponential bound is too weak, and the
form that the record argument needs is the *relative* one,
`W_{s'} ≤ K (1 + W_s) Δ^{s' - s}` on stretches of small relative period: the bound of `V.2.3`.

This module proves, for a tower `T` and a length `L`, with no hypothesis on the levels beyond `L`:

* **`chain_bound`**. The relative exponential bound on the stretches of relative period at most `P₀`,
  the cap on the jumps at the levels of relative period above `P₀`, and the *halving or jump*
  alternative at one distance `n₀` give an explicit bound for `W_s`, `s ≤ L`, that does not depend on
  `L`: it depends on the constants and on the first `n₀` widths only. The three regimes occur at
  once: a stretch may be of bounded period (virtual bounded type), contain levels of large period
  (virtual near-neutral), or mix them in any order.
* **`aPrioriBounds_of_relExp`**: the infinite tower, as the limit `L → ∞`, with no case split and no
  supply of levels of large period.
* **`HalvingOrJump`** is the one form of the dichotomy that the argument uses; it follows from the
  linear dichotomy (`halving_of_linearDichotomy`), from the dichotomy with a period-dependent error
  for bounded relative periods (`halving_of_dichotomy`), and from stacked annuli
  (`WV1Stack.lean`).
* **`not_chain_bound_of_absolute`**: the relative form cannot be replaced by the absolute one. For
  every `B` there is a tower and a length `L` with `W_s ≤ 2^s` for all `s`, the halving alternative
  at distance `1` at every level inside the chain and relative periods `2`, and `W_L > B`.

The widths are the abstract positive numbers of `Mlc/Research/Degeneration.lean`; nothing here
defines a modulus. What is not proved: that the virtual widths satisfy the relative exponential
bound, the cap or the dichotomy (those are the open lemmas `V.2.3`, `V.4`, `V.5`).
-/

namespace MLC.Research.WV1

open Finset

noncomputable section

/-- **Halving or jump at one distance.** For every level `k` with `k + n₀ < L`, either the
degeneration at the level `k + n₀` is at most half of that at `k` up to the additive constant `E₁`,
or it jumps by the factor `C` at `k + n₀`. -/
def HalvingOrJump (T : WidthTower) (C E₁ : ℝ) (n₀ L : ℕ) : Prop :=
  ∀ k, k + n₀ < L → 2 * T.width (k + n₀) ≤ T.width k + E₁ ∨ T.Jumps C (k + n₀)

/-- The first threshold of the record argument: it dominates the additive constant, the ceiling
divided by the jump factor, the first `n₀` widths, and `1`. -/
def chainM (T : WidthTower) (n₀ : ℕ) (E₁ B₀ C : ℝ) : ℝ :=
  max (max (max E₁ (B₀ / C)) (∑ j ∈ range n₀, |T.width j|)) 1

/-- The bound for the first level that exceeds the threshold `M`. -/
def chainB₁ (M C₀ B₀ K Δ : ℝ) : ℝ := max (max B₀ (C₀ * M)) (K * (1 + M) * Δ)

/-- The bound along the chain: the threshold, the bound of the first exceeding level, and the
growth of the last `j₀` levels from it. -/
def chainBound (M B₁ K Δ : ℝ) (j₀ : ℕ) : ℝ :=
  max (max M B₁) (K * (1 + B₁) * Δ ^ j₀)

/-- **A chain of jumps from a first exceedance.** Let `m ≥ n₀` be a level above the threshold `M`
with all earlier levels at most `M`. If the halving alternative fails at the levels of the chain, the
levels `m, m + 1, …` jump, each by the factor `C`, they have relative period at most `P₀` (the cap
forbids the jump from a level of larger period), and each is above all earlier ones. -/
theorem chain_jumps (T : WidthTower) {L n₀ P₀ m : ℕ} {C₀ B₀ C E₁ M : ℝ}
    (hC : max C₀ 2 ≤ C) (hn₀ : 0 < n₀)
    (hcap : ∀ m, m < L → P₀ < T.rel m → T.Jumps C₀ m → T.width (m + 1) ≤ B₀)
    (hhalf : HalvingOrJump T C E₁ n₀ L) (hE : E₁ ≤ M) (hB : B₀ / C ≤ M)
    (hnm : n₀ ≤ m) (hm : M < T.width m) (hrec : ∀ i < m, T.width i ≤ M) :
    ∀ j, m + j ≤ L → (∀ i, m ≤ i → i < m + j → T.rel i ≤ P₀) ∧
      C ^ j * T.width m ≤ T.width (m + j) ∧ M < T.width (m + j) ∧
      ∀ i < m + j, T.width i < T.width (m + j) := by
  have hC2 : 2 ≤ C := le_trans (le_max_right _ _) hC
  have hC0 : C₀ ≤ C := le_trans (le_max_left _ _) hC
  have hCpos : 0 < C := by linarith
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun i h1 h2 => absurd h2 (by omega), by simp, by simpa using hm, fun i hi => ?_⟩
    have := hrec i (by simpa using hi)
    simpa using lt_of_le_of_lt this hm
  | succ j ih =>
    intro hjL
    obtain ⟨hsmall, hpow, hMm', hrecm'⟩ := ih (by omega)
    have hwpos : 0 < T.width (m + j) := T.width_pos _
    have hmL : m + j < L := by omega
    have hk : m + j - n₀ + n₀ = m + j := Nat.sub_add_cancel (by omega)
    have hcase := hhalf (m + j - n₀) (by omega)
    rw [hk] at hcase
    have hjump : T.Jumps C (m + j) := by
      rcases hcase with h | h
      · exfalso
        have h1 : T.width (m + j - n₀) < T.width (m + j) := hrecm' _ (by omega)
        linarith
      · exact h
    have hjump' : C * T.width (m + j) ≤ T.width (m + j + 1) := hjump
    have hrel : T.rel (m + j) ≤ P₀ := by
      by_contra hnot
      push Not at hnot
      have hJ₀ : T.Jumps C₀ (m + j) := by
        show C₀ * T.width (m + j) ≤ T.width (m + j + 1)
        have := mul_le_mul_of_nonneg_right hC0 hwpos.le
        linarith
      have hcapm := hcap (m + j) hmL hnot hJ₀
      have h5 : B₀ ≤ C * M := by
        have := (div_le_iff₀ hCpos).1 hB
        linarith
      have h6 : C * M < C * T.width (m + j) := mul_lt_mul_of_pos_left hMm' hCpos
      linarith
    have hstep : T.width (m + j) < T.width (m + j + 1) := by
      have := mul_le_mul_of_nonneg_right hC2 hwpos.le
      linarith
    refine ⟨fun i h1 h2 => ?_, ?_, ?_, fun i hi => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i < m + j + 1) with hlt | heq
      · exact hsmall i h1 hlt
      · rw [heq]; exact hrel
    · calc C ^ (j + 1) * T.width m = C * (C ^ j * T.width m) := by ring
        _ ≤ C * T.width (m + j) := mul_le_mul_of_nonneg_left hpow hCpos.le
        _ ≤ T.width (m + (j + 1)) := by
          have e : m + (j + 1) = m + j + 1 := by omega
          rw [e]
          exact hjump'
    · have e : m + (j + 1) = m + j + 1 := by omega
      rw [e]
      linarith
    · have e : m + (j + 1) = m + j + 1 := by omega
      rw [e]
      rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i < m + j + 1) with hlt | heq
      · exact lt_trans (hrecm' i hlt) hstep
      · rw [heq]; exact hstep

/-- **Uniform a priori bounds along a finite chain.** Let `T` be a tower and `L` a length. Assume
on the levels `s ≤ L`:

* the relative exponential bound on the stretches of relative period at most `P₀`:
  `W_{s'} ≤ K (1 + W_s) Δ^{s' - s}`;
* the cap: a jump by `C₀` at a level `m < L` of relative period above `P₀` lands below `B₀`;
* the halving or jump alternative at the distance `n₀ > 0`, for the factor `C`, where
  `C ≥ max C₀ 2`, `C > Δ`, and `2 K < (C/Δ)^{j₀}`.

Then `W_s ≤ chainBound …` for every `s ≤ L`. The bound depends on the constants and on the first `n₀`
widths, and not on `L`. -/
theorem chain_bound (T : WidthTower) {L n₀ j₀ P₀ : ℕ} {C₀ B₀ K Δ C E₁ : ℝ}
    (hC₀ : 0 < C₀) (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hn₀ : 0 < n₀)
    (hC : max C₀ 2 ≤ C) (hCΔ : Δ < C) (hj₀ : 2 * K < (C / Δ) ^ j₀)
    (hexp : ∀ s s' : ℕ, s ≤ s' → s' ≤ L → (∀ i, s ≤ i → i < s' → T.rel i ≤ P₀) →
      T.width s' ≤ K * (1 + T.width s) * Δ ^ (s' - s))
    (hcap : ∀ m, m < L → P₀ < T.rel m → T.Jumps C₀ m → T.width (m + 1) ≤ B₀)
    (hhalf : HalvingOrJump T C E₁ n₀ L) :
    ∀ s, s ≤ L → T.width s ≤
      chainBound (chainM T n₀ E₁ B₀ C) (chainB₁ (chainM T n₀ E₁ B₀ C) C₀ B₀ K Δ) K Δ j₀ := by
  have hC2 : 2 ≤ C := le_trans (le_max_right _ _) hC
  have hCpos : 0 < C := by linarith
  have hΔpos : 0 < Δ := by linarith
  have hK0 : 0 ≤ K := by linarith
  set M := chainM T n₀ E₁ B₀ C with hMdef
  set B₁ := chainB₁ M C₀ B₀ K Δ with hB₁def
  have hM1 : 1 ≤ M := le_max_right _ _
  have hME : E₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hMB : B₀ / C ≤ M :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hMS : ∑ j ∈ range n₀, |T.width j| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMB' : M ≤ chainBound M B₁ K Δ j₀ :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hB₁B : B₁ ≤ chainBound M B₁ K Δ j₀ :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  intro s hs
  classical
  by_cases hex : ∃ t, t ≤ L ∧ M < T.width t
  · set m := Nat.find hex with hmdef
    have hm : m ≤ L ∧ M < T.width m := Nat.find_spec hex
    have hrec : ∀ i < m, T.width i ≤ M := by
      intro i hi
      have := Nat.find_min hex hi
      push Not at this
      exact this (by omega)
    have hnm : n₀ ≤ m := by
      by_contra hlt
      push Not at hlt
      have h1 : |T.width m| ≤ ∑ j ∈ range n₀, |T.width j| :=
        Finset.single_le_sum (f := fun j => |T.width j|) (fun j _ => abs_nonneg _)
          (mem_range.mpr hlt)
      have h3 : T.width m ≤ |T.width m| := le_abs_self _
      linarith [hm.2]
    have hjumps := chain_jumps T (L := L) hC hn₀ hcap hhalf hME hMB hnm hm.2 hrec
    have hwm : 0 < T.width m := T.width_pos m
    -- the chain of jumps is short
    have hshort : L - m < j₀ := by
      by_contra hge
      push Not at hge
      obtain ⟨hsm, hpow, -, -⟩ := hjumps (L - m) (by omega)
      have hmL : m + (L - m) = L := by omega
      rw [hmL] at hpow hsm
      have hexp' := hexp m L hm.1 le_rfl (fun i h1 h2 => hsm i h1 (by omega))
      have h1 : 1 + T.width m ≤ 2 * T.width m := by linarith [hm.2]
      have h2 : C ^ (L - m) * T.width m ≤ 2 * K * Δ ^ (L - m) * T.width m := by
        calc C ^ (L - m) * T.width m ≤ T.width L := hpow
          _ ≤ K * (1 + T.width m) * Δ ^ (L - m) := hexp'
          _ ≤ K * (2 * T.width m) * Δ ^ (L - m) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left h1 hK0
          _ = 2 * K * Δ ^ (L - m) * T.width m := by ring
      have h3 : C ^ (L - m) ≤ 2 * K * Δ ^ (L - m) := le_of_mul_le_mul_right h2 hwm
      have h4 : (C / Δ) ^ (L - m) ≤ 2 * K := by
        rw [div_pow, div_le_iff₀ (pow_pos hΔpos _)]
        exact h3
      have h5 : (C / Δ) ^ j₀ ≤ (C / Δ) ^ (L - m) :=
        pow_le_pow_right₀ (by rw [one_le_div hΔpos]; exact hCΔ.le) hge
      linarith
    -- the first exceeding level is bounded
    have hmB₁ : T.width m ≤ B₁ := by
      obtain ⟨m₁, hm₁⟩ : ∃ m₁, m = m₁ + 1 := ⟨m - 1, by omega⟩
      have hw₁ : T.width m₁ ≤ M := hrec m₁ (by omega)
      have hw₁pos : 0 < T.width m₁ := T.width_pos m₁
      have hm₁L : m₁ < L := by omega
      by_cases hsmall : T.rel m₁ ≤ P₀
      · have := hexp m₁ m (by omega) hm.1 (fun i h1 h2 => by
          have : i = m₁ := by omega
          rw [this]; exact hsmall)
        have e : m - m₁ = 1 := by omega
        rw [e, pow_one] at this
        have h2 : K * (1 + T.width m₁) * Δ ≤ K * (1 + M) * Δ := by
          apply mul_le_mul_of_nonneg_right _ hΔpos.le
          exact mul_le_mul_of_nonneg_left (by linarith) hK0
        exact le_trans (le_trans this h2) (le_max_right _ _)
      · push Not at hsmall
        by_cases hj : T.Jumps C₀ m₁
        · have := hcap m₁ hm₁L hsmall hj
          rw [← hm₁] at this
          exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
        · have hj' : ¬ C₀ * T.width m₁ ≤ T.width (m₁ + 1) := hj
          push Not at hj'
          rw [← hm₁] at hj'
          have h2 : C₀ * T.width m₁ ≤ C₀ * M := mul_le_mul_of_nonneg_left hw₁ hC₀.le
          exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
    by_cases hsm : s < m
    · exact le_trans (hrec s hsm) hMB'
    · push Not at hsm
      obtain ⟨hsmall, -, -, -⟩ := hjumps (s - m) (by omega)
      have hsmL : m + (s - m) = s := by omega
      rw [hsmL] at hsmall
      have hexp' := hexp m s hsm hs (fun i h1 h2 => hsmall i h1 h2)
      have hΔj : Δ ^ (s - m) ≤ Δ ^ j₀ := pow_le_pow_right₀ hΔ (by omega)
      have hB₁pos : 0 ≤ B₁ := le_trans (by linarith) hmB₁
      calc T.width s ≤ K * (1 + T.width m) * Δ ^ (s - m) := hexp'
        _ ≤ K * (1 + B₁) * Δ ^ (s - m) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) hK0
        _ ≤ K * (1 + B₁) * Δ ^ j₀ :=
          mul_le_mul_of_nonneg_left hΔj (by positivity)
        _ ≤ chainBound M B₁ K Δ j₀ := le_max_right _ _
  · push Not at hex
    exact le_trans (hex s hs) hMB'

/-- **No case split.** A tower that satisfies, at every level, the relative exponential bound on the
stretches of relative period at most `P₀`, the cap above `P₀`, and the halving or jump alternative
at one distance has bounded degeneration, whatever its relative periods are: bounded, unbounded, or
mixed in any order. No supply of levels of large relative period is assumed. -/
theorem aPrioriBounds_of_relExp (T : WidthTower) {n₀ j₀ P₀ : ℕ} {C₀ B₀ K Δ C E₁ : ℝ}
    (hC₀ : 0 < C₀) (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hn₀ : 0 < n₀)
    (hC : max C₀ 2 ≤ C) (hCΔ : Δ < C) (hj₀ : 2 * K < (C / Δ) ^ j₀)
    (hexp : ∀ s s' : ℕ, s ≤ s' → (∀ i, s ≤ i → i < s' → T.rel i ≤ P₀) →
      T.width s' ≤ K * (1 + T.width s) * Δ ^ (s' - s))
    (hcap : ∀ m, P₀ < T.rel m → T.Jumps C₀ m → T.width (m + 1) ≤ B₀)
    (hhalf : ∀ k, 2 * T.width (k + n₀) ≤ T.width k + E₁ ∨ T.Jumps C (k + n₀)) :
    T.APrioriBounds := by
  refine ⟨chainBound (chainM T n₀ E₁ B₀ C) (chainB₁ (chainM T n₀ E₁ B₀ C) C₀ B₀ K Δ) K Δ j₀,
    fun s => ?_⟩
  exact chain_bound T (L := s) hC₀ hK hΔ hn₀ hC hCΔ hj₀
    (fun a b hab _ hs => hexp a b hab hs) (fun m _ h1 h2 => hcap m h1 h2)
    (fun k _ => hhalf k) s le_rfl

/-! ### Where the halving alternative comes from -/

/-- The linear dichotomy gives the halving or jump alternative at one distance, for every factor. -/
theorem halving_of_linearDichotomy {T : WidthTower} (hD : T.LinearDichotomy) {C : ℝ}
    (hC : 0 < C) : ∃ (n₀ : ℕ) (E₁ : ℝ), 0 < n₀ ∧ ∀ k, 2 * T.width (k + n₀) ≤ T.width k + E₁ ∨
      T.Jumps C (k + n₀) := by
  obtain ⟨c, hc, A, -, hE⟩ := hD C hC
  obtain ⟨n₀, hn₀, hcn⟩ := WidthTower.exists_two_le_mul_two_pow hc
  refine ⟨n₀, 2 * A / c, hn₀, fun k => ?_⟩
  rcases hE k n₀ with h | h
  · exact Or.inl (T.two_mul_le_of_amplifies hcn h)
  · exact Or.inr h

/-- For towers of bounded relative periods the dichotomy with a period-dependent error gives the
halving or jump alternative at one distance, for every factor: only the finitely many periods up to
`P ^ n₀` occur. -/
theorem halving_of_dichotomy {T : WidthTower} {P : ℕ} (hP : ∀ k, T.rel k ≤ P)
    (hD : T.Dichotomy) {C : ℝ} (hC : 0 < C) :
    ∃ (n₀ : ℕ) (E₁ : ℝ), 0 < n₀ ∧ ∀ k, 2 * T.width (k + n₀) ≤ T.width k + E₁ ∨
      T.Jumps C (k + n₀) := by
  obtain ⟨c, hc, E, hE⟩ := hD C hC
  obtain ⟨n₀, hn₀, hcn⟩ := WidthTower.exists_two_le_mul_two_pow hc
  refine ⟨n₀, ∑ p ∈ range (P ^ n₀ + 1), |E p|, hn₀, fun k => ?_⟩
  rcases hE k n₀ with h | h
  · left
    unfold WidthTower.Amplifies at h
    have hle : T.period k n₀ ≤ P ^ n₀ := T.period_le_pow hP k n₀
    have h1 : |E (T.period k n₀)| ≤ ∑ p ∈ range (P ^ n₀ + 1), |E p| :=
      Finset.single_le_sum (f := fun p => |E p|) (fun p _ => abs_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le hle))
    have h2 : E (T.period k n₀) ≤ ∑ p ∈ range (P ^ n₀ + 1), |E p| := (le_abs_self _).trans h1
    have hp : (2 : ℝ) ^ n₀ ≤ (T.period k n₀ : ℝ) := by exact_mod_cast T.two_pow_le_period k n₀
    have hcp : 2 ≤ c * (T.period k n₀ : ℝ) :=
      hcn.trans (mul_le_mul_of_nonneg_left hp hc.le)
    have hw : 0 < T.width (k + n₀) := T.width_pos _
    have h3 := mul_le_mul_of_nonneg_right hcp hw.le
    linarith
  · exact Or.inr h

/-! ### The relative form cannot be replaced by the absolute one -/

/-- The tower with relative periods `2`, widths `1` below the level `L`, and `2^L` from `L` on. -/
def stepTower (L : ℕ) : WidthTower where
  rel := fun _ => 2
  two_le := fun _ => le_rfl
  kind := fun _ => LevelKind.satellite
  width := fun s => if s < L then 1 else (2 : ℝ) ^ L
  width_pos := fun s => by split_ifs <;> positivity

theorem stepTower_width_le (L s : ℕ) : (stepTower L).width s ≤ 1 * 2 ^ s := by
  show (if s < L then (1 : ℝ) else (2 : ℝ) ^ L) ≤ 1 * 2 ^ s
  split_ifs with h
  · rw [one_mul]; exact one_le_pow₀ (by norm_num)
  · rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (not_lt.mp h)

theorem stepTower_halving (L : ℕ) (C : ℝ) :
    HalvingOrJump (stepTower L) C 1 1 L := by
  intro k hk
  left
  have h1 : (stepTower L).width (k + 1) = 1 := by
    show (if k + 1 < L then (1 : ℝ) else (2 : ℝ) ^ L) = 1
    rw [ite_eq_left hk]
  have h2 : (stepTower L).width k = 1 := by
    show (if k < L then (1 : ℝ) else (2 : ℝ) ^ L) = 1
    rw [ite_eq_left (by omega)]
  rw [h1, h2]
  norm_num

/-- **The absolute exponential bound does not give a bound uniform in the length.** For every `B`
there is a tower and a length `L` such that all widths satisfy the absolute bound `W_s ≤ 2^s`, all
relative periods are `2` (so the cap is vacuous), the halving alternative holds at distance `1` at
every level inside the chain, and the degeneration at the last level `L` exceeds `B`. -/
theorem not_chain_bound_of_absolute (B : ℝ) :
    ∃ (T : WidthTower) (L : ℕ), (∀ s, T.width s ≤ 1 * 2 ^ s) ∧ (∀ s, T.rel s = 2) ∧
      HalvingOrJump T 3 1 1 L ∧ B < T.width L := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  refine ⟨stepTower L, L, stepTower_width_le L, fun _ => rfl, stepTower_halving L 3, ?_⟩
  show B < (if L < L then (1 : ℝ) else (2 : ℝ) ^ L)
  rw [ite_eq_right (lt_irrefl L)]
  exact hL

end

end MLC.Research.WV1
