import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval

/-!
# The counting lemmas of Redkin's Part II

Source: D. Redkin, *Uniform shrinking of satellite copies at angles ±1/q* (Zenodo,
doi:10.5281/zenodo.25251537), §2.4 and §3. The preprint is a **claim** (AI-assisted, not
independently verified; `docs/redkin/README.md`), and its two analytic hypotheses (A), (B) are not
proved anywhere in the tree. This module proves the two purely arithmetic lemmas of §2–§3 that
use them only through their consequences, over real sequences, with no hypothesis about the
Mandelbrot set.

* `row_shape` is **Lemma 2.1 (shape of a row)**: if a positive entry of a row is always preceded
  by a full entry, then every entry that precedes a positive entry is full. So a row consists of
  full entries, at most one entry strictly between `0` and `t_j`, and then zeros
  (`row_shape_unique_partial`).
* `predecessor` is **Lemma 3.2 (predecessors)**: let `q_s ≤ f + C Σ_b S_b^{3/4}` (the bound (3.2)),
  where the terms are indexed by `b ∈ B`, each `b` has a chosen index `k b < s` with
  `s − k b ≤ C₀ log q_{k b}` and `S_b ≤ 2 q_{k b}`, and each index is chosen at most twice (the
  bounds (3.4)). If `q_s > 2 f` and every chosen `q_{k b}` is at least a threshold `M₀`, then there is
  an earlier index `k < s` with `s − k ≤ C₀ log q_k` and `q_s ≤ q_k^{7/8}`. The threshold depends
  on `C` and `C₀` only (`exists_threshold`).
-/

namespace MLC.Research.RedkinCounting

open Finset Real

/-- **Lemma 2.1 (shape of a row).** Let `y j ∈ [0, t j]` with `t j > 0` and suppose that a positive
entry is preceded by a full entry: `0 < y (j + 1) → y j = t j` for `j₀ ≤ j`. Then if `0 < y b`, every
entry `y a` with `j₀ ≤ a < b` is full. -/
theorem row_shape {y t : ℕ → ℝ} {j₀ : ℕ}
    (hstep : ∀ j, j₀ ≤ j → 0 < y (j + 1) → y j = t j) {a b : ℕ} (ha : j₀ ≤ a) (hab : a < b)
    (hb : 0 < y b) (hpos : ∀ j, 0 < t j) : y a = t a := by
  suffices h : ∀ d a b : ℕ, b - a = d → j₀ ≤ a → a < b → 0 < y b → y a = t a from
    h _ a b rfl ha hab hb
  intro d
  induction d with
  | zero => intro a b h _ hab _; omega
  | succ d ih =>
    intro a b hd ha hab hb
    by_cases h1 : a + 1 = b
    · subst h1
      exact hstep a ha hb
    · have hlt : a + 1 < b := by omega
      have hfull : y (a + 1) = t (a + 1) := ih (a + 1) b (by omega) (by omega) hlt hb
      exact hstep a ha (by rw [hfull]; exact hpos _)

/-- A row has at most one entry strictly between `0` and `t j`: if `y a` is strictly between, every
later entry vanishes (the entries are nonnegative). -/
theorem row_shape_unique_partial {y t : ℕ → ℝ} {j₀ : ℕ}
    (hstep : ∀ j, j₀ ≤ j → 0 < y (j + 1) → y j = t j) (hpos : ∀ j, 0 < t j)
    (hnn : ∀ j, 0 ≤ y j) {a b : ℕ} (ha : j₀ ≤ a) (hab : a < b)
    (hpart : y a < t a) : y b = 0 := by
  by_contra hne
  have hb : 0 < y b := lt_of_le_of_ne (hnn b) (Ne.symm hne)
  exact absurd (row_shape hstep ha hab hb hpos) (ne_of_lt hpart)

/-- The asymptotics behind Lemma 3.2: for every `A` and `A₀` there is a threshold `M₀` such that
`A (A₀ log M + 1) M^{3/4} ≤ M^{7/8}` for `M ≥ M₀`. -/
theorem exists_threshold (A A₀ : ℝ) (hA : 0 ≤ A) (hA₀ : 0 ≤ A₀) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      A * (A₀ * Real.log M + 1) * M ^ ((3 : ℝ) / 4) ≤ M ^ ((7 : ℝ) / 8) := by
  set K : ℝ := 16 * A * A₀ + A with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max 1 ((K + 1) ^ 16), le_max_left _ _, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hMpos : 0 < M := by linarith
  have hlog : Real.log M ≤ M ^ ((1 : ℝ) / 16) / ((1 : ℝ) / 16) :=
    Real.log_le_rpow_div hMpos.le (by norm_num)
  have hp1 : 1 ≤ M ^ ((1 : ℝ) / 16) := Real.one_le_rpow hM1 (by norm_num)
  have hm34 : M ^ ((3 : ℝ) / 4) ≤ M ^ ((13 : ℝ) / 16) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have e1 : M ^ ((1 : ℝ) / 16) * M ^ ((3 : ℝ) / 4) = M ^ ((13 : ℝ) / 16) := by
    rw [← Real.rpow_add hMpos]; norm_num
  have e2 : M ^ ((13 : ℝ) / 16) * M ^ ((1 : ℝ) / 16) = M ^ ((7 : ℝ) / 8) := by
    rw [← Real.rpow_add hMpos]; norm_num
  have h34nn : 0 ≤ M ^ ((3 : ℝ) / 4) := by positivity
  have hlog' : A₀ * Real.log M ≤ A₀ * (16 * M ^ ((1 : ℝ) / 16)) := by
    apply mul_le_mul_of_nonneg_left _ hA₀
    have h16 : M ^ ((1 : ℝ) / 16) / ((1 : ℝ) / 16) = 16 * M ^ ((1 : ℝ) / 16) := by field_simp
    rw [← h16]; exact hlog
  -- `A (A₀ log M + 1) M^{3/4} ≤ K M^{13/16}`
  have h1 : A * (A₀ * Real.log M + 1) * M ^ ((3 : ℝ) / 4) ≤
      K * M ^ ((13 : ℝ) / 16) := by
    have h2 : A * (A₀ * Real.log M + 1) ≤ A * (A₀ * (16 * M ^ ((1 : ℝ) / 16)) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hA
    have h3 : A * (A₀ * (16 * M ^ ((1 : ℝ) / 16)) + 1) * M ^ ((3 : ℝ) / 4) ≤
        (16 * A * A₀ * M ^ ((1 : ℝ) / 16) + A) * M ^ ((3 : ℝ) / 4) := by
      apply mul_le_mul_of_nonneg_right _ h34nn
      nlinarith
    have h4 : (16 * A * A₀ * M ^ ((1 : ℝ) / 16) + A) * M ^ ((3 : ℝ) / 4) ≤
        K * M ^ ((13 : ℝ) / 16) := by
      have h5 : 16 * A * A₀ * (M ^ ((1 : ℝ) / 16) * M ^ ((3 : ℝ) / 4)) +
          A * M ^ ((3 : ℝ) / 4) ≤ 16 * A * A₀ * M ^ ((13 : ℝ) / 16) + A * M ^ ((13 : ℝ) / 16) := by
        rw [e1]
        have := mul_le_mul_of_nonneg_left hm34 hA
        linarith
      calc (16 * A * A₀ * M ^ ((1 : ℝ) / 16) + A) * M ^ ((3 : ℝ) / 4)
          = 16 * A * A₀ * (M ^ ((1 : ℝ) / 16) * M ^ ((3 : ℝ) / 4)) + A * M ^ ((3 : ℝ) / 4) := by
            ring
        _ ≤ 16 * A * A₀ * M ^ ((13 : ℝ) / 16) + A * M ^ ((13 : ℝ) / 16) := h5
        _ = K * M ^ ((13 : ℝ) / 16) := by rw [hK]; ring
    exact le_trans (mul_le_mul_of_nonneg_right h2 h34nn) (h3.trans h4)
  -- `K ≤ M^{1/16}` since `M ≥ (K + 1)^16`
  have hKM : K ≤ M ^ ((1 : ℝ) / 16) := by
    have h6 : (K + 1) ^ 16 ≤ M := (le_max_right _ _).trans hM
    have h7 : K + 1 ≤ M ^ ((1 : ℝ) / 16) := by
      have h8 : (K + 1) = ((K + 1) ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      rw [h8]
      exact Real.rpow_le_rpow (by positivity) h6 (by norm_num)
    linarith
  calc A * (A₀ * Real.log M + 1) * M ^ ((3 : ℝ) / 4) ≤ K * M ^ ((13 : ℝ) / 16) := h1
    _ ≤ M ^ ((1 : ℝ) / 16) * M ^ ((13 : ℝ) / 16) :=
        mul_le_mul_of_nonneg_right hKM (by positivity)
    _ = M ^ ((7 : ℝ) / 8) := by rw [mul_comm, e2]

/-- **Lemma 3.2 (predecessors).** For the position `s`, let `B` be the finite set of terms of the
bound (3.2) `q s ≤ f + C Σ_{b ∈ B} S_b^{3/4}`. Each `b ∈ B` has a chosen index `k b < s` with
`s − k b ≤ C₀ log q (k b)` and `S b ≤ 2 q (k b)` (the bounds (3.4)), and each index is chosen at most
twice. If `q s > 2 f` and all chosen denominators are at least the threshold of `exists_threshold` for
the constants `4 C 2^{3/4}` and `C₀`, there is `k < s` with `s − k ≤ C₀ log q k` and `q s ≤ q k ^ (7/8)`. -/
theorem predecessor {q S : ℕ → ℝ} {k : ℕ → ℕ} {B : Finset ℕ} {s : ℕ} {f C C₀ M₀ : ℝ}
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hthr : ∀ M : ℝ, M₀ ≤ M → 4 * C * 2 ^ ((3 : ℝ) / 4) * (C₀ * Real.log M + 1) * M ^ ((3 : ℝ) / 4) ≤
      M ^ ((7 : ℝ) / 8))
    (hM₀ : 1 ≤ M₀)
    (hS : ∀ b ∈ B, 0 < S b) (hk : ∀ b ∈ B, k b < s)
    (hdist : ∀ b ∈ B, (s : ℝ) - k b ≤ C₀ * Real.log (q (k b)))
    (hSq : ∀ b ∈ B, S b ≤ 2 * q (k b)) (hq : ∀ b ∈ B, M₀ ≤ q (k b))
    (hmult : ∀ j, (B.filter fun b => k b = j).card ≤ 2) (hqs : 0 < q s)
    (hbound : q s ≤ f + C * ∑ b ∈ B, S b ^ ((3 : ℝ) / 4)) (hbig : 2 * f < q s) :
    ∃ j, j < s ∧ (s : ℝ) - j ≤ C₀ * Real.log (q j) ∧ q s ≤ q j ^ ((7 : ℝ) / 8) := by
  have hBne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp at hbound
    linarith
  obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image B (fun b => q (k b)) hBne
  set M := q (k b₀) with hMdef
  have hM1 : M₀ ≤ M := hq b₀ hb₀
  have hMpos : 0 < M := by linarith
  -- the chosen indices lie in the window of length `C₀ log M` before `s`
  have hwin : ∀ b ∈ B, (s : ℝ) - C₀ * Real.log M ≤ k b := by
    intro b hb
    have h1 : q (k b) ≤ M := hmax b hb
    have hqpos : 0 < q (k b) := lt_of_lt_of_le (by linarith) (hq b hb)
    have h2 : Real.log (q (k b)) ≤ Real.log M := Real.log_le_log hqpos h1
    have h3 := hdist b hb
    have h4 := mul_le_mul_of_nonneg_left h2 hC₀
    linarith
  have hcardK : ((B.image k).card : ℝ) ≤ C₀ * Real.log M + 1 := by
    have hsub : B.image k ⊆ Finset.Ico (⌈(s : ℝ) - C₀ * Real.log M⌉₊) s := by
      intro j hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
      refine Finset.mem_Ico.2 ⟨?_, hk b hb⟩
      exact Nat.ceil_le.2 (hwin b hb)
    have h1 : (B.image k).card ≤ s - ⌈(s : ℝ) - C₀ * Real.log M⌉₊ := by
      have := Finset.card_le_card hsub
      simpa using this
    have hlog0 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    have hc0 : 0 ≤ C₀ * Real.log M := mul_nonneg hC₀ hlog0
    have h2 : ((s - ⌈(s : ℝ) - C₀ * Real.log M⌉₊ : ℕ) : ℝ) ≤ C₀ * Real.log M + 1 := by
      by_cases hle : ⌈(s : ℝ) - C₀ * Real.log M⌉₊ ≤ s
      · rw [Nat.cast_sub hle]
        have := Nat.le_ceil ((s : ℝ) - C₀ * Real.log M)
        have h3 : (s : ℝ) - C₀ * Real.log M ≤ ⌈(s : ℝ) - C₀ * Real.log M⌉₊ := this
        linarith
      · rw [Nat.sub_eq_zero_of_le (by omega)]
        simp
        linarith
    exact (Nat.cast_le.2 h1).trans h2
  have hcardB : (B.card : ℝ) ≤ 2 * (C₀ * Real.log M + 1) := by
    have h1 : B.card ≤ 2 * (B.image k).card := by
      rw [Finset.card_eq_sum_card_image k B]
      calc ∑ j ∈ B.image k, (B.filter fun b => k b = j).card ≤ ∑ _j ∈ B.image k, 2 :=
            Finset.sum_le_sum fun j _ => hmult j
        _ = 2 * (B.image k).card := by simp [mul_comm]
    have h2 : (B.card : ℝ) ≤ 2 * ((B.image k).card : ℝ) := by exact_mod_cast h1
    linarith
  -- each term is at most `(2 M)^{3/4}`
  have hterm : ∀ b ∈ B, S b ^ ((3 : ℝ) / 4) ≤ (2 * M) ^ ((3 : ℝ) / 4) := by
    intro b hb
    apply Real.rpow_le_rpow (hS b hb).le _ (by norm_num)
    have := hmax b hb
    linarith [hSq b hb]
  have hsum : ∑ b ∈ B, S b ^ ((3 : ℝ) / 4) ≤ (B.card : ℝ) * (2 * M) ^ ((3 : ℝ) / 4) := by
    calc ∑ b ∈ B, S b ^ ((3 : ℝ) / 4) ≤ ∑ _b ∈ B, (2 * M) ^ ((3 : ℝ) / 4) :=
          Finset.sum_le_sum hterm
      _ = (B.card : ℝ) * (2 * M) ^ ((3 : ℝ) / 4) := by simp
  have h2M : (2 * M) ^ ((3 : ℝ) / 4) = 2 ^ ((3 : ℝ) / 4) * M ^ ((3 : ℝ) / 4) :=
    Real.mul_rpow (by norm_num) hMpos.le
  -- `q s < 2 C Σ`
  have hqs2 : q s < 2 * (C * ∑ b ∈ B, S b ^ ((3 : ℝ) / 4)) := by linarith
  have hfin : q s ≤ 4 * C * 2 ^ ((3 : ℝ) / 4) * (C₀ * Real.log M + 1) * M ^ ((3 : ℝ) / 4) := by
    have h1 : C * ∑ b ∈ B, S b ^ ((3 : ℝ) / 4) ≤
        C * ((B.card : ℝ) * (2 ^ ((3 : ℝ) / 4) * M ^ ((3 : ℝ) / 4))) := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← h2M]; exact hsum
    have h2 : (B.card : ℝ) * (2 ^ ((3 : ℝ) / 4) * M ^ ((3 : ℝ) / 4)) ≤
        2 * (C₀ * Real.log M + 1) * (2 ^ ((3 : ℝ) / 4) * M ^ ((3 : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_right hcardB (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hC
    nlinarith
  refine ⟨k b₀, hk b₀ hb₀, hdist b₀ hb₀, ?_⟩
  exact hfin.trans (hthr M hM1)

/-- **Lemma 3.2 with the threshold chosen first.** For `C, C₀ ≥ 0` there is a threshold `M₀ ≥ 1` such that
for every position `s` and every family as in `predecessor`, if all chosen denominators are at least
`M₀` and `q s > 2 f`, there is an earlier index `k < s` with `s − k ≤ C₀ log q k` and
`q s ≤ q k ^ (7/8)`. -/
theorem predecessor_of_threshold {C C₀ : ℝ} (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ {q S : ℕ → ℝ} {k : ℕ → ℕ} {B : Finset ℕ} {s : ℕ} {f : ℝ},
      (∀ b ∈ B, 0 < S b) → (∀ b ∈ B, k b < s) →
      (∀ b ∈ B, (s : ℝ) - k b ≤ C₀ * Real.log (q (k b))) → (∀ b ∈ B, S b ≤ 2 * q (k b)) →
      (∀ b ∈ B, M₀ ≤ q (k b)) → (∀ j, (B.filter fun b => k b = j).card ≤ 2) → 0 < q s →
      q s ≤ f + C * ∑ b ∈ B, S b ^ ((3 : ℝ) / 4) → 2 * f < q s →
      ∃ j, j < s ∧ (s : ℝ) - j ≤ C₀ * Real.log (q j) ∧ q s ≤ q j ^ ((7 : ℝ) / 8) := by
  obtain ⟨M₀, hM₀, hthr⟩ := exists_threshold (4 * C * 2 ^ ((3 : ℝ) / 4)) C₀ (by positivity) hC₀
  exact ⟨M₀, hM₀, fun hS hk hdist hSq hq hmult hqs hbound hbig =>
    predecessor hC hC₀ hthr hM₀ hS hk hdist hSq hq hmult hqs hbound hbig⟩

end MLC.Research.RedkinCounting
