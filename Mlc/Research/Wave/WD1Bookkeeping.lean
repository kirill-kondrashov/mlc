import Mathlib

/-!
# The bookkeeping of the horizontal weight over `8 p` pull-backs

Kahn (arXiv:math/0609045, Theorem `loss of hor weight`) proves that the horizontal weight of the
canonical weighted arc diagram loses a definite part under `8 p` restrictions
`U ⊃ U¹ ⊃ … ⊃ U^{8p}`, `‖X^{8p}‖₁ ≤ ‖X⁰‖₁ / 3`, provided `‖X⁰‖₁ ≥ M(p)`. The proof subtracts a
constant from the weight of every arc at every stage: with `X̂ⁿ = Xⁿ - qₙ`,
`q₀ = 0`, `q_{n+1} = 3 p (qₙ + 2)`, the relations `X̂^{n+1} ≤ i^* X̂ⁿ` and `f^* X̂ⁿ ⊸ X̂^{n+1}` hold
exactly, so the purely combinatorial entropy theorem (`‖X̂^{8p}‖₁ ≤ ‖X̂⁰‖₁ / 4`) applies; the
threshold is `M(p) = 36 p q_{8p}`.

This module records the two bookkeeping regimes as arithmetic.

* **The published regime** (`kahnQ`, `kahnM`): the constants satisfy `q_n = 6p((3p)^n - 1)/(3p - 1)`
  (`kahnQ_closed`), `(3p)^n ≤ q_n ≤ 3 (3p)^n`, hence
  `36 p (3p)^{8p} ≤ M(p) ≤ 108 p (3p)^{8p}`. So `M(p)` is `p^{Θ(p)}`: it exceeds every exponential
  `c^p` (`kahnM_superexp`) and is not `O(p)` (`kahnM_not_linear`). The factor `3p` in the recursion
  is the number of arcs: subtracting `m` from the weight of every arc costs `3 |χ| m` in `‖·‖₁`
  (Kahn, Corollary `sub-sub`), and the cost of one stage is subtracted again, arc by arc, at the next.
* **The total-error regime** (`recursion_decay`, `threshold_linear`): if the errors are tracked in
  total, that is a single inequality `v_{n+1} ≤ θ v_n + b` for a linear functional `v` (the value of
  Kahn–Kapiamba–Lyubich, with `θ = λ_F⁻¹` the inverse of the core eigenvalue and `b` the total error
  of one stage), the errors add up geometrically: `v_n ≤ θⁿ v_0 + b / (1 - θ)`, and a contraction
  `θ^N ≤ 1/4` over `N` stages gives `1 / (1 - θ) ≤ 4 N / 3`, so the threshold is `16 b N`: linear in
  the total error `b` of a stage and in the number `N = 8 p` of stages (`threshold_linear`).
  `lone_threshold_le_kahn` compares the two: for the per-stage total error `b = 18 p²` (the
  constant `6 p` on each of at most `3 p` arcs) the threshold `128 p b` is polynomial, below Kahn's.

What is not proved: that the relations of Kahn's Proposition `restrictions` hold in the total-error
form `v_{n+1} ≤ θ v_n + b` (this needs the domination calculus of weighted arc diagrams and the
valuation of Kahn–Kapiamba–Lyubich), and the value of `θ` and `b` for a primitive or satellite
renormalization of period `p`. The module is the arithmetic of the two regimes only.
-/

namespace MLC.Research.WD1

open Finset

noncomputable section

/-! ### The published regime -/

/-- Kahn's constants: `q₀ = 0`, `q_{n+1} = 3 p (qₙ + 2)`. -/
def kahnQ (p : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 3 * p * (kahnQ p n + 2)

/-- Kahn's threshold `M(p) = 36 p q_{8p}` in the loss of horizontal weight. -/
def kahnM (p : ℕ) : ℝ := 36 * p * kahnQ p (8 * p)

theorem kahnQ_nonneg (p n : ℕ) : 0 ≤ kahnQ p n := by
  induction n with
  | zero => simp [kahnQ]
  | succ n ih => simp only [kahnQ]; positivity

/-- **The closed form of Kahn's recursion**: `(3p - 1) q_n = 6 p ((3p)^n - 1)`. -/
theorem kahnQ_closed (p n : ℕ) :
    (3 * (p : ℝ) - 1) * kahnQ p n = 6 * p * ((3 * p) ^ n - 1) := by
  induction n with
  | zero => simp [kahnQ]
  | succ n ih =>
    simp only [kahnQ]
    have : (3 * (p : ℝ) - 1) * (3 * p * (kahnQ p n + 2)) =
        3 * p * ((3 * (p : ℝ) - 1) * kahnQ p n) + 6 * p * (3 * p - 1) := by ring
    rw [this, ih]
    ring

theorem pow_le_kahnQ {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    (3 * (p : ℝ)) ^ n ≤ kahnQ p n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    simp only [kahnQ, pow_one]
    nlinarith [kahnQ_nonneg p 0]
  | succ n hn ih =>
    have hp0 : (0 : ℝ) ≤ 3 * p := by positivity
    calc (3 * (p : ℝ)) ^ (n + 1) = 3 * p * (3 * p) ^ n := by ring
      _ ≤ 3 * p * (kahnQ p n + 2) := by
        apply mul_le_mul_of_nonneg_left _ hp0
        linarith
      _ = kahnQ p (n + 1) := rfl

theorem kahnQ_le {p : ℕ} (hp : 1 ≤ p) (n : ℕ) : kahnQ p n ≤ 3 * ((3 * (p : ℝ)) ^ n - 1) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  induction n with
  | zero => simp [kahnQ]
  | succ n ih =>
    simp only [kahnQ]
    have hp0 : (0 : ℝ) ≤ 3 * p := by positivity
    calc 3 * (p : ℝ) * (kahnQ p n + 2) ≤ 3 * p * (3 * ((3 * (p : ℝ)) ^ n - 1) + 2) := by
          gcongr
      _ = 3 * (3 * (p : ℝ)) ^ (n + 1) - 3 * p := by ring
      _ ≤ 3 * ((3 * (p : ℝ)) ^ (n + 1) - 1) := by linarith

/-- **Kahn's threshold is `p^{Θ(p)}`**: `36 p (3p)^{8p} ≤ M(p) ≤ 108 p (3p)^{8p}`. -/
theorem kahnM_ge {p : ℕ} (hp : 1 ≤ p) : 36 * p * (3 * (p : ℝ)) ^ (8 * p) ≤ kahnM p := by
  unfold kahnM
  have : (0 : ℝ) ≤ 36 * p := by positivity
  exact mul_le_mul_of_nonneg_left (pow_le_kahnQ hp (by omega)) this

theorem kahnM_le {p : ℕ} (hp : 1 ≤ p) : kahnM p ≤ 108 * p * (3 * (p : ℝ)) ^ (8 * p) := by
  unfold kahnM
  have h := kahnQ_le hp (8 * p)
  have hpow : (0 : ℝ) ≤ (3 * (p : ℝ)) ^ (8 * p) := by positivity
  have hp0 : (0 : ℝ) ≤ 36 * p := by positivity
  calc 36 * (p : ℝ) * kahnQ p (8 * p) ≤ 36 * p * (3 * ((3 * (p : ℝ)) ^ (8 * p) - 1)) :=
        mul_le_mul_of_nonneg_left h hp0
    _ ≤ 108 * p * (3 * (p : ℝ)) ^ (8 * p) := by nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

/-- **Kahn's threshold exceeds every exponential**: for every real `c` there is `p₀` with
`c^p ≤ M(p)` for all `p ≥ p₀`. -/
theorem kahnM_superexp (c : ℝ) : ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → c ^ p ≤ kahnM p := by
  refine ⟨max 1 ⌈|c|⌉₊, fun p hp => ?_⟩
  have hp1 : 1 ≤ p := le_trans (le_max_left _ _) hp
  have hpc : |c| ≤ p :=
    le_trans (Nat.le_ceil |c|) (by exact_mod_cast le_trans (le_max_right _ _) hp)
  have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have h1 : c ^ p ≤ (p : ℝ) ^ p :=
    calc c ^ p ≤ |c ^ p| := le_abs_self _
      _ = |c| ^ p := abs_pow c p
      _ ≤ (p : ℝ) ^ p := pow_le_pow_left₀ (abs_nonneg c) hpc p
  have h2 : (p : ℝ) ^ p ≤ (3 * (p : ℝ)) ^ (8 * p) := by
    calc (p : ℝ) ^ p ≤ (3 * (p : ℝ)) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
      _ ≤ (3 * (p : ℝ)) ^ (8 * p) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 := kahnM_ge hp1
  have h4 : (3 * (p : ℝ)) ^ (8 * p) ≤ 36 * p * (3 * (p : ℝ)) ^ (8 * p) := by
    have : (1 : ℝ) ≤ 36 * p := by linarith
    have hpow : (0 : ℝ) ≤ (3 * (p : ℝ)) ^ (8 * p) := by positivity
    nlinarith
  linarith

/-- **Kahn's threshold is not linear in `p`**: there is no `A` with `M(p) ≤ A p` for all `p ≥ 1`. -/
theorem kahnM_not_linear : ¬ ∃ A : ℝ, ∀ p : ℕ, 1 ≤ p → kahnM p ≤ A * p := by
  rintro ⟨A, hA⟩
  obtain ⟨p₀, hp₀⟩ := kahnM_superexp (A + 1)
  set p := max (max p₀ 1) ⌈A + 1⌉₊ + 1 with hpdef
  have hp1 : 1 ≤ p := by omega
  have hpp0 : p₀ ≤ p := by omega
  have h1 := hp₀ p hpp0
  have h2 := hA p hp1
  have hpA : A + 1 < p := by
    have : A + 1 ≤ (⌈A + 1⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (⌈A + 1⌉₊ : ℝ) + 1 ≤ p := by
      have : ⌈A + 1⌉₊ + 1 ≤ p := by omega
      exact_mod_cast this
    linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  -- `(A+1)^p` with `A + 1 < p` is not a contradiction by itself; use `p^p ≤ M(p)` instead
  have h3 : (p : ℝ) ^ p ≤ kahnM p := by
    have h := kahnM_ge hp1
    have h2' : (p : ℝ) ^ p ≤ (3 * (p : ℝ)) ^ (8 * p) :=
      calc (p : ℝ) ^ p ≤ (3 * (p : ℝ)) ^ p :=
            pow_le_pow_left₀ (by positivity) (by linarith) p
        _ ≤ (3 * (p : ℝ)) ^ (8 * p) :=
            pow_le_pow_right₀ (by have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
                                  linarith) (by omega)
    have h4 : (3 * (p : ℝ)) ^ (8 * p) ≤ 36 * p * (3 * (p : ℝ)) ^ (8 * p) := by
      have : (1 : ℝ) ≤ 36 * p := by
        have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
        linarith
      have hpow : (0 : ℝ) ≤ (3 * (p : ℝ)) ^ (8 * p) := by positivity
      nlinarith
    linarith
  -- `p^p ≥ p^2 > A p` for large `p`
  have h5 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ p := by
    have hp2 : 2 ≤ p := by omega
    exact pow_le_pow_right₀ (by exact_mod_cast hp1) hp2
  nlinarith

/-! ### The total-error regime -/

/-- **Geometric accumulation of the total errors.** If `v_{n+1} ≤ θ v_n + b` with `0 ≤ θ < 1` and
`b ≥ 0`, then `v_n ≤ θⁿ v_0 + b / (1 - θ)`. -/
theorem recursion_decay {θ b : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hb : 0 ≤ b) (v : ℕ → ℝ)
    (hv : ∀ n, v (n + 1) ≤ θ * v n + b) (n : ℕ) : v n ≤ θ ^ n * v 0 + b / (1 - θ) := by
  have h1 : 0 < 1 - θ := by linarith
  induction n with
  | zero =>
    have : 0 ≤ b / (1 - θ) := by positivity
    simpa using this
  | succ n ih =>
    calc v (n + 1) ≤ θ * v n + b := hv n
      _ ≤ θ * (θ ^ n * v 0 + b / (1 - θ)) + b := by gcongr
      _ = θ ^ (n + 1) * v 0 + b / (1 - θ) := by field_simp; ring

/-- A contraction `θ^N ≤ ρ` over `N` steps bounds the gap `1 - θ` from below by `(1 - ρ) / N`:
`1 - ρ ≤ N (1 - θ)`. -/
theorem one_sub_le_mul {θ ρ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {N : ℕ} (hρ : θ ^ N ≤ ρ) :
    1 - ρ ≤ N * (1 - θ) := by
  have h := mul_neg_geom_sum θ N
  have hsum : ∑ i ∈ range N, θ ^ i ≤ N := by
    calc ∑ i ∈ range N, θ ^ i ≤ ∑ _i ∈ range N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => pow_le_one₀ hθ0 hθ1.le
      _ = N := by simp
  have h1 : 0 ≤ 1 - θ := by linarith
  calc 1 - ρ ≤ 1 - θ ^ N := by linarith
    _ = (1 - θ) * ∑ i ∈ range N, θ ^ i := h.symm
    _ ≤ (1 - θ) * N := mul_le_mul_of_nonneg_left hsum h1
    _ = N * (1 - θ) := mul_comm _ _

/-- **A threshold linear in the total error and in the number of stages.** If the total errors add
up as `v_{n+1} ≤ θ v_n + b` (`0 ≤ θ < 1`, `b ≥ 0`), the contraction over `N` stages is `θ^N ≤ 1/4`,
and `v_0 ≥ 16 b N`, then `v_N ≤ v_0 / 3`. With `N = 8 p` the threshold is `128 p b`. -/
theorem threshold_linear {θ b : ℝ} {N : ℕ} (hN : 1 ≤ N) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hb : 0 ≤ b) (hθN : θ ^ N ≤ 1 / 4) (v : ℕ → ℝ) (hv : ∀ n, v (n + 1) ≤ θ * v n + b)
    (hv0 : 16 * b * N ≤ v 0) : v N ≤ v 0 / 3 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hv00 : 0 ≤ v 0 := le_trans (by positivity) hv0
  have h1 : 0 < 1 - θ := by linarith
  have hdec := recursion_decay hθ0 hθ1 hb v hv N
  have hgap : 3 / 4 ≤ N * (1 - θ) := by
    have := one_sub_le_mul hθ0 hθ1 hθN
    linarith
  have hb1 : b / (1 - θ) ≤ 4 * N * b / 3 := by
    rw [div_le_iff₀ h1]
    have : b * (3 / 4) ≤ b * (N * (1 - θ)) := mul_le_mul_of_nonneg_left hgap hb
    nlinarith
  have hθv : θ ^ N * v 0 ≤ v 0 / 4 := by
    calc θ ^ N * v 0 ≤ 1 / 4 * v 0 := mul_le_mul_of_nonneg_right hθN hv00
      _ = v 0 / 4 := by ring
  linarith

/-- **The two regimes side by side.** The per-stage total error `b = 18 p²` (the constant `6 p` on
each of at most `3 p` arcs) gives the polynomial threshold `128 p b = 2304 p³` over `N = 8 p`
stages, below Kahn's `M(p) = 36 p q_{8p}` for every `p ≥ 1`. -/
theorem lone_threshold_le_kahn {p : ℕ} (hp : 1 ≤ p) :
    16 * (18 * (p : ℝ) ^ 2) * (8 * p : ℕ) ≤ kahnM p := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h4 : 64 * (p : ℝ) ^ 2 ≤ (3 * (p : ℝ)) ^ (8 * p) := by
    calc 64 * (p : ℝ) ^ 2 ≤ (3 * (p : ℝ)) ^ 4 := by nlinarith [sq_nonneg ((p : ℝ) ^ 2 - 1)]
      _ ≤ (3 * (p : ℝ)) ^ (8 * p) := pow_le_pow_right₀ (by linarith) (by omega)
  have h := kahnM_ge hp
  have hp0 : (0 : ℝ) ≤ 36 * p := by positivity
  calc 16 * (18 * (p : ℝ) ^ 2) * (8 * p : ℕ) = 36 * p * (64 * (p : ℝ) ^ 2) := by
        push_cast; ring
    _ ≤ 36 * p * (3 * (p : ℝ)) ^ (8 * p) := mul_le_mul_of_nonneg_left h4 hp0
    _ ≤ kahnM p := h

end

end MLC.Research.WD1
