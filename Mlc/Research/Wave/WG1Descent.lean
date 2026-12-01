import Mathlib

/-!
# Descent: violations that propagate, waves that terminate, induction from deep to shallow

This module proves the logic of three arguments that the near-degenerate regime uses, with every
geometric input an explicit hypothesis. The widths are real numbers; nothing here is a modulus.

* **Violation chains** (`no_violation_of_successor`, `no_violation_of_successor_exp`). The proofs
  of Dudko–Lyubich (neutral: arXiv:2210.09280, Figure 27 and §10; Feigenbaum: arXiv:2309.02107,
  proof of Theorem 7.1) show that a violation of a bound at one level produces a larger violation at
  the same or a deeper level (`bad now ⇒ worse tomorrow`). If violations are bounded in terms of the
  level, with no bound (`no_violation_of_successor`: the qualitative quasi-disk constant `K_θ` of a
  Siegel disk) or with the exponential bound `A Δ^m` of the Teichmüller contraction
  (`no_violation_of_successor_exp`: the successor lies at most `L` levels deeper, and the gain `γ`
  beats `Δ^L`), a violation of size above `1` cannot exist. The order of the choices is explicit:
  `Δ` is given, then the gain `γ > Δ^L` is forced by the choice of the loss parameter `δ` and the
  step `L` by the choice of the depth `n`.
* **Downward induction** (`downward_induction`): a statement that holds on all levels from `N` on
  and at each level whenever it holds on all deeper levels holds on all levels. This is the format of
  the induction of the neutral proof; the base is the qualitative deep case.
* **Waves terminate** (`wave_bound`, `wave_bound_dudko_lyubich`). The Wave Lemma of Dudko–Lyubich
  (arXiv:2309.02107, §5, Lemma 5.1; the statement `lem:terminal` of Kahn–Kapiamba–Lyubich,
  arXiv:2606.27272, with a universal `δ`) has the form: a wave of width `K` has vertical width at
  least `δ K`, or there is a wave of width at least `(1 + δ) K - E`. If the widths of the waves are
  bounded, the widest wave has width at most `max (V / δ) ((2 + δ) E / δ)`, where `V` is the vertical
  width; this is the arithmetic of the argument "by considering the widest wave we must have definite
  vertical width".
* **Exponential boosts beat every linear gain** (`exp_boost_ge`): `log W ≥ c K` gives `W ≥ t K` for
  `K ≥ K₀(c, t)`.

Not proved here: that the dynamical families satisfy the hypotheses (the existence of the successor
violation, the boundedness of the waves, the constants `δ`, `E`).
-/

namespace MLC.Research.WG1

open Finset

noncomputable section

/-- **A violation chain contradicts qualitative boundedness.** `V m s` says that a statement fails
at the level `m` with normalised size `s`. If every violation of size above `1` has a successor at
the same or a deeper level whose size is at least `γ > 1` times larger, and the sizes of violations
are bounded, then there is no violation of size above `1`. -/
theorem no_violation_of_successor {V : ℕ → ℝ → Prop} {γ : ℝ} (hγ : 1 < γ)
    (hsucc : ∀ m s, 1 < s → V m s → ∃ m' s', m ≤ m' ∧ γ * s ≤ s' ∧ V m' s')
    (hbdd : ∃ B : ℝ, ∀ m s, V m s → s ≤ B) : ∀ m s, 1 < s → ¬ V m s := by
  intro m s hs hV
  obtain ⟨B, hB⟩ := hbdd
  have chain : ∀ j : ℕ, ∃ m' s', 1 < s' ∧ γ ^ j * s ≤ s' ∧ V m' s' := by
    intro j
    induction j with
    | zero => exact ⟨m, s, hs, by simp, hV⟩
    | succ j ih =>
      obtain ⟨m', s', h1, h2, h3⟩ := ih
      obtain ⟨m'', s'', -, h4, h5⟩ := hsucc m' s' h1 h3
      refine ⟨m'', s'', ?_, ?_, h5⟩
      · nlinarith
      · calc γ ^ (j + 1) * s = γ * (γ ^ j * s) := by ring
          _ ≤ γ * s' := mul_le_mul_of_nonneg_left h2 (by linarith)
          _ ≤ s'' := h4
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B / s) hγ
  obtain ⟨m', s', -, h2, h3⟩ := chain j
  have h4 := hB m' s' h3
  have hspos : 0 < s := by linarith
  rw [div_lt_iff₀ hspos] at hj
  linarith

/-- **A violation chain contradicts the exponential bound of the Teichmüller contraction.** The
sizes of the violations at the level `m` are at most `A Δ^m` (the published form of the contraction,
`Δ ≥ 1`), and every violation of size above `1` has a successor at most `L` levels deeper whose size
is at least `γ` times larger, with `γ > Δ^L`. Then there is no violation of size above `1`.
In the survey's order of choice: `Δ = Δ_p` is given, `γ = C_δ` is made larger than `Δ^L` by the
choice of `δ`, and `L` is fixed by the choice of the depth `n`. -/
theorem no_violation_of_successor_exp {V : ℕ → ℝ → Prop} {γ Δ A : ℝ} {L : ℕ}
    (hΔ : 1 ≤ Δ) (hγ : Δ ^ L < γ)
    (hsucc : ∀ m s, 1 < s → V m s → ∃ m' s', m ≤ m' ∧ m' ≤ m + L ∧ γ * s ≤ s' ∧ V m' s')
    (hgrowth : ∀ m s, V m s → s ≤ A * Δ ^ m) : ∀ m s, 1 < s → ¬ V m s := by
  intro m s hs hV
  have hΔpos : 0 < Δ := by linarith
  have hΔL : 0 < Δ ^ L := by positivity
  have hγpos : 0 < γ := lt_trans hΔL hγ
  have chain : ∀ j : ℕ, ∃ m' s', 1 < s' ∧ γ ^ j * s ≤ s' ∧ m' ≤ m + j * L ∧ V m' s' := by
    intro j
    induction j with
    | zero => exact ⟨m, s, hs, by simp, by simp, hV⟩
    | succ j ih =>
      obtain ⟨m', s', h1, h2, h3, h4⟩ := ih
      obtain ⟨m'', s'', h5, h6, h7, h8⟩ := hsucc m' s' h1 h4
      have hγ1 : 1 < γ := lt_of_le_of_lt (one_le_pow₀ hΔ) hγ
      refine ⟨m'', s'', ?_, ?_, ?_, h8⟩
      · have : s' < γ * s' := by nlinarith
        linarith
      · calc γ ^ (j + 1) * s = γ * (γ ^ j * s) := by ring
          _ ≤ γ * s' := mul_le_mul_of_nonneg_left h2 hγpos.le
          _ ≤ s'' := h7
      · calc m'' ≤ m' + L := h6
          _ ≤ m + j * L + L := by omega
          _ = m + (j + 1) * L := by ring
  set r : ℝ := γ / Δ ^ L with hr
  have hr1 : 1 < r := (one_lt_div hΔL).2 hγ
  have hγr : γ = r * Δ ^ L := by
    rw [hr]
    field_simp
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (A * Δ ^ m / s) hr1
  obtain ⟨m', s', h1, h2, h3, h4⟩ := chain j
  have h5 := hgrowth m' s' h4
  have hspos : 0 < s := by linarith
  have hA : 0 < A * Δ ^ m' := by linarith
  have hApos : 0 < A := by
    by_contra hneg
    have : A * Δ ^ m' ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (by positivity)
    linarith
  have h6 : Δ ^ m' ≤ Δ ^ (m + j * L) := pow_le_pow_right₀ hΔ h3
  have h7 : γ ^ j * s ≤ A * Δ ^ m * (Δ ^ L) ^ j := by
    calc γ ^ j * s ≤ s' := h2
      _ ≤ A * Δ ^ m' := h5
      _ ≤ A * Δ ^ (m + j * L) := mul_le_mul_of_nonneg_left h6 hApos.le
      _ = A * Δ ^ m * (Δ ^ L) ^ j := by rw [pow_add, pow_mul]; ring
  have h8 : r ^ j * (Δ ^ L) ^ j * s ≤ A * Δ ^ m * (Δ ^ L) ^ j := by
    have e : γ ^ j = r ^ j * (Δ ^ L) ^ j := by rw [hγr, mul_pow]
    rw [e] at h7
    exact h7
  have h9 : r ^ j * s ≤ A * Δ ^ m := by
    have hpos : 0 < (Δ ^ L) ^ j := by positivity
    have h10 : (r ^ j * s) * (Δ ^ L) ^ j ≤ (A * Δ ^ m) * (Δ ^ L) ^ j := by
      calc (r ^ j * s) * (Δ ^ L) ^ j = r ^ j * (Δ ^ L) ^ j * s := by ring
        _ ≤ _ := h8
    exact le_of_mul_le_mul_right h10 hpos
  rw [div_lt_iff₀ hspos] at hj
  linarith

/-- **Induction from deep to shallow levels.** A statement `P` that holds on all levels from `N` on,
and holds at a level whenever it holds on all deeper levels, holds on all levels. In the neutral
proof the base is the qualitative deep case (an eventually golden-mean rotation number), and the
step is the chain of implications of Figure 27 of arXiv:2210.09280. -/
theorem downward_induction {P : ℕ → Prop} (N : ℕ) (hbase : ∀ m, N ≤ m → P m)
    (hstep : ∀ m, (∀ m', m < m' → P m') → P m) : ∀ m, P m := by
  have key : ∀ k m, N - k ≤ m → P m := by
    intro k
    induction k with
    | zero => intro m hm; exact hbase m (by simpa using hm)
    | succ k ih =>
      intro m hm
      by_cases h : N - k ≤ m
      · exact ih m h
      · push_neg at h
        refine hstep m fun m' hm' => ih m' ?_
        omega
  exact fun m => key N m (by simp)

/-- **The widest wave is terminal.** Let `S` be a nonempty bounded set of widths of waves. Suppose
that each wave of width `K` has either vertical width at least `δ K` (`δ K ≤ V`, where `V` is the
width of the surface) or is dominated by a wider wave: some wave has width at least `(1 + δ) K - E`.
Then every wave has width at most `max (V / δ) ((2 + δ) E / δ)`. -/
theorem wave_bound {S : Set ℝ} {δ E V : ℝ} (hδ : 0 < δ) (hV : 0 ≤ V)
    (hS : S.Nonempty) (hbdd : BddAbove S)
    (hterm : ∀ K ∈ S, V < δ * K → ∃ K' ∈ S, (1 + δ) * K - E ≤ K') :
    ∀ K ∈ S, K ≤ max (V / δ) ((2 + δ) * E / δ) := by
  intro K0 hK0
  by_contra hlt
  push_neg at hlt
  set M : ℝ := max (V / δ) ((2 + δ) * E / δ) with hM
  have hM0 : 0 ≤ M := le_trans (div_nonneg hV hδ.le) (le_max_left _ _)
  have hsup : M < sSup S := lt_of_lt_of_le hlt (le_csSup hbdd hK0)
  have hc : 0 < 1 + δ / 2 := by positivity
  have hs0 : 0 < sSup S := lt_of_le_of_lt hM0 hsup
  have hb : max (sSup S / (1 + δ / 2)) (V / δ) < sSup S := by
    refine max_lt ?_ (lt_of_le_of_lt (le_max_left _ _) hsup)
    rw [div_lt_iff₀ hc]
    nlinarith
  obtain ⟨K, hKS, hK⟩ := exists_lt_of_lt_csSup hS hb
  have hK1 : sSup S / (1 + δ / 2) < K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK2 : V / δ < K := lt_of_le_of_lt (le_max_right _ _) hK
  have hVK : V < δ * K := by
    rw [div_lt_iff₀ hδ] at hK2
    linarith
  obtain ⟨K', hK'S, hK'⟩ := hterm K hKS hVK
  have hK's : K' ≤ sSup S := le_csSup hbdd hK'S
  rw [div_lt_iff₀ hc] at hK1
  -- `(1 + δ) K - E ≤ s < (1 + δ/2) K` gives `(δ/2) K < E`, hence `s < (2 + δ) E / δ`
  have h1 : δ / 2 * K < E := by nlinarith
  have h2 : sSup S < (2 + δ) * E / δ := by
    rw [lt_div_iff₀ hδ]
    nlinarith
  have h3 : (2 + δ) * E / δ ≤ M := le_max_right _ _
  linarith

/-- **The Wave Lemma of Dudko–Lyubich in affine form.** With the dichotomy of the proof of the Wave
Lemma (arXiv:2309.02107, §5): a wave of width `K` has vertical width at least `K / (3 · 2^n)` or there
is a wave of width at least `4/3 K - E`, the widths of the waves being bounded, every wave has width
at most `3 · 2^n · max V (3 E)` up to the factor `(2 + δ)/δ ≤ 7 · 2^n`, with `δ = 1/(3 · 2^n)`. The
constant `2^n`, `n ≤ M³` in the source, is the degree loss of the pull-back; for the Wave Lemma of
Kahn–Kapiamba–Lyubich the loss is additive (`O (1 + log d)` for a map of degree `d`) and `δ` is
universal. -/
theorem wave_bound_dudko_lyubich {S : Set ℝ} {n : ℕ} {E V : ℝ} (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hS : S.Nonempty) (hbdd : BddAbove S)
    (hterm : ∀ K ∈ S, V < K / (3 * 2 ^ n) → ∃ K' ∈ S, 4 / 3 * K - E ≤ K') :
    ∀ K ∈ S, K ≤ max (3 * 2 ^ n * V) (7 * 2 ^ n * E) := by
  have hδ : 0 < 1 / (3 * 2 ^ n : ℝ) := by positivity
  have h := wave_bound (S := S) (δ := 1 / (3 * 2 ^ n)) (E := E) (V := V) hδ hV hS hbdd
    (fun K hK hVK => by
      obtain ⟨K', hK', hle⟩ := hterm K hK (by simpa [div_eq_mul_inv, mul_comm] using hVK)
      refine ⟨K', hK', le_trans ?_ hle⟩
      have hKnn : 0 ≤ K := by
        by_contra hneg
        push_neg at hneg
        have : 1 / (3 * 2 ^ n : ℝ) * K < 0 := mul_neg_of_pos_of_neg hδ hneg
        linarith
      have h3 : 1 / (3 * 2 ^ n : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      nlinarith)
  intro K hK
  refine le_trans (h K hK) ?_
  have e1 : V / (1 / (3 * 2 ^ n : ℝ)) = 3 * 2 ^ n * V := by
    field_simp
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have e2 : (2 + 1 / (3 * 2 ^ n : ℝ)) * E / (1 / (3 * 2 ^ n)) ≤ 7 * 2 ^ n * E := by
    have : (2 + 1 / (3 * 2 ^ n : ℝ)) * E / (1 / (3 * 2 ^ n)) = (6 * 2 ^ n + 1) * E := by
      field_simp
      ring
    rw [this]
    nlinarith
  rw [e1]
  exact max_le_max le_rfl e2

/-- **Exponential boosts beat every linear gain.** For `c, t > 0` there is a threshold `K₀` such that
`log W ≥ c K` with `K ≥ K₀` gives `W ≥ t K`. In the trichotomy of regularization (Corollary 7.3 of
arXiv:2210.09280) the second and third cases are boosts of this kind (`log W⁺ ≳ W(R)`), which exceed
the factor `t` of the amplification theorem for every `t` once `W(R)` is large. -/
theorem exp_boost_ge {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K → t * K ≤ Real.exp (c * K) := by
  refine ⟨2 * t / c ^ 2 + 1, by positivity, fun K hK => ?_⟩
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have h1 := Real.quadratic_le_exp_of_nonneg (x := c * K) (by positivity)
  have h2 : 2 * t / c ^ 2 ≤ K := by linarith
  have h3 : 2 * t ≤ K * c ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  nlinarith [mul_pos hc hK0, mul_pos hK0 hK0]

/-- **The exponential boost with an explicit threshold.** For `c, t > 0` and `K ≥ 2 t / c² + 1`:
`t K ≤ exp (c K)`. -/
theorem exp_boost_ge_explicit {c t K : ℝ} (hc : 0 < c) (ht : 0 < t) (hK : 2 * t / c ^ 2 + 1 ≤ K) :
    t * K ≤ Real.exp (c * K) := by
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have h1 := Real.quadratic_le_exp_of_nonneg (x := c * K) (by positivity)
  have h2 : 2 * t / c ^ 2 ≤ K := by linarith
  have h3 : 2 * t ≤ K * c ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  nlinarith [mul_pos hc hK0, mul_pos hK0 hK0]

/-- **The boost constant `c₀ / q` needs the threshold `2 t q² / c₀² + 1`.** If the exponential boost
of the regularization trichotomy is `log W⁺ ≥ (c₀ / q) W(R)` (the constant degrades like `1/q` when
the fjord is a strip of height `2π / q` instead of a half-disk, G.3.1.3.3.2.4), it exceeds the
amplification factor `t` only once the width `W(R) = K` is at least `2 t q² / c₀² + 1`, quadratic
in the relative period. -/
theorem exp_boost_ge_scaled {c₀ t q K : ℝ} (hc : 0 < c₀) (ht : 0 < t) (hq : 0 < q)
    (hK : 2 * t * q ^ 2 / c₀ ^ 2 + 1 ≤ K) : t * K ≤ Real.exp (c₀ / q * K) := by
  have hc' : 0 < c₀ / q := div_pos hc hq
  refine exp_boost_ge_explicit hc' ht ?_
  have e : 2 * t / (c₀ / q) ^ 2 = 2 * t * q ^ 2 / c₀ ^ 2 := by
    field_simp
  rw [e]
  exact hK

end

end MLC.Research.WG1
