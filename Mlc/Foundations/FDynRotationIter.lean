import Mlc.Foundations.FDynRotation

/-!
# Iterates of the rotation, and the periods of the rays at `α`

With `L` the lifts of `Θ` in the window `[b, b + 1/2]` and `p` the rotation of the ranks given by
`doubling_rotates_ranks`:

* `doubling_rotates_ranks_iter`: if `t, t' ∈ L` and `t' ≡ 2^n t (mod 1)`, then
  `rank t' ≡ rank t + n p (mod #L)`: the `n`-th doubling rotates the ranks by `n p` (every angle of `Θ` has a
  lift in `L`).
* `periodic_card_dvd`: if `t ∈ L` and `2^n t ≡ t (mod 1)`, then `#L` divides `n p`. So every doubling period of an
  angle of `Θ` is a multiple of `#L / gcd (#L, p)`: the rays at `α` fall into `gcd (#L, p)` cycles, all of the
  same length.

By hand: this is the "all rays at `α` have the same period" of Goldberg-Milnor, obtained from the half circle,
not from the combinatorics of the cycle. It is not shown that there is one cycle (`gcd = 1`). No improvement on the
literature.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

/-- **The `n`-th doubling rotates the ranks by `n p`.** -/
theorem doubling_rotates_ranks_iter (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : (0 : ℂ) ∈ (d.toBase h hρ).domain 1)
    (hna : ∀ θ ∈ d.Θ, ∀ θ' ∈ d.Θ, ∀ k : ℤ, (θ' : ℝ) ≠ θ + 1 / 2 + k) :
    ∃ (b : ℝ) (L : Finset ℝ), (∀ r, r ∈ L ↔ r ∈ Icc b (b + 1 / 2) ∧ d.OnΘ r) ∧
      (∀ θ ∈ d.Θ, ∃ k : ℤ, (θ : ℝ) + k ∈ L) ∧ ∃ p : ℕ,
      ∀ (n : ℕ), ∀ t ∈ L, ∀ t' ∈ L, (∃ m : ℤ, t' = 2 ^ n * t + m) →
        rank L t' ≡ rank L t + n * p [MOD L.card] := by
  obtain ⟨b, L, hmem, hlift, hcl, cut, p, hrot⟩ := doubling_rotates_ranks h d hρ h0 hna
  have hstep : ∀ t ∈ L, ∀ t' ∈ L, (∃ m : ℤ, t' = 2 * t + m) →
      rank L t' ≡ rank L t + p [MOD L.card] := by
    intro t ht t' ht' hm
    have := hrot t ht t' ht' hm
    split_ifs at this with hc
    · rw [add_zero] at this; rw [this]
    · have h1 : (rank L t' + L.card) ≡ rank L t' [MOD L.card] := by simp [Nat.ModEq]
      rw [this] at h1
      exact h1.symm
  refine ⟨b, L, hmem, hlift, p, fun n => ?_⟩
  induction n with
  | zero =>
    intro t ht t' ht' ⟨m, hm⟩
    obtain ⟨hw, -⟩ := (hmem t).1 ht
    obtain ⟨hw', -⟩ := (hmem t').1 ht'
    have h1 : (m : ℝ) < 1 := by simp at hm; linarith [hw.1, hw.2, hw'.1, hw'.2]
    have h2 : (-1 : ℝ) < m := by simp at hm; linarith [hw.1, hw.2, hw'.1, hw'.2]
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    have : m = 0 := by omega
    subst this
    simp at hm
    rw [hm]; simp; exact Nat.ModEq.refl _
  | succ n ih =>
    intro t ht t' ht' ⟨m, hm⟩
    obtain ⟨t'', ht'', m1, hm1⟩ := hcl t ht
    have h1 := ih t'' ht'' t' ht' ⟨m - 2 ^ n * m1, by
      rw [hm, hm1]; push_cast; ring⟩
    have h2 := hstep t ht t'' ht'' ⟨m1, hm1⟩
    calc rank L t' ≡ rank L t'' + n * p [MOD L.card] := h1
      _ ≡ (rank L t + p) + n * p [MOD L.card] := h2.add_right _
      _ = rank L t + (n + 1) * p := by ring

/-- **Doubling periods of the rays at `α` are multiples of `#L / gcd (#L, p)`.** -/
theorem periodic_card_dvd (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : (0 : ℂ) ∈ (d.toBase h hρ).domain 1)
    (hna : ∀ θ ∈ d.Θ, ∀ θ' ∈ d.Θ, ∀ k : ℤ, (θ' : ℝ) ≠ θ + 1 / 2 + k) :
    ∃ (b : ℝ) (L : Finset ℝ), (∀ r, r ∈ L ↔ r ∈ Icc b (b + 1 / 2) ∧ d.OnΘ r) ∧ ∃ p : ℕ,
      ∀ (n : ℕ), ∀ t ∈ L, (∃ m : ℤ, 2 ^ n * t = t + m) → L.card ∣ n * p := by
  obtain ⟨b, L, hmem, -, p, hit⟩ := doubling_rotates_ranks_iter h d hρ h0 hna
  refine ⟨b, L, hmem, p, fun n t ht ⟨m, hm⟩ => ?_⟩
  have := hit n t ht t ht ⟨-m, by push_cast; linarith⟩
  have h2 : rank L t + 0 ≡ rank L t + n * p [MOD L.card] := by simpa using this
  exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' _ h2).symm

end

end MLC.Quadratic
