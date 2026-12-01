import Mathlib

/-!
# The satellite flower: a cycle of `q` little Julia sets under the rotation `p / q`

A satellite renormalization of type `p/q` has `q` little Julia sets, which meet at the `α`-fixed
point and are permuted by `f` as the rotation `j ↦ j + p` of `ℤ/q` (Dudko–Lyubich,
arXiv:2309.02107, §2.3: satellite flowers; Dudko, arXiv:2512.24171, §4.3–§4.5). For a virtual step
the little Julia sets are Cantor sets of a quadratic-like family with escaping critical value, and
the combinatorics of the `q` arms is the same. This module proves the combinatorics of the arms:

* **`rotation_return_time`**: `j ↦ j + p` returns the arm `0` to itself after `t` steps exactly when
  `q ∣ t` (for `gcd(p, q) = 1`).
* **`rotation_first_return`**: the first return of the critical arm is at time `q`: the relative
  period of the satellite step is the number of arms.
* **`rotation_cycle`, `rotation_injOn`**: the orbit of an arm under the rotation visits every arm
  exactly once in `q` steps: the `q` little Julia sets form one cycle, so the `q` sub-annuli of the
  stacking of `Stacking.lean` are pairwise distinct arms, and `period k n = q` is their number.

Not proved: anything about the geometry of the arms or the little Julia sets.
-/

namespace MLC.Research.WV1

/-- **Return times of the rotation.** For `gcd(p, q) = 1`, `t p ≡ 0 (mod q)` exactly when `q ∣ t`. -/
theorem rotation_return_time {p q t : ℕ} (hpq : Nat.Coprime p q) :
    ((t * p : ℕ) : ZMod q) = 0 ↔ q ∣ t := by
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.Coprime.dvd_mul_right hpq.symm

/-- **The first return of the critical arm is at time `q`.** -/
theorem rotation_first_return {p q : ℕ} (hpq : Nat.Coprime p q) :
    ((q * p : ℕ) : ZMod q) = 0 ∧ ∀ t, 0 < t → t < q → ((t * p : ℕ) : ZMod q) ≠ 0 := by
  refine ⟨(rotation_return_time hpq).2 dvd_rfl, fun t ht0 htq h => ?_⟩
  have := (rotation_return_time hpq).1 h
  exact absurd (Nat.le_of_dvd ht0 this) (not_le.2 htq)

/-- **The `q` arms form one cycle.** Every arm `j` is reached from the arm `0` in `k < q` steps. -/
theorem rotation_cycle {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (j : ZMod q) :
    ∃ k : ℕ, k < q ∧ ((k * p : ℕ) : ZMod q) = j := by
  haveI : NeZero q := ⟨hq.ne'⟩
  refine ⟨(j * (p : ZMod q)⁻¹).val, ZMod.val_lt _, ?_⟩
  have h1 : (p : ZMod q)⁻¹ * (p : ZMod q) = 1 := by
    rw [mul_comm]
    exact ZMod.coe_mul_inv_eq_one p hpq
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc, h1, mul_one]

/-- **Distinct times below `q` visit distinct arms.** -/
theorem rotation_injOn {p q : ℕ} (hpq : Nat.Coprime p q) {k₁ k₂ : ℕ} (h₁ : k₁ < q) (h₂ : k₂ < q)
    (h : ((k₁ * p : ℕ) : ZMod q) = ((k₂ * p : ℕ) : ZMod q)) : k₁ = k₂ := by
  have hmod : k₁ * p ≡ k₂ * p [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).1 h
  have h3 : k₁ ≡ k₂ [MOD q] := Nat.ModEq.cancel_right_of_coprime (by simpa [Nat.Coprime, Nat.gcd_comm] using hpq) hmod
  exact Nat.ModEq.eq_of_lt_of_lt h3 h₁ h₂

/-- **The rotation is a bijection from the times `0, …, q - 1` to the arms.** -/
theorem rotation_bijective {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) :
    Function.Bijective (fun k : Fin q => ((k.val * p : ℕ) : ZMod q)) := by
  constructor
  · intro a b hab
    exact Fin.ext (rotation_injOn hpq a.2 b.2 hab)
  · intro j
    obtain ⟨k, hk, hkj⟩ := rotation_cycle hq hpq j
    exact ⟨⟨k, hk⟩, hkj⟩

end MLC.Research.WV1
