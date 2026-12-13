import Mathlib.Order.Circular
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Data.ZMod.Coprime
import Mathlib.Data.ZMod.Units
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A cyclic-order-preserving cyclic permutation of `q` points of a circle is a rotation

Let `x₀, …, x_{q-1}` (`q ≥ 2`) be distinct points of a circle (any type with a circular order in
the sense of `Mathlib/Order/Circular.lean`, for example `AddCircle T`), labelled by `ZMod q` in
counterclockwise cyclic order: no point lies strictly between `x_i` and `x_{i+1}`. Let `σ` be a
permutation of the labels that preserves the cyclic order of the points
(`sbtw x_i x_j x_k → sbtw x_{σ i} x_{σ j} x_{σ k}`). Then:

* `eq_add_of_preserves` : `σ i = i + σ 0` for every `i`: `σ` is a rotation of the labels;
* `rotation_of_preserves_of_isCycle` : if moreover `σ` is one `q`-cycle (a cycle whose support is
  all of `ZMod q`), then `σ i = i + p` for an integer `p` with `gcd(p, q) = 1` and
  `-q < 2p ≤ q`, i.e. `σ` is the rotation by `p/q` with `p ∈ (-q/2, q/2]`;
* `isCycle_addRight_of_isCoprime` : conversely every rotation by `p` coprime to `q` is one
  `q`-cycle.

This is the combinatorial step of the rotation number of a satellite renormalization
(Douady–Hubbard; Milnor, *Periodic orbits, external rays and the Mandelbrot set*, Lemma 2.7).
-/

namespace MLC.Foundations.Form

set_option linter.unusedSectionVars false

open Equiv

variable {α : Type*} [CircularOrder α]

/-- Three distinct points of a circle are in one of the two cyclic orders. -/
theorem sbtw_or_sbtw_of_ne {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    sbtw a b c ∨ sbtw a c b := by
  by_cases h : btw c b a
  · right
    rw [sbtw_iff_not_btw]
    intro h'
    have h1 : btw a b c := h'.cyclic_left.cyclic_left
    rcases h1.antisymm h with h2 | h2 | h2
    · exact hab h2
    · exact hbc h2
    · exact hca h2
  · exact Or.inl (sbtw_iff_not_btw.2 h)

lemma ne_of_sbtw_left {a b c : α} (h : sbtw a b c) : a ≠ b := by
  rintro rfl; exact sbtw_irrefl_left h

lemma ne_of_sbtw_right {a b c : α} (h : sbtw a b c) : b ≠ c := by
  rintro rfl; exact sbtw_irrefl_right h

lemma ne_of_sbtw_out {a b c : α} (h : sbtw a b c) : c ≠ a := by
  rintro rfl; exact sbtw_irrefl_left_right h

variable {q : ℕ} [Fact (1 < q)]

instance fact_neZero : NeZero q := ⟨by have h : 1 < q := Fact.out; omega⟩

lemma zmod_one_ne_zero : (1 : ZMod q) ≠ 0 := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 (by have h : 1 < q := Fact.out; omega)
  exact one_ne_zero

lemma zmod_add_one_ne (s : ZMod q) : s + 1 ≠ s := by
  intro h
  exact zmod_one_ne_zero (q := q) (by simpa using congrArg (· - s) h)

/-- The points `x : ZMod q → α` are labelled in counterclockwise cyclic order: no point lies
strictly between `x i` and `x (i + 1)`. -/
def CCWOrdered (x : ZMod q → α) : Prop :=
  ∀ i j, j ≠ i → j ≠ i + 1 → ¬ sbtw (x i) (x j) (x (i + 1))

/-- `σ` preserves the cyclic order of the labelled points. -/
def PreservesCyclicOrder (x : ZMod q → α) (σ : Perm (ZMod q)) : Prop :=
  ∀ i j k, sbtw (x i) (x j) (x k) → sbtw (x (σ i)) (x (σ j)) (x (σ k))

variable {x : ZMod q → α} {σ : Perm (ZMod q)}

/-- An order-preserving bijection of finitely many points also reflects the cyclic order. -/
theorem reflects_of_preserves (hx : Function.Injective x) (hσ : PreservesCyclicOrder x σ)
    {i j k : ZMod q} (h : sbtw (x (σ i)) (x (σ j)) (x (σ k))) : sbtw (x i) (x j) (x k) := by
  have hij : x i ≠ x j := fun e => ne_of_sbtw_left h (by rw [hx e])
  have hjk : x j ≠ x k := fun e => ne_of_sbtw_right h (by rw [hx e])
  have hki : x k ≠ x i := fun e => ne_of_sbtw_out h (by rw [hx e])
  rcases sbtw_or_sbtw_of_ne hij hjk hki with h' | h'
  · exact h'
  · exact absurd (hσ i k j h').cyclic_left (sbtw_asymm h)

/-- **Successors go to successors**: `σ (i + 1) = σ i + 1`. -/
theorem map_add_one_of_preserves (hx : Function.Injective x) (hccw : CCWOrdered x)
    (hσ : PreservesCyclicOrder x σ) (i : ZMod q) : σ (i + 1) = σ i + 1 := by
  by_contra hne
  set s := σ i
  set t := σ (i + 1)
  set j := σ.symm (s + 1)
  have hj : σ j = s + 1 := by simp [j]
  have hts : t ≠ s := fun e => by
    have := σ.injective e
    exact zmod_add_one_ne i this
  have hji : j ≠ i := fun e => by
    have : σ j = s := by rw [e]
    rw [hj] at this
    exact zmod_add_one_ne s this
  have hji1 : j ≠ i + 1 := fun e => by
    have : σ j = t := by rw [e]
    rw [hj] at this
    exact hne this.symm
  have h1 : ¬ sbtw (x s) (x t) (x (s + 1)) := hccw s t hts (Ne.symm (by simpa [t] using hne) |>.symm)
  have hst : x s ≠ x (s + 1) := fun e => zmod_add_one_ne s (hx e).symm
  have hs1t : x (s + 1) ≠ x t := fun e => hne (hx e).symm
  have hts' : x t ≠ x s := fun e => hts (hx e)
  have h2 : sbtw (x s) (x (s + 1)) (x t) := by
    rcases sbtw_or_sbtw_of_ne hst hs1t hts' with h | h
    · exact h
    · exact absurd h h1
  have h3 : sbtw (x (σ i)) (x (σ j)) (x (σ (i + 1))) := by rw [hj]; exact h2
  exact hccw i j hji hji1 (reflects_of_preserves hx hσ h3)

/-- **A cyclic-order-preserving permutation of the labels is a rotation**: `σ i = i + σ 0`. -/
theorem eq_add_of_preserves (hx : Function.Injective x) (hccw : CCWOrdered x)
    (hσ : PreservesCyclicOrder x σ) (i : ZMod q) : σ i = i + σ 0 := by
  have key : ∀ n : ℕ, σ (n : ZMod q) = (n : ZMod q) + σ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [map_add_one_of_preserves hx hccw hσ, ih]
      ring
  rw [← ZMod.natCast_zmod_val i]
  exact key _

/-- Iterates of the rotation `i ↦ i + p`. -/
lemma addRight_pow_apply (p y : ZMod q) (n : ℕ) : ((Equiv.addRight p) ^ n) y = y + n * p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, Equiv.coe_addRight]
    push_cast
    ring

/-- **The rotation by `p` is one `q`-cycle when `p` is coprime to `q`.** -/
theorem isCycle_addRight_of_isUnit {p : ZMod q} (hp : IsUnit p) :
    (Equiv.addRight p).IsCycle ∧ ∀ y, (Equiv.addRight p) y ≠ y := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 (by have h : 1 < q := Fact.out; omega)
    exact not_isUnit_zero hp
  have hmove : ∀ y, (Equiv.addRight p) y ≠ y := fun y h => hp0 (by simpa using h)
  refine ⟨⟨0, hmove 0, fun y _ => ?_⟩, hmove⟩
  obtain ⟨u, rfl⟩ := hp
  refine ⟨((y * ↑u⁻¹).val : ℕ), ?_⟩
  rw [zpow_natCast, addRight_pow_apply, ZMod.natCast_zmod_val, zero_add, mul_assoc,
    Units.inv_mul, mul_one]

theorem isCycle_addRight_of_isCoprime {p : ℤ} (hp : IsCoprime (q : ℤ) p) :
    (Equiv.addRight (p : ZMod q)).IsCycle ∧ ∀ y, (Equiv.addRight (p : ZMod q)) y ≠ y :=
  isCycle_addRight_of_isUnit ((ZMod.isUnit_intCast_iff_isCoprime p q).2 hp)

/-- **Cyclic permutations of `q` circle points that preserve the cyclic order are rotations by
`p/q` with `gcd(p, q) = 1`.** If `σ` preserves the cyclic order of the counterclockwise labelled
distinct points `x i` and `σ` is one `q`-cycle (a cycle moving every label), then there is an
integer `p ∈ (-q/2, q/2]` coprime to `q` with `σ i = i + p` for all `i`. -/
theorem rotation_of_preserves_of_isCycle (hx : Function.Injective x) (hccw : CCWOrdered x)
    (hσ : PreservesCyclicOrder x σ) (hcyc : σ.IsCycle) (hfull : ∀ y, σ y ≠ y) :
    ∃ p : ℤ, IsCoprime (q : ℤ) p ∧ -(q : ℤ) < 2 * p ∧ 2 * p ≤ q ∧
      ∀ i, σ i = i + (p : ZMod q) := by
  have hrot := eq_add_of_preserves hx hccw hσ
  set p0 := σ 0
  have hσeq : σ = Equiv.addRight p0 := by ext1 i; simp [hrot i]
  -- the labels `0` and `1` lie in the same cycle
  obtain ⟨n, hn⟩ := hcyc.sameCycle (hfull 0) (hfull 1)
  have hunit : IsUnit p0 := by
    rw [hσeq] at hn
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg n
    · subst hm
      rw [zpow_natCast, addRight_pow_apply, zero_add] at hn
      exact isUnit_iff_exists_inv'.2 ⟨_, hn⟩
    · subst hm
      rw [zpow_neg, zpow_natCast, Perm.inv_eq_iff_eq, addRight_pow_apply] at hn
      have h1 : (-(m : ZMod q)) * p0 = 1 := by
        linear_combination hn
      exact isUnit_iff_exists_inv'.2 ⟨_, h1⟩
  refine ⟨p0.valMinAbs, ?_, ?_, ?_, ?_⟩
  · rw [← ZMod.isUnit_intCast_iff_isCoprime, ZMod.coe_valMinAbs]
    exact hunit
  · have := p0.valMinAbs_mem_Ioc
    linarith [this.1]
  · have := p0.valMinAbs_mem_Ioc
    linarith [this.2]
  · intro i
    rw [ZMod.coe_valMinAbs]
    exact hrot i

end MLC.Foundations.Form
