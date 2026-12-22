import Mathlib

/-!
# The tuning monoid acts on binary words by substitution

Douady's tuning of external angles replaces, in the binary expansion of an angle, the digit `0` by the
period block of the smaller angle `θ₋` of a window and the digit `1` by the period block of the
larger angle `θ₊` (both blocks have the length `p`, the period of the window). A tuning is therefore
a *block substitution* `0 ↦ a`, `1 ↦ b`, an endomorphism of the free monoid on two letters, and the
composition of tunings is the composition of substitutions: the angles of the window `v ∗ w` are
`σ_v (a_w)` and `σ_v (b_w)`. This file proves what is purely combinatorial about that picture; the
dictionary with the parameter plane (the angles of a window, the landing of rays) is a theorem of the
literature that is not formalized.

* `subst_comp`: the composition law `σ_{(a,b)} ∘ σ_{(c,d)} = σ_{(σ_{(a,b)} c, σ_{(a,b)} d)}`.
* `eq_id_or_swap_of_inverse` and `units_eq_one_or_swapUnit`: **the only invertible substitutions are
  the identity and the exchange of the digits**, so the group of units of the monoid of substitutions
  has order `2` (`card_units`). The exchange is complex conjugation on angles (`θ ↦ 1 - θ`
  complements the digits). Every other substitution is a tuning in the proper sense: it is not
  invertible, and its image is a proper part of the space of words.
* `lex_substList`: a substitution with two blocks of the same positive length, the first smaller than
  the second, preserves the lexicographic order of words, so the tuning preserves the order in which
  the angles are met: inside a copy the order of encounter is the order of `M`.
* `drop_substList`: the shift by one letter on the words is conjugated to the shift by the block length
  on their images, the combinatorial form of renormalization.
* `period_doubling_prefix`: the substitution `0 ↦ 01`, `1 ↦ 10` of the window of period `2` produces
  the prefix `0110 1001` of the Thue–Morse word, the binary expansion of the external angle of the
  Feigenbaum point.
-/

namespace MLC.Research

namespace TuningWords

open FreeMonoid

/-- Words on the alphabet `Bool`: `false` is the digit `0` and `true` the digit `1` of a binary
expansion. -/
abbrev Word := FreeMonoid Bool

/-- The block substitution `0 ↦ a`, `1 ↦ b`. -/
def subst (a b : Word) : Word →* Word := FreeMonoid.lift fun x : Bool => if x then b else a

@[simp] theorem subst_false (a b : Word) : subst a b (of false) = a := by simp [subst]

@[simp] theorem subst_true (a b : Word) : subst a b (of true) = b := by simp [subst]

/-- The exchange of the digits `0` and `1`. -/
def swap : Word →* Word := subst (of true) (of false)

theorem swap_comp_swap : swap.comp swap = MonoidHom.id Word := by
  apply FreeMonoid.hom_eq
  intro x
  cases x <;> simp [swap]

/-- **Substitutions compose by substitution.** The star product of two windows. -/
theorem subst_comp (a b c d : Word) :
    (subst a b).comp (subst c d) = subst (subst a b c) (subst a b d) := by
  apply FreeMonoid.hom_eq
  intro x
  cases x <;> simp

theorem length_ne_zero_of_ne_one {x : Word} (h : x ≠ 1) : 1 ≤ x.toList.length := by
  by_contra hlt
  push Not at hlt
  have h0 : x.toList = [] := List.length_eq_zero_iff.1 (by omega)
  exact h (FreeMonoid.ext (by simpa using h0))

/-- A substitution that sends no letter to the empty word does not shorten a word. -/
theorem length_le_length_map (f : Word →* Word) (hf : ∀ x : Bool, f (of x) ≠ 1) (y : Word) :
    y.toList.length ≤ (f y).toList.length := by
  induction y using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul b a iha =>
    rw [map_mul, FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.length_append, List.length_append,
      FreeMonoid.toList_of, List.length_singleton]
    have := length_ne_zero_of_ne_one (hf b)
    omega

/-- A word of length one is a letter. -/
theorem exists_of_length_eq_one {x : Word} (h : x.toList.length = 1) : ∃ y : Bool, x = of y := by
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 h
  exact ⟨y, FreeMonoid.ext (by simpa using hy)⟩

/-- **The invertible substitutions of two letters are the identity and the exchange.** A monoid
endomorphism of the free monoid on `{0, 1}` that has a two-sided inverse is either the identity or
the exchange of the digits. The exchange is complex conjugation on the external angles
(`θ ↦ 1 - θ` complements the binary digits). -/
theorem eq_id_or_swap_of_inverse (f g : Word →* Word) (hfg : f.comp g = MonoidHom.id Word)
    (hgf : g.comp f = MonoidHom.id Word) : f = MonoidHom.id Word ∨ f = swap := by
  have hfg' : ∀ y, f (g y) = y := fun y => by simpa using congrArg (fun h => h y) hfg
  have hgf' : ∀ y, g (f y) = y := fun y => by simpa using congrArg (fun h => h y) hgf
  have hne : ∀ x : Bool, f (of x) ≠ 1 := by
    intro x h
    have h1 := hgf' (of x)
    rw [h, map_one] at h1
    have := congrArg (fun a => a.toList.length) h1
    simp at this
  have hg_ne : ∀ x : Bool, g (of x) ≠ 1 := by
    intro x h
    have h1 := hfg' (of x)
    rw [h, map_one] at h1
    have := congrArg (fun a => a.toList.length) h1
    simp at this
  have hlen : ∀ x : Bool, (g (of x)).toList.length = 1 := by
    intro x
    have h1 := length_le_length_map f hne (g (of x))
    rw [hfg' (of x), FreeMonoid.toList_of, List.length_singleton] at h1
    have := length_ne_zero_of_ne_one (hg_ne x)
    omega
  obtain ⟨y₀, hy₀⟩ := exists_of_length_eq_one (hlen false)
  obtain ⟨y₁, hy₁⟩ := exists_of_length_eq_one (hlen true)
  have hf₀ : f (of y₀) = of false := by rw [← hy₀]; exact hfg' _
  have hf₁ : f (of y₁) = of true := by rw [← hy₁]; exact hfg' _
  cases y₀ <;> cases y₁
  · exact absurd (FreeMonoid.of_injective (hf₀.symm.trans hf₁)) (by decide)
  · left
    apply FreeMonoid.hom_eq
    intro x
    cases x
    · simpa using hf₀
    · simpa using hf₁
  · right
    apply FreeMonoid.hom_eq
    intro x
    cases x
    · simpa [swap] using hf₁
    · simpa [swap] using hf₀
  · exact absurd (FreeMonoid.of_injective (hf₀.symm.trans hf₁)) (by decide)

/-- The exchange of the digits as a unit of the monoid of substitutions. -/
def swapUnit : (Monoid.End Word)ˣ := ⟨swap, swap, swap_comp_swap, swap_comp_swap⟩

theorem swapUnit_ne_one : swapUnit ≠ 1 := by
  intro h
  have h1 : swap (of false) = (1 : Monoid.End Word) (of false) := by
    have := congrArg (fun u : (Monoid.End Word)ˣ => (u : Monoid.End Word) (of false)) h
    exact this
  have h2 : (of true : Word) = of false := by simpa [swap] using h1
  exact absurd (FreeMonoid.of_injective h2) (by decide)

/-- **The group of units of the monoid of substitutions is `{1, swap}`.** -/
theorem units_eq_one_or_swapUnit (u : (Monoid.End Word)ˣ) : u = 1 ∨ u = swapUnit := by
  rcases eq_id_or_swap_of_inverse u.1 u.2 u.mul_inv u.inv_mul with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

theorem card_units : Nat.card (Monoid.End Word)ˣ = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨1, swapUnit, swapUnit_ne_one.symm, ?_⟩
  ext u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact units_eq_one_or_swapUnit u

/-! ### Substitution on lists and the order of words -/

/-- The substitution `0 ↦ a`, `1 ↦ b` on lists of digits. -/
def substList (a b : List Bool) (x : List Bool) : List Bool :=
  x.flatMap fun c => if c then b else a

theorem toList_subst (a b x : Word) :
    FreeMonoid.toList (subst a b x) =
      substList (FreeMonoid.toList a) (FreeMonoid.toList b) (FreeMonoid.toList x) := by
  rw [subst, FreeMonoid.lift_apply, FreeMonoid.toList_prod, substList, List.flatMap,
    List.map_map]
  congr 2
  funext c
  by_cases hc : c = true <;> simp [hc]

@[simp] theorem substList_nil (a b : List Bool) : substList a b [] = [] := rfl

theorem substList_cons (a b : List Bool) (c : Bool) (x : List Bool) :
    substList a b (c :: x) = (if c then b else a) ++ substList a b x := by
  simp [substList, List.flatMap_cons]

theorem length_substList (a b : List Bool) {p : ℕ} (ha : a.length = p) (hb : b.length = p)
    (x : List Bool) : (substList a b x).length = p * x.length := by
  induction x with
  | nil => simp
  | cons c x ih =>
    rw [substList_cons, List.length_append, ih, List.length_cons]
    cases c <;> simp [ha, hb] <;> ring

/-- The image of a word begins with the block of its first letter. -/
theorem take_substList (a b : List Bool) {p : ℕ} (ha : a.length = p) (hb : b.length = p)
    (c : Bool) (x : List Bool) :
    (substList a b (c :: x)).take p = if c then b else a := by
  rw [substList_cons]
  cases c
  · simpa using List.take_left' (l₁ := a) (l₂ := substList a b x) ha
  · simpa using List.take_left' (l₁ := b) (l₂ := substList a b x) hb

/-- **Renormalization is a conjugacy of shifts.** Removing the image of the first letter from the
image of a word is the image of the word without its first letter. -/
theorem drop_substList (a b : List Bool) {p : ℕ} (ha : a.length = p) (hb : b.length = p)
    (c : Bool) (x : List Bool) : (substList a b (c :: x)).drop p = substList a b x := by
  rw [substList_cons]
  cases c
  · simpa using List.drop_left' (l₁ := a) (l₂ := substList a b x) ha
  · simpa using List.drop_left' (l₁ := b) (l₂ := substList a b x) hb

/-- Blocks of the same length: the first difference of `a ++ s` and `b ++ t` lies in the blocks. -/
theorem lex_append_of_lex_of_length_eq {a b : List Bool} (h : List.Lex (· < ·) a b)
    (hl : a.length = b.length) (s t : List Bool) : List.Lex (· < ·) (a ++ s) (b ++ t) := by
  revert hl
  induction h with
  | nil => intro hl; simp at hl
  | cons h ih =>
    intro hl
    simp only [List.cons_append]
    exact List.Lex.cons (ih (by simpa using hl))
  | rel h => intro _; exact List.Lex.rel h

theorem lex_nil_append {blk : List Bool} (h : blk ≠ []) (s : List Bool) :
    List.Lex (· < ·) [] (blk ++ s) := by
  cases blk with
  | nil => exact absurd rfl h
  | cons c cs => exact List.Lex.nil

/-- **Tuning preserves the order of encounter.** A substitution with two blocks of the same positive
length, the first smaller than the second in the lexicographic order, preserves the lexicographic
order of words. -/
theorem lex_substList {a b : List Bool} (hab : List.Lex (· < ·) a b) (hl : a.length = b.length)
    (hpos : 0 < a.length) {x y : List Bool} (h : List.Lex (· < ·) x y) :
    List.Lex (· < ·) (substList a b x) (substList a b y) := by
  have ha : a ≠ [] := fun h0 => by simp [h0] at hpos
  have hb : b ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hl
    omega
  induction h with
  | nil =>
    rename_i d l
    rw [substList_nil, substList_cons]
    cases d
    · exact lex_nil_append (by simpa using ha) _
    · exact lex_nil_append (by simpa using hb) _
  | cons h ih =>
    rename_i c l₁ l₂
    rw [substList_cons, substList_cons]
    exact List.Lex.append_left _ ih _
  | rel h =>
    rename_i c d l₁ l₂
    rw [Bool.lt_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [substList_cons, substList_cons]
    exact lex_append_of_lex_of_length_eq hab hl _ _

/-- **The period doubling window.** The substitution `0 ↦ 01`, `1 ↦ 10` of the window of period `2`
(the angles `1/3 = 0.(01)` and `2/3 = 0.(10)`), applied three times to the digit `0`, gives the prefix
`0110 1001` of the Thue–Morse word, the binary expansion of the external angle of the Feigenbaum
point. -/
theorem period_doubling_prefix :
    (substList [false, true] [true, false])^[3] [false] =
      [false, true, true, false, true, false, false, true] := by
  decide

/-- The two angles of the period doubling window are `01` and `10`, and `01 < 10`. -/
theorem period_doubling_lex : List.Lex (· < ·) [false, true] [true, false] :=
  List.Lex.rel (by decide)

end TuningWords

end MLC.Research
