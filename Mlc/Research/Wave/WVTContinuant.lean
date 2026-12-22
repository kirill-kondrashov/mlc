import Mathlib
import Mlc.Research.Wave.WVTChain
/-!
# Continued fractions: the relative period of a satellite step against the invariants `h` and `d`

Kahn–Kapiamba–Lyubich (arXiv:2606.27272, §1.3) sort the primitive types by the invariants of the
chain of satellite copies above them: for a satellite with rotation number
`p/q = [0; a₁, …, a_k]`, `h(p/q) = sup aᵢ` (large for near-parabolic satellites) and `d(p/q) = k`
(large for near-neutral satellites).  The relative period of the satellite step is `q`, the
denominator of the continued fraction, and the towers of the repository (`WidthTower.rel`) record
only `q`.  This module proves, for the denominator `q = cfDenom [a₁, …, a_k]` computed by the
continuant recurrence `q_j = a_j q_{j-1} + q_{j-2}`, that

* `le_cfDenom_of_mem`: every partial quotient is at most `q` (`h ≤ q`);
* `length_le_cfDenom`: the length is at most `q` (`d ≤ q`), through `fib_succ_le_cfDenom`:
  `q ≥ F_{k+1}`;
* `cfDenom_le_prod`: `q ≤ ∏ (aᵢ + 1) ≤ (h + 1)^d`;
* `cfDenom_bounded_iff`: the denominators of a family of continued fractions are bounded if and only
  if `h` and `d` are bounded for the family;
* `Family.boundedRel_iff_boundedType`: the relative periods of the chains of a family `F`
  (`WVTChain.lean`) are bounded if and only if `h` and `d` of the continued fractions of its steps
  are bounded.

So "bounded relative periods of the virtual tower" is the same as the finiteness of `h` and `d` over
the steps, and the cases `h(C) = ∞` (near-parabolic), `d(C) = ∞` (near-neutral) are the cases
with unbounded relative periods.  The module models the continuant recurrence only: that the
satellite copy with rotation number `[0; a₁, …, a_k]` has period `q` relative to its parent is a
fact about the Mandelbrot set that is used, not proved, and no rational `p/q` is constructed.
-/

namespace MLC.Research.WVT

open Finset

noncomputable section

/-- One step of the continuant recurrence: from `(q_{j-1}, q_j)` to `(q_j, a q_j + q_{j-1})`. -/
def cfStep (p : ℕ × ℕ) (a : ℕ) : ℕ × ℕ := (p.2, a * p.2 + p.1)

/-- The pair `(q_{k-1}, q_k)` of consecutive denominators of `[0; a₁, …, a_k]`, started from `(0, 1)`. -/
def cfState (l : List ℕ) : ℕ × ℕ := l.foldl cfStep (0, 1)

/-- The denominator `q = q_k` of the continued fraction `[0; a₁, …, a_k]` of a list of partial
quotients: the period of the satellite copy relative to its parent. -/
def cfDenom (l : List ℕ) : ℕ := (cfState l).2

theorem cfState_nil : cfState [] = (0, 1) := rfl

theorem cfState_append_singleton (l : List ℕ) (a : ℕ) :
    cfState (l ++ [a]) = cfStep (cfState l) a := by
  simp [cfState, List.foldl_append]

/-- With positive partial quotients, `q_{j-1} ≤ q_j` and `q_j ≥ 1`. -/
theorem inv_state : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) →
    (cfState l).1 ≤ (cfState l).2 ∧ 1 ≤ (cfState l).2 := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; simp [cfState_nil]
  | append_singleton l a ih =>
    intro h
    have ha : 1 ≤ a := h a (by simp)
    have hl : ∀ b ∈ l, 1 ≤ b := fun b hb => h b (by simp [hb])
    obtain ⟨h1, h2⟩ := ih hl
    rw [cfState_append_singleton]
    simp only [cfStep]
    constructor <;> nlinarith

theorem cfDenom_append_singleton (l : List ℕ) (a : ℕ) :
    cfDenom (l ++ [a]) = a * cfDenom l + (cfState l).1 := by
  simp [cfDenom, cfState_append_singleton, cfStep]

/-- The denominators grow at least like the Fibonacci numbers: `F_k ≤ q_{k-1}` and `F_{k+1} ≤ q_k`. -/
theorem fib_le_state : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) →
    Nat.fib l.length ≤ (cfState l).1 ∧ Nat.fib (l.length + 1) ≤ (cfState l).2 := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; simp [cfState_nil]
  | append_singleton l a ih =>
    intro h
    have ha : 1 ≤ a := h a (by simp)
    have hl : ∀ b ∈ l, 1 ≤ b := fun b hb => h b (by simp [hb])
    obtain ⟨h1, h2⟩ := ih hl
    obtain ⟨h3, h4⟩ := inv_state l hl
    rw [cfState_append_singleton]
    simp only [cfStep, List.length_append, List.length_singleton]
    refine ⟨h2, ?_⟩
    have e : Nat.fib (l.length + 1 + 1) = Nat.fib l.length + Nat.fib (l.length + 1) :=
      Nat.fib_add_two
    rw [e]
    nlinarith

theorem fib_succ_le_cfDenom {l : List ℕ} (h : ∀ a ∈ l, 1 ≤ a) :
    Nat.fib (l.length + 1) ≤ cfDenom l := (fib_le_state l h).2

/-- `d ≤ F_{d+1}`. -/
theorem le_fib_succ : ∀ d : ℕ, d ≤ Nat.fib (d + 1) ∧ d + 1 ≤ Nat.fib (d + 2) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : 1 ≤ Nat.fib (d + 1) := Nat.fib_pos.2 (by omega)
    have e : Nat.fib (d + 1 + 2) = Nat.fib (d + 1) + Nat.fib (d + 2) := Nat.fib_add_two
    refine ⟨h2, ?_⟩
    omega

/-- **`d ≤ q`**: the length of the continued fraction is at most the denominator. -/
theorem length_le_cfDenom {l : List ℕ} (h : ∀ a ∈ l, 1 ≤ a) : l.length ≤ cfDenom l :=
  (le_fib_succ l.length).1.trans (fib_succ_le_cfDenom h)

/-- **`h ≤ q`**: every partial quotient is at most the denominator. -/
theorem le_cfDenom_of_mem : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → ∀ a ∈ l, a ≤ cfDenom l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _ a ha; simp at ha
  | append_singleton l x ih =>
    intro h a ha
    have hx : 1 ≤ x := h x (by simp)
    have hl : ∀ b ∈ l, 1 ≤ b := fun b hb => h b (by simp [hb])
    obtain ⟨h3, h4⟩ := inv_state l hl
    have hd : cfDenom l = (cfState l).2 := rfl
    rw [cfDenom_append_singleton, hd]
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · have := ih hl a ha
      rw [hd] at this
      nlinarith
    · nlinarith

/-- **`q ≤ ∏ (aᵢ + 1)`**. -/
theorem cfDenom_le_prod : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) →
    cfDenom l ≤ (l.map (· + 1)).prod := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; simp [cfDenom, cfState_nil]
  | append_singleton l x ih =>
    intro h
    have hx : 1 ≤ x := h x (by simp)
    have hl : ∀ b ∈ l, 1 ≤ b := fun b hb => h b (by simp [hb])
    obtain ⟨h3, h4⟩ := inv_state l hl
    have h5 := ih hl
    have hd : cfDenom l = (cfState l).2 := rfl
    rw [cfDenom_append_singleton, hd]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [hd] at h5
    have h6 := Nat.mul_le_mul_right (x + 1) h5
    nlinarith

/-- **The denominators of a family of continued fractions are bounded if and only if the partial
quotients and the lengths are.** (`h(C) < ∞` and `d(C) < ∞` of Kahn–Kapiamba–Lyubich.) -/
theorem cfDenom_bounded_iff {ι : Type*} (L : ι → List ℕ) (hpos : ∀ i, ∀ a ∈ L i, 1 ≤ a) :
    (∃ Q : ℕ, ∀ i, cfDenom (L i) ≤ Q) ↔
      ∃ H D : ℕ, ∀ i, (∀ a ∈ L i, a ≤ H) ∧ (L i).length ≤ D := by
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨Q, Q, fun i => ⟨fun a ha => ?_, ?_⟩⟩
    · exact (le_cfDenom_of_mem _ (hpos i) a ha).trans (hQ i)
    · exact (length_le_cfDenom (hpos i)).trans (hQ i)
  · rintro ⟨H, D, hHD⟩
    refine ⟨(H + 1) ^ D, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := hHD i
    have h3 := cfDenom_le_prod (L i) (hpos i)
    have h4 : ((L i).map (· + 1)).prod ≤ (H + 1) ^ ((L i).map (· + 1)).length :=
      List.prod_le_pow_length _ _ fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        exact Nat.add_le_add_right (h1 a ha) 1
    rw [List.length_map] at h4
    exact h3.trans (h4.trans (pow_le_pow_right₀ (by omega) h2))

namespace Family

/-- **Bounded relative periods of a family of chains are bounded `h` and `d`.** If the relative period
of the step `s` of the chain `k` is the denominator of the continued fraction `L k s` of positive
partial quotients, the relative periods are bounded if and only if the partial quotients and the
lengths of the continued fractions are bounded. -/
theorem boundedRel_iff_boundedType (F : Family) (L : ℕ → ℕ → List ℕ)
    (hpos : ∀ k s, ∀ a ∈ L k s, 1 ≤ a)
    (hrel : ∀ k s, s ≤ (F k).n → (F k).rel s = cfDenom (L k s)) :
    F.BoundedRel ↔ ∃ H D : ℕ, ∀ k s, s ≤ (F k).n →
      (∀ a ∈ L k s, a ≤ H) ∧ (L k s).length ≤ D := by
  let ι := {p : ℕ × ℕ // p.2 ≤ (F p.1).n}
  have key := cfDenom_bounded_iff (ι := ι) (fun p => L p.1.1 p.1.2) (fun p => hpos p.1.1 p.1.2)
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨H, D, hHD⟩ := key.1 ⟨P, fun p => by
      rw [← hrel p.1.1 p.1.2 p.2]
      exact hP p.1.1 p.1.2 p.2⟩
    exact ⟨H, D, fun k s hs => hHD ⟨(k, s), hs⟩⟩
  · rintro ⟨H, D, hHD⟩
    obtain ⟨Q, hQ⟩ := key.2 ⟨H, D, fun p => hHD p.1.1 p.1.2 p.2⟩
    exact ⟨Q, fun k s hs => by rw [hrel k s hs]; exact hQ ⟨(k, s), hs⟩⟩

end Family

end

end MLC.Research.WVT
