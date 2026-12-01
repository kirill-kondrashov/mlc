import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Order.Basic

/-!
# Walks of exact length in a finite relation, and the growth lemma

For a relation `R` on a type `V`, `Reach R n x y` says that there is a walk
`x = c 0 → c 1 → ⋯ → c n = y` of exact length `n` with `R (c i) (c (i+1))`.
This is the exact-length reachability of the digraph of `R` (Brualdi–Ryser,
*Combinatorial matrix theory*, §3.4; Seneta, *Non-negative matrices*, §1.2).

We prove the composition law `Reach R (a + b) = Reach R a ∘ Reach R b`, the description by
functions `ℕ → V`, backward and forward closure, and the **growth lemma**: an increasing
sequence of finsets of a finite type that can only stabilise at `univ` reaches `univ` after
`card V - card (T 0)` steps. These are the combinatorial tools of Wielandt's theorem
(file `FNewWielandt`).
-/

namespace MLC.Foundations.New

variable {V : Type*} (R : V → V → Prop)

/-- `Reach R n x y`: there is a walk of exact length `n` from `x` to `y` along `R`. -/
def Reach : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, Reach n x z ∧ R z y

variable {R}

@[simp] theorem reach_zero {x y : V} : Reach R 0 x y ↔ x = y := Iff.rfl

theorem reach_succ {n : ℕ} {x y : V} : Reach R (n + 1) x y ↔ ∃ z, Reach R n x z ∧ R z y :=
  Iff.rfl

theorem reach_one {x y : V} : Reach R 1 x y ↔ R x y := by
  simp [reach_succ]

/-- Composition of walks. -/
theorem reach_add {a b : ℕ} {x y : V} :
    Reach R (a + b) x y ↔ ∃ z, Reach R a x z ∧ Reach R b z y := by
  induction b generalizing y with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, reach_succ]
    constructor
    · rintro ⟨w, hw, hwy⟩
      obtain ⟨z, hz, hzw⟩ := ih.1 hw
      exact ⟨z, hz, w, hzw, hwy⟩
    · rintro ⟨z, hz, w, hzw, hwy⟩
      exact ⟨w, ih.2 ⟨z, hz, hzw⟩, hwy⟩

theorem Reach.trans {a b : ℕ} {x y z : V} (h₁ : Reach R a x y) (h₂ : Reach R b y z) :
    Reach R (a + b) x z :=
  reach_add.2 ⟨y, h₁, h₂⟩

theorem reach_succ' {n : ℕ} {x y : V} : Reach R (n + 1) x y ↔ ∃ z, R x z ∧ Reach R n z y := by
  rw [Nat.add_comm, reach_add]
  simp only [reach_one]

/-- A walk along a sequence. -/
theorem reach_of_seq (c : ℕ → V) (hc : ∀ i, R (c i) (c (i + 1))) (i m : ℕ) :
    Reach R m (c i) (c (i + m)) := by
  induction m with
  | zero => simp
  | succ m ih => exact ⟨c (i + m), ih, by simpa [Nat.add_assoc] using hc (i + m)⟩

/-- A walk of length `n` is given by a function `c : ℕ → V`. -/
theorem exists_seq_of_reach {n : ℕ} {x y : V} (h : Reach R n x y) :
    ∃ c : ℕ → V, c 0 = x ∧ c n = y ∧ ∀ i < n, R (c i) (c (i + 1)) := by
  classical
  induction n generalizing y with
  | zero => exact ⟨fun _ => x, rfl, h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨z, hz, hzy⟩ := h
    obtain ⟨c, hc0, hcn, hc⟩ := ih hz
    refine ⟨fun i => if i ≤ n then c i else y, by simp [hc0], by simp, ?_⟩
    intro i hi
    by_cases hin : i + 1 ≤ n
    · simpa [hin, show i ≤ n by omega] using hc i (by omega)
    · have : i = n := by omega
      subst this
      simpa [hcn, show ¬ (i + 1 ≤ i) by omega] using hzy

/-- If every point has an `R`-predecessor, walks of length `k` between all pairs propagate to
all lengths `m ≥ k`. -/
theorem reach_of_le {k m : ℕ} (hpred : ∀ y, ∃ z, R z y) (hk : ∀ x y, Reach R k x y)
    (hkm : k ≤ m) : ∀ x y, Reach R m x y := by
  induction m with
  | zero => intro x y; have : k = 0 := by omega
            subst this; exact hk x y
  | succ m ih =>
    rcases Nat.lt_or_ge m k with h | h
    · have : k = m + 1 := by omega
      subst this; exact hk
    · intro x y
      obtain ⟨z, hz⟩ := hpred y
      exact ⟨z, ih h x z, hz⟩

/-- A set closed under `R`-predecessors is closed under predecessors along walks. -/
theorem mem_of_reach_of_pred_closed {T : Set V} (hT : ∀ x z, R x z → z ∈ T → x ∈ T)
    {n : ℕ} {x z : V} (h : Reach R n x z) (hz : z ∈ T) : x ∈ T := by
  induction n generalizing z with
  | zero => exact (show x = z from h) ▸ hz
  | succ n ih =>
    obtain ⟨w, hw, hwz⟩ := h
    exact ih hw (hT w z hwz hz)

/-- **Growth lemma.** Let `T 0 ⊆ T 1 ⊆ ⋯` be finsets of a finite type such that the sequence can
stop growing only at `univ`. Then `T k = univ` as soon as `card V ≤ card (T 0) + k`. -/
theorem eq_univ_of_growth [Fintype V] [DecidableEq V] (T : ℕ → Finset V)
    (hmono : ∀ k, T k ⊆ T (k + 1)) (hstop : ∀ k, T (k + 1) = T k → T k = Finset.univ)
    {k : ℕ} (hk : Fintype.card V ≤ (T 0).card + k) : T k = Finset.univ := by
  have key : ∀ k, T k = Finset.univ ∨ (T 0).card + k ≤ (T k).card := by
    intro k
    induction k with
    | zero => right; simp
    | succ k ih =>
      by_cases hu : T k = Finset.univ
      · left
        exact Finset.eq_univ_of_forall fun x => hmono k (hu ▸ Finset.mem_univ x)
      · rcases ih with h | h
        · exact absurd h hu
        · right
          have hne : T k ≠ T (k + 1) := fun he => hu (hstop k he.symm)
          have hss : T k ⊂ T (k + 1) := Finset.ssubset_iff_subset_ne.2 ⟨hmono k, hne⟩
          have := Finset.card_lt_card hss
          omega
  rcases key k with h | h
  · exact h
  · exact Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (le_trans hk h))

end MLC.Foundations.New
