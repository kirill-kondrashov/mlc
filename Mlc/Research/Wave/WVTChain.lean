import Mlc.Research.RecordArgument
import Mlc.Research.Problem44

/-!
# Virtual satellite chains and the bounded or unbounded relative periods of the virtual tower

The survey (Dudko, arXiv:2512.24171, §4.5) attaches to a parameter whose first renormalization is
primitive a canonical chain of satellite copies `M = M^(0) ⊋ M^(1) ⊋ ⋯ ⊋ M^(n+1)`, such that `M^(s+1)`
is a maximal satellite subcopy of `M^(s)`; the period of `M^(s+1)` relative to `M^(s)` is the
denominator `q` of the rotation number `p/q` of the satellite.  The primitive copy `M₁` is close to
the main Molecule if and only if the period of `M^(n+1)` is big.  Kahn–Kapiamba–Lyubich
(arXiv:2606.27272, §1.3) sort the families of primitive types into four cases by the invariants
`l, h, d` of this chain; Dudko's two subcases of the virtual Molecule are two of the four.

This module models the numerical part of that picture and nothing else.

* **`SatChain`**: a finite chain `M^(0) ⊋ ⋯ ⊋ M^(n+1)` by its relative periods `rel s ≥ 2`
  (`s ≤ n`), with the periods `period s` of the copies, and the total period `total` of `M^(n+1)`.
  `two_pow_le_total`, `rel_le_total`, `total_le_pow` bound the total period between a function of the
  length and a function of the largest relative period, and `long_or_large` says that a big total
  period forces a long chain or a big relative period: the numerical form of "`M₁` is close to the
  Molecule if and only if the period of `M^(n+1)` is big".  The closeness of `M₁` to the Molecule
  is a statement about the position of `M₁` in the parameter plane and is not modelled.
* **`Family`, `Family.BoundedTotal`, `Family.BoundedLength`, `Family.BoundedRel`**: one chain for each
  ordinary level `k`.  `Family.boundedTotal_iff` shows that the total periods are bounded if and
  only if the chain lengths and the relative periods are bounded.  Four cases remain
  (`Family.four_cases`), and the mixed case, unbounded lengths and unbounded relative periods, is not
  one of the survey's two subcases.
* **`Blocks T F`**: a virtual tower `T` (a `WidthTower`) is the concatenation of the chains of `F`:
  the block `k` occupies the levels `off k, …, off k + (F k).n` and carries the relative periods of the
  chain.  `Blocks.rel_bounded_iff` shows that `T` has bounded relative periods if and only if `F` has
  bounded relative periods, and `Blocks.period_block` that the period over a block is the total period
  of the chain.
* **`aPrioriBounds_of_blocks`**: the recursion of Problem 4.4 in the language of chains.  Whatever the
  lengths of the chains, a virtual tower of bounded relative periods needs the exponential bound
  (Lemma VT1) and one of unbounded relative periods needs the cap at the large periods
  (Lemma VG2); the linear dichotomy covers both.  So the mixed case needs no new analytic input
  beyond Lemmas VG2 and VD2, and the dictionary has to class it with the virtual near-neutral
  case, which the survey does not mention.

Nothing here defines a virtual level, a width or a modulus: the widths are those of the
`WidthTower`.
-/

namespace MLC.Research.WVT

open Finset

noncomputable section

/-- **A virtual satellite chain** `M^(0) ⊋ M^(1) ⊋ ⋯ ⊋ M^(n+1)`, given by the period `rel s ≥ 2` of
`M^(s+1)` relative to `M^(s)` for `s ≤ n` (the denominator of the rotation number of the satellite). -/
structure SatChain where
  n : ℕ
  rel : ℕ → ℕ
  two_le : ∀ s, s ≤ n → 2 ≤ rel s

namespace SatChain

variable (C : SatChain)

/-- The period of the copy `M^(s)`: the product of the first `s` relative periods. -/
def period (s : ℕ) : ℕ := ∏ j ∈ range s, C.rel j

/-- The total period of the chain: the period of `M^(n+1)`. -/
def total : ℕ := C.period (C.n + 1)

theorem period_zero : C.period 0 = 1 := by simp [period]

theorem period_succ (s : ℕ) : C.period (s + 1) = C.period s * C.rel s := by
  simp [period, Finset.prod_range_succ]

theorem two_pow_le_period {s : ℕ} (hs : s ≤ C.n + 1) : 2 ^ s ≤ C.period s := by
  unfold period
  calc 2 ^ s = ∏ _j ∈ range s, 2 := by simp
    _ ≤ ∏ j ∈ range s, C.rel j :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun j hj =>
        C.two_le j (by have := Finset.mem_range.1 hj; omega)

theorem period_le_pow {P : ℕ} (hP : ∀ s, s ≤ C.n → C.rel s ≤ P) {s : ℕ} (hs : s ≤ C.n + 1) :
    C.period s ≤ P ^ s := by
  unfold period
  calc ∏ j ∈ range s, C.rel j ≤ ∏ _j ∈ range s, P :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun j hj =>
          hP j (by have := Finset.mem_range.1 hj; omega)
    _ = P ^ s := by simp

theorem period_lt_succ {s : ℕ} (hs : s ≤ C.n) : C.period s < C.period (s + 1) := by
  have h2 := C.two_le s hs
  have h1 : 0 < C.period s := lt_of_lt_of_le (by positivity) (C.two_pow_le_period (by omega))
  rw [period_succ]
  nlinarith

theorem period_mono {s t : ℕ} (hst : s ≤ t) (ht : t ≤ C.n + 1) : C.period s ≤ C.period t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih =>
    exact (ih (by omega)).trans (C.period_lt_succ (by omega)).le

/-- The total period is at least `2 ^ (n + 1)`: a long chain has a big total period. -/
theorem two_pow_le_total : 2 ^ (C.n + 1) ≤ C.total := C.two_pow_le_period le_rfl

/-- Each relative period divides the total period, so it is at most the total period. -/
theorem rel_le_total {s : ℕ} (hs : s ≤ C.n) : C.rel s ≤ C.total := by
  have h1 : C.rel s ∣ C.period (s + 1) := ⟨C.period s, by rw [period_succ, mul_comm]⟩
  have h2 : 0 < C.period (s + 1) :=
    lt_of_lt_of_le (by positivity) (C.two_pow_le_period (by omega))
  exact (Nat.le_of_dvd h2 h1).trans (C.period_mono (by omega) le_rfl)

/-- The total period is at most `P ^ (n + 1)` when all relative periods are at most `P`. -/
theorem total_le_pow {P : ℕ} (hP : ∀ s, s ≤ C.n → C.rel s ≤ P) : C.total ≤ P ^ (C.n + 1) :=
  C.period_le_pow hP le_rfl

/-- **A big total period forces a long chain or a big relative period.** If the total period exceeds
`P ^ N`, then either the chain has more than `N` steps, or some relative period exceeds `P`. -/
theorem long_or_large {N P : ℕ} (hbig : P ^ N < C.total) :
    N ≤ C.n ∨ ∃ s, s ≤ C.n ∧ P < C.rel s := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hN, hP⟩ := hcon
  have hP' : ∀ s, s ≤ C.n → C.rel s ≤ P := hP
  have hP1 : 1 ≤ P := by
    have := C.two_le 0 (Nat.zero_le _)
    have := hP' 0 (Nat.zero_le _)
    omega
  have h1 := C.total_le_pow hP'
  have h2 : P ^ (C.n + 1) ≤ P ^ N := pow_le_pow_right₀ hP1 (by omega)
  omega

/-- A short chain with small relative periods has a small total period. -/
theorem total_le_of_short {N P : ℕ} (hN : C.n < N) (hP : ∀ s, s ≤ C.n → C.rel s ≤ P) :
    C.total ≤ P ^ N := by
  have hP1 : 1 ≤ P := by
    have := C.two_le 0 (Nat.zero_le _)
    have := hP 0 (Nat.zero_le _)
    omega
  exact (C.total_le_pow hP).trans (pow_le_pow_right₀ hP1 (by omega))

end SatChain

/-! ### Families of chains: one chain for each ordinary level -/

/-- A virtual family: the chain of virtual satellite steps of each ordinary level `k`. -/
abbrev Family := ℕ → SatChain

namespace Family

variable (F : Family)

/-- The total periods of the chains are bounded. -/
def BoundedTotal : Prop := ∃ Q : ℕ, ∀ k, (F k).total ≤ Q

/-- The lengths of the chains are bounded. -/
def BoundedLength : Prop := ∃ N : ℕ, ∀ k, (F k).n ≤ N

/-- The relative periods of all steps of all chains are bounded. -/
def BoundedRel : Prop := ∃ P : ℕ, ∀ k s, s ≤ (F k).n → (F k).rel s ≤ P

/-- **The total periods are bounded if and only if the lengths and the relative periods are.** -/
theorem boundedTotal_iff : F.BoundedTotal ↔ F.BoundedLength ∧ F.BoundedRel := by
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨⟨Q, fun k => ?_⟩, ⟨Q, fun k s hs => ?_⟩⟩
    · have h1 := (F k).two_pow_le_total
      have h2 : (F k).n + 1 < 2 ^ ((F k).n + 1) := Nat.lt_two_pow_self
      have := hQ k
      omega
    · exact ((F k).rel_le_total hs).trans (hQ k)
  · rintro ⟨⟨N, hN⟩, ⟨P, hP⟩⟩
    refine ⟨(max P 1) ^ (N + 1), fun k => ?_⟩
    have hP' : ∀ s, s ≤ (F k).n → (F k).rel s ≤ max P 1 :=
      fun s hs => (hP k s hs).trans (le_max_left _ _)
    exact ((F k).total_le_pow hP').trans
      (pow_le_pow_right₀ (le_max_right _ _) (by have := hN k; omega))

/-- **The four cases** (lengths bounded or not, relative periods bounded or not). Dudko's virtual
bounded-type satellite case is the case with unbounded lengths and bounded relative periods, and
the virtual near-neutral case is contained in the case with bounded lengths and unbounded relative
periods (it has `n = 0`); the case with both unbounded is the mixed case. -/
theorem four_cases :
    (F.BoundedLength ∧ F.BoundedRel) ∨ (F.BoundedLength ∧ ¬ F.BoundedRel) ∨
      (¬ F.BoundedLength ∧ F.BoundedRel) ∨ (¬ F.BoundedLength ∧ ¬ F.BoundedRel) := by
  by_cases h1 : F.BoundedLength <;> by_cases h2 : F.BoundedRel <;> simp [h1, h2]

/-- **Unbounded total periods.** The total periods are unbounded if and only if the lengths or the
relative periods are unbounded. -/
theorem not_boundedTotal_iff : ¬ F.BoundedTotal ↔ ¬ F.BoundedLength ∨ ¬ F.BoundedRel := by
  rw [F.boundedTotal_iff, not_and_or]

end Family

/-! ### Towers as concatenations of chains -/

/-- **A virtual tower as the concatenation of the chains of `F`.** The block `k` occupies the levels
`off k, …, off k + (F k).n` of `T`, and the relative period of `T` at `off k + s` is the relative
period `rel s` of the chain. -/
structure Blocks (T : WidthTower) (F : Family) where
  off : ℕ → ℕ
  off_zero : off 0 = 0
  off_succ : ∀ k, off (k + 1) = off k + (F k).n + 1
  rel_eq : ∀ k s, s ≤ (F k).n → T.rel (off k + s) = (F k).rel s

namespace Blocks

variable {T : WidthTower} {F : Family}

theorem le_off (B : Blocks T F) (k : ℕ) : k ≤ B.off k := by
  induction k with
  | zero => simp [B.off_zero]
  | succ k ih => rw [B.off_succ]; omega

/-- Every level of the tower lies in a block. -/
theorem cover (B : Blocks T F) (m : ℕ) : ∃ k s, s ≤ (F k).n ∧ m = B.off k + s := by
  classical
  have hex : ∃ k, m < B.off (k + 1) := ⟨m, by have := B.le_off (m + 1); omega⟩
  obtain ⟨k, hk, hmin⟩ : ∃ k, m < B.off (k + 1) ∧ ∀ j < k, ¬ m < B.off (j + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hoff : B.off k ≤ m := by
    rcases k with _ | k
    · simp [B.off_zero]
    · exact not_lt.1 (hmin k (Nat.lt_succ_self k))
  refine ⟨k, m - B.off k, ?_, by omega⟩
  rw [B.off_succ] at hk
  omega

/-- **Bounded relative periods of the tower are bounded relative periods of the chains.** -/
theorem rel_bounded_iff (B : Blocks T F) : (∃ P : ℕ, ∀ m, T.rel m ≤ P) ↔ F.BoundedRel := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P, fun k s hs => by rw [← B.rel_eq k s hs]; exact hP _⟩
  · rintro ⟨P, hP⟩
    refine ⟨P, fun m => ?_⟩
    obtain ⟨k, s, hs, rfl⟩ := B.cover m
    rw [B.rel_eq k s hs]
    exact hP k s hs

/-- **Unbounded relative periods of the tower are unbounded relative periods of the chains.** -/
theorem rel_unbounded_iff (B : Blocks T F) : (∀ P : ℕ, ∃ m, P < T.rel m) ↔ ¬ F.BoundedRel := by
  rw [← B.rel_bounded_iff]
  constructor
  · rintro h ⟨P, hP⟩
    obtain ⟨m, hm⟩ := h P
    exact absurd (hP m) (not_le.2 hm)
  · intro h P
    by_contra hcon
    push_neg at hcon
    exact h ⟨P, hcon⟩

/-- **The period over a block is the total period of its chain.** -/
theorem period_block (B : Blocks T F) (k : ℕ) :
    T.period (B.off k) ((F k).n + 1) = (F k).total := by
  unfold WidthTower.period SatChain.total SatChain.period
  refine Finset.prod_congr rfl fun j hj => ?_
  exact B.rel_eq k j (by have := Finset.mem_range.1 hj; omega)

/-- **A priori bounds of the virtual tower give bounds for the genuine levels.** The block-initial
levels, the quadratic-like levels `f_k`, form a subsequence of the virtual tower. -/
theorem genuine_bounded (B : Blocks T F) (h : T.APrioriBounds) : ∃ M : ℝ, ∀ k, T.width (B.off k) ≤ M := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun k => hM _⟩

end Blocks

/-- **The recursion of Problem 4.4 in the language of chains.** A virtual tower that is the
concatenation of the chains of `F` has a priori bounds if the linear dichotomy (Lemma VD2, which
contains Lemma VD1) holds and: when the relative periods are bounded, the exponential bound
(Lemma VT1) holds; when they are unbounded, the jumps at the levels of large relative period are
capped (Lemma VG2). The lengths of the chains play no role: the mixed case is in the second
alternative. -/
theorem aPrioriBounds_of_blocks {T : WidthTower} {F : Family} (B : Blocks T F)
    (hD : T.LinearDichotomy) (hexp : F.BoundedRel → T.ExpGrowth)
    (hcap : ¬ F.BoundedRel → ∃ (P₀ : ℕ) (C₀ B₀ : ℝ), 0 < C₀ ∧ T.LargePeriodJumpCap P₀ C₀ B₀) :
    T.APrioriBounds := by
  by_cases hb : F.BoundedRel
  · obtain ⟨P, hP⟩ := B.rel_bounded_iff.2 hb
    exact T.aPrioriBounds_of_expGrowth hP hD.toDichotomy (hexp hb)
  · obtain ⟨P₀, C₀, B₀, -, hL⟩ := hcap hb
    exact T.aPrioriBounds_of_unbounded_cap hL hD
      (fun N => T.exists_large_rel_ge (B.rel_unbounded_iff.2 hb) P₀ N)

end

end MLC.Research.WVT
