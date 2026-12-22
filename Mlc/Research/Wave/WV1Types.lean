import Mlc.Research.RecordArgument
import Mlc.Research.TailInvariance
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic

/-!
# The case split of the virtual regimes

Problem 4.4 (Dudko, arXiv:2512.24171, §4.5) is split by the survey into two subcases of the virtual
satellite chain `M(0) ⊋ ⋯ ⊋ M(n+1)`: *virtual bounded-type satellite* (`n ≫ 1`, bounded relative
periods) and *virtual near-neutral* (`n = 0`). Kahn–Kapiamba–Lyubich (arXiv:2606.27272, §1.3) split
the families of prime primitive types into four regimes by the invariants `(l, h, d)`: anti-Molecule
(all finite), near-parabolic (`h = ∞`, `l, d < ∞`), near-neutral (`d = ∞`, `l < ∞`), virtually
satellite (`l = ∞`). This module checks, in Lean, which splits are exhaustive and which levels of a
tower are covered by which lemma.

* **The four regimes of KKL are exclusive and exhaustive** (`kkl_exactly_one`); the function
  `regimeOf` realizes the split, and `regimeOf_eq_*_iff` show that it is exactly the four cases of
  KKL, with the lexicographic priority `l, d, h`.
* **Compactness of the type space** (`exists_regime_subseq`): every sequence of types
  `(l, h, d) ∈ ℕ³` has a subsequence along which each coordinate is constant or tends to `∞`. So a
  uniform statement about a family that fails produces a failing sequence in one pure regime: the
  four regimes are the faces of the compactification `(ℕ ∪ {∞})³`, as the compactification
  `Θ̄` of the rotation numbers in Dudko–Lyubich (arXiv:2210.09280, §1.2).
* **The two subcases of the survey do not exhaust the chains** (`chainShape`): for a bound `Q` of the
  relative periods and a length `N`, a chain is bounded and short (anti-Molecule, §4.2), bounded
  and long (the first subcase), a single large step (the second subcase, `n = 0`), or *mixed* (a
  large step in a chain of length at least `2`). `exists_first_large` decomposes a mixed chain into
  a bounded prefix, a first large step, and the rest.
* **The recursion needs no class** (`aPrioriBounds_of_cases`): the exponential bound for the towers
  of bounded relative periods, the cap at large periods and the linear dichotomy give a priori
  bounds for *every* tower, since a tower has bounded relative periods or infinitely many levels of
  relative period above every bound (`tower_bounded_or_unbounded`). So a tower that alternates
  regimes needs no third argument at the level of the recursion; what has to be provided for it is
  the three lemmas for towers of its kind (the dictionary has to assign it a class for which they
  hold).

Not proved: that the survey's `n` is `l(M) − 1`, anything about the Mandelbrot set, and the three
lemmas themselves.
-/

namespace MLC.Research.WV1

open Filter

/-- The four regimes of a family of prime primitive types (KKL, arXiv:2606.27272, §1.3). -/
inductive Regime
  | antiMolecule
  | nearParabolic
  | nearNeutral
  | virtuallySatellite
  deriving DecidableEq

/-- The regime of a type with invariants `l, h, d` in `ℕ ∪ {∞}`, with the priority `l`, then `d`,
then `h`. -/
def regimeOf (l h d : ℕ∞) : Regime :=
  if l = ⊤ then .virtuallySatellite
  else if d = ⊤ then .nearNeutral
  else if h = ⊤ then .nearParabolic
  else .antiMolecule

/-- Case (1) of KKL: `l, h, d < ∞`. -/
def IsAntiMolecule (l h d : ℕ∞) : Prop := l ≠ ⊤ ∧ h ≠ ⊤ ∧ d ≠ ⊤

/-- Case (2) of KKL: `h = ∞` and `l, d < ∞`. -/
def IsNearParabolic (l h d : ℕ∞) : Prop := h = ⊤ ∧ l ≠ ⊤ ∧ d ≠ ⊤

/-- Case (3) of KKL: `d = ∞` and `l < ∞`. -/
def IsNearNeutral (l _h d : ℕ∞) : Prop := d = ⊤ ∧ l ≠ ⊤

/-- Case (4) of KKL: `l = ∞`. -/
def IsVirtuallySatellite (l _h _d : ℕ∞) : Prop := l = ⊤

theorem regimeOf_eq_antiMolecule_iff {l h d : ℕ∞} :
    regimeOf l h d = .antiMolecule ↔ IsAntiMolecule l h d := by
  unfold regimeOf IsAntiMolecule
  by_cases hl : l = ⊤ <;> by_cases hd : d = ⊤ <;> by_cases hh : h = ⊤ <;> simp [hl, hd, hh]

theorem regimeOf_eq_nearParabolic_iff {l h d : ℕ∞} :
    regimeOf l h d = .nearParabolic ↔ IsNearParabolic l h d := by
  unfold regimeOf IsNearParabolic
  by_cases hl : l = ⊤ <;> by_cases hd : d = ⊤ <;> by_cases hh : h = ⊤ <;> simp [hl, hd, hh]

theorem regimeOf_eq_nearNeutral_iff {l h d : ℕ∞} :
    regimeOf l h d = .nearNeutral ↔ IsNearNeutral l h d := by
  unfold regimeOf IsNearNeutral
  by_cases hl : l = ⊤ <;> by_cases hd : d = ⊤ <;> by_cases hh : h = ⊤ <;> simp [hl, hd, hh]

theorem regimeOf_eq_virtuallySatellite_iff {l h d : ℕ∞} :
    regimeOf l h d = .virtuallySatellite ↔ IsVirtuallySatellite l h d := by
  unfold regimeOf IsVirtuallySatellite
  by_cases hl : l = ⊤ <;> by_cases hd : d = ⊤ <;> by_cases hh : h = ⊤ <;> simp [hl, hd, hh]

/-- **The four cases of KKL are exclusive and exhaustive.** For every triple `(l, h, d)` in
`(ℕ ∪ {∞})³` exactly one of the four conditions holds. -/
theorem kkl_exactly_one (l h d : ℕ∞) :
    (IsAntiMolecule l h d ∨ IsNearParabolic l h d ∨ IsNearNeutral l h d ∨
        IsVirtuallySatellite l h d) ∧
      (IsAntiMolecule l h d → ¬ IsNearParabolic l h d ∧ ¬ IsNearNeutral l h d ∧
        ¬ IsVirtuallySatellite l h d) ∧
      (IsNearParabolic l h d → ¬ IsNearNeutral l h d ∧ ¬ IsVirtuallySatellite l h d) ∧
      (IsNearNeutral l h d → ¬ IsVirtuallySatellite l h d) := by
  unfold IsAntiMolecule IsNearParabolic IsNearNeutral IsVirtuallySatellite
  by_cases hl : l = ⊤ <;> by_cases hd : d = ⊤ <;> by_cases hh : h = ⊤ <;> simp [hl, hd, hh]

/-! ### Compactness of the type space -/

/-- A sequence of naturals is constant or tends to infinity. -/
def ConstOrTop (a : ℕ → ℕ) : Prop := (∃ N, ∀ n, a n = N) ∨ Tendsto a atTop atTop

theorem ConstOrTop.comp {a : ℕ → ℕ} (h : ConstOrTop a) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ConstOrTop (fun n => a (φ n)) := by
  rcases h with ⟨N, hN⟩ | h
  · exact Or.inl ⟨N, fun n => hN _⟩
  · exact Or.inr (h.comp hφ.tendsto_atTop)

/-- Every sequence of naturals has a subsequence that is constant or tends to infinity. -/
theorem exists_subseq_constOrTop (a : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConstOrTop (fun n => a (φ n)) := by
  by_cases hb : ∃ B, ∀ n, a n ≤ B
  · obtain ⟨B, hB⟩ := hb
    have hfreq : ∃ N, ∃ᶠ n in atTop, a n = N := by
      by_contra hcon
      push Not at hcon
      have hev : ∀ᶠ n in atTop, ∀ N ∈ Finset.range (B + 1), a n ≠ N := by
        rw [Filter.eventually_all_finset]
        intro N _
        simpa [Filter.not_frequently] using hcon N
      obtain ⟨n, hn⟩ := hev.exists
      exact hn (a n) (Finset.mem_range.2 (Nat.lt_succ_of_le (hB n))) rfl
    obtain ⟨N, hN⟩ := hfreq
    obtain ⟨φ, hφ, hφN⟩ := Filter.extraction_of_frequently_atTop hN
    exact ⟨φ, hφ, Or.inl ⟨N, hφN⟩⟩
  · push Not at hb
    have hfreq : ∀ B : ℕ, ∃ᶠ n in atTop, B < a n := by
      intro B
      rw [Filter.frequently_atTop]
      intro M
      by_contra hcon
      push Not at hcon
      obtain ⟨n, hn⟩ := hb (max B (∑ i ∈ Finset.range M, a i))
      by_cases hnM : M ≤ n
      · have h1 := hcon n hnM
        have h2 : B ≤ max B (∑ i ∈ Finset.range M, a i) := le_max_left _ _
        omega
      · have h1 : a n ≤ ∑ i ∈ Finset.range M, a i :=
          Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
        have h2 : (∑ i ∈ Finset.range M, a i) ≤ max B (∑ i ∈ Finset.range M, a i) :=
          le_max_right _ _
        omega
    obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently hfreq
    refine ⟨φ, hφ, Or.inr ?_⟩
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun n hn => by have := hφP n; omega⟩

/-- **Compactness of the type space.** Every sequence of types `(l, h, d) ∈ ℕ³` has a subsequence
along which each of `l`, `h`, `d` is constant or tends to infinity. -/
theorem exists_regime_subseq (u : ℕ → ℕ × ℕ × ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConstOrTop (fun n => (u (φ n)).1) ∧
      ConstOrTop (fun n => (u (φ n)).2.1) ∧ ConstOrTop (fun n => (u (φ n)).2.2) := by
  obtain ⟨φ₁, hφ₁, h₁⟩ := exists_subseq_constOrTop (fun n => (u n).1)
  obtain ⟨φ₂, hφ₂, h₂⟩ := exists_subseq_constOrTop (fun n => (u (φ₁ n)).2.1)
  obtain ⟨φ₃, hφ₃, h₃⟩ := exists_subseq_constOrTop (fun n => (u (φ₁ (φ₂ n))).2.2)
  refine ⟨fun n => φ₁ (φ₂ (φ₃ n)), hφ₁.comp (hφ₂.comp hφ₃), ?_, ?_, h₃⟩
  · exact (h₁.comp hφ₂).comp hφ₃
  · exact h₂.comp hφ₃

/-! ### The two subcases of the survey and the mixed chains -/

/-- The shape of a chain of relative periods `q_1, …, q_{n+1}` for a bound `Q` of the relative
periods and a length `N`. -/
inductive ChainShape
  /-- All steps at most `Q`, length below `N`: the anti-Molecule shape, handled by the puzzle
  levels of §4.2. -/
  | shortBounded
  /-- All steps at most `Q`, length at least `N`: the first subcase of §4.5. -/
  | virtualBounded
  /-- A single step above `Q` (`n = 0`): the second subcase of §4.5. -/
  | singleLarge
  /-- A step above `Q` in a chain of length at least `2`: in neither subcase of the survey. -/
  | mixed
  deriving DecidableEq

/-- The shape of a chain. -/
def chainShape (Q N : ℕ) (qs : List ℕ) : ChainShape :=
  if ∀ q ∈ qs, q ≤ Q then (if qs.length < N then .shortBounded else .virtualBounded)
  else if qs.length = 1 then .singleLarge else .mixed

theorem chainShape_eq_mixed_iff {Q N : ℕ} {qs : List ℕ} :
    chainShape Q N qs = .mixed ↔ (∃ q ∈ qs, Q < q) ∧ qs.length ≠ 1 := by
  unfold chainShape
  by_cases h : ∀ q ∈ qs, q ≤ Q
  · rw [ite_eq_left h]
    have hno : ¬ ∃ q ∈ qs, Q < q := by
      rintro ⟨q, hq, hQ⟩
      exact absurd (h q hq) (not_le.2 hQ)
    by_cases hl : qs.length < N
    · rw [ite_eq_left hl]; simp [hno]
    · rw [ite_eq_right hl]; simp [hno]
  · rw [ite_eq_right h]
    have hex : ∃ q ∈ qs, Q < q := by
      push Not at h
      exact h
    by_cases hl : qs.length = 1
    · rw [ite_eq_left hl]; simp [hex, hl]
    · rw [ite_eq_right hl]; simp [hex, hl]

/-- A chain with a step above `Q` and a length different from `1` is mixed: it is not in the first
subcase (all steps at most `Q`) nor in the second (a single step). -/
theorem mixed_of_large_step {Q N : ℕ} {qs : List ℕ} (h : ∃ q ∈ qs, Q < q)
    (hl : qs.length ≠ 1) : chainShape Q N qs = .mixed :=
  chainShape_eq_mixed_iff.2 ⟨h, hl⟩

/-- **The first large step.** A chain with a step above `Q` is a bounded prefix, a first large step
`q > Q`, and the rest. -/
theorem exists_first_large {Q : ℕ} : ∀ qs : List ℕ, (∃ q ∈ qs, Q < q) →
    ∃ (pre : List ℕ) (q : ℕ) (post : List ℕ), qs = pre ++ q :: post ∧ (∀ x ∈ pre, x ≤ Q) ∧ Q < q
  | [], h => by
    obtain ⟨q, hq, _⟩ := h
    simp at hq
  | x :: rest, h => by
    by_cases hx : Q < x
    · exact ⟨[], x, rest, rfl, by simp, hx⟩
    · have hrest : ∃ q ∈ rest, Q < q := by
        obtain ⟨q, hq, hQ⟩ := h
        rcases List.mem_cons.1 hq with rfl | hq'
        · exact absurd hQ hx
        · exact ⟨q, hq', hQ⟩
      obtain ⟨pre, q, post, hqs, hpre, hQ⟩ := exists_first_large rest hrest
      refine ⟨x :: pre, q, post, by simp [hqs], fun y hy => ?_, hQ⟩
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact not_lt.1 hx
      · exact hpre y hy'

/-! ### The recursion needs no class -/

/-- **A tower with a large level is a bounded prefix followed by a tower that starts with a large
step.** The untuning `T.shift s` by the prefix (`Mlc/Research/TailInvariance.lean`, which proves that
the a priori bounds and the three lemmas are invariant under it) has a first step of relative period
above `P₀`. -/
theorem exists_shift_first_large (T : WidthTower) {P₀ : ℕ} (h : ∃ k, P₀ < T.rel k) :
    ∃ s : ℕ, (∀ i < s, T.rel i ≤ P₀) ∧ P₀ < (T.shift s).rel 0 := by
  classical
  refine ⟨Nat.find h, fun i hi => ?_, ?_⟩
  · exact not_lt.1 (Nat.find_min h hi)
  · simpa using Nat.find_spec h

/-- A tower has bounded relative periods, or infinitely many levels of relative period above every
bound. -/
theorem tower_bounded_or_unbounded (T : WidthTower) :
    (∃ P : ℕ, ∀ k, T.rel k ≤ P) ∨ ∀ P N : ℕ, ∃ k, N ≤ k ∧ P < T.rel k := by
  by_cases h : ∃ P : ℕ, ∀ k, T.rel k ≤ P
  · exact Or.inl h
  · right
    push Not at h
    exact fun P N => T.exists_large_rel_ge (fun P' => h P') P N

/-- **A priori bounds for every tower, with no class.** The exponential bound for the towers of
bounded relative periods, a cap on the jumps at the levels of relative period above `P₀`, and the
linear dichotomy give a priori bounds for every tower: bounded periods, unbounded periods, or any
alternation of the two. -/
theorem aPrioriBounds_of_cases (T : WidthTower)
    (hexp : (∃ P : ℕ, ∀ k, T.rel k ≤ P) → T.ExpGrowth)
    (hcap : ∃ (P₀ : ℕ) (C₀ B₀ : ℝ), 0 < C₀ ∧ T.LargePeriodJumpCap P₀ C₀ B₀)
    (hD : T.LinearDichotomy) : T.APrioriBounds := by
  rcases tower_bounded_or_unbounded T with ⟨P, hP⟩ | hU
  · exact T.aPrioriBounds_of_expGrowth hP hD.toDichotomy (hexp ⟨P, hP⟩)
  · obtain ⟨P₀, C₀, B₀, -, hL⟩ := hcap
    exact T.aPrioriBounds_of_unbounded_cap hL hD (fun N => hU P₀ N)

end MLC.Research.WV1
