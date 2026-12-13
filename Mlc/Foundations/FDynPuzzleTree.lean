import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The counting of the descendants of a critical annulus

The critical annuli of a puzzle are indexed by their depth `p : ℕ`, and carry a modulus `m p`. A
*child* relation `Child p q` ("the annulus of depth `q` is mapped onto the annulus of depth `p` by an
unramified double cover", `puzzle_ring_modulus_child`) satisfies `m p ≤ 2 · m q` and `p < q`. Each
annulus has at most one parent (`huniq`): the depth of the children of different parents differ.

Branner, Hubbard and Yoccoz count the descendants. If a family `S` of annuli is closed under taking
children and each annulus of `S` has two different children, then the generation `k` of the
descendants of an annulus `e` of `S` consists of `2^k` annuli at least, each of modulus at least
`m e / 2^k`. Hence every generation contributes at least `m e` to the sum `∑_p m p`, and the
generations are disjoint: the sum is infinite (`tsum_modulus_eq_top_of_binary_family`). With the
Grötzsch inequality, the divergence of `∑ m p` makes the nest of critical pieces shrink to a point
(`puzzle_shrinks_of_divergent_moduli`).

The combinatorics of the tableau of the critical orbit only has to produce such a family `S`: either
every descendant of the annulus has two children, or one of them is an only child, which is *excellent*
(Milnor, *Local connectivity of Julia sets: expository lectures*, Lemma 1).
-/

open Filter Topology Set
open scoped ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleTree

variable {Child : ℕ → ℕ → Prop}

/-- The `k`-th generation of the descendants of `e`: `Gen Child k e q` when `q` is reached from `e` by
`k` steps of the child relation. -/
def Gen (Child : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | 0, e, q => q = e
  | k + 1, e, q => ∃ q', Gen Child k e q' ∧ Child q' q

lemma Gen.lt {e q : ℕ} (hlt : ∀ p q, Child p q → p < q) :
    ∀ {k}, Gen Child (k + 1) e q → e < q := by
  intro k
  induction k generalizing q with
  | zero =>
    rintro ⟨q', rfl, hq⟩
    exact hlt _ _ hq
  | succ k ih =>
    rintro ⟨q', hq', hq⟩
    exact (ih hq').trans (hlt _ _ hq)

/-- Different generations of the descendants of `e` are disjoint, since an annulus has at most one
parent and the depth increases along the descent. -/
lemma Gen.unique {e : ℕ} (hlt : ∀ p q, Child p q → p < q)
    (huniq : ∀ p p' q, Child p q → Child p' q → p = p') :
    ∀ {j k q}, Gen Child j e q → Gen Child k e q → j = k := by
  intro j
  induction j with
  | zero =>
    intro k q hj hk
    cases k with
    | zero => rfl
    | succ k =>
      have := Gen.lt hlt hk
      subst hj
      exact absurd this (lt_irrefl _)
  | succ j ih =>
    intro k q hj hk
    cases k with
    | zero =>
      have := Gen.lt hlt hj
      simp only [Gen] at hk
      subst hk
      exact absurd this (lt_irrefl _)
    | succ k =>
      obtain ⟨q₁, h₁, hc₁⟩ := hj
      obtain ⟨q₂, h₂, hc₂⟩ := hk
      have := huniq _ _ _ hc₁ hc₂
      subst this
      exact congrArg Nat.succ (ih h₁ h₂)

variable {S : ℕ → Prop}

/-- The descendants of an element of a family closed under children stay in the family. -/
lemma Gen.mem (hSc : ∀ p q, S p → Child p q → S q) {e : ℕ} (he : S e) :
    ∀ {k q}, Gen Child k e q → S q := by
  intro k
  induction k with
  | zero =>
    intro q hq
    simp only [Gen] at hq
    exact hq ▸ he
  | succ k ih =>
    rintro q ⟨q', hq', hq⟩
    exact hSc _ _ (ih hq') hq

end PuzzleTree

open PuzzleTree in
/-- **The modulus of the descendants of a critical annulus adds up to infinity** (stage S5). Let
`m p` be the moduli of the annuli of depth `p`, and `Child p q` a relation with `p < q`,
`m p ≤ 2 m q` and at most one parent for each `q`. If `S` is a family of depths closed under taking
children, each of whose members has two different children, then `∑_p m p = ∞` as soon as `S` has a
member of nonzero modulus: the generation `k` of the descendants of this member has the total modulus
at least its own, and the generations are disjoint. -/
theorem tsum_modulus_eq_top_of_binary_family {m : ℕ → ℝ≥0∞} {Child : ℕ → ℕ → Prop}
    (hhalf : ∀ p q, Child p q → m p ≤ 2 * m q) (hlt : ∀ p q, Child p q → p < q)
    (huniq : ∀ p p' q, Child p q → Child p' q → p = p') {S : ℕ → Prop}
    (hS2 : ∀ p, S p → ∃ q₁ q₂, q₁ ≠ q₂ ∧ Child p q₁ ∧ Child p q₂)
    (hSc : ∀ p q, S p → Child p q → S q) {e : ℕ} (he : S e) (hm : m e ≠ 0) :
    ∑' d, m d = ⊤ := by
  classical
  -- two children of each member of `S`
  choose! c₁ c₂ hne h₁ h₂ using hS2
  -- the weight of a generation
  let T : ℕ → Set ℕ := fun k => {q | Gen Child k e q}
  have hTS : ∀ k, ∀ q ∈ T k, S q := fun k q hq => Gen.mem hSc he hq
  -- the generation `k+1` carries at least the weight of the generation `k`
  have hstep : ∀ k, ∑' q : T k, m q ≤ ∑' q : T (k + 1), m q := by
    intro k
    let φ : T k × Bool → T (k + 1) := fun x =>
      ⟨if x.2 then c₁ x.1 else c₂ x.1, by
        rcases x with ⟨⟨q, hq⟩, b⟩
        cases b
        · exact ⟨q, hq, h₂ q (hTS k q hq)⟩
        · exact ⟨q, hq, h₁ q (hTS k q hq)⟩⟩
    have hφ : Function.Injective φ := by
      rintro ⟨⟨q, hq⟩, b⟩ ⟨⟨q', hq'⟩, b'⟩ hEq
      have hval : (if b then c₁ q else c₂ q) = if b' then c₁ q' else c₂ q' :=
        congrArg Subtype.val hEq
      have hcq : ∀ (q : ℕ) (hq : q ∈ T k) (b : Bool),
          Child q (if b then c₁ q else c₂ q) := by
        intro q hq b
        cases b
        · exact h₂ q (hTS k q hq)
        · exact h₁ q (hTS k q hq)
      have hqq : q = q' := huniq _ _ _ (hval ▸ hcq q hq b) (hcq q' hq' b')
      subst hqq
      have hn := hne q (hTS k q hq)
      have : b = b' := by
        cases b <;> cases b'
        · rfl
        · exact absurd hval.symm hn
        · exact absurd hval hn
        · rfl
      subst this
      rfl
    calc ∑' q : T k, m q
        ≤ ∑' q : T k, (m (c₁ q) + m (c₂ q)) := by
          refine ENNReal.tsum_le_tsum fun q => ?_
          have a1 := hhalf _ _ (h₁ q (hTS k q q.2))
          have a2 := hhalf _ _ (h₂ q (hTS k q q.2))
          have : 2 * m q ≤ 2 * (m (c₁ q) + m (c₂ q)) := by
            calc 2 * m q = m q + m q := two_mul _
              _ ≤ 2 * m (c₁ q) + 2 * m (c₂ q) := add_le_add a1 a2
              _ = 2 * (m (c₁ q) + m (c₂ q)) := (mul_add _ _ _).symm
          exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).1 this
      _ = ∑' x : T k × Bool, m (φ x) := by
          rw [ENNReal.tsum_prod' (f := fun x : T k × Bool => m (φ x))]
          refine tsum_congr fun q => ?_
          rw [tsum_fintype, Fintype.sum_bool]
          simp [φ]
      _ ≤ ∑' q : T (k + 1), m q :=
          ENNReal.tsum_comp_le_tsum_of_injective hφ (fun q : T (k + 1) => m q)
  have hbase : m e ≤ ∑' q : T 0, m q := by
    have : (⟨e, rfl⟩ : T 0) ∈ (Set.univ : Set (T 0)) := trivial
    calc m e = m (⟨e, rfl⟩ : T 0) := rfl
      _ ≤ ∑' q : T 0, m q := ENNReal.le_tsum (f := fun q : T 0 => m q) _
  have hge : ∀ k, m e ≤ ∑' q : T k, m q := by
    intro k
    induction k with
    | zero => exact hbase
    | succ k ih => exact ih.trans (hstep k)
  -- the generations are disjoint
  let ι : (Σ k : ℕ, T k) → ℕ := fun x => x.2
  have hι : Function.Injective ι := by
    rintro ⟨k, q, hq⟩ ⟨k', q', hq'⟩ hEq
    have hq'' : q = q' := hEq
    subst hq''
    have := Gen.unique hlt huniq hq hq'
    subst this
    rfl
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ∑' k : ℕ, m e := (ENNReal.tsum_const_eq_top_of_ne_zero hm).symm
    _ ≤ ∑' k : ℕ, ∑' q : T k, m q := ENNReal.tsum_le_tsum hge
    _ = ∑' x : (Σ k : ℕ, T k), m x.2 := (ENNReal.tsum_sigma' (fun x : (Σ k : ℕ, T k) => m x.2)).symm
    _ ≤ ∑' d, m d := ENNReal.tsum_comp_le_tsum_of_injective hι m

end

end MLC.Quadratic
