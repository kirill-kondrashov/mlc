import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Critical values of iterates of a holomorphic map on a domain

Let `g` be holomorphic (complex differentiable) on an open set `U`. The `k`-th iterate `g^k` is
defined on `D_k = {z | g^j z ∈ U for all j < k}`, and by the chain rule
`(g^k)'(z) = ∏_{j<k} g'(g^j z)`. Hence (`critValues_iterate_subset`)

  `CV(g^k) ⊆ ⋃_{j<k} g^j(CV(g))`,

where `CV(g) = g({z ∈ U : g'(z) = 0})`. In particular (`ncard_critValues_iterate_le`), if `g` has
at most `d` critical values then `g^k` has at most `k d` of them.

For register entry R115: the return map of a sublevel with `k` retained returns is the `k`-fold
composition of a first-return map `g`; a first-return map whose sheets are components of preimages
(so proper onto the target) has as singular values exactly its critical values, and for a
quadratic-like first return there is one critical value. So the return map with `k` retained
returns has at most `k` critical values, the orbit `v, g v, …, g^{k-1} v` of the critical value
`v` (the register's bound `D ≤ k + 1` with one to spare). The covering statement (proper sheets
are coverings off the critical values) is classical and not formalized here.
-/

namespace MLC.Foundations.New

open Set Finset

/-- Critical values of `g` on `U`. -/
def critValues (g : ℂ → ℂ) (U : Set ℂ) : Set ℂ := g '' {z | z ∈ U ∧ deriv g z = 0}

/-- The domain of the `k`-th iterate. -/
def iterDomain (g : ℂ → ℂ) (U : Set ℂ) (k : ℕ) : Set ℂ := {z | ∀ j < k, g^[j] z ∈ U}

/-- The chain rule for iterates on a domain. -/
theorem hasDerivAt_iterate_of_mem {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {k : ℕ} {z : ℂ} (hz : z ∈ iterDomain g U k) :
    HasDerivAt g^[k] (∏ j ∈ range k, deriv g (g^[j] z)) z := by
  induction k with
  | zero => simpa using hasDerivAt_id z
  | succ k ih =>
    have hz' : z ∈ iterDomain g U k := fun j hj => hz j (by omega)
    have hk : g^[k] z ∈ U := hz k (by omega)
    have hd : HasDerivAt g (deriv g (g^[k] z)) (g^[k] z) :=
      (hg.differentiableAt (hU.mem_nhds hk)).hasDerivAt
    rw [Function.iterate_succ', prod_range_succ, mul_comm]
    exact hd.comp z (ih hz')

/-- **Critical values of an iterate.** `CV(g^k) ⊆ ⋃_{j<k} g^j(CV(g))` on the domain of `g^k`. -/
theorem critValues_iterate_subset {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (k : ℕ) :
    critValues g^[k] (iterDomain g U k) ⊆ ⋃ j ∈ Finset.range k, g^[j] '' critValues g U := by
  rintro _ ⟨z, ⟨hz, hcrit⟩, rfl⟩
  rw [(hasDerivAt_iterate_of_mem hU hg hz).deriv, prod_eq_zero_iff] at hcrit
  obtain ⟨j, hj, hj0⟩ := hcrit
  have hjk := Finset.mem_range.1 hj
  simp only [Set.mem_iUnion]
  refine ⟨k - 1 - j, Finset.mem_range.2 (by omega), g (g^[j] z),
    ⟨g^[j] z, ⟨hz j hjk, hj0⟩, rfl⟩, ?_⟩
  rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply]
  congr 1
  omega

/-- **Counting.** If `g` has at most `d` critical values on `U`, its `k`-th iterate has at most
`k d` critical values on its domain. -/
theorem ncard_critValues_iterate_le {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {d : ℕ} (hfin : (critValues g U).Finite)
    (hd : (critValues g U).ncard ≤ d) (k : ℕ) :
    (critValues g^[k] (iterDomain g U k)).ncard ≤ k * d := by
  have hsub := critValues_iterate_subset hU hg k
  have hfinU : (⋃ j ∈ Finset.range k, g^[j] '' critValues g U).Finite :=
    Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet (Finset.range k))
      fun j _ => hfin.image (g^[j])) (by intro x hx; simpa using hx)
  refine (Set.ncard_le_ncard hsub hfinU).trans ?_
  refine ((Finset.range k).set_ncard_biUnion_le _).trans ?_
  calc ∑ j ∈ Finset.range k, (g^[j] '' critValues g U).ncard
      ≤ ∑ _j ∈ Finset.range k, d :=
        Finset.sum_le_sum fun j _ => (Set.ncard_image_le hfin).trans hd
    _ = k * d := by simp

/-- Non-vacuity: `z ↦ z²` has the single critical value `0` on `ℂ`. -/
theorem critValues_sq : critValues (fun z : ℂ => z ^ 2) univ = {0} := by
  ext w
  simp only [critValues, mem_image, mem_ofPred_eq, mem_univ, true_and, mem_singleton_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have : deriv (fun z : ℂ => z ^ 2) z = 2 * z := by simp
    rw [this] at hz
    have : z = 0 := by simpa using hz
    simp [this]
  · rintro rfl
    exact ⟨0, by simp, by simp⟩

end MLC.Foundations.New
