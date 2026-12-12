import Mlc.Foundations.FDynVirtualReturn

/-!
# A chain of nested virtual returns

Let `U' = P_{m'}(x') ⊆ U = P_m(x)` be two nested pieces. A point of `U'` that returns to `U'` passes
through `U` in between, so the first return map to `U'` is an iterate of the first return map to `U`:

* `exists_retMap_iterate`: if `w ∈ U` and `f^T w ∈ U'` with `T > 0`, there is `ℓ > 0` such that
  `R_U^ℓ w = f^T w` and the points `R_U^i w`, `i < ℓ`, lie in the domain of `R_U`.
* `retMap_eq_iterate`: for `z` in the domain of `R_{U'}` the return map to `U'` is `R_U^ℓ`, `ℓ > 0`.
* `returnDomain_mono`, `virtualJulia_mono`: the domain of the return map and the virtual Julia set
  of the smaller piece lie in those of the larger one.

For the critical pieces `P_m(0) ⊇ P_{m'}(0)` (`m ≤ m'`): `NonReturning m` implies `NonReturning m'`
(`NonReturning.mono`), so a virtual return stays virtual along the whole critical nest, and
`virtual_chain` collects the chain: all levels are non-returning, the virtual Julia sets decrease,
and at every level the branches of the return map are conformal isomorphisms onto the piece.

By hand: the chain is the critical nest read as a tower of induced maps; the relative period of a level
over the previous one is the number `ℓ` of iterates of the previous return map. Nothing here bounds `ℓ`,
the moduli of the levels, or the diameters of the branches (a Cantor set needs a contraction).
-/

open Complex Filter Topology Set
open scoped ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- A critical piece of larger depth is inside the one of smaller depth. -/
lemma piece_zero_subset {m m' : ℕ} (h : m ≤ m') : B.piece m' 0 ⊆ B.piece m 0 := by
  intro y hy
  exact B.piece_subset_of_le h (B.mem_domain_of_mem_piece hy) hy

variable {B} {m m' : ℕ} {x x' : ℂ}

/-- A point of `U` whose orbit reaches `U` has a first return time at most that time. -/
lemma exists_returnsAt_le {w : ℂ} {T : ℕ} (hw : w ∈ B.piece m x) (hT : 0 < T)
    (hfw : (fc c)^[T] w ∈ B.piece m x) : ∃ r, r ≤ T ∧ B.ReturnsAt m x w r := by
  classical
  have hex : ∃ i, 0 < i ∧ (fc c)^[i] w ∈ B.piece m x := ⟨T, hT, hfw⟩
  refine ⟨Nat.find hex, Nat.find_min' hex ⟨hT, hfw⟩, (Nat.find_spec hex).1, hw,
    (Nat.find_spec hex).2, fun i hi hlt hmem => ?_⟩
  exact Nat.find_min hex hlt ⟨hi, hmem⟩

/-- **The return to a smaller piece is an iterate of the return to a larger one.** -/
theorem exists_retMap_iterate (hsub : B.piece m' x' ⊆ B.piece m x) :
    ∀ (T : ℕ) (w : ℂ), w ∈ B.piece m x → 0 < T → (fc c)^[T] w ∈ B.piece m' x' →
      ∃ ℓ, 0 < ℓ ∧ (B.retMap m x)^[ℓ] w = (fc c)^[T] w ∧
        ∀ i < ℓ, (B.retMap m x)^[i] w ∈ B.returnDomain m x := by
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    intro w hw hT hfw
    obtain ⟨r, hrT, hr⟩ := exists_returnsAt_le hw hT (hsub hfw)
    have hmap : B.retMap m x w = (fc c)^[r] w := by rw [retMap, hr.retTime_eq]
    rcases hrT.eq_or_lt with rfl | hlt
    · refine ⟨1, one_pos, ?_, ?_⟩
      · simpa using hmap
      · intro i hi
        have : i = 0 := by omega
        subst this
        exact ⟨r, hr⟩
    · have hr0 : 0 < r := hr.1
      have hw1 : (fc c)^[r] w ∈ B.piece m x := hr.2.2.1
      have hT1 : (fc c)^[T - r] ((fc c)^[r] w) = (fc c)^[T] w := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hrT]
      obtain ⟨ℓ, hℓ, hiter, hdom⟩ := ih (T - r) (by omega) _ hw1 (by omega) (by rwa [hT1])
      refine ⟨ℓ + 1, by omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, hmap, hiter, hT1]
      · intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact ⟨r, hr⟩
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          rw [Function.iterate_succ_apply, hmap]
          exact hdom i' (by omega)

/-- For `z` in the domain of the return to `U'`, the return map is an iterate of the return map to
`U`, and the intermediate points are in its domain. -/
theorem retMap_eq_iterate (hsub : B.piece m' x' ⊆ B.piece m x) {z : ℂ}
    (hz : z ∈ B.returnDomain m' x') :
    ∃ ℓ, 0 < ℓ ∧ B.retMap m' x' z = (B.retMap m x)^[ℓ] z ∧
      ∀ i < ℓ, (B.retMap m x)^[i] z ∈ B.returnDomain m x := by
  obtain ⟨T, hT⟩ := hz
  obtain ⟨ℓ, hℓ, hiter, hdom⟩ :=
    exists_retMap_iterate hsub T z (hsub hT.2.1) hT.1 hT.2.2.1
  refine ⟨ℓ, hℓ, ?_, hdom⟩
  rw [hiter, retMap, hT.retTime_eq]

theorem returnDomain_mono (hsub : B.piece m' x' ⊆ B.piece m x) :
    B.returnDomain m' x' ⊆ B.returnDomain m x := by
  intro z hz
  obtain ⟨ℓ, hℓ, -, hdom⟩ := retMap_eq_iterate hsub hz
  simpa using hdom 0 hℓ

/-- **The virtual Julia sets of nested pieces are nested.** -/
theorem virtualJulia_mono (hsub : B.piece m' x' ⊆ B.piece m x) :
    B.virtualJulia m' x' ⊆ B.virtualJulia m x := by
  intro z hz n
  induction n using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    have hzD : z ∈ B.returnDomain m' x' := by simpa using hz 0
    obtain ⟨ℓ, hℓ, hiter, hdom⟩ := retMap_eq_iterate hsub hzD
    by_cases hn : n < ℓ
    · exact hdom n hn
    · have hz' : B.retMap m' x' z ∈ B.virtualJulia m' x' := B.retMap_mem_virtualJulia hz
      have := ih (n - ℓ) (by omega) hz'
      rw [hiter, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at this
      exact this

/-- A non-returning critical orbit does not return to deeper critical pieces either. -/
lemma NonReturning.mono (h : B.NonReturning m) (hmm : m ≤ m') : B.NonReturning m' :=
  fun j hj hmem => h j hj (B.piece_zero_subset hmm hmem)

end PuzzleBase

/-- **A chain of nested virtual returns.** Over a ray datum, let `ℓ` be a monotone sequence of depths
with a non-returning critical orbit at depth `ℓ 0`. Then all levels are non-returning, the virtual
Julia sets decrease along the chain, and at every level the branches of the first return map to the
critical piece `P_{ℓ i}(0)` are conformal isomorphisms onto it. -/
theorem virtual_chain {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {ℓ : ℕ → ℕ} (hℓ : Monotone ℓ)
    (hnr : (d.toBase h hρ).NonReturning (ℓ 0)) :
    (∀ i, (d.toBase h hρ).NonReturning (ℓ i)) ∧
      (∀ i, (d.toBase h hρ).virtualJulia (ℓ (i + 1)) 0 ⊆ (d.toBase h hρ).virtualJulia (ℓ i) 0) ∧
      (∀ i z j, (d.toBase h hρ).ReturnsAt (ℓ i) 0 z j →
        Set.InjOn ((fc c)^[j]) ((d.toBase h hρ).piece (ℓ i + j) z) ∧
          (fc c)^[j] '' (d.toBase h hρ).piece (ℓ i + j) z = (d.toBase h hρ).piece (ℓ i) 0) := by
  set B := d.toBase h hρ with hB
  have hall : ∀ i, B.NonReturning (ℓ i) := fun i => hnr.mono (hℓ (Nat.zero_le i))
  refine ⟨hall, fun i => PuzzleBase.virtualJulia_mono (B.piece_zero_subset (hℓ (Nat.le_succ i))),
    fun i z j hz => virtual_branches_univalent h hc d hρ (hall i) hz⟩

end

end MLC.Quadratic
