import Yoccoz.Yoccoz

/-!
# Audit of the `yoccoz-theorem` package: the hypothesis of `MLC.yoccoz_theorem` is never satisfied
(cluster T: node T.2.2.4, a remark on the existing Lean)

The package `yoccoz-theorem` (a dependency of this repository) states
`MLC.yoccoz_theorem : ¬ Summable (fun n => modulus (PuzzleAnnulus c n)) → ⋂ n, DynamicalPuzzlePiece c n 0 = {0}`.
Its `modulus` is `modulus A = ∫ z in A, exp (-|z|²)` (a Gaussian-weighted area, described in its own
docstring as "a proxy for the conformal modulus"), not the conformal modulus of an annulus. For this
weighted area the total mass of the plane is finite (`π`), so the moduli of the pairwise disjoint
annuli `P_n ∖ P_{n+1}` of any nested sequence are summable:

* **`summable_modulus_puzzleAnnulus`**: for every `c`, the sequence `modulus (PuzzleAnnulus c n)` is
  summable.
* **`not_nonRenormalizable`**: so `MLC.NonRenormalizable c` (defined in the package as the negation of
  this summability) is false for every `c`, and the hypothesis of `MLC.yoccoz_theorem` is never
  satisfied: that theorem is vacuous, and says nothing about local connectivity of Julia sets or of `M`.

The repository imports from the package only the basic definitions (`MandelbrotSet`, filled Julia
sets, Green's function) and never this theorem, so nothing in the programme depends on it. The
genuine Grötzsch–Teichmüller criterion is `ConnectedNest.DivergentModuli.shrinking`
(`Mlc/Research/NestModulus.lean`), whose moduli are extremal widths of families of loops.
-/

namespace MLC.Research.WT1

open MLC.Quadratic Set MeasureTheory

noncomputable section

private lemma puzzleAnnulus_measurable (c : ℂ) (n : ℕ) :
    NullMeasurableSet (DynamicalPuzzlePiece c n 0) volume := by
  refine MeasurableSet.nullMeasurableSet ?_
  rw [DynamicalPuzzlePiece]
  exact (IsOpen.connectedComponentIn
    (IsOpen.preimage (continuous_green_function c) isOpen_Iio)).measurableSet

/-- **The moduli of the puzzle annuli of the package are summable for every `c`**: the weighted area
of the plane is finite, and the annuli are pairwise disjoint. -/
theorem summable_modulus_puzzleAnnulus (c : ℂ) :
    Summable (fun n => modulus (PuzzleAnnulus c n)) := by
  set P : ℕ → Set ℂ := fun n => DynamicalPuzzlePiece c n 0 with hP
  have hnest : ∀ n, P (n + 1) ⊆ P n := dynamical_puzzle_piece_nested c
  have hmeas : ∀ n, NullMeasurableSet (P n) volume := puzzleAnnulus_measurable c
  have hsub' : ∀ i k : ℕ, P (i + k) ⊆ P i := by
    intro i k
    induction k with
    | zero => exact subset_rfl
    | succ m ih => exact (hnest (i + m)).trans ih
  have hsub : ∀ {i j : ℕ}, i ≤ j → P j ⊆ P i := fun {i j} hij => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact hsub' i k
  have hmono : ∀ {U V : Set ℂ}, U ⊆ V → NullMeasurableSet U volume → modulus U ≤ modulus V :=
    fun {U V} hUV hU => by
      have h := groetzsch_inequality (disjoint_empty U) (by simpa using hUV) hU
        MeasurableSet.empty.nullMeasurableSet
      rwa [modulus_empty, add_zero] at h
  have hsum : ∀ N, ∑ n ∈ Finset.range N, modulus (PuzzleAnnulus c n) ≤ modulus univ := by
    intro N
    have h1 : ∑ n ∈ Finset.range N, modulus (PuzzleAnnulus c n) ≤ modulus (P 0 \ P N) := by
      induction N with
      | zero => simp [modulus_empty]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hsplit : P 0 \ P (k + 1) = (P 0 \ P k) ∪ (P k \ P (k + 1)) := by
          ext z
          simp only [mem_sdiff, mem_union]
          constructor
          · intro h
            by_cases hk : z ∈ P k
            · exact Or.inr ⟨hk, h.2⟩
            · exact Or.inl ⟨h.1, hk⟩
          · rintro (h | h)
            · exact ⟨h.1, fun hin => h.2 (hnest k hin)⟩
            · exact ⟨hsub (Nat.zero_le k) h.1, h.2⟩
        have hdisj : Disjoint (P 0 \ P k) (P k \ P (k + 1)) :=
          disjoint_left.2 fun z h1 h2 => h1.2 h2.1
        have hgr := groetzsch_inequality hdisj (subset_of_eq hsplit.symm)
          ((hmeas 0).diff (hmeas k)) ((hmeas k).diff (hmeas (k + 1)))
        exact (add_le_add ih (le_refl _)).trans hgr
    exact h1.trans (hmono (subset_univ _) ((hmeas 0).diff (hmeas N)))
  exact summable_of_sum_range_le (fun n => modulus_nonneg _) hsum

/-- **No parameter is `NonRenormalizable` in the sense of the package**: the definition is the
negation of a summability that always holds, so the hypothesis of `MLC.yoccoz_theorem` is never
satisfied. -/
theorem not_nonRenormalizable (c : ℂ) : ¬ MLC.NonRenormalizable c := fun h =>
  h (summable_modulus_puzzleAnnulus c)

end

end MLC.Research.WT1
