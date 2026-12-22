import Mlc.Research.LevelTower

/-!
# The degeneration of a regularized level is at most the quadratic-like degeneration

The pseudo-Siegel degeneration `W^{ps}_m = W(V_m ∖ Ẑ_m)` of a satellite level measures the curves
that go around the regularized set `Ẑ_m ⊇ H_{f_m}` (a Jordan disk around the hull of the postcritical
set) and the quadratic-like degeneration `W(f_m) = W(V_m ∖ K_{f_m})` measures the curves that go
around the whole filled Julia set `K_{f_m} ⊇ Ẑ_m`. Enlarging the removed set shrinks the annulus
and enlarges the degeneration, so `W^{ps}_m ≤ W(f_m)`. This is why Lemma G for the pseudo-Siegel
widths is not refuted by the non-locally connected satellite parameters (Levin; Sørensen;
`G.2`): the quadratic-like degeneration can be unbounded there while the pseudo-Siegel one is smaller.

* `width_le_of_filled_subset`: for level towers with the same range domain at the level
  `k`, if the filled set of one is contained in the filled set of the other, its degeneration is at
  most the degeneration of the other. The proof is the monotonicity of the family of the loops that
  separate the filled set from the complement of the range domain (`loopFamily_mono`) and of the
  extremal width (`extWidth_mono`).
* `aPrioriBounds_of_filled_subset`: a bound of the degeneration of the larger filled sets bounds the
  degeneration of the smaller ones.

Nothing here constructs a regularized set; the inclusion `Ẑ_m ⊆ K_{f_m}` and the equality of the
range domains are hypotheses of the dictionary.
-/

namespace MLC.Research.WG1

open MeasureTheory ENNReal Set

noncomputable section

/-- **Enlarging the filled set enlarges the degeneration.** If the range domains of two level towers
agree at the level `k` and the filled set of `T₂` is contained in that of `T₁`, then
`W₂(k) ≤ W₁(k)`: the degeneration of the regularized level is at most that of the quadratic-like
level. -/
theorem width_le_of_filled_subset (T₁ T₂ : MLC.Research.LevelTower) (k : ℕ)
    (htarget : T₂.target k = T₁.target k) (hsub : T₂.filled k ⊆ T₁.filled k) :
    T₂.width k ≤ T₁.width k := by
  have hfam : loopFamily (T₁.target k \ T₁.filled k) (T₁.filled k) (T₁.target k) ⊆
      loopFamily (T₂.target k \ T₂.filled k) (T₂.filled k) (T₂.target k) := by
    rw [htarget]
    exact loopFamily_mono (sdiff_subset_sdiff_right hsub) hsub subset_rfl
  have hmod : T₁.modulus k ≤ T₂.modulus k := extWidth_mono hfam
  rw [T₁.modulus_eq k, T₂.modulus_eq k] at hmod
  have h2 : ENNReal.ofReal (T₂.width k) ≤ ENNReal.ofReal (T₁.width k) :=
    ENNReal.inv_le_inv.1 hmod
  exact (ENNReal.ofReal_le_ofReal_iff (T₁.width_pos k).le).1 h2

/-- The same, for all levels at once: if `T₂.filled k ⊆ T₁.filled k` and the range domains agree at
every level, then `W₂(k) ≤ W₁(k)` for every `k`; in particular a bound of the quadratic-like
degeneration bounds the pseudo-Siegel degeneration. -/
theorem aPrioriBounds_of_filled_subset (T₁ T₂ : MLC.Research.LevelTower)
    (htarget : ∀ k, T₂.target k = T₁.target k) (hsub : ∀ k, T₂.filled k ⊆ T₁.filled k)
    (h : T₁.toWidthTower.APrioriBounds) : T₂.toWidthTower.APrioriBounds := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun k => (width_le_of_filled_subset T₁ T₂ k (htarget k) (hsub k)).trans (hB k)⟩

end

end MLC.Research.WG1
