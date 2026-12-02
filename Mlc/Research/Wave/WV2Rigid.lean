import Mlc.Research.Degeneration

/-!
# Beau bounds and the puzzle Teichmüller diameter (V.6.4)

Theorem B of Kahn–Kapiamba–Lyubich (arXiv:2606.27272, §7) says: every family of prime primitive
types with beau bounds and bounded puzzle Teichmüller diameter is rigid. This module records the two
hypotheses in the vocabulary of the repository and proves what is elementary about them. The
analytic content of Theorem B (the construction of Lyubich, Acta Math. 178, §10: pull-back of
quasiconformal conjugacies, compactness, no invariant line fields) is not formalized: the
repository has no quasiconformal maps.

* `BeauBounds 𝒯 K`: a bound `K` that depends only on the family `𝒯` of towers, valid from a level
  that may depend on the tower. It is uniform in the tower, unlike `WidthTower.APrioriBounds`.
* `aPrioriBounds_of_beau`, `beauBounds_of_uniform`: beau bounds give a priori bounds for each tower
  of the family, and a uniform bound gives beau bounds.
* `not_beau_of_perTower` (**audit**): a family of towers that all have a priori bounds need not have
  beau bounds: the towers of constant width `m + 1` have the bounds `m + 1`, and no `K` bounds
  their tails. So the programme's `APrioriBounds` (a bound for the tower of one parameter) is weaker
  than the hypothesis of Theorem B (a bound that depends only on the family of types of the tower).
  Lemma VT of the programme uses the per-tower bound alone.
* `BeauBounds.union`, `BeauBounds.mono`: beau bounds of finitely many families combine, as in the
  passage from Theorems A and B to Theorem C for finite unions of types and tails.
* `teichDist`, `teichDist_mul`, `dilatation_le_exp_of_diam_le`: the Teichmüller distance
  `d = (1/2) log K` of a dilatation `K` is additive for compositions, and a bound `D` on the
  puzzle Teichmüller diameter bounds the dilatation of the canonical conjugacies by `e^{2D}`,
  uniformly in the level: the form in which the bounded diameter enters the pull-back.
-/

namespace MLC.Research.WV2

open MLC.Research Finset

noncomputable section

/-! ### Beau bounds -/

/-- **Beau bounds** for a family `𝒯` of towers: a bound `K` that depends only on the family, valid
from a level `N` that may depend on the tower (Kahn–Kapiamba–Lyubich, §1.1: the bound depends only
on the family when `n` is large enough, depending on `mod (V₀ ∖ U₀)`). -/
def BeauBounds (𝒯 : Set WidthTower) (K : ℝ) : Prop :=
  ∀ T ∈ 𝒯, ∃ N : ℕ, ∀ n, N ≤ n → T.width n ≤ K

/-- **Beau bounds give a priori bounds for each tower of the family**: the levels below `N` are
finitely many. -/
theorem aPrioriBounds_of_beau {𝒯 : Set WidthTower} {K : ℝ} (h : BeauBounds 𝒯 K) {T : WidthTower}
    (hT : T ∈ 𝒯) : T.APrioriBounds := by
  obtain ⟨N, hN⟩ := h T hT
  refine ⟨max K (∑ j ∈ range N, |T.width j|), fun k => ?_⟩
  by_cases hk : N ≤ k
  · exact (hN k hk).trans (le_max_left _ _)
  · have h1 : |T.width k| ≤ ∑ j ∈ range N, |T.width j| :=
      Finset.single_le_sum (f := fun j => |T.width j|) (fun j _ => abs_nonneg _)
        (mem_range.2 (not_le.1 hk))
    exact (le_abs_self _).trans (h1.trans (le_max_right _ _))

/-- A uniform bound on the widths of all levels of all towers gives beau bounds. -/
theorem beauBounds_of_uniform {𝒯 : Set WidthTower} {K : ℝ}
    (h : ∀ T ∈ 𝒯, ∀ n, T.width n ≤ K) : BeauBounds 𝒯 K :=
  fun T hT => ⟨0, fun n _ => h T hT n⟩

theorem BeauBounds.mono {𝒯 𝒯' : Set WidthTower} {K K' : ℝ} (h : BeauBounds 𝒯 K) (h' : 𝒯' ⊆ 𝒯)
    (hK : K ≤ K') : BeauBounds 𝒯' K' := fun T hT =>
  (h T (h' hT)).imp fun _ hN n hn => (hN n hn).trans hK

/-- Beau bounds of two families combine. -/
theorem BeauBounds.union {𝒯₁ 𝒯₂ : Set WidthTower} {K₁ K₂ : ℝ} (h₁ : BeauBounds 𝒯₁ K₁)
    (h₂ : BeauBounds 𝒯₂ K₂) : BeauBounds (𝒯₁ ∪ 𝒯₂) (max K₁ K₂) := by
  intro T hT
  rcases hT with hT | hT
  · exact (h₁ T hT).imp fun _ hN n hn => (hN n hn).trans (le_max_left _ _)
  · exact (h₂ T hT).imp fun _ hN n hn => (hN n hn).trans (le_max_right _ _)

/-- The tower with relative period `2` and constant width `w > 0`. -/
def constWidthTower (w : ℝ) (hw : 0 < w) : WidthTower where
  rel := fun _ => 2
  two_le := fun _ => le_rfl
  kind := fun _ => LevelKind.satellite
  width := fun _ => w
  width_pos := fun _ => hw

/-- **A family of towers with a priori bounds need not have beau bounds.** The towers of constant
width `m + 1` have the a priori bounds `m + 1`, and no constant bounds their tails. -/
theorem not_beau_of_perTower :
    ∃ 𝒯 : Set WidthTower, (∀ T ∈ 𝒯, T.APrioriBounds) ∧ ∀ K : ℝ, ¬ BeauBounds 𝒯 K := by
  have hpos : ∀ m : ℕ, (0 : ℝ) < m + 1 := fun m => by positivity
  refine ⟨Set.range fun m : ℕ => constWidthTower ((m : ℝ) + 1) (hpos m), ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨(m : ℝ) + 1, fun _ => le_rfl⟩
  · intro K hK
    obtain ⟨m, hm⟩ := exists_nat_gt K
    obtain ⟨N, hN⟩ := hK _ ⟨m, rfl⟩
    have := hN N le_rfl
    simp only [constWidthTower] at this
    linarith

/-! ### The puzzle Teichmüller diameter -/

/-- The Teichmüller distance of a dilatation `K`: half of its logarithm (KKL §7: `d_M(f, g)` is
half of the logarithm of the smallest dilatation of a quasiconformal map that agrees with the
canonical marking). -/
def teichDist (K : ℝ) : ℝ := Real.log K / 2

/-- The Teichmüller distance is additive under composition: the dilatation of a composition is at
most the product of the dilatations, and the distance is half the logarithm. -/
theorem teichDist_mul {K₁ K₂ : ℝ} (h₁ : 0 < K₁) (h₂ : 0 < K₂) :
    teichDist (K₁ * K₂) = teichDist K₁ + teichDist K₂ := by
  unfold teichDist
  rw [Real.log_mul h₁.ne' h₂.ne']
  ring

/-- The dilatation is recovered from the distance: `K = e^{2 d}`. -/
theorem dilatation_eq_exp {K : ℝ} (hK : 0 < K) : K = Real.exp (2 * teichDist K) := by
  unfold teichDist
  rw [show 2 * (Real.log K / 2) = Real.log K by ring, Real.exp_log hK]

/-- **A bound on the puzzle Teichmüller diameter bounds the dilatation.** If the canonical
conjugacies between the puzzle graphs of level `n` of the maps of a type have Teichmüller distance
at most `D`, their dilatations are at most `e^{2D}`, uniformly in the type and the level. -/
theorem dilatation_le_exp_of_diam_le {K D : ℝ} (hK : 0 < K) (h : teichDist K ≤ D) :
    K ≤ Real.exp (2 * D) := by
  rw [dilatation_eq_exp hK]
  exact Real.exp_le_exp.2 (by linarith)

/-- **Pulling back a conjugacy along holomorphic maps does not change the dilatation**, so the bound
of the first step is the bound of all steps: a sequence of dilatations that never exceeds the
previous one stays below the first. This is the arithmetic of the uniform bound in the pull-back
argument. -/
theorem dilatation_le_first {K : ℕ → ℝ} (h : ∀ n, K (n + 1) ≤ K n) (n : ℕ) : K n ≤ K 0 :=
  antitone_nat_of_succ_le h (Nat.zero_le n)

end

end MLC.Research.WV2
