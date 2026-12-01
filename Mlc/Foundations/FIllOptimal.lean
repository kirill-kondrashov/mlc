import Mlc.Research.Wave.WDYOptimal

/-!
# Optimal-from-level towers need an attained supremum (register entry R215, nodes `FD.3.4.4`,
`FD.5.5.1`)

`WDYOptimal.lean` proves `IsOptimalFromLevel.width_le_iff`: for a free level tower whose modulus is
the optimal modulus `optimalModulus c q_k K_k` (the supremum of the moduli of the quadratic-like
restrictions of `f_c^{q_k}` with filled set `K_k`) from the level `k₀` on, `T.width k ≤ B ↔
1/B ≤ optimalModulus`. The register entry R215 says that the hypothesis needs the supremum to be
attained, so that the iff may be vacuous.

* **`exists_attaining_of_isOptimalFromLevel`**: an optimal-from-level tower provides, at each level
  `k ≥ k₀`, a restriction attaining the supremum. So the hypothesis is exactly the attainment of the
  supremum at every level `k ≥ k₀`, together with a compatible choice.
* **`not_isOptimalFromLevel_of_improvable`**: if at some level `k ≥ k₀` every restriction can be
  thickened to a restriction of strictly larger modulus (`Improvable`), no free tower is optimal
  from `k₀`. The thickening principle (enlarge `V` slightly, take the pull-back `U'`; the polynomial
  `f_c^{q}` has finitely many critical points, so `U' → V'` stays proper of degree `2`, and Grötzsch
  makes the modulus grow strictly) is the dynamical reason to expect `Improvable` at every level; it
  is not proved here.
* **`isOptimalFromLevel_zero_false`**: at level `0` the class is empty unconditionally (the optimal
  modulus is `⊤`, `optimalModulus_one_eq_top`), so `k₀ ≥ 1` is forced.

The meaningful replacement is the `ε`-optimal form `exists_freeLevelTower_near_optimal`
(`WDYComplete.lean`), already in the repository.
-/

namespace MLC.Foundations.Ill

open MeasureTheory ENNReal Set MLC.Quadratic MLC.Research MLC.Research.WDY

noncomputable section

/-- The moduli of the restrictions of `f_c^q` with filled set `K` can always be strictly improved. -/
def Improvable (c : ℂ) (q : ℕ) (K : Set ℂ) : Prop :=
  ∀ g ∈ qlRestrictions c q K, ∃ g' ∈ qlRestrictions c q K, g.modulus < g'.modulus

/-- The supremum of the moduli is attained by some restriction. -/
def OptimalAttained (c : ℂ) (q : ℕ) (K : Set ℂ) : Prop :=
  ∃ g ∈ qlRestrictions c q K, g.modulus = optimalModulus c q K

/-- An improvable level has no restriction attaining the supremum. -/
theorem not_optimalAttained_of_improvable {c : ℂ} {q : ℕ} {K : Set ℂ} (h : Improvable c q K) :
    ¬ OptimalAttained c q K := by
  rintro ⟨g, hg, heq⟩
  obtain ⟨g', hg', hlt⟩ := h g hg
  exact absurd (heq ▸ modulus_le_optimalModulus hg') (not_le.2 hlt)

/-- **An optimal-from-level tower attains the supremum at every level `k ≥ k₀`.** -/
theorem exists_attaining_of_isOptimalFromLevel {c : ℂ} {C : RenormalizationChain c}
    {T : LevelTower} {k₀ : ℕ} (h : IsOptimalFromLevel C T k₀) {k : ℕ} (hk : k₀ ≤ k) :
    OptimalAttained c (C.absPeriod k) (C.level k).filled := by
  obtain ⟨g, hg, hcod⟩ := h.1.target_mem k
  have hmod : T.modulus k = g.modulus := by
    unfold LevelTower.modulus PolynomialLike.modulus
    rw [h.1.filled_eq k, hcod, hg.2]
  exact ⟨g, hg, hmod ▸ h.2 k hk⟩

/-- **No tower is optimal from `k₀` if some level `k ≥ k₀` is improvable.** -/
theorem not_isOptimalFromLevel_of_improvable {c : ℂ} {C : RenormalizationChain c}
    {T : LevelTower} {k₀ k : ℕ} (hk : k₀ ≤ k)
    (himp : Improvable c (C.absPeriod k) (C.level k).filled) : ¬ IsOptimalFromLevel C T k₀ :=
  fun h => not_optimalAttained_of_improvable himp (exists_attaining_of_isOptimalFromLevel h hk)

/-- **The class of towers optimal from level `0` is empty.** -/
theorem isOptimalFromLevel_zero_false {c : ℂ} (C : RenormalizationChain c) (T : LevelTower) :
    ¬ IsOptimalFromLevel C T 0 :=
  fun h => not_isOptimalFreeLevelTower C T ⟨h.1, fun k => h.2 k (Nat.zero_le k)⟩

end

end MLC.Foundations.Ill
