import Mlc.Research.Wave.WDYFinite
/-!
# Completeness of the dictionary up to a factor `1 + ε`

`WDYOptimal.lean` proves *soundness*: a bound for a level tower of the dynamics is a bound for the
choice-free optimal moduli (`IsFreeLevelTowerOf.toInf`). This module proves the converse, up to a factor
`1 + ε` and the first level: if the optimal moduli of the levels `k ≥ 1` of an infinite chain are at least
`1/B`, then a free level tower of the chain exists whose widths are at most `(1 + ε) B` from the level `1` on.

* **Theorem `exists_freeLevelTower_of_restrictions`**: a choice of quadratic-like restrictions of
  `f_c^{q_k}` with the filled Julia sets `K_k` and positive finite moduli gives a level tower whose
  moduli are the moduli of the restrictions.
* **Theorem `exists_freeLevelTower_near_optimal`**: assuming `RiemannHurwitzDegreeTwo` (the finiteness
  of the optimal modulus, `WDYFinite.lean`) and `1/B ≤ optimalModulus` for `k ≥ 1`, for every `ε > 0` a free
  level tower with `T.width k ≤ (1 + ε) B` for `k ≥ 1` exists. Level `0` has the infinite optimal modulus
  (`optimalModulus_one_eq_top`) and is given the quadratic-like map `f_c : {|z² + c| < R_c + 1} → B(0, R_c + 1)`.
* **Theorem `IsFreeLevelTowerOf.ofReal_inv_le_optimal`**: soundness for a single level.

* **Theorem `freeAPrioriBounds_iff`**: assuming `RiemannHurwitzDegreeTwo`, the dynamics of `c` has
  choice-free a priori bounds (`DynamicalAPrioriBoundsInf`) iff some infinite chain of `c` has a free level
  tower of bounded widths (`FreeAPrioriBounds`): soundness and completeness of the free dictionary.

Together: for an infinite chain, the choice-free a priori bounds of the dynamics hold from the level `1` on
exactly when free level towers of the chain have bounded widths from the level `1` on, up to the factor
`1 + ε`. Not proved: that the chosen restrictions are compatible along the chain (`FD.3.4.6`), and the
existence of the chain, and the Riemann–Hurwitz hypothesis.
-/

namespace MLC.Research.WDY

open MeasureTheory ENNReal Set MLC.Quadratic MLC.Research Real

noncomputable section

/-- **A free level tower from a choice of restrictions.** -/
theorem exists_freeLevelTower_of_restrictions {c : ℂ} (C : RenormalizationChain c)
    (hinf : C.len = ⊤) (g : ℕ → QuadraticLike)
    (hg : ∀ k, g k ∈ qlRestrictions c (C.absPeriod k) (C.level k).filled)
    (hpos : ∀ k, 0 < (g k).modulus) (hfin : ∀ k, (g k).modulus < ⊤) :
    ∃ T : LevelTower, IsFreeLevelTowerOf C T ∧ ∀ k, T.modulus k = (g k).modulus := by
  have hinv : ∀ k, ((g k).modulus)⁻¹ ≠ ⊤ := fun k => ENNReal.inv_ne_top.2 (hpos k).ne'
  have hinv0 : ∀ k, ((g k).modulus)⁻¹ ≠ 0 := fun k => ENNReal.inv_ne_zero.2 (hfin k).ne
  have hmod : ∀ k, extWidth volume (loopFamily ((g k).cod \ (C.level k).filled)
      (C.level k).filled (g k).cod) = (g k).modulus := fun k => by
    unfold PolynomialLike.modulus
    rw [(hg k).2]
  refine ⟨{ rel := C.rel
            two_le := fun k => C.two_le_rel k (by simp [hinf])
            kind := C.kindOf
            width := fun k => (((g k).modulus)⁻¹).toReal
            width_pos := fun k => ENNReal.toReal_pos (hinv0 k) (hinv k)
            filled := fun k => (C.level k).filled
            target := fun k => (g k).cod
            width_eq := fun k => by rw [ENNReal.ofReal_toReal (hinv k), hmod k] }, ?_, fun k => ?_⟩
  · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun k => ⟨g k, hg k, rfl⟩⟩
  · unfold LevelTower.modulus
    exact hmod k

/-- **Soundness for a single level**: a width bound for a level of a free tower is a lower bound for the
optimal modulus of the level. -/
theorem IsFreeLevelTowerOf.ofReal_inv_le_optimal {c : ℂ} {C : RenormalizationChain c}
    {T : LevelTower} (h : IsFreeLevelTowerOf C T) {B : ℝ} (hB : 0 < B) {k : ℕ}
    (hk : T.width k ≤ B) :
    ENNReal.ofReal B⁻¹ ≤ optimalModulus c (C.absPeriod k) (C.level k).filled :=
  ((width_le_iff_ofReal_le_modulus T hB k).1 hk).trans (h.modulus_le_optimal k)

/-- **Completeness up to a factor `1 + ε`.** If the optimal moduli of the levels `k ≥ 1` of an infinite
chain are at least `1/B` and `RiemannHurwitzDegreeTwo` holds, then for every `ε > 0` there is a free level
tower of the chain with `width k ≤ (1 + ε) B` for every `k ≥ 1`. -/
theorem exists_freeLevelTower_near_optimal (hRH : RiemannHurwitzDegreeTwo) {c : ℂ}
    (C : RenormalizationChain c) (hinf : C.len = ⊤) {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hbd : ∀ k, 1 ≤ k → ENNReal.ofReal B⁻¹ ≤ optimalModulus c (C.absPeriod k) (C.level k).filled) :
    ∃ T : LevelTower, IsFreeLevelTowerOf C T ∧ ∀ k, 1 ≤ k → T.width k ≤ (1 + ε) * B := by
  have hB' : 0 < (1 + ε) * B := by positivity
  have hall : ∀ k, ∃ g : QuadraticLike,
      g ∈ qlRestrictions c (C.absPeriod k) (C.level k).filled ∧ 0 < g.modulus ∧
        g.modulus < ⊤ ∧ (1 ≤ k → ENNReal.ofReal (((1 + ε) * B)⁻¹) < g.modulus) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have hR : MLC.Quadratic.R c < MLC.Quadratic.R c + 1 := lt_add_one _
      refine ⟨quadraticLike c (MLC.Quadratic.R c + 1) hR, ⟨fun z _ => ?_, ?_⟩,
        modulus_quadraticLike_pos hR, modulus_quadraticLike_lt_top hR, fun h => absurd h (by norm_num)⟩
      · simp
      · rw [filled_quadraticLike hR, C.filled_zero]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
      have hlt : ENNReal.ofReal (((1 + ε) * B)⁻¹) <
          optimalModulus c (C.absPeriod k) (C.level k).filled := by
        refine lt_of_lt_of_le ?_ (hbd k hk1)
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), inv_lt_inv₀ hB' hB]
        nlinarith
      obtain ⟨g, hg, hgt⟩ := exists_restriction_modulus_gt hlt
      have hfin : g.modulus < ⊤ :=
        lt_of_le_of_lt (modulus_le_optimalModulus hg)
          (C.optimalModulus_lt_top_of_pos hRH (by simp [hinf]) hk1)
      exact ⟨g, hg, (ENNReal.ofReal_pos.2 (by positivity)).trans hgt, hfin, fun _ => hgt⟩
  choose g hg using hall
  obtain ⟨T, hT, hmod⟩ := exists_freeLevelTower_of_restrictions C hinf g (fun k => (hg k).1)
    (fun k => (hg k).2.1) (fun k => (hg k).2.2.1)
  refine ⟨T, hT, fun k hk => ?_⟩
  rw [width_le_iff_ofReal_le_modulus T hB' k, hmod k]
  exact ((hg k).2.2.2 hk).le

/-- **Free a priori bounds**: an infinite chain of `c` with a free level tower of bounded widths. -/
def FreeAPrioriBounds (c : ℂ) : Prop :=
  ∃ C : RenormalizationChain c, C.len = ⊤ ∧ ∃ T : LevelTower, IsFreeLevelTowerOf C T ∧
    ∃ B : ℝ, ∀ k, T.width k ≤ B

/-- **Soundness and completeness of the free dictionary for a priori bounds.** Assuming
`RiemannHurwitzDegreeTwo`, the dynamics of `c` has choice-free a priori bounds iff it has a free level
tower of bounded widths: `←` is `IsFreeLevelTowerOf.toInf`, `→` is `exists_freeLevelTower_near_optimal` with
`ε = 1` and a larger bound for the level `0`. -/
theorem freeAPrioriBounds_iff (hRH : RiemannHurwitzDegreeTwo) (c : ℂ) :
    FreeAPrioriBounds c ↔ ∃ B : ℝ, 0 < B ∧ DynamicalAPrioriBoundsInf c B := by
  constructor
  · rintro ⟨C, hinf, T, hT, B, hB⟩
    exact ⟨B, lt_of_lt_of_le (T.width_pos 0) (hB 0), hT.toInf hinf hB⟩
  · rintro ⟨B, hB, C, hinf, hk⟩
    obtain ⟨T, hT, hle⟩ :=
      exists_freeLevelTower_near_optimal hRH C hinf hB one_pos (fun k _ => hk k)
    refine ⟨C, hinf, T, hT, max (2 * B) (T.width 0), fun k => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact le_max_right _ _
    · calc T.width k ≤ (1 + 1) * B := hle k hk1
        _ = 2 * B := by ring
        _ ≤ max (2 * B) (T.width 0) := le_max_left _ _

end

end MLC.Research.WDY
