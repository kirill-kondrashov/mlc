import Mlc.Research.Wave.WDYModulus
import Mlc.Research.Wave.WDYGeometry
/-!
# The choice of the domains and the optimal modulus of a level

The filled Julia set `K_k` and the period `q_k` of a level of the renormalization chain of `c` are
invariants, the domains `U_k`, `V_k` are not: `f_c^{q_k}` has many quadratic-like restrictions with the
same filled Julia set, and a thicker `V_k` has a larger modulus `mod(V_k ∖ K_k)`
(`extWidth_loopFamily_mono_cod`). The survey identifies a quadratic-like map with its class under
thickening and thinning (§3.1), and a priori bounds mean that *some* restriction of every level has a modulus
bounded below (§1.3, "a quadratic-like structure with `|V'| ≍ η`"). This module makes the dictionary
choice-free.

* **`qlRestrictions c q K`**: the quadratic-like maps that restrict `f_c^q` and have the filled Julia
  set `K`.
* **`optimalModulus c q K`**: the supremum of their moduli. It is the invariant modulus of the level.
* **Theorem `IsLevelTowerOf.modulus_le_optimal`**: the modulus of every level of every level tower of
  a chain is at most the optimal modulus, so every width of a tower of the dynamics is at least the
  canonical width `1 / optimalModulus`.
* **`DynamicalAPrioriBoundsInf c B`**: choice-free a priori bounds for the dynamics: an infinite chain
  whose levels have an optimal modulus at least `1/B`.
* **Theorem `DynamicalAPrioriBounds.toInf`**: a canonical level tower with widths at most `B` gives
  the choice-free bounds (soundness: no choice produces a bound that the dynamics does not have).
* **Theorem `IsOptimalLevelTower.width_le_iff`**: for a level tower whose levels have the optimal modulus the
  two notions agree, `T.width k ≤ B ↔ 1/B ≤ optimalModulus`. A dictionary that chooses the domains
  optimally is therefore complete for the bounds. That the supremum is attained, or approximated by a
  consistent choice along the chain, is not proved (`FD.3.4`).
-/

namespace MLC.Research.WDY

open MeasureTheory ENNReal Set MLC.Quadratic MLC.Research Real

noncomputable section

/-- **The quadratic-like restrictions of `f_c^q` with filled Julia set `K`.** -/
def qlRestrictions (c : ℂ) (q : ℕ) (K : Set ℂ) : Set QuadraticLike :=
  {g | (∀ z ∈ g.dom, g.toFun z = (fc c)^[q] z) ∧ g.filled = K}

/-- **The optimal modulus of the level of period `q` with filled Julia set `K`**: the supremum of
`mod(V ∖ K)` over the quadratic-like restrictions of `f_c^q` with that filled Julia set. -/
def optimalModulus (c : ℂ) (q : ℕ) (K : Set ℂ) : ℝ≥0∞ :=
  ⨆ g ∈ qlRestrictions c q K, g.modulus

theorem modulus_le_optimalModulus {c : ℂ} {q : ℕ} {K : Set ℂ} {g : QuadraticLike}
    (hg : g ∈ qlRestrictions c q K) : g.modulus ≤ optimalModulus c q K :=
  le_iSup₂ (f := fun g _ => g.modulus) g hg

/-- **Approximation of the supremum**: below the optimal modulus there is a restriction with a larger
modulus. A dictionary that chooses an `ε`-optimal restriction at every level loses a factor `1 + ε` at
most when the optimal modulus is positive and finite. -/
theorem exists_restriction_modulus_gt {c : ℂ} {q : ℕ} {K : Set ℂ} {M : ℝ≥0∞}
    (hM : M < optimalModulus c q K) : ∃ g ∈ qlRestrictions c q K, M < g.modulus := by
  obtain ⟨g, hg⟩ := lt_iSup_iff.1 hM
  obtain ⟨hgs, hlt⟩ := lt_iSup_iff.1 hg
  exact ⟨g, hgs, hlt⟩

/-- A restriction with a larger range domain and the same filled Julia set has a larger modulus. -/
theorem PolynomialLike.modulus_mono_cod {d e : ℕ} {f : PolynomialLike d} {g : PolynomialLike e}
    (hK : f.filled = g.filled) (hV : f.cod ⊆ g.cod) : f.modulus ≤ g.modulus := by
  unfold PolynomialLike.modulus
  rw [← hK]
  exact extWidth_loopFamily_mono_cod hV

namespace RenormalizationChain

variable {c : ℂ} (C : RenormalizationChain c)

/-- **Every level of a chain is a quadratic-like restriction of `f_c^{q_k}` with its filled Julia set.** -/
theorem level_mem_qlRestrictions {k : ℕ} (hk : (k : ℕ∞) ≤ C.len) :
    C.level k ∈ qlRestrictions c (C.absPeriod k) (C.level k).filled :=
  ⟨C.level_eq_iterate hk, rfl⟩

end RenormalizationChain

/-- **The modulus of a level of a level tower is at most the optimal modulus.** -/
theorem IsLevelTowerOf.modulus_le_optimal {c : ℂ} {C : RenormalizationChain c} {T : LevelTower}
    (h : IsLevelTowerOf C T) (hinf : C.len = ⊤) (k : ℕ) :
    T.modulus k ≤ optimalModulus c (C.absPeriod k) (C.level k).filled := by
  rw [h.modulus_eq k]
  exact modulus_le_optimalModulus (C.level_mem_qlRestrictions (by simp [hinf]))

/-- **Choice-free a priori bounds for the dynamics of `c`**: an infinite chain whose levels have an
optimal modulus at least `1 / B`. -/
def DynamicalAPrioriBoundsInf (c : ℂ) (B : ℝ) : Prop :=
  ∃ C : RenormalizationChain c, C.len = ⊤ ∧
    ∀ k, ENNReal.ofReal B⁻¹ ≤ optimalModulus c (C.absPeriod k) (C.level k).filled

/-- For a level tower, `width ≤ B` says that the modulus is at least `1/B`. -/
theorem width_le_iff_ofReal_le_modulus (T : LevelTower) {B : ℝ} (hB : 0 < B) (k : ℕ) :
    T.width k ≤ B ↔ ENNReal.ofReal B⁻¹ ≤ T.modulus k := by
  rw [T.modulus_eq k, ENNReal.ofReal_inv_of_pos hB, ENNReal.inv_le_inv,
    ENNReal.ofReal_le_ofReal_iff hB.le]

/-- **Soundness: a bound for a canonical level tower is a choice-free bound for the dynamics.** -/
theorem DynamicalAPrioriBounds.toInf {c : ℂ} {B : ℝ} (h : DynamicalAPrioriBounds c B) :
    DynamicalAPrioriBoundsInf c B := by
  obtain ⟨T, ⟨C, hinf, hT⟩, hle⟩ := h
  refine ⟨C, hinf, fun k => ?_⟩
  have hB : 0 < B := lt_of_lt_of_le (T.width_pos 0) (hle 0)
  have h1 := (width_le_iff_ofReal_le_modulus T hB k).1 (hle k)
  exact h1.trans (hT.modulus_le_optimal hinf k)

/-- **A level tower whose levels have the optimal modulus.** -/
def IsOptimalLevelTower {c : ℂ} (C : RenormalizationChain c) (T : LevelTower) : Prop :=
  IsLevelTowerOf C T ∧ ∀ k, T.modulus k = optimalModulus c (C.absPeriod k) (C.level k).filled

/-- **For an optimal level tower, the width bound is the choice-free bound.** -/
theorem IsOptimalLevelTower.width_le_iff {c : ℂ} {C : RenormalizationChain c} {T : LevelTower}
    (h : IsOptimalLevelTower C T) {B : ℝ} (hB : 0 < B) (k : ℕ) :
    T.width k ≤ B ↔ ENNReal.ofReal B⁻¹ ≤ optimalModulus c (C.absPeriod k) (C.level k).filled := by
  rw [width_le_iff_ofReal_le_modulus T hB k, h.2 k]

/-- **Completeness for an optimal tower**: the choice-free bound of the chain gives the width bound of
the optimal level tower. -/
theorem IsOptimalLevelTower.widths_le_of_inf {c : ℂ} {C : RenormalizationChain c} {T : LevelTower}
    (h : IsOptimalLevelTower C T) {B : ℝ} (hB : 0 < B)
    (hinf : ∀ k, ENNReal.ofReal B⁻¹ ≤ optimalModulus c (C.absPeriod k) (C.level k).filled) (k : ℕ) :
    T.width k ≤ B :=
  (h.width_le_iff hB k).2 (hinf k)

/-! ### Towers with freely chosen domains -/

/-- **A level tower of the dynamics with the domains chosen freely, level by level.** The filled sets and
the combinatorics are those of the chain `C`, and the range domain of the level `k` is the range domain of
*some* quadratic-like restriction of `f_c^{q_k}` with the filled Julia set `K_k`, not necessarily the
level of the chain. A level tower of the chain (`IsLevelTowerOf`) is such a tower, but the converse fails
in general: the orbit condition of `IsIterateRestriction` ties the domain of the level `k + 1` to the
chosen domain of the level `k`, and the optimal restrictions of different levels need not be compatible. -/
structure IsFreeLevelTowerOf {c : ℂ} (C : RenormalizationChain c) (T : LevelTower) : Prop where
  rel_eq : ∀ k, T.rel k = C.rel k
  kind_eq : ∀ k, T.kind k = C.kindOf k
  filled_eq : ∀ k, T.filled k = (C.level k).filled
  target_mem : ∀ k, ∃ g ∈ qlRestrictions c (C.absPeriod k) (C.level k).filled, T.target k = g.cod

theorem IsLevelTowerOf.toFree {c : ℂ} {C : RenormalizationChain c} {T : LevelTower}
    (h : IsLevelTowerOf C T) (hinf : C.len = ⊤) : IsFreeLevelTowerOf C T :=
  ⟨h.rel_eq, h.kind_eq, h.filled_eq, fun k =>
    ⟨C.level k, C.level_mem_qlRestrictions (by simp [hinf]), h.target_eq k⟩⟩

/-- The modulus of a level of a free tower is the modulus of the chosen restriction. -/
theorem IsFreeLevelTowerOf.modulus_le_optimal {c : ℂ} {C : RenormalizationChain c} {T : LevelTower}
    (h : IsFreeLevelTowerOf C T) (k : ℕ) :
    T.modulus k ≤ optimalModulus c (C.absPeriod k) (C.level k).filled := by
  obtain ⟨g, hg, hcod⟩ := h.target_mem k
  have hmod : T.modulus k = g.modulus := by
    unfold LevelTower.modulus PolynomialLike.modulus
    rw [h.filled_eq k, hcod, hg.2]
  rw [hmod]
  exact modulus_le_optimalModulus hg

/-- **Choice-free a priori bounds from a free tower.** -/
theorem IsFreeLevelTowerOf.toInf {c : ℂ} {C : RenormalizationChain c} {T : LevelTower}
    (h : IsFreeLevelTowerOf C T) (hinf : C.len = ⊤) {B : ℝ} (hle : ∀ k, T.width k ≤ B) :
    DynamicalAPrioriBoundsInf c B := by
  refine ⟨C, hinf, fun k => ?_⟩
  have hB : 0 < B := lt_of_lt_of_le (T.width_pos 0) (hle 0)
  exact ((width_le_iff_ofReal_le_modulus T hB k).1 (hle k)).trans (h.modulus_le_optimal k)

/-- **A free level tower whose levels have the optimal modulus.** -/
def IsOptimalFreeLevelTower {c : ℂ} (C : RenormalizationChain c) (T : LevelTower) : Prop :=
  IsFreeLevelTowerOf C T ∧ ∀ k, T.modulus k = optimalModulus c (C.absPeriod k) (C.level k).filled

/-- **Completeness for an optimal free tower**: the choice-free bound of the chain is the width bound
of the tower, and conversely. -/
theorem IsOptimalFreeLevelTower.width_le_iff {c : ℂ} {C : RenormalizationChain c} {T : LevelTower}
    (h : IsOptimalFreeLevelTower C T) {B : ℝ} (hB : 0 < B) (k : ℕ) :
    T.width k ≤ B ↔ ENNReal.ofReal B⁻¹ ≤ optimalModulus c (C.absPeriod k) (C.level k).filled := by
  rw [width_le_iff_ofReal_le_modulus T hB k, h.2 k]

/-! ### The optimal modulus of level `0` is infinite -/

/-- **The modulus of level `0` is at least `log (R'/R c) / 2π` for every `R c < R' < R`.** -/
theorem ofReal_le_modulus_quadraticLike {c : ℂ} {R R' : ℝ} (hR : MLC.Quadratic.R c < R)
    (h1 : MLC.Quadratic.R c < R') (h2 : R' < R) :
    ENNReal.ofReal (Real.log (R' / MLC.Quadratic.R c) / (2 * π)) ≤
      (quadraticLike c R hR).modulus := by
  have hRc : 0 < MLC.Quadratic.R c := lt_of_lt_of_le zero_lt_two (R_ge_two c)
  unfold PolynomialLike.modulus
  refine ofReal_le_extWidth_of_round (w := 0) hRc h1 ?_ ?_
  · rw [filled_quadraticLike hR]
    exact K_subset_closedBall c
  · intro z hz
    rw [quadraticLike_cod, mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at hz
    linarith

/-- **The supremum of the moduli of the quadratic-like restrictions of `f_c` itself is infinite.** The
polynomial `f_c` has a single critical point, so `f_c : {‖z² + c‖ < R} → B(0, R)` is quadratic-like for
every `R > R c`, and the modulus of its annulus `B(0, R) ∖ K c` grows like `log R / 2π`. The width of
level `0` has no canonical value: the domain `V_0` has to be normalized (the survey fixes the size of
`V'` by the dynamical scale `η`, §1.3), or the tower is read from level `1` on. -/
theorem optimalModulus_one_eq_top (c : ℂ) : optimalModulus c 1 (K c) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun x => ?_
  have hRc : 0 < MLC.Quadratic.R c := lt_of_lt_of_le zero_lt_two (R_ge_two c)
  set R' : ℝ := MLC.Quadratic.R c * Real.exp (2 * π * (x + 1)) with hR'
  have hexp : 1 < Real.exp (2 * π * (x + 1)) := Real.one_lt_exp_iff.2 (by positivity)
  have h1 : MLC.Quadratic.R c < R' := by
    rw [hR']
    nlinarith
  have hR : MLC.Quadratic.R c < R' + 1 := by linarith
  have hmem : quadraticLike c (R' + 1) hR ∈ qlRestrictions c 1 (K c) :=
    ⟨fun z _ => by simp [quadraticLike_toFun], filled_quadraticLike hR⟩
  refine le_trans ?_ (modulus_le_optimalModulus hmem)
  refine le_trans ?_ (ofReal_le_modulus_quadraticLike hR h1 (by linarith))
  have hlog : Real.log (R' / MLC.Quadratic.R c) / (2 * π) = (x : ℝ) + 1 := by
    rw [hR', mul_div_cancel_left₀ _ hRc.ne', Real.log_exp]
    field_simp
  rw [hlog]
  calc (x : ℝ≥0∞) = ENNReal.ofReal (x : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal ((x : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)

/-- **No free level tower has the optimal modulus at every level**: at level `0` the optimal modulus is
`⊤`, while the modulus of a level of a `LevelTower` is the reciprocal of a positive real width. So the
tower of the dictionary is optimal only from a level `k₀ ≥ 1` on (`IsOptimalFromLevel`). -/
theorem not_isOptimalFreeLevelTower {c : ℂ} (C : RenormalizationChain c) (T : LevelTower) :
    ¬ IsOptimalFreeLevelTower C T := by
  intro h
  have h0 := h.2 0
  have htop : optimalModulus c (C.absPeriod 0) (C.level 0).filled = ⊤ := by
    rw [C.absPeriod_zero, C.filled_zero]
    exact optimalModulus_one_eq_top c
  rw [htop] at h0
  have h1 := T.modulus_eq 0
  rw [h0] at h1
  have hne : (ENNReal.ofReal (T.width 0))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (T.width_pos 0)).ne'
  exact hne h1.symm

/-- **A free level tower that has the optimal modulus from the level `k₀` on.** -/
def IsOptimalFromLevel {c : ℂ} (C : RenormalizationChain c) (T : LevelTower) (k₀ : ℕ) : Prop :=
  IsFreeLevelTowerOf C T ∧
    ∀ k, k₀ ≤ k → T.modulus k = optimalModulus c (C.absPeriod k) (C.level k).filled

theorem IsOptimalFromLevel.width_le_iff {c : ℂ} {C : RenormalizationChain c} {T : LevelTower}
    {k₀ : ℕ} (h : IsOptimalFromLevel C T k₀) {B : ℝ} (hB : 0 < B) {k : ℕ} (hk : k₀ ≤ k) :
    T.width k ≤ B ↔ ENNReal.ofReal B⁻¹ ≤ optimalModulus c (C.absPeriod k) (C.level k).filled := by
  rw [width_le_iff_ofReal_le_modulus T hB k, h.2 k hk]

end

end MLC.Research.WDY
