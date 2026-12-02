import Mlc.Research.Wave.WDYGeometry
import Mlc.Research.Wave.WDYBasilica
/-!
# Period doubling at the abstract combinatorial level

The period-doubling cascade of the real quadratic family (Feigenbaum, Coullet–Tresser; the survey, §1
and Figure 1) is the chain of renormalizations of `f_c` at the Feigenbaum parameter `c*` whose every step
has relative period `2` and is **satellite**: the two little Julia sets of a step touch at the fixed point
that doubles its period (the `α` of the satellite bulb; at `c = -1` it is the golden point of
`WDYBasilica.lean`). Dudko–Lyubich (arXiv: *MLC at Feigenbaum points*, reference [18] of the survey,
Theorem 4.1) prove a priori bounds and MLC for this combinatorics.

* **`RenormalizationChain.IsPeriodDoubling`**: every step has relative period `2` and is satellite.
* **`IsPeriodDoubling.absPeriod_eq`**: the absolute period of the level `k` is `2 ^ k`.
* **`basilicaChain_isPeriodDoubling`**: the chain of the basilica `c = -1` (of length `1`) is a period
  doubling chain: the first step of the cascade, checked in Lean from the explicit quadratic-like map.
* **`periodDoublingTower w`**: the combinatorial skeleton of the tower of the cascade, a `WidthTower` with
  `rel ≡ 2`, `kind ≡ satellite` and the widths `w`; its periods are `2 ^ n`.
* **Theorem `periodDoublingTower_aPrioriBounds`**: the recursion of `Mlc/Research/RecordArgument.lean`
  specializes to it: the dichotomy (4.6) and the exponential growth of the Teichmüller contraction give a
  priori bounds. For the bounded type of this tower the published inputs are exactly Theorem 4.1 of the
  survey and the contraction of Dudko–Lyubich (arXiv:2309.02107, Proposition 2.7).
* **`IsPeriodDoubling.boundedTypeDyn`, `canonicalLevelTower_periodDoubling`**: an infinite period doubling
  chain is of bounded type, and a canonical level tower of it has the combinatorics of
  `periodDoublingTower`.

Not formalized: that the Feigenbaum parameter has an infinite period doubling chain (it is the limit of
the centres `c_n` of the period `2^n` components; Sullivan–McMullen–Lyubich construct the
renormalization fixed point, Dudko–Lyubich prove MLC there), and the existence of the width bounds, which
are the content of Theorem 4.1 and are inputs of the programme (`Geometry.BoundedTypeInputs`,
`Geometry.TeichmullerContraction`).
-/

namespace MLC.Research.WDY

open MLC.Research MLC.Quadratic

noncomputable section

namespace RenormalizationChain

variable {c : ℂ} (C : RenormalizationChain c)

/-- **A period doubling chain**: every step has relative period `2` and is satellite. -/
def IsPeriodDoubling : Prop :=
  ∀ k : ℕ, (k : ℕ∞) < C.len → C.rel k = 2 ∧ C.IsSatelliteStep k

variable {C}

/-- **The absolute period of the level `k` of a period doubling chain is `2 ^ k`.** -/
theorem IsPeriodDoubling.absPeriod_eq (h : C.IsPeriodDoubling) {k : ℕ} (hk : (k : ℕ∞) ≤ C.len) :
    C.absPeriod k = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt := C.lt_of_succ_le hk
    rw [C.absPeriod_succ, ih hlt.le, (h k hlt).1, pow_succ]

/-- **An infinite period doubling chain has bounded relative periods.** -/
theorem IsPeriodDoubling.rel_le_two (h : C.IsPeriodDoubling) (hinf : C.len = ⊤) (k : ℕ) :
    C.rel k ≤ 2 :=
  ((h k (by simp [hinf])).1).le

theorem IsPeriodDoubling.boundedTypeDyn (h : C.IsPeriodDoubling) (hinf : C.len = ⊤) :
    BoundedTypeDyn c :=
  ⟨C, hinf, 2, h.rel_le_two hinf⟩

/-- Every step of an infinite period doubling chain is satellite. -/
theorem IsPeriodDoubling.kindOf_eq (h : C.IsPeriodDoubling) (hinf : C.len = ⊤) (k : ℕ) :
    C.kindOf k = LevelKind.satellite :=
  (C.kindOf_eq_satellite_iff k).2 (h k (by simp [hinf])).2

end RenormalizationChain

/-- **The chain of the basilica is a period doubling chain** (of length `1`): the first step of the
cascade. -/
theorem basilicaChain_isPeriodDoubling : basilicaChain.IsPeriodDoubling := by
  intro k hk
  rw [basilicaChain_len] at hk
  have hk0 : k = 0 := by
    have : k < 1 := by exact_mod_cast hk
    omega
  subst hk0
  exact ⟨rfl, basilica_isSatelliteStep⟩

theorem basilicaChain_absPeriod_eq : basilicaChain.absPeriod 1 = 2 ^ 1 :=
  basilicaChain_isPeriodDoubling.absPeriod_eq (by rw [basilicaChain_len, Nat.cast_one])

/-! ### The combinatorial tower -/

/-- **The combinatorial skeleton of the Feigenbaum tower**: relative period `2` and satellite steps at
every level, with the given widths. -/
def periodDoublingTower (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) : WidthTower where
  rel := fun _ => 2
  two_le := fun _ => le_refl 2
  kind := fun _ => LevelKind.satellite
  width := w
  width_pos := hw

variable (w : ℕ → ℝ) (hw : ∀ k, 0 < w k)

/-- The period of the level `k + n` relative to the level `k` is `2 ^ n`. -/
theorem periodDoublingTower_period (k n : ℕ) : (periodDoublingTower w hw).period k n = 2 ^ n := by
  unfold WidthTower.period
  simp [periodDoublingTower]

theorem periodDoublingTower_rel_le (k : ℕ) : (periodDoublingTower w hw).rel k ≤ 2 := le_refl 2

/-- **The a priori bounds of the cascade, from the two published inputs.** For the tower of relative
period `2` the dichotomy (4.6) and the exponential growth of the degeneration give a priori bounds
(the recursion `WidthTower.aPrioriBounds_of_expGrowth`, with `P = 2`). -/
theorem periodDoublingTower_aPrioriBounds (hD : (periodDoublingTower w hw).Dichotomy)
    (hE : (periodDoublingTower w hw).ExpGrowth) : (periodDoublingTower w hw).APrioriBounds :=
  (periodDoublingTower w hw).aPrioriBounds_of_expGrowth (P := 2) (periodDoublingTower_rel_le w hw) hD hE

/-- **A canonical level tower of an infinite period doubling chain has the combinatorics of the
cascade.** -/
theorem canonicalLevelTower_periodDoubling {c : ℂ} {T : LevelTower} {C : RenormalizationChain c}
    (hC : C.IsPeriodDoubling) (hinf : C.len = ⊤) (hT : IsLevelTowerOf C T) (k : ℕ) :
    T.rel k = 2 ∧ T.kind k = LevelKind.satellite := by
  refine ⟨?_, ?_⟩
  · rw [hT.rel_eq k]
    exact (hC k (by simp [hinf])).1
  · rw [hT.kind_eq k]
    exact hC.kindOf_eq hinf k

end

end MLC.Research.WDY
