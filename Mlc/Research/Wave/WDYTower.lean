import Mlc.Research.Wave.WDYKind
import Mlc.Research.LevelTower

/-!
# The level tower of a renormalization chain

`Mlc/Research/LevelTower.lean` records the level `k` of a tower by a filled set `filled k` and a range
domain `target k` with `W_k = 1 / mod(V_k ∖ K_k)`, the modulus of an annulus being the extremal width of
the `C¹` loops in it that separate the inner set from the complement of the outer one (`loopFamily`,
`extWidth`). The structure carries no dynamics: every width tower is realized by round levels
(`RoundTower.lean`). This module ties the structure to the dynamics of `f_c`.

* **`PolynomialLike.modulus f`**: the modulus `mod⁺(f) = mod(V ∖ K_f)` of a polynomial-like map, the
  extremal width of the loops of `cod ∖ filled` that separate `filled` from the complement of `cod`
  (the survey (3.2)). Its reciprocal is the degeneration `W(f)` of (4.1).
* **`IsLevelTowerOf C T`**: the `LevelTower` `T` has the combinatorics of the chain `C` (`rel`, `kind`) and
  the level sets of the chain (`filled k` the filled Julia set of the level `k`, `target k` its range
  domain).
* **`CanonicalLevelTower c T`**: `T` is a level tower of an infinite renormalization chain of `c`. It is
  a definition of a `Prop`; no axiom or instance asserts it. It is the dictionary that the programme
  needs for `Geometry`, stated as a hypothesis wherever it is used.
* **Theorem `exists_levelTower_of_moduli`**: if the modulus of every level of an infinite chain is a
  positive finite number, a level tower of the chain exists; its widths are the reciprocal moduli.
* **Theorems `IsLevelTowerOf.period_eq`, `absPeriod_eq`**: the periods of the tower are the periods of the
  chain.

**What `CanonicalLevelTower` is not.** The level sets of a chain are not canonical: the domains `U_k, V_k`
of a level are chosen, and a thicker `V_k` gives a larger modulus (`modulus_mono_cod` in
`WDYModulus.lean`). The filled Julia sets `K_k` and the periods are the invariants; the width of a
level is canonical only as an infimum over the choices (`FD.3`). So `CanonicalLevelTower c T` says that
`T` is a tower of the dynamics of `c` (soundness: every bound for `T` is a bound for some tower of the
dynamics), and the converse (a dynamical bound is a bound for the tower of the dictionary) needs the
dictionary to choose the domains well, which is the node `FD.3.4`.
-/

namespace MLC.Research.WDY

open MeasureTheory ENNReal Set MLC.Quadratic MLC.Research

noncomputable section

/-- **The modulus `mod⁺(f) = mod(V ∖ K_f)` of a polynomial-like map**: the extremal width of the `C¹`
loops in `cod ∖ filled` that separate `filled` from the complement of `cod`. -/
def PolynomialLike.modulus {d : ℕ} (f : PolynomialLike d) : ℝ≥0∞ :=
  extWidth volume (loopFamily (f.cod \ f.filled) f.filled f.cod)

/-- **`T` is a level tower of the chain `C`**: the same relative periods and kinds, and the level sets
are the filled Julia sets and the range domains of the levels of the chain. -/
structure IsLevelTowerOf {c : ℂ} (C : RenormalizationChain c) (T : LevelTower) : Prop where
  rel_eq : ∀ k, T.rel k = C.rel k
  kind_eq : ∀ k, T.kind k = C.kindOf k
  filled_eq : ∀ k, T.filled k = (C.level k).filled
  target_eq : ∀ k, T.target k = (C.level k).cod

/-- **The canonical level tower of `c`**: `T` is a level tower of an infinite renormalization chain of
`c`. This is the dictionary that `Geometry` is meant to be; nothing asserts that it exists. -/
def CanonicalLevelTower (c : ℂ) (T : LevelTower) : Prop :=
  ∃ C : RenormalizationChain c, C.len = ⊤ ∧ IsLevelTowerOf C T

/-- The modulus of a level of a `LevelTower` is positive: it is the reciprocal of a finite width. -/
theorem levelTower_modulus_pos (T : LevelTower) (k : ℕ) : 0 < T.modulus k := by
  rw [T.modulus_eq k]
  exact ENNReal.inv_pos.2 ENNReal.ofReal_ne_top

/-- The modulus of a level of a `LevelTower` is finite: the width is positive. -/
theorem levelTower_modulus_lt_top (T : LevelTower) (k : ℕ) : T.modulus k < ⊤ := by
  rw [T.modulus_eq k]
  exact ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (T.width_pos k))

namespace IsLevelTowerOf

variable {c : ℂ} {C : RenormalizationChain c} {T : LevelTower} (h : IsLevelTowerOf C T)

include h

/-- The modulus of the level `k` of the tower is the modulus of the quadratic-like map of the level. -/
theorem modulus_eq (k : ℕ) : T.modulus k = (C.level k).modulus := by
  unfold LevelTower.modulus PolynomialLike.modulus
  rw [h.filled_eq, h.target_eq]

/-- The degeneration of the level `k` is the reciprocal of the modulus of the level. -/
theorem ofReal_width_eq (k : ℕ) : ENNReal.ofReal (T.width k) = ((C.level k).modulus)⁻¹ := by
  rw [T.width_eq k, h.filled_eq, h.target_eq]
  rfl

/-- **The periods of the tower are the periods of the chain.** -/
theorem period_eq (k n : ℕ) : T.period k n = C.relPeriod k n := by
  unfold WidthTower.period RenormalizationChain.relPeriod
  exact Finset.prod_congr rfl fun j _ => h.rel_eq (k + j)

/-- The absolute period of the level `k` is the period of the level `k` relative to the level `0`. -/
theorem absPeriod_eq (k : ℕ) : T.period 0 k = C.absPeriod k := by
  rw [h.period_eq]
  unfold RenormalizationChain.relPeriod RenormalizationChain.absPeriod
  simp

/-- The kind of the level `k` of the tower is satellite iff the step of the chain is. -/
theorem kind_eq_satellite_iff (k : ℕ) :
    T.kind k = LevelKind.satellite ↔ C.IsSatelliteStep k := by
  rw [h.kind_eq, C.kindOf_eq_satellite_iff]

end IsLevelTowerOf

namespace CanonicalLevelTower

variable {c : ℂ} {T : LevelTower} (h : CanonicalLevelTower c T)

include h

/-- A parameter with a canonical level tower lies in the Mandelbrot set. -/
theorem mem_mandelbrotSet : c ∈ MandelbrotSet := by
  obtain ⟨C, -, -⟩ := h
  exact C.mem_mandelbrotSet

/-- The filled sets of a canonical level tower are nested subsets of `K c`. -/
theorem filled_subset_K (k : ℕ) : T.filled k ⊆ K c := by
  obtain ⟨C, hC, hT⟩ := h
  rw [hT.filled_eq]
  exact C.filled_subset_K (by simp [hC])

theorem filled_succ_subset (k : ℕ) : T.filled (k + 1) ⊆ T.filled k := by
  obtain ⟨C, hC, hT⟩ := h
  rw [hT.filled_eq, hT.filled_eq]
  exact C.filled_succ_subset (by simp [hC])

/-- The periods of a canonical level tower multiply: `q_{k+n} = q_k · (period of k+n rel k)` for the
absolute periods `q_k = T.period 0 k`. -/
theorem period_add (k n : ℕ) : T.period 0 (k + n) = T.period 0 k * T.period k n := by
  obtain ⟨C, -, hT⟩ := h
  rw [hT.absPeriod_eq, hT.absPeriod_eq, hT.period_eq]
  exact C.absPeriod_add k n

/-- The class of a canonical tower: the relative periods are bounded exactly when the tower has
bounded relative periods in the sense of the programme (`Geometry.bounded_spec`). -/
theorem exists_chain_rel_le_iff :
    (∃ P : ℕ, ∀ k, T.rel k ≤ P) ↔
      ∃ C : RenormalizationChain c, C.len = ⊤ ∧ IsLevelTowerOf C T ∧ ∃ P : ℕ, ∀ k, C.rel k ≤ P := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨C, hC, hT⟩ := h
    exact ⟨C, hC, hT, P, fun k => (hT.rel_eq k) ▸ hP k⟩
  · rintro ⟨C, -, hT, P, hP⟩
    exact ⟨P, fun k => (hT.rel_eq k).symm ▸ hP k⟩

end CanonicalLevelTower

/-! ### Existence of the level tower of a chain -/

/-- **A level tower of a chain exists once every level has a positive finite modulus.** The widths are
the reciprocal moduli `W_k = 1 / mod⁺(f_k)`. The hypotheses are what `WDYModulus.lean` proves for the
levels that have a round collar and two points in the filled Julia set. -/
theorem exists_levelTower_of_moduli {c : ℂ} (C : RenormalizationChain c) (hinf : C.len = ⊤)
    (hpos : ∀ k, 0 < (C.level k).modulus) (hfin : ∀ k, (C.level k).modulus < ⊤) :
    ∃ T : LevelTower, IsLevelTowerOf C T := by
  have hinv : ∀ k, ((C.level k).modulus)⁻¹ ≠ ⊤ := fun k =>
    ENNReal.inv_ne_top.2 (hpos k).ne'
  have hinv0 : ∀ k, ((C.level k).modulus)⁻¹ ≠ 0 := fun k =>
    ENNReal.inv_ne_zero.2 (hfin k).ne
  refine ⟨{ rel := C.rel
            two_le := fun k => C.two_le_rel k (by simp [hinf])
            kind := C.kindOf
            width := fun k => (((C.level k).modulus)⁻¹).toReal
            width_pos := fun k => ENNReal.toReal_pos (hinv0 k) (hinv k)
            filled := fun k => (C.level k).filled
            target := fun k => (C.level k).cod
            width_eq := fun k => ?_ }, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  rw [ENNReal.ofReal_toReal (hinv k)]
  rfl

/-- **A canonical level tower exists for an infinite chain whose levels have positive finite
modulus.** -/
theorem canonicalLevelTower_of_moduli {c : ℂ} (C : RenormalizationChain c) (hinf : C.len = ⊤)
    (hpos : ∀ k, 0 < (C.level k).modulus) (hfin : ∀ k, (C.level k).modulus < ⊤) :
    ∃ T : LevelTower, CanonicalLevelTower c T := by
  obtain ⟨T, hT⟩ := exists_levelTower_of_moduli C hinf hpos hfin
  exact ⟨T, C, hinf, hT⟩

end

end MLC.Research.WDY
