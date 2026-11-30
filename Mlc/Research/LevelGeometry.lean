import Mlc.ProgrammeRoot
import Mlc.Research.Stacking
import Mlc.Research.CollarCriterion
import Mlc.Research.VirtualNest

/-!
# The geometric form of the programme

`Mlc/ProgrammeRoot.lean` decomposes Problems 4.3 and 4.4 into fifteen abstract lemmas about a
dictionary `Geometry`, whose towers carry abstract widths. This module states six geometric
statements about the level sets of the towers, and derives seven of the abstract lemmas from them:
G, D and T for the towers (Problem 4.3 and the transfer), and VG2, VD1, VD2 and VT for the virtual
towers (Problem 4.4).

* **Structure `LevelGeometry`**: a `Geometry` together with the level towers (`LevelTower`) behind
  its towers, `levels c` for the tower of `c` and `vlevels c` for its virtual tower, that is, with
  the sets that define the degeneration of the levels, such that the widths are the ones of the
  dictionary. For the classes of quadratic-like towers these are the filled Julia sets and the range
  domains of quadratic-like restrictions of `f_c`; for the class of unbounded satellite type, whose
  widths are the pseudo-Siegel degenerations (`CaseTree.lean`), they are the regularized sets of the
  pseudo-Siegel disks and their domains, since the quadratic-like degeneration is unbounded in some
  of these classes (Sørensen; Cheraghi–Shishikura). As `Geometry` is, it is a parameter of the
  statements: that the sets are the dynamical ones is the faithfulness of the dictionary, which the
  structure does not contain (every width tower is realized by round levels, `RoundTower.lean`).
  The statements are dictionary-dependent in two further ways. For a dictionary with no towers
  (`levels c = none` for every `c`, for instance `cls` constantly `finite`) the six geometric
  statements are vacuous and the published lemma `Yoccoz` carries the whole content; the six
  published lemmas are published for the true dictionary only. And the comparison is more than a
  bound on widths: for round level sets with constant width it asserts a nest in `M` around `c`
  whose annuli have moduli bounded below, which gives the local connectivity of `M` at `c`
  (`CollarCriterion.lean`). The structure does not link the virtual level sets `vlevels c` to the
  virtual Julia hulls of the survey's route (`Problem44.lean`), and the survey's near-neutral
  virtual case is one step (`n = 0`) rather than an infinite tower: both belong to the
  faithfulness of the dictionary and to the reading of §4.5 proposed in `Problem44.lean`.
* **`LevelGeometry.UnboundedCollars`, `LevelGeometry.VirtualCollars`**: Lemma G in collar form, for
  the tower of unbounded satellite type and for the virtual near-neutral tower: collars of bounded
  dilatation and definite modulus at the jumps at the levels of large relative period
  (`LevelTower.largePeriodJumpCap_of_collars`).
* **`LevelGeometry.UnboundedStacked`, `LevelGeometry.VirtualStacked`**: Lemma D in the form of stacked
  annuli (`LevelTower.StackedAnnuli`, `LevelTower.linearDichotomy_of_stacked`), for the tower of
  unbounded satellite type and for the virtual towers of both subcases: the linear dichotomy of
  the near-neutral subcase (VD2) and, the error `A' p` being a function of the period, the
  dichotomy of the bounded subcase (VD1, `WidthTower.LinearDichotomy.toDichotomy`).
* **`LevelGeometry.Comparison`, `LevelGeometry.VirtualComparison`**: the phase–parameter comparison
  of the moduli of the levels of the dictionary (of the virtual levels) with the moduli of a nest
  in `M` (`Geometry.transfer_of_comparison`; `LevelGeometry.virtualTransfer`, through the moduli
  form `Geometry.VirtualNest` of `VirtualNest.lean`).
* **Theorem `MLC.mlc_of_levelGeometry`**: MLC from the six published lemmas, the Teichmüller
  contraction for the pseudo-Siegel and for the virtual levels (TC′, VT1), and the six geometric
  statements above. None of them is proved here.
-/

namespace MLC.Research

open MeasureTheory ENNReal Set Real

noncomputable section

/-- **A dictionary with the level sets of its towers.** The level towers `levels c` and `vlevels c`
carry, with the widths of `tower c` and `vtower c`, the sets that define the degeneration of the
levels: the filled sets and the range domains of the quadratic-like levels, or the regularized sets
of the pseudo-Siegel levels. -/
structure LevelGeometry extends Geometry where
  levels : ℂ → Option LevelTower
  vlevels : ℂ → Option LevelTower
  tower_eq : ∀ c, tower c = (levels c).map LevelTower.toWidthTower
  vtower_eq : ∀ c, vtower c = (vlevels c).map LevelTower.toWidthTower

namespace LevelGeometry

variable (LG : LevelGeometry)

/-- **Lemma G in collar form (Problem 4.3).** At a parameter of unbounded satellite type, the
annulus of the level that follows a jump by the factor `C₀` at a level of relative period above
`P₀` has a collar of dilatation at most `K₀` and modulus at least `μ₀ / 2π`. -/
def UnboundedCollars : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
    LG.toGeometry.cls c = .unboundedSatellite → ∃ L : LevelTower, LG.levels c = some L ∧
      ∃ (P₀ : ℕ) (C₀ K₀ μ₀ : ℝ), 0 < C₀ ∧ 0 < K₀ ∧ 0 < μ₀ ∧
        ∀ m, P₀ < L.rel m → L.Jumps C₀ m → ∃ Kd r R : ℝ, Kd ≤ K₀ ∧
          μ₀ ≤ Real.log (R / r) ∧ IsCollar (L.filled (m + 1)) (L.target (m + 1)) Kd r R

/-- **Lemma D in the form of stacked annuli (Problem 4.3).** At a parameter of unbounded satellite
type, the levels have stacked annuli for every threshold. -/
def UnboundedStacked : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
    LG.toGeometry.cls c = .unboundedSatellite → ∃ L : LevelTower, LG.levels c = some L ∧
      ∀ C : ℝ, 0 < C → ∃ c' : ℝ, 0 < c' ∧ ∃ A' : ℝ, 0 ≤ A' ∧ L.StackedAnnuli C c' A'

/-- **Lemma VG2 in collar form (Problem 4.4, virtual near-neutral).** -/
def VirtualCollars : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
    LG.toGeometry.cls c = .virtualNearNeutral → ∃ L : LevelTower, LG.vlevels c = some L ∧
      ∃ (P₀ : ℕ) (C₀ K₀ μ₀ : ℝ), 0 < C₀ ∧ 0 < K₀ ∧ 0 < μ₀ ∧
        ∀ m, P₀ < L.rel m → L.Jumps C₀ m → ∃ Kd r R : ℝ, Kd ≤ K₀ ∧
          μ₀ ≤ Real.log (R / r) ∧ IsCollar (L.filled (m + 1)) (L.target (m + 1)) Kd r R

/-- **Lemmas VD1 and VD2 in the form of stacked annuli (Problem 4.4).** At a parameter of the virtual
Molecule, in either subcase, the virtual levels have stacked annuli for every threshold. -/
def VirtualStacked : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
    LG.toGeometry.IsVirtual c → ∃ L : LevelTower, LG.vlevels c = some L ∧
      ∀ C : ℝ, 0 < C → ∃ c' : ℝ, 0 < c' ∧ ∃ A' : ℝ, 0 ≤ A' ∧ L.StackedAnnuli C c' A'

/-- **The phase–parameter comparison for the level sets of the dictionary.** An a priori bound on the
degeneration of the tower of `c` gives a connected nest in `M` around `c` such that the modulus of
the annulus of each level is at most a fixed multiple `Kd` of the modulus of the corresponding
annulus of the nest. -/
def Comparison : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, ∀ (B : ℝ), 0 < B → LG.toGeometry.HasBound c B →
    ∃ L : LevelTower, LG.levels c = some L ∧
      ∃ (D : ConnectedNest MLC.Quadratic.MandelbrotSet c) (Kd : ℝ), 0 < Kd ∧
        ∀ k, L.modulus k ≤ ENNReal.ofReal Kd * extWidth volume (D.loops k)

/-- **The virtual phase–parameter comparison for the level sets of the dictionary.** A bound on the
degeneration of the virtual tower of a boundary parameter `c` of the virtual Molecule gives a
connected nest in `M` around `c` such that the modulus of the annulus of each virtual level is at
most a fixed multiple `Kd` of the modulus of the corresponding annulus of the nest. -/
def VirtualComparison : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
    LG.toGeometry.IsVirtual c → ∀ (B : ℝ), 0 < B →
      (∃ T, LG.toGeometry.vtower c = some T ∧ ∀ k, T.width k ≤ B) →
        ∃ L : LevelTower, LG.vlevels c = some L ∧
          ∃ (D : ConnectedNest MLC.Quadratic.MandelbrotSet c) (Kd : ℝ), 0 < Kd ∧
            ∀ k, L.modulus k ≤ ENNReal.ofReal Kd * extWidth volume (D.loops k)

/-- Collars at the large-period jumps give Lemma G. -/
theorem unboundedJumpCap (h : LG.UnboundedCollars) : LG.toGeometry.UnboundedJumpCap := by
  intro c hc hi hcls
  obtain ⟨L, hL, P₀, C₀, K₀, μ₀, hC₀, hK₀, hμ₀, hcol⟩ := h c hc hi hcls
  exact ⟨L.toWidthTower, by rw [LG.tower_eq c, hL]; rfl, P₀, C₀, 2 * π * K₀ / μ₀, hC₀,
    L.largePeriodJumpCap_of_collars hK₀ hμ₀ hcol⟩

/-- Stacked annuli give Lemma D. -/
theorem unboundedDichotomy (h : LG.UnboundedStacked) : LG.toGeometry.UnboundedDichotomy := by
  intro c hc hi hcls
  obtain ⟨L, hL, hst⟩ := h c hc hi hcls
  exact ⟨L.toWidthTower, by rw [LG.tower_eq c, hL]; rfl, L.linearDichotomy_of_stacked hst⟩

/-- Collars at the large-period jumps of the virtual levels give Lemma VG2. -/
theorem virtualJumpCap (h : LG.VirtualCollars) : LG.toGeometry.VirtualJumpCap := by
  intro c hc hi hcls
  obtain ⟨L, hL, P₀, C₀, K₀, μ₀, hC₀, hK₀, hμ₀, hcol⟩ := h c hc hi hcls
  exact ⟨L.toWidthTower, by rw [LG.vtower_eq c, hL]; rfl, P₀, C₀, 2 * π * K₀ / μ₀, hC₀,
    L.largePeriodJumpCap_of_collars hK₀ hμ₀ hcol⟩

/-- Stacked annuli of the virtual levels give Lemma VD1: the error `A' p` of the stacked annuli is
a function of the period. -/
theorem virtualDichotomy (h : LG.VirtualStacked) : LG.toGeometry.VirtualDichotomy := by
  intro c hc hi hcls
  obtain ⟨L, hL, hst⟩ := h c hc hi (Or.inl hcls)
  exact ⟨L.toWidthTower, by rw [LG.vtower_eq c, hL]; rfl,
    (L.linearDichotomy_of_stacked hst).toDichotomy⟩

/-- Stacked annuli of the virtual levels give Lemma VD2. -/
theorem virtualLinearDichotomy (h : LG.VirtualStacked) :
    LG.toGeometry.VirtualLinearDichotomy := by
  intro c hc hi hcls
  obtain ⟨L, hL, hst⟩ := h c hc hi (Or.inr hcls)
  exact ⟨L.toWidthTower, by rw [LG.vtower_eq c, hL]; rfl, L.linearDichotomy_of_stacked hst⟩

/-- The comparison for the level sets of the dictionary gives Lemma T. -/
theorem transfer (h : LG.Comparison) : LG.toGeometry.Transfer := by
  refine LG.toGeometry.transfer_of_comparison ?_
  intro c hc B hB hbound
  obtain ⟨L, hL, D, Kd, hKd, hcmp⟩ := h c hc B hB hbound
  exact ⟨L, D, Kd, hKd, by rw [LG.tower_eq c, hL]; rfl, hcmp⟩

/-- **The virtual comparison gives a nest whose annuli have a definite modulus.** The virtual levels
of a tower with a degeneration bound `B` have moduli at least `1/B`, and the comparison gives a
connected nest in `M` around `c` whose annuli have moduli at least `1 / (B Kd)`, so they add up to
infinity: the moduli form of Lemma VT. -/
theorem virtualNest (h : LG.VirtualComparison) : LG.toGeometry.VirtualNest := by
  intro c hc hi hv B hB hbound
  obtain ⟨L, hL, D, Kd, hKd, hcmp⟩ := h c hc hi hv B hB hbound
  obtain ⟨T, hT, hle⟩ := hbound
  have hvt : LG.toGeometry.vtower c = some L.toWidthTower := by rw [LG.vtower_eq c, hL]; rfl
  have hTL : T = L.toWidthTower := Option.some.inj (hT.symm.trans hvt)
  subst hTL
  have hmod : ∀ k, ENNReal.ofReal (B⁻¹ / Kd) ≤ extWidth volume (D.loops k) := fun k => by
    have h1 : ENNReal.ofReal B⁻¹ ≤ L.modulus k := by
      rw [L.modulus_eq k]
      calc ENNReal.ofReal B⁻¹ = (ENNReal.ofReal B)⁻¹ := ENNReal.ofReal_inv_of_pos hB
        _ ≤ (ENNReal.ofReal (L.width k))⁻¹ :=
          ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (hle k))
    rw [ENNReal.ofReal_div_of_pos hKd]
    exact ENNReal.div_le_of_le_mul' (h1.trans (hcmp k))
  exact ⟨D, D.divergentModuli_of_uniform (w := ENNReal.ofReal (B⁻¹ / Kd))
    (ENNReal.ofReal_pos.2 (by positivity)).ne' hmod⟩

/-- The virtual comparison for the level sets of the dictionary gives Lemma VT. -/
theorem virtualTransfer (h : LG.VirtualComparison) : LG.toGeometry.VirtualTransfer :=
  LG.toGeometry.virtualTransfer_of_virtualNest (LG.virtualNest h)

end LevelGeometry

end

end MLC.Research

namespace MLC

open Research

/-- **MLC from the geometric form of the programme.** For a dictionary with the level sets of its
towers, MLC follows from the six published lemmas, the Teichmüller contraction for the
pseudo-Siegel and for the virtual levels, and six geometric statements about the level sets:
collars at the large-period jumps (for the unbounded satellite tower and for the virtual
near-neutral tower), stacked annuli (for the unbounded satellite tower and for the virtual towers of
both subcases) and the phase–parameter comparison of moduli (for the towers and for the virtual
towers). None of the hypotheses is proved. -/
theorem mlc_of_levelGeometry (LG : LevelGeometry) (hcomp : LG.Comparison)
    (hy : LG.toGeometry.Yoccoz) (hT : LG.toGeometry.TeichmullerContraction)
    (hB : LG.toGeometry.BoundedTypeInputs) (hA : LG.toGeometry.AntiMoleculeInputs)
    (hN : LG.toGeometry.Neutral) (hQ : LG.toGeometry.QuadraticGrowth)
    (hTC : LG.toGeometry.UnboundedTeichmuller) (hGc : LG.UnboundedCollars)
    (hDs : LG.UnboundedStacked) (hVT1 : LG.toGeometry.VirtualTeichmuller)
    (hVGc : LG.VirtualCollars) (hVDs : LG.VirtualStacked) (hVcomp : LG.VirtualComparison) :
    LocallyConnectedSpace mandelbrotSet :=
  mlc_of_programme (G := LG.toGeometry)
    { transfer := LG.transfer hcomp
      yoccoz := hy
      teichmuller := hT
      boundedType := hB
      antiMolecule := hA
      neutral := hN
      quadraticGrowth := hQ
      unboundedTeichmuller := hTC
      unboundedJumpCap := LG.unboundedJumpCap hGc
      unboundedDichotomy := LG.unboundedDichotomy hDs
      virtualTeichmuller := hVT1
      virtualDichotomy := LG.virtualDichotomy hVDs
      virtualJumpCap := LG.virtualJumpCap hVGc
      virtualLinearDichotomy := LG.virtualLinearDichotomy hVDs
      virtualTransfer := LG.virtualTransfer hVcomp }

end MLC
