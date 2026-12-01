import Mlc.Research.Wave.WDYTower
import Mlc.Research.LevelGeometry
import Mlc.Research.Consistency

/-!
# The specifications of `Geometry` read in the canonical dictionary

`Geometry` (`Mlc/Research/CaseTree.lean`) is an assignment of a class and a tower to every parameter,
constrained by three specification fields (`bounded_spec`, `virtualBounded_spec`,
`unboundedSatellite_spec`), and `Mlc/Research/Consistency.lean` shows that the programme is consistent
through the `towerless` dictionary, which gives no parameter a tower. This module states what it means
for a dictionary with level sets (`LevelGeometry`) to be faithful to the dynamics of `f_c`, and proves
how the specifications relate to that.

**The dynamical classes** are defined from a renormalization chain (`WDYRenorm.lean`):
`InfinitelyRenormalizable c` (an infinite chain exists), `BoundedTypeDyn c` (its relative periods are
bounded), `UnboundedSatelliteDyn c` (its satellite steps have unbounded relative periods; the
quadratic-growth exclusion of the programme needs rotation numbers and is not formalized) and
`IrrationallyIndifferent c` (a cycle whose multiplier is `exp (2π i θ)` with `θ` irrational).

**`FaithfulDictionary LG`** says: a parameter of the class `finite` is not infinitely
renormalizable, a parameter of the class `neutral` has an irrationally indifferent cycle, the tower of a
parameter of the class `boundedType` is a canonical level tower of an infinite chain of bounded relative
periods, and the tower of a parameter of the class `unboundedSatellite` has the combinatorics (relative
periods and kinds) of an infinite chain whose satellite steps have unbounded relative periods. The sets
of the unbounded satellite tower are not constrained: its widths are the pseudo-Siegel degenerations,
whose level sets are the regularized sets of `WDYPseudoSiegel.lean`, not the filled Julia sets.

* **Reading of the specifications.** `FaithfulDictionary.bounded_spec` and
  `FaithfulDictionary.unboundedSatellite_spec` derive
  the fields `bounded_spec` and `unboundedSatellite_spec` of `Geometry` from faithfulness, and
  `LevelGeometry.ofFaithfulData` builds a `LevelGeometry` from the faithful data, so that the two
  specifications are *definitional*: they say that a class is defined by its chain. The field
  `virtualBounded_spec` is about the virtual tower, the canonical sequence of satellite copies of `M`
  of §4.5, for which no chain of `f_c` is available (it lives in the parameter plane: hyperbolic
  components, maximal satellite subcopies, decorations); in `ofFaithfulData` it stays a hypothesis on
  `vlevels`.
* **The gap quantified.** `LevelGeometry.towerless` is the level form of the dictionary of
  `Consistency.lean`. `towerless_faithful_iff`: it is faithful exactly if no `c` is infinitely
  renormalizable. A single infinitely renormalizable parameter (the Feigenbaum parameter, a theorem of
  the literature) makes it unfaithful (`towerless_not_faithful`).
* **Soundness of the bounds.** `hasBound_dyn`: for a faithful dictionary and a parameter of the class
  `boundedType`, a bound `HasBound c B` on the dictionary tower is a bound on the widths of a canonical
  level tower of an infinite chain of `c` (`DynamicalAPrioriBounds`).

What stays open is recorded in `FD.5`: the content of the lemmas G, D, T (bounds on the widths), the
virtual specification, the classes `antiMolecule`, `quadraticGrowth`, `virtualBounded`,
`virtualNearNeutral` (they need the Molecule, rotation numbers and the canonical sequence of
satellite copies), and the completeness of a dictionary (that it has a tower wherever the dynamics has
one, which needs the existence of chains).
-/

namespace MLC.Research.WDY

open MLC.Research MLC.Quadratic Real

noncomputable section

/-! ### The dynamical classes -/

/-- `c` is **infinitely renormalizable**: an infinite chain of first renormalizations of `f_c` exists. -/
def InfinitelyRenormalizable (c : ℂ) : Prop := ∃ C : RenormalizationChain c, C.len = ⊤

/-- `c` is of **bounded type**: an infinite chain with bounded relative periods exists. -/
def BoundedTypeDyn (c : ℂ) : Prop :=
  ∃ C : RenormalizationChain c, C.len = ⊤ ∧ ∃ P : ℕ, ∀ k, C.rel k ≤ P

/-- `c` is infinitely renormalizable with **unbounded relative periods at satellite steps**. -/
def UnboundedSatelliteDyn (c : ℂ) : Prop :=
  ∃ C : RenormalizationChain c, C.len = ⊤ ∧
    ∀ P : ℕ, ∃ k, C.kindOf k = LevelKind.satellite ∧ P < C.rel k

/-- `f_c` has an **irrationally indifferent cycle**: a periodic point whose multiplier is
`exp (2π i θ)` with `θ` irrational. -/
def IrrationallyIndifferent (c : ℂ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ z : ℂ, (fc c)^[n] z = z ∧
    ∃ θ : ℝ, Irrational θ ∧ deriv ((fc c)^[n]) z = Complex.exp (2 * π * Complex.I * θ)

theorem BoundedTypeDyn.infinitelyRenormalizable {c : ℂ} (h : BoundedTypeDyn c) :
    InfinitelyRenormalizable c := by
  obtain ⟨C, hC, -⟩ := h
  exact ⟨C, hC⟩

theorem UnboundedSatelliteDyn.infinitelyRenormalizable {c : ℂ} (h : UnboundedSatelliteDyn c) :
    InfinitelyRenormalizable c := by
  obtain ⟨C, hC, -⟩ := h
  exact ⟨C, hC⟩

/-- A chain cannot have both bounded relative periods and satellite steps of unbounded relative
period. (That the classes are exclusive for different chains of the same `c` is the uniqueness of the
sequence of first renormalization periods, a theorem of the literature that is not formalized.) -/
theorem not_bounded_and_unboundedSatellite {c : ℂ} (C : RenormalizationChain c) :
    ¬ ((∃ P : ℕ, ∀ k, C.rel k ≤ P) ∧ ∀ P : ℕ, ∃ k, C.kindOf k = LevelKind.satellite ∧ P < C.rel k) := by
  rintro ⟨⟨P, hP⟩, hU⟩
  obtain ⟨k, -, hk⟩ := hU P
  exact absurd (hP k) (not_le.2 hk)

/-- The combinatorics of the chain: the relative periods and the kinds of the tower are those of the
chain. The sets and the widths are not constrained. -/
def HasCombinatoricsOf {c : ℂ} (C : RenormalizationChain c) (T : LevelTower) : Prop :=
  (∀ k, T.rel k = C.rel k) ∧ ∀ k, T.kind k = C.kindOf k

theorem IsLevelTowerOf.hasCombinatoricsOf {c : ℂ} {C : RenormalizationChain c} {T : LevelTower}
    (h : IsLevelTowerOf C T) : HasCombinatoricsOf C T :=
  ⟨h.rel_eq, h.kind_eq⟩

/-! ### Faithful dictionaries -/

/-- **A level geometry that is faithful to the dynamics of `f_c`** (see the module docstring). -/
structure FaithfulDictionary (LG : LevelGeometry) : Prop where
  finite_spec : ∀ c, LG.cls c = BoundaryClass.finite → ¬ InfinitelyRenormalizable c
  neutral_spec : ∀ c, LG.cls c = BoundaryClass.neutral → IrrationallyIndifferent c
  bounded_tower : ∀ c, LG.cls c = BoundaryClass.boundedType →
    ∃ L : LevelTower, LG.levels c = some L ∧ ∃ C : RenormalizationChain c, C.len = ⊤ ∧
      IsLevelTowerOf C L ∧ ∃ P : ℕ, ∀ k, C.rel k ≤ P
  unbounded_tower : ∀ c, LG.cls c = BoundaryClass.unboundedSatellite →
    ∃ L : LevelTower, LG.levels c = some L ∧ ∃ C : RenormalizationChain c, C.len = ⊤ ∧
      HasCombinatoricsOf C L ∧ ∀ P : ℕ, ∃ k, C.kindOf k = LevelKind.satellite ∧ P < C.rel k

namespace FaithfulDictionary

variable {LG : LevelGeometry} (h : FaithfulDictionary LG)

include h

/-- **`bounded_spec` is a consequence of faithfulness**: the class of bounded type means bounded
relative periods because the class is defined by the chain. -/
theorem bounded_spec (c : ℂ) (hc : LG.cls c = BoundaryClass.boundedType) :
    ∃ T : WidthTower, LG.tower c = some T ∧ ∃ P : ℕ, ∀ k, T.rel k ≤ P := by
  obtain ⟨L, hL, C, -, hT, P, hP⟩ := h.bounded_tower c hc
  exact ⟨L.toWidthTower, by rw [LG.tower_eq c, hL]; rfl, P, fun k => (hT.rel_eq k) ▸ hP k⟩

/-- **`unboundedSatellite_spec` is a consequence of faithfulness.** -/
theorem unboundedSatellite_spec (c : ℂ) (hc : LG.cls c = BoundaryClass.unboundedSatellite) :
    ∃ T : WidthTower, LG.tower c = some T ∧ ∀ P : ℕ, ∃ k, P < T.rel k := by
  obtain ⟨L, hL, C, -, hT, hU⟩ := h.unbounded_tower c hc
  refine ⟨L.toWidthTower, by rw [LG.tower_eq c, hL]; rfl, fun P => ?_⟩
  obtain ⟨k, -, hk⟩ := hU P
  exact ⟨k, (hT.1 k) ▸ hk⟩

/-- **Soundness of the bounds.** A degeneration bound `B` for the tower of a parameter of bounded type
in a faithful dictionary is a bound for the widths of a canonical level tower of an infinite chain of `c`:
the dictionary does not invent bounds. -/
theorem hasBound_dyn {c : ℂ} {B : ℝ} (hc : LG.cls c = BoundaryClass.boundedType)
    (hB : LG.toGeometry.HasBound c B) : ∃ T : LevelTower, CanonicalLevelTower c T ∧ ∀ k, T.width k ≤ B := by
  obtain ⟨L, hL, C, hinf, hT, -⟩ := h.bounded_tower c hc
  obtain ⟨-, T, hT', hle⟩ := hB
  have hTL : T = L.toWidthTower := by
    have := hT'.symm.trans (by rw [LG.tower_eq c, hL]; rfl : LG.tower c = some L.toWidthTower)
    exact (Option.some.inj this).symm ▸ rfl
  subst hTL
  exact ⟨L, ⟨C, hinf, hT⟩, hle⟩

end FaithfulDictionary

/-- **A level geometry built from faithful data.** The classes `boundedType` and `unboundedSatellite` are
defined by the chain, and then the specification fields of `Geometry` for them are proved, not assumed.
The virtual specification stays a hypothesis on the virtual towers. -/
def LevelGeometry.ofFaithfulData (cls : ℂ → BoundaryClass) (levels vlevels : ℂ → Option LevelTower)
    (hb : ∀ c, cls c = BoundaryClass.boundedType →
      ∃ L : LevelTower, levels c = some L ∧ ∃ C : RenormalizationChain c, C.len = ⊤ ∧
        IsLevelTowerOf C L ∧ ∃ P : ℕ, ∀ k, C.rel k ≤ P)
    (hu : ∀ c, cls c = BoundaryClass.unboundedSatellite →
      ∃ L : LevelTower, levels c = some L ∧ ∃ C : RenormalizationChain c, C.len = ⊤ ∧
        HasCombinatoricsOf C L ∧ ∀ P : ℕ, ∃ k, C.kindOf k = LevelKind.satellite ∧ P < C.rel k)
    (hv : ∀ c, cls c = BoundaryClass.virtualBounded →
      ∃ L : LevelTower, vlevels c = some L ∧ ∃ P : ℕ, ∀ k, L.rel k ≤ P) : LevelGeometry where
  cls := cls
  tower c := (levels c).map LevelTower.toWidthTower
  vtower c := (vlevels c).map LevelTower.toWidthTower
  bounded_spec c hc := by
    obtain ⟨L, hL, C, -, hT, P, hP⟩ := hb c hc
    exact ⟨L.toWidthTower, by rw [hL]; rfl, P, fun k => (hT.rel_eq k) ▸ hP k⟩
  virtualBounded_spec c hc := by
    obtain ⟨L, hL, P, hP⟩ := hv c hc
    exact ⟨L.toWidthTower, by rw [hL]; rfl, P, hP⟩
  unboundedSatellite_spec c hc := by
    obtain ⟨L, hL, C, -, hT, hU⟩ := hu c hc
    refine ⟨L.toWidthTower, by rw [hL]; rfl, fun P => ?_⟩
    obtain ⟨k, -, hk⟩ := hU P
    exact ⟨k, (hT.1 k) ▸ hk⟩
  levels := levels
  vlevels := vlevels
  tower_eq _ := rfl
  vtower_eq _ := rfl

/-- The dictionary built from faithful data is faithful, once the classes `finite` and `neutral` are
read from the dynamics. -/
theorem LevelGeometry.faithful_ofFaithfulData (cls : ℂ → BoundaryClass)
    (levels vlevels : ℂ → Option LevelTower)
    (hb : ∀ c, cls c = BoundaryClass.boundedType →
      ∃ L : LevelTower, levels c = some L ∧ ∃ C : RenormalizationChain c, C.len = ⊤ ∧
        IsLevelTowerOf C L ∧ ∃ P : ℕ, ∀ k, C.rel k ≤ P)
    (hu : ∀ c, cls c = BoundaryClass.unboundedSatellite →
      ∃ L : LevelTower, levels c = some L ∧ ∃ C : RenormalizationChain c, C.len = ⊤ ∧
        HasCombinatoricsOf C L ∧ ∀ P : ℕ, ∃ k, C.kindOf k = LevelKind.satellite ∧ P < C.rel k)
    (hv : ∀ c, cls c = BoundaryClass.virtualBounded →
      ∃ L : LevelTower, vlevels c = some L ∧ ∃ P : ℕ, ∀ k, L.rel k ≤ P)
    (hfin : ∀ c, cls c = BoundaryClass.finite → ¬ InfinitelyRenormalizable c)
    (hneu : ∀ c, cls c = BoundaryClass.neutral → IrrationallyIndifferent c) :
    FaithfulDictionary (LevelGeometry.ofFaithfulData cls levels vlevels hb hu hv) :=
  ⟨hfin, hneu, hb, hu⟩

/-! ### The towerless dictionary -/

/-- The level form of the towerless dictionary of `Consistency.lean`: class `finite` and no tower at
every parameter. -/
def LevelGeometry.towerless : LevelGeometry where
  toGeometry := Geometry.towerless
  levels _ := none
  vlevels _ := none
  tower_eq _ := rfl
  vtower_eq _ := rfl

/-- **The towerless dictionary is faithful exactly if no parameter is infinitely renormalizable.**
Every parameter has the class `finite` there, so faithfulness asks that no `c` has an infinite chain;
the other classes are never assigned. -/
theorem towerless_faithful_iff :
    FaithfulDictionary LevelGeometry.towerless ↔ ∀ c, ¬ InfinitelyRenormalizable c := by
  constructor
  · intro h c
    exact h.finite_spec c rfl
  · intro h
    refine ⟨fun c _ => h c, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
    · exact absurd (show BoundaryClass.finite = BoundaryClass.neutral from hc) (by decide)
    · exact absurd (show BoundaryClass.finite = BoundaryClass.boundedType from hc) (by decide)
    · exact absurd (show BoundaryClass.finite = BoundaryClass.unboundedSatellite from hc)
        (by decide)

/-- **A single infinitely renormalizable parameter refutes the faithfulness of the towerless
dictionary.** The dynamics supplies such a parameter (the Feigenbaum parameter, by the theory of
Sullivan–McMullen–Lyubich: a theorem of the literature, not formalized), so the consistency result of
`Consistency.lean` says nothing about a faithful dictionary. -/
theorem towerless_not_faithful {c : ℂ} (h : InfinitelyRenormalizable c) :
    ¬ FaithfulDictionary LevelGeometry.towerless :=
  fun hf => towerless_faithful_iff.1 hf c h

/-! ### Dynamical a priori bounds -/

/-- **A priori bounds for the dynamics.** Some infinite chain of `c` has a level tower whose widths are
at most `B`. For a faithful dictionary and a parameter of bounded type this is implied by `HasBound`
(`FaithfulDictionary.hasBound_dyn`). -/
def DynamicalAPrioriBounds (c : ℂ) (B : ℝ) : Prop :=
  ∃ T : LevelTower, CanonicalLevelTower c T ∧ ∀ k, T.width k ≤ B

end

end MLC.Research.WDY
