import Mlc.Foundations.FWindJordanCurve
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Path

/-!
# The Jordan curve theorem

`FWindJordanCurve.lean` proves the separation half for a closed curve `Γ : [0,1] → ℂ`, injective on
`[0,1)`. The other half (exactly two components, each with boundary `Γ`) is in Tau Ceti for a subset
homeomorphic to the circle (`TauCeti.IsJordanCurve`). This file carries it over to the closed curves of
the tree:

* `isJordanCurve_range`: the image of such a curve is a Jordan curve in the sense of Tau Ceti;
* `natCard_components_compl_jordan`: its complement has exactly two components;
* `frontier_component_compl_jordan`: the boundary of each component is the whole curve.
-/

open Set Topology

local notation "𝕀" => unitInterval

namespace MLC.Foundations.Wind

variable {Γ : C(𝕀, ℂ)}

/-- The image of a closed curve, injective on `[0,1)`, is homeomorphic to the circle. -/
theorem isJordanCurve_range (hloop : Γ 0 = Γ 1) (hinj : InjOn Γ (Ico 0 1)) :
    TauCeti.IsJordanCurve (range Γ) := by
  refine TauCeti.isJordanCurve_range_of_eq_or_eq_endpoints
    (⟨Γ, rfl, hloop.symm⟩ : Path (Γ 0) (Γ 0)) fun s t hst => ?_
  change Γ s = Γ t at hst
  have hlt : ∀ x : 𝕀, x ≠ 1 → x ∈ Ico (0 : 𝕀) 1 := fun x hx =>
    ⟨unitInterval.nonneg', unitInterval.lt_one_iff_ne_one.2 hx⟩
  have h01 : (0 : 𝕀) ≠ 1 := zero_ne_one
  by_cases hs : s = 1 <;> by_cases ht : t = 1
  · exact Or.inl (hs.trans ht.symm)
  · subst hs
    exact Or.inr (Or.inr ⟨rfl, (hinj (hlt 0 h01) (hlt t ht) (hloop.trans hst)).symm⟩)
  · subst ht
    exact Or.inr (Or.inl ⟨hinj (hlt s hs) (hlt 0 h01) (hst.trans hloop.symm), rfl⟩)
  · exact Or.inl (hinj (hlt s hs) (hlt t ht) hst)

/-- **The Jordan curve theorem**: the complement of a Jordan curve has exactly two components. -/
theorem natCard_components_compl_jordan (hloop : Γ 0 = Γ 1) (hinj : InjOn Γ (Ico 0 1)) :
    Nat.card (ConnectedComponents ↥(range Γ)ᶜ) = 2 :=
  (isJordanCurve_range hloop hinj).natCard_connectedComponents_compl_eq_two

/-- **The Jordan curve theorem, the boundary**: every component of the complement of a Jordan curve
has the whole curve as its boundary. -/
theorem frontier_component_compl_jordan (hloop : Γ 0 = Γ 1) (hinj : InjOn Γ (Ico 0 1)) {x : ℂ}
    (hx : x ∉ range Γ) : frontier (connectedComponentIn (range Γ)ᶜ x) = range Γ :=
  (isJordanCurve_range hloop hinj).frontier_connectedComponentIn hx

end MLC.Foundations.Wind
