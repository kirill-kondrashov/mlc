import Mlc.Research.CaseTree
import Mlc.Research.RecordArgument
import Mlc.Research.VirtualMolecule

/-!
# Problem 4.4, decomposed

> **Interpolation Problem 4.4.** Develop a Virtual Molecule version of the Near-Degenerate
> Regime. (Dudko, arXiv:2512.24171, §4.5.)

For a parameter whose first quadratic-like renormalization is primitive, encoded by a maximal
primitive copy `M₁ ⊂ M`, there is a canonical chain of satellite copies
`M = M^(0) ⊋ M^(1) ⊋ ⋯ ⊋ M^(n+1)`, and `M₁` is close to the main Molecule if and only if
the period of `M^(n+1)` is large. The puzzle levels of §4.2 control the scales between
`M^(n)` and `M₁` and fail between `M` and `M^(n)`, the *virtual Molecule*. It has two subcases:

* **virtual bounded-type satellite**, `n ≫ 1` with bounded relative periods of `M^(s+1)` rel
  `M^(s)` (the class `virtualBounded`);
* **virtual near-neutral**, `n = 0` (the class `virtualNearNeutral`).

The survey's strategy: *partially invariant virtual Julia sets of `M^(s)`*, the connected hulls
of the Cantor small Julia sets inside `J_f`, which contain the critical orbit only up to an
appropriate number of first returns (`VirtualJuliaNest` in `Mlc/Research/VirtualMolecule.lean`).

The decomposition proposed here asks what the logic of the programme needs of that strategy:

* **Lemma VT1** (first subcase): the exponential bound for the virtual levels of bounded
  relative periods, `W_k ≤ A Δ^k`, the virtual analogue of the published form of the
  Teichmüller contraction (`Geometry.TeichmullerContraction`; Dudko–Lyubich, arXiv:2309.02107,
  Proposition 2.7). It is stated for every virtual tower of bounded relative periods, of either
  subcase; a virtual tower of unbounded relative periods needs no contraction;
* **Lemma VD1** (first subcase): the dichotomy (4.6) for the virtual levels of bounded
  relative periods, so that `WidthTower.aPrioriBounds_of_expGrowth` gives a priori bounds for
  the virtual degeneration;
* **Lemmas VG2, VD2** (second subcase): the cap on the jumps of the degeneration at the
  virtual levels of large relative period and the dichotomy with an error at most linear in
  the period for the virtual near-neutral step, which need the pseudo-Siegel regularization
  of Problem 4.3. If the virtual periods are unbounded, `WidthTower.aPrioriBounds_of_unbounded_cap`
  gives the a priori bounds with no contraction; if they are bounded, the linear dichotomy is a
  dichotomy and Lemma VT1 gives them (`WidthTower.aPrioriBounds_of_expGrowth`);
* **Lemma VT** the virtual phase–parameter transfer: a degeneration bound on the virtual levels
  gives a connected nest in `M` around `c` with the separation estimate of the canonical budget,
  that is, a parameter realization of the budget (`Geometry.VirtualTransfer`). It is the virtual
  analogue of Lemma T (`Geometry.Transfer`), and it is all that the root consumes of the virtual
  strategy: the nest, whose pieces then shrink to `c`.

**The survey's route to Lemma VT is checked, and stays outside the lemmas of the programme.** The
virtual
Julia sets give a nest by a chain: a virtual Julia nest `V` with its hulls inside `J_c` and
partial invariance; a connected nest in `M` around `c` with a phase–parameter chart from its
pieces into the hulls; and the dynamical separation estimate of the hulls, which the chart
transports to the parameter pieces (`VirtualPhaseParameter.parameterSeparationEstimate`).
`Geometry.VirtualHullRoute` states that at every boundary parameter of the virtual Molecule some
`V` has this property for every degeneration bound on the virtual levels.
`Geometry.virtualTransfer_of_hullRoute` proves that the route gives Lemma VT, and
`Geometry.virtualControl` that, with Lemmas VT1, VD1, VG2 and VD2, it gives the a priori-control
package of the virtual Molecule (`VirtualMoleculeAPrioriControl`). The programme asks for the
weaker Lemma VT alone: the hull route is one way to prove it, and whether a statement about the
hulls is easier than one about a nest of parameter pieces is not decided here.

**The virtual Julia nest is chosen, not quantified over.** The structure `VirtualJuliaNest` ties
its small Julia sets to nothing but `J_c`, so no statement can hold for *every* nest. An earlier
form of Lemma VT (a field of `ProgrammeInput`) said that for every virtual Julia nest `V` with its
hulls inside `J_c` and partial invariance, a degeneration bound gives a nest, a chart and the
separation estimate of the hulls. That statement, for the canonical budget of any `B > 0`, is false
at every `c ∈ M` such that `interior K_c = ∅` and `K_c` contains a Cantor set
(`not_forall_virtualJuliaNest_separation` in `VirtualShrinking.lean`; at `c = -2` with no further
hypothesis, `not_forall_virtualJuliaNest_separation_neg_two` in `ChebyshevWitness.lean`): the nest
with one constant Cantor set and one-point critical windows has two points in every hull, and for a
cost with divergent partial sums, such as the canonical cost of a degeneration bound, the
separation estimate is the shrinking of the hulls to their origins
(`VirtualJuliaNest.separationEstimate_iff`). (In general the first condition holds when `f_c` has no
attracting or parabolic cycle and no Siegel disk, the second because `J_c` is perfect; both are
classical and not formalized here.) So a field of the earlier form was false for every dictionary
that gives such a parameter a virtual class and a degeneration bound on its virtual levels, and
given the other lemmas of Problem 4.4 every virtual boundary parameter has such a bound
(`Geometry.virtual_hasBound`): the conditional theorem built on it said nothing at the virtual
boundary parameters with `interior K_c = ∅`. A statement about hulls has to say that some nest has
the property, as `VirtualHullRoute` does, and Lemma VT says nothing about hulls.

The survey states only the strategy. The lemmas are the proposed reading, as in
`Mlc/Research/Problem43.lean`. In particular the survey describes the near-neutral subcase by
`n = 0`, one virtual step of large relative period; the dictionary does not say whether the virtual
periods of the class are bounded, so both cases are treated: unbounded virtual periods by the record
argument, which needs no contraction, and bounded ones by Lemma VT1.
-/

namespace MLC.Research

open Set

noncomputable section

namespace Geometry

variable (G : Geometry)

/-- The parameters of the two virtual subcases. -/
def IsVirtual (c : ℂ) : Prop := G.cls c = .virtualBounded ∨ G.cls c = .virtualNearNeutral

/-- **Lemma VT1 (Problem 4.4, virtual levels of bounded relative periods).** The degeneration of
the virtual levels of a virtual tower of bounded relative periods, of either subcase, grows at most
exponentially in the index of the level: the virtual analogue of
`Geometry.TeichmullerContraction`, in the form that the sources prove for the levels of a tower of
bounded type. A virtual tower of unbounded relative periods needs no contraction
(`WidthTower.aPrioriBounds_of_unbounded_cap`). -/
def VirtualTeichmuller : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
    G.IsVirtual c → ∀ T, G.vtower c = some T → (∃ P : ℕ, ∀ k, T.rel k ≤ P) → T.ExpGrowth

/-- **Lemma VD1 (Problem 4.4, virtual bounded type).** The dichotomy (4.6) holds for the
virtual levels. -/
def VirtualDichotomy : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
    G.cls c = .virtualBounded → ∃ T, G.vtower c = some T ∧ T.Dichotomy

/-- **Lemma VG2 (Problem 4.4, virtual near-neutral).** A jump of the degeneration of the
virtual levels by a fixed factor `C₀` at a level of large relative period lands below a fixed
ceiling `B₀`: the virtual version of Lemma G. -/
def VirtualJumpCap : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
    G.cls c = .virtualNearNeutral → ∃ T, G.vtower c = some T ∧
      ∃ (P₀ : ℕ) (C₀ B₀ : ℝ), 0 < C₀ ∧ T.LargePeriodJumpCap P₀ C₀ B₀

/-- **Lemma VD2 (Problem 4.4, virtual near-neutral).** The dichotomy (4.6) holds for the
virtual levels with an additive error at most linear in the period. -/
def VirtualLinearDichotomy : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
    G.cls c = .virtualNearNeutral → ∃ T, G.vtower c = some T ∧ T.LinearDichotomy

/-- **The survey's route to Lemma VT: partially invariant virtual Julia sets (outside the lemmas of
the programme).** At every boundary parameter of the virtual Molecule there is a virtual Julia nest
`V`, with its hulls inside `J_c` and partial invariance (the connected hull of the Cantor small
Julia sets with a finite critical return window lies inside `J_c`, and the first-return window maps
the invariant part into the hull), such that every degeneration bound on the virtual levels gives a
connected nest in `M` around `c`, a phase–parameter chart from its pieces into the hulls, and the
dynamical separation estimate of the canonical budget on the hulls. The nest `V` is chosen, not
quantified over: the statement for every `V` is false (`not_forall_virtualJuliaNest_separation`).
With one-point windows the partial invariance asks only that the invariant part lie in the hull, so
the content of the route is in the shrinking of the hulls and in the chart. -/
def VirtualHullRoute : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet → G.IsVirtual c →
    ∃ V : VirtualJuliaNest c, V.HullWithinJulia ∧ V.PartialInvariance ∧
      ∀ (B : ℝ) (hB : 0 < B), (∃ T, G.vtower c = some T ∧ ∀ k, T.width k ≤ B) →
        ∃ (D : ConnectedNest MLC.Quadratic.MandelbrotSet c) (_ : VirtualPhaseParameter c V D),
          V.SeparationEstimate (ReturnBudget.ofBound B hB).cost

/-- **Lemma VT (Problem 4.4).** The virtual phase–parameter transfer: a degeneration bound on
the virtual levels gives a connected nest in `M` around `c` with the separation estimate of the
canonical budget. It is the virtual analogue of Lemma T (`Geometry.Transfer`), and the parameter
side of the virtual-Molecule strategy, which is all that the root consumes. -/
def VirtualTransfer : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet → G.IsVirtual c →
    ∀ (B : ℝ) (hB : 0 < B), (∃ T, G.vtower c = some T ∧ ∀ k, T.width k ≤ B) →
      Nonempty (ParameterRealization MLC.Quadratic.MandelbrotSet c (ReturnBudget.ofBound B hB))

/-- **The survey's route gives Lemma VT.** The route gives a virtual Julia nest `V`, a nest `D`
and a chart `P` with the separation estimate of the hulls, and the chart transports the estimate
to the pieces of `D` (`VirtualPhaseParameter.parameterSeparationEstimate`). -/
theorem virtualTransfer_of_hullRoute (hR : G.VirtualHullRoute) : G.VirtualTransfer := by
  intro c hc hi hv B hB hbound
  obtain ⟨V, -, -, hroute⟩ := hR c hc hi hv
  obtain ⟨D, P, hsep⟩ := hroute B hB hbound
  exact ⟨⟨D, P.parameterSeparationEstimate hsep⟩⟩

/-- **A virtual degeneration bound and Lemma VT make a parameter eligible.** The canonical
budget of the bound has linear loss, and Lemma VT realizes it. -/
theorem eligible_of_virtualTransfer (h : G.VirtualTransfer) {c : ℂ}
    (hc : c ∈ MLC.Quadratic.MandelbrotSet) (hi : c ∉ interior MLC.Quadratic.MandelbrotSet)
    (hv : G.IsVirtual c) {B : ℝ} (hB : 0 < B)
    (hbound : ∃ T, G.vtower c = some T ∧ ∀ k, T.width k ≤ B) : G.system.Eligible c :=
  G.eligible_of_realization (h c hc hi hv B hB hbound)
    (ReturnBudget.ofBound_linearLossControl B hB)

/-- The lemmas VT1, VD1, VG2 and VD2 give a priori bounds for the virtual degeneration. In the first
subcase VT1 and VD1 give them (`WidthTower.aPrioriBounds_of_expGrowth`). In the second, if the
virtual periods are bounded VT1 and the linear dichotomy VD2 give them in the same way, and if they
are unbounded VG2 and VD2 give them with no contraction
(`WidthTower.aPrioriBounds_of_unbounded_cap`). -/
theorem virtual_hasBound (hT1 : G.VirtualTeichmuller) (hD1 : G.VirtualDichotomy)
    (hG2 : G.VirtualJumpCap) (hD2 : G.VirtualLinearDichotomy) {c : ℂ}
    (hc : c ∈ MLC.Quadratic.MandelbrotSet) (hi : c ∉ interior MLC.Quadratic.MandelbrotSet)
    (hv : G.IsVirtual c) :
    ∃ (B : ℝ), 0 < B ∧ ∃ T, G.vtower c = some T ∧ ∀ k, T.width k ≤ B := by
  rcases hv with h1 | h2
  · obtain ⟨T, hT, P, hP⟩ := G.virtualBounded_spec c h1
    have hExp := hT1 c hc hi (Or.inl h1) T hT ⟨P, hP⟩
    obtain ⟨T2, hT2', hDich⟩ := hD1 c hc hi h1
    have e2 : T2 = T := Option.some.inj (hT2'.symm.trans hT)
    rw [e2] at hDich
    obtain ⟨B, hBd⟩ := T.aPrioriBounds_of_expGrowth hP hDich hExp
    exact ⟨B, lt_of_lt_of_le (T.width_pos 0) (hBd 0), T, hT, hBd⟩
  · obtain ⟨T, hT, P₀, C₀, B₀, -, hL⟩ := hG2 c hc hi h2
    obtain ⟨T2, hT2', hDich⟩ := hD2 c hc hi h2
    have e2 : T2 = T := Option.some.inj (hT2'.symm.trans hT)
    rw [e2] at hDich
    by_cases hb : ∃ P : ℕ, ∀ k, T.rel k ≤ P
    · obtain ⟨P, hP⟩ := hb
      obtain ⟨B, hBd⟩ :=
        T.aPrioriBounds_of_expGrowth hP hDich.toDichotomy (hT1 c hc hi (Or.inr h2) T hT ⟨P, hP⟩)
      exact ⟨B, lt_of_lt_of_le (T.width_pos 0) (hBd 0), T, hT, hBd⟩
    · push_neg at hb
      obtain ⟨B, hBd⟩ :=
        T.aPrioriBounds_of_unbounded_cap hL hDich (T.exists_large_rel_ge hb P₀)
      exact ⟨B, lt_of_lt_of_le (T.width_pos 0) (hBd 0), T, hT, hBd⟩

/-- **Virtual a priori control (the survey's route).** The route and the lemmas VT1, VD1, VG2 and
VD2 of Problem 4.4 give the a priori-control package of the virtual Molecule at every boundary
parameter of the two virtual subcases. The programme does not use this package: it needs Lemma VT
(`virtualTransfer_of_hullRoute`, `eligible_of_virtualTransfer`). -/
theorem virtualControl (hR : G.VirtualHullRoute) (hT1 : G.VirtualTeichmuller)
    (hD1 : G.VirtualDichotomy) (hG2 : G.VirtualJumpCap) (hD2 : G.VirtualLinearDichotomy)
    {c : ℂ} (hc : c ∈ MLC.Quadratic.MandelbrotSet)
    (hi : c ∉ interior MLC.Quadratic.MandelbrotSet) (hv : G.IsVirtual c) :
    Nonempty (VirtualMoleculeAPrioriControl c) := by
  obtain ⟨V, hV1, hV2, hroute⟩ := hR c hc hi hv
  obtain ⟨B, hB, hbound⟩ := G.virtual_hasBound hT1 hD1 hG2 hD2 hc hi hv
  obtain ⟨D, P, hsep⟩ := hroute B hB hbound
  exact ⟨{ virtualJulia := V
           hullWithinJulia := hV1
           partialInvariance := hV2
           budget := ReturnBudget.ofBound B hB
           parameterNest := D
           phaseParameter := P
           linearLossControl := ReturnBudget.ofBound_linearLossControl B hB
           dynamicSeparationEstimate := hsep }⟩

end Geometry

end

end MLC.Research
