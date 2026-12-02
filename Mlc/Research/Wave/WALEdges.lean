import Mlc.Research.Wave.WALPeano
import Mlc.Research.Wave.WALAttractor
import Mlc.Research.Wave.WALScaling
import Mlc.Research.Wave.WALTypeSeq
import Mlc.Research.Wave.WALLamination
import Mlc.Research.Wave.WALRoutes
import Mlc.Research.Wave.WALRatio
import Mlc.Research.Wave.WALTransfer
import Mlc.Research.Problem43
import Mathlib

/-!
# Statements and edges of the decomposition below T.3.1, T.3.2, VT.5 and V.8

The nodes of `ext.json` for the leaves T.3.1, T.3.2, VT.5 and V.8 refer to Lean statements. This module
states them as `Prop`-valued definitions and proves the edges (children imply parent) for the nodes
whose children are all proved in Lean:

* `ScopeStatement` (node T.3.1.1): the continuant bounds, the split of unbounded relative periods
  into unbounded heights or depths, and the existence of unbounded periods outside the published
  growth classes (`scopeStatement_of_children`).
* `hasBound_of_cap_and_dichotomy` (node T.3.1.2): the repository's reduction of the a priori bounds
  of a tower of unbounded relative periods to the cap and the linear dichotomy, as an edge.
* `locallyConnectedAt_of_rigid_nest` (node T.3.2.1): a connected nest with kernel `{c}` gives local
  connectivity at `c`.
* `RouteHSkeleton` (node T.3.2.3): an attractor datum gives a priori bounds, and a scaling datum gives
  local connectivity (`routeHSkeleton_of_children`).
* `UniformHyperbolicityStatement` (node VT.5.1): uniform hyperbolicity of the virtual Molecule gives
  Lemma VT and the bounds of the virtual towers (`uniformHyperbolicityStatement_of_children`).
* `LaminationRoute` (node V.8.4.1): the model of a closed lamination is locally connected, and an exact
  model of the Mandelbrot set gives MLC.

Every statement is about arbitrary data (`Geometry`, `ScalingDatum`, `AttractorDatum`, a closed
relation); none asserts the existence of such data for the quadratic family.
-/

namespace MLC.Research.WAL

open Set Filter Topology

noncomputable section

/-! ### Node T.3.1.1: the scope of Problem 4.3 -/

/-- **The continuant bounds**: for continued fractions with positive partial quotients, the
denominator is at least every partial quotient, at least `F_{d+1}`, and at most `(h+1)^d`. -/
def ContinuantBounds : Prop :=
  ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) →
    (∀ x ∈ l, x ≤ cfDen l) ∧ Nat.fib (l.length + 1) ≤ cfDen l ∧
      ∀ H D : ℕ, (∀ x ∈ l, x ≤ H) → l.length ≤ D → cfDen l ≤ (H + 1) ^ D

theorem continuantBounds : ContinuantBounds := fun _ h =>
  ⟨fun _ hx => le_cfDen_of_mem h hx, fib_succ_length_le_cfDen h,
    fun _ _ hH hD => cfDen_le_pow h hH hD⟩

/-- **Unbounded relative periods split**: unbounded periods mean unbounded heights or depths. -/
def UnboundedSplit : Prop :=
  ∀ (T : WidthTower) (a : ℕ → List ℕ), HasCFData T a →
    ((∀ P : ℕ, ∃ k, P < T.rel k) ↔
      ((∀ H : ℕ, ∃ k, ∃ x ∈ a k, H < x) ∨ (∀ D : ℕ, ∃ k, D < (a k).length)))

theorem unboundedSplit : UnboundedSplit := fun _ _ h => unbounded_rel_iff h

/-- **The gap**: there are unbounded relative periods in none of the published growth classes. -/
def GapExample : Prop :=
  ∃ q : ℕ → ℕ, (∀ i, 2 ≤ q i) ∧ (∀ P : ℕ, ∃ i, P < q i) ∧ (∀ N, ¬ QuadraticGrowth N q) ∧
    ¬ LevinRelativeGrowth q ∧ ¬ LevinExpGrowth q

theorem gapExample : GapExample :=
  ⟨fun i => i + 2, unbounded_not_covered⟩

/-- **The scope statement** (node T.3.1.1). -/
def ScopeStatement : Prop := ContinuantBounds ∧ UnboundedSplit ∧ GapExample

/-- **Edge of T.3.1.1**: the three children give the scope statement. -/
theorem scopeStatement_of_children (h1 : ContinuantBounds) (h2 : UnboundedSplit)
    (h3 : GapExample) : ScopeStatement := ⟨h1, h2, h3⟩

theorem scopeStatement : ScopeStatement :=
  scopeStatement_of_children continuantBounds unboundedSplit gapExample

/-! ### Node T.3.1.2: the reduction of the bounds -/

/-- **Edge of T.3.1.2.** The cap (Lemma G) and the linear dichotomy (Lemma D) give the pseudo-Siegel
a priori bounds at the parameters of the class of Problem 4.3, with no contraction: the periods are
unbounded by the specification of the class (`Geometry.hasBound_of_unbounded`, record argument). -/
theorem hasBound_of_cap_and_dichotomy (G : Geometry) (hG : G.UnboundedJumpCap)
    (hD : G.UnboundedDichotomy) {c : ℂ} (hc : c ∈ MLC.Quadratic.MandelbrotSet)
    (hi : c ∉ interior MLC.Quadratic.MandelbrotSet) (hcls : G.cls c = .unboundedSatellite) :
    ∃ B, G.HasBound c B :=
  G.hasBound_of_unbounded hG hD hc hi hcls

/-! ### Node T.3.2.1: rigidity of the nest gives local connectivity -/

/-- **Edge of T.3.2.1.** A connected nest around `c` with kernel `{c}` (the combinatorial class of
`c` is `{c}`) gives local connectivity at `c`. -/
theorem locallyConnectedAt_of_rigid_nest {S : Set ℂ} {c : ℂ} (D : ConnectedNest S c)
    (hc : c ∈ S) (h : D.kernel = {c}) : LocallyConnectedAtSet S ⟨c, hc⟩ :=
  D.locallyConnectedAt_of_singleton hc h

/-! ### Node T.3.2: the identification of the parameter -/

/-- **Edge of T.3.2 (abstraction).** The straightened closed pieces of the nest have bounded diameter
(a priori bounds and the rigidity of the attractor put them in a compact set) and the parameter
renormalization expands them (hyperbolicity): then the parameter is identified, the kernel of the nest
is `{c}`, and `S` is locally connected at `c`. -/
theorem identification_of_parameter {S : Set ℂ} {c : ℂ} (D : ConnectedNest S c) (hc : c ∈ S)
    (R : ℕ → ℂ → ℂ) {lam : ℝ} (hlam : 1 < lam)
    (hexp : ∀ k, ∀ x ∈ closure (D.piece (k + 1)), ∀ y ∈ closure (D.piece (k + 1)),
      lam * dist (chain R k x) (chain R k y) ≤ dist (chain R (k + 1) x) (chain R (k + 1) y))
    {B : ℝ} (hbd : ∀ n, ∀ x ∈ closure (D.piece n), ∀ y ∈ closure (D.piece n),
      dist (chain R n x) (chain R n y) ≤ B) :
    D.kernel = {c} ∧ LocallyConnectedAtSet S ⟨c, hc⟩ :=
  ⟨nest_kernel_eq_singleton_of_scaling D R hlam hexp hbd,
    nest_locallyConnectedAt_of_scaling D hc R hlam hexp hbd⟩

/-! ### Node T.3.2.3: the skeleton of Route H -/

/-- An attractor datum exists for the tower. -/
def HasAttractor (T : WidthTower) : Prop :=
  ∃ (X : Type) (_ : PseudoMetricSpace X), Nonempty (AttractorDatum X T)

/-- A scaling datum exists at `c` in `S`. -/
def HasScaling (S : Set ℂ) (c : ℂ) : Prop := Nonempty (ScalingDatum S c)

/-- A tower with an attractor datum has a priori bounds. -/
def AttractorGivesBounds : Prop := ∀ T : WidthTower, HasAttractor T → T.APrioriBounds

theorem attractorGivesBounds : AttractorGivesBounds := by
  rintro T ⟨X, _, ⟨D⟩⟩
  exact D.aPrioriBounds

/-- A scaling datum gives local connectivity. -/
def ScalingGivesLC : Prop :=
  ∀ (S : Set ℂ) (c : ℂ) (hc : c ∈ S), HasScaling S c → LocallyConnectedAtSet S ⟨c, hc⟩

theorem scalingGivesLC : ScalingGivesLC := by
  rintro S c hc ⟨D⟩
  exact D.locallyConnectedAt hc

/-- A scaling datum gives a connected nest with divergent moduli. -/
def ScalingGivesNest : Prop :=
  ∀ (S : Set ℂ) (c : ℂ), HasScaling S c → ∃ D : ConnectedNest S c, D.DivergentModuli

theorem scalingGivesNest : ScalingGivesNest := by
  rintro S c ⟨D⟩
  exact D.exists_divergentNest

/-- **The skeleton of Route H** (node T.3.2.3): attractor gives bounds, scaling gives local
connectivity. -/
def RouteHSkeleton : Prop := AttractorGivesBounds ∧ ScalingGivesLC

/-- **Edge of T.3.2.3.** -/
theorem routeHSkeleton_of_children (h1 : AttractorGivesBounds) (h2 : ScalingGivesLC) :
    RouteHSkeleton := ⟨h1, h2⟩

theorem routeHSkeleton : RouteHSkeleton :=
  routeHSkeleton_of_children attractorGivesBounds scalingGivesLC

/-! ### Node VT.5.1: what uniform hyperbolicity gives -/

/-- **What uniform hyperbolicity of the virtual Molecule gives**: Lemma VT and the bounds of the
virtual towers. -/
def UniformHyperbolicityStatement (G : Geometry) : Prop :=
  UniformHyperbolicity G →
    G.VirtualTransfer ∧
      ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
        G.IsVirtual c →
          ∃ B : ℝ, 0 < B ∧ ∃ T, G.vtower c = some T ∧ ∀ k, T.width k ≤ B

/-- **Edge of VT.5.1.** The attractor data give the bounds and the scaling data give the nest with
divergent moduli, which is Lemma VT in moduli form (`Geometry.virtualTransfer_iff_virtualNest`). -/
theorem uniformHyperbolicityStatement_of_children (G : Geometry) (h1 : AttractorGivesBounds)
    (h2 : ScalingGivesNest) : UniformHyperbolicityStatement G := by
  intro hUH
  have hbound : ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
      G.IsVirtual c →
        ∃ B : ℝ, 0 < B ∧ ∃ T, G.vtower c = some T ∧ ∀ k, T.width k ≤ B := by
    intro c hc hi hv
    obtain ⟨T, hT, hatt, -⟩ := hUH c hc hi hv
    obtain ⟨B, hB⟩ := h1 T hatt
    exact ⟨B, lt_of_lt_of_le (T.width_pos 0) (hB 0), T, hT, hB⟩
  refine ⟨?_, hbound⟩
  refine (G.virtualTransfer_iff_virtualNest).mpr ?_
  intro c hc hi hv _ _ _
  obtain ⟨T, -, -, hsc⟩ := hUH c hc hi hv
  exact h2 _ _ hsc

theorem uniformHyperbolicityStatement (G : Geometry) : UniformHyperbolicityStatement G :=
  uniformHyperbolicityStatement_of_children G attractorGivesBounds scalingGivesNest

/-! ### Node V.8.4.1: the lamination route -/

/-- **The lamination route**: the model of a closed lamination of a locally connected compact
Hausdorff space is locally connected, and an exact model of the Mandelbrot set gives MLC. -/
def LaminationRoute : Prop :=
  (∀ (Y : Type) [TopologicalSpace Y] [LocallyConnectedSpace Y] (r : Setoid Y),
      LocallyConnectedSpace (Quotient r)) ∧
    (∀ (Y : Type) [TopologicalSpace Y] [LocallyConnectedSpace Y] (r : Setoid Y),
      ModelExact MLC.mandelbrotSet r → LocallyConnectedSpace MLC.mandelbrotSet)

theorem laminationRoute : LaminationRoute :=
  ⟨fun _ _ _ r => locallyConnectedSpace_quotient r, fun _ _ _ _ h => mlc_of_modelExact h⟩

end

end MLC.Research.WAL
