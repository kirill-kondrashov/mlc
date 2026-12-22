import Mlc.Research.Programme
import Mlc.Research.ConnectedHull
import Mlc.FilledJuliaConnected
import Mlc.MandelbrotCompact
import Mlc.GridCertified
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The virtual-Molecule programme

The source paragraph in `arXiv:2512.24171/main.tex`, §4.5, says:

> Jointly with Kahn and Lyubich, we put forward a strategy to approach
> Problem 4.4 by considering partially invariant virtual Julia sets of
> M^(s). They are connected hulls of the corresponding Cantor small Julia
> sets within J_f and contain the critical orbit only up to an appropriate
> number of first returns. A posteriori, bounds for virtual Julia sets can be
> deduced by assuming a uniform hyperbolicity of the renormalization associated
> with M. The strategy towards Problem 4.4 is to develop such control a
> priori.

This module records the operational consequences of that paragraph. A virtual
Julia set is kept as explicit data: small Julia sets and a finite first-return
window inside the Julia set, whose connected hull in the filled Julia set is
chosen minimal, and partial invariance. A phase-parameter
realization then transports a return budget to the connected parameter nest
already used by the checked MLC kernel. Uniform hyperbolicity is not assumed
as a root input; `dynamicSeparationEstimate` is the a priori object of the
survey's route, and the root consumes only the parameter realization that the
package contains (`Geometry.virtualTransfer_of_hullRoute`).
-/

namespace MLC.Research

open Set Filter Topology Metric MeasureTheory

noncomputable section

/-- First-return depths associated with the levels of a virtual-Molecule
    tower. -/
structure FirstReturnSchedule where
  start : ℕ → ℕ
  stop : ℕ → ℕ
  start_le_stop : ∀ n, start n ≤ stop n
  disjoint_successive :
    ∀ n, stop n < start (n + 1)

/-- The critical-orbit window ending at the prescribed first return. -/
def CriticalOrbitWindow
    (c : ℂ) (returns : FirstReturnSchedule) (n : ℕ) : Set ℂ :=
  MLC.Quadratic.orbit c 0 '' Set.Icc (returns.start n) (returns.stop n)

def FirstReturnSchedule.origin
    (returns : FirstReturnSchedule) (c : ℂ) (n : ℕ) : ℂ :=
  MLC.Quadratic.orbit c 0 (returns.start n)

/-- Partially invariant virtual Julia data for the quadratic polynomial
    `f_c`. The carrier is not assumed: it is chosen as an inclusion-minimal
    continuum hull in `K_c` of the Cantor small Julia set together with
    the finite critical-return window; that it lies inside `J_c` is the
    hypothesis `HullWithinJulia`. -/
structure VirtualJuliaNest (c : ℂ) where
  smallJulia : ℕ → Set ℂ
  returns : FirstReturnSchedule
  parameter_mem : c ∈ MLC.Quadratic.MandelbrotSet
  smallJulia_nonempty : ∀ n, (smallJulia n).Nonempty
  smallJulia_compact : ∀ n, IsCompact (smallJulia n)
  smallJulia_totallyDisconnected :
    ∀ n, TotallyDisconnectedSpace (smallJulia n)
  smallJulia_no_isolated :
    ∀ n x, x ∈ smallJulia n →
      x ∈ closure (smallJulia n \ {x})
  smallJulia_subset_julia :
    ∀ n, smallJulia n ⊆ MLC.Quadratic.J c
  critical_window_subset_julia :
    ∀ n, CriticalOrbitWindow c returns n ⊆ MLC.Quadratic.J c
  invariantPart : ℕ → Set ℂ
  critical_window_subset_invariant :
    ∀ n, CriticalOrbitWindow c returns n ⊆ invariantPart n

def VirtualJuliaNest.generatingSet
    {c : ℂ} (V : VirtualJuliaNest c) (n : ℕ) : Set ℂ :=
  V.smallJulia n ∪ CriticalOrbitWindow c V.returns n

noncomputable def VirtualJuliaNest.carrier
    {c : ℂ} (V : VirtualJuliaNest c) (n : ℕ) : Set ℂ :=
  Classical.choose
    (exists_minimal_connected_hull
      (C := MLC.Quadratic.K c) (A := V.generatingSet n)
      (MLC.Quadratic.filled_julia_set_compact c)
      (MLC.Quadratic.filled_julia_set_connected_proved V.parameter_mem)
      (V.smallJulia_nonempty n |>.mono Set.subset_union_left)
      (Set.union_subset
        ((V.smallJulia_subset_julia n).trans (MLC.Quadratic.julia_subset_filled_julia c))
        ((V.critical_window_subset_julia n).trans
          (MLC.Quadratic.julia_subset_filled_julia c))))

def VirtualJuliaNest.HullWithinJulia
    {c : ℂ} (V : VirtualJuliaNest c) : Prop :=
  ∀ n, V.carrier n ⊆ MLC.Quadratic.J c

def VirtualJuliaNest.PartialInvariance
    {c : ℂ} (V : VirtualJuliaNest c) : Prop :=
  ∀ n, MapsTo ((MLC.Quadratic.fc c)^[V.returns.stop n - V.returns.start n])
    (V.invariantPart n) (V.carrier n)

/-- Dynamical separation control on the virtual hulls. This is the concrete
    a priori budget that must eventually be extracted from the near-degenerate
    argument. -/
def VirtualJuliaNest.SeparationEstimate
    {c : ℂ} (V : VirtualJuliaNest c) (cost : ℕ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ n z, z ∈ closure (V.carrier n) →
    ε ≤ dist z (V.returns.origin c n) →
      (∑ j ∈ Finset.range n, cost j) ≤ C

/-- A phase--parameter realization from connected parameter pieces into
    virtual Julia hulls. -/
structure VirtualPhaseParameter
    (c : ℂ) (V : VirtualJuliaNest c)
    (D : ConnectedNest MLC.Quadratic.MandelbrotSet c) where
  chart : ℕ → ℂ → ℂ
  continuous_chart : ∀ n, Continuous (chart n)
  mapsTo_carrier : ∀ n, MapsTo (chart n) (D.piece n) (V.carrier n)
  chart_center : ∀ n, chart n c = V.returns.origin c n
  parameterDistanceBound : ℝ
  parameterDistanceBound_pos : 0 < parameterDistanceBound
  parameterDistance_le :
    ∀ n z, z ∈ closure (D.piece n) →
      dist z c ≤
        parameterDistanceBound * dist (chart n z) (V.returns.origin c n)

/-- A dynamical separation estimate transfers through a phase--parameter
    realization to the parameter nest. -/
theorem VirtualPhaseParameter.parameterSeparationEstimate
    {c : ℂ} {V : VirtualJuliaNest c}
    {D : ConnectedNest MLC.Quadratic.MandelbrotSet c}
    (P : VirtualPhaseParameter c V D) {cost : ℕ → ℝ}
    (hVirtual : V.SeparationEstimate cost) :
    D.SeparationEstimate cost := by
  intro ε hε
  obtain ⟨C, hC⟩ := hVirtual
    (ε / P.parameterDistanceBound)
    (div_pos hε P.parameterDistanceBound_pos)
  refine ⟨C, ?_⟩
  intro n z hz hDistance
  have hzCarrier :
      P.chart n z ∈ closure (V.carrier n) :=
    (P.mapsTo_carrier n).closure (P.continuous_chart n) hz
  have hDynamicalDistance :
      ε / P.parameterDistanceBound ≤
        dist (P.chart n z) (V.returns.origin c n) := by
    rw [div_le_iff₀ P.parameterDistanceBound_pos]
    rw [mul_comm]
    exact hDistance.trans (P.parameterDistance_le n z hz)
  exact hC n (P.chart n z) hzCarrier hDynamicalDistance

/-- The concrete a priori-control package sought in Dudko's virtual-Molecule
    programme. The checked MLC kernel needs precisely its return budget and
    parameter-side separation estimate. -/
structure VirtualMoleculeAPrioriControl (c : ℂ) where
  virtualJulia : VirtualJuliaNest c
  hullWithinJulia : virtualJulia.HullWithinJulia
  partialInvariance : virtualJulia.PartialInvariance
  budget : ReturnBudget
  parameterNest : ConnectedNest MLC.Quadratic.MandelbrotSet c
  phaseParameter : VirtualPhaseParameter c virtualJulia parameterNest
  linearLossControl : budget.LinearLossControl
  dynamicSeparationEstimate :
    virtualJulia.SeparationEstimate budget.cost

/-- Forget the dynamical data and retain exactly the parameter realization
    consumed by the checked MLC kernel. -/
def VirtualMoleculeAPrioriControl.parameterRealization
    {c : ℂ} (V : VirtualMoleculeAPrioriControl c) :
    ParameterRealization MLC.Quadratic.MandelbrotSet c V.budget where
  nest := V.parameterNest
  separation :=
    V.phaseParameter.parameterSeparationEstimate V.dynamicSeparationEstimate

/-- Add the virtual-Molecule branch to an admissible return system. -/
def CandidateSystem.withVirtualMolecule (A : CandidateSystem) :
    CandidateSystem where
  admissible c b :=
    A.admissible c b ∨
      ∃ V : VirtualMoleculeAPrioriControl c, V.budget = b

/-- Problem 4.3's known realization extends to every virtual-Molecule
    a priori-control witness. -/
theorem CandidateSystem.withVirtualMolecule_realization
    (A : CandidateSystem) (h : A.Realization) :
    A.withVirtualMolecule.Realization := by
  intro c hc b hAdmissible hControl
  rcases hAdmissible with hBase | hVirtual
  · exact h c hc b hBase hControl
  · rcases hVirtual with ⟨V, rfl⟩
    exact ⟨V.parameterRealization⟩

/-- Parameters still outside every proved or virtual-Molecule class. -/
def CandidateSystem.VirtualMoleculeResidual (A : CandidateSystem) : Set ℂ :=
  {c | c ∈ MLC.Quadratic.MandelbrotSet ∧
    c ∉ interior MLC.Quadratic.MandelbrotSet ∧
    ¬ A.Eligible c ∧
    ¬ Nonempty (VirtualMoleculeAPrioriControl c)}

/-- Outer area of the unresolved virtual-Molecule boundary class. -/
noncomputable def CandidateSystem.residualOuterArea
    (A : CandidateSystem) : ENNReal :=
  volume A.VirtualMoleculeResidual

theorem CandidateSystem.residualSubsetClosedBall (A : CandidateSystem) :
    A.VirtualMoleculeResidual ⊆ Metric.closedBall (0 : ℂ) 2 := by
  intro c hc
  exact MLC.Quadratic.mandelbrot_subset_closedBall hc.1

theorem CandidateSystem.residualSubsetClosedBallMinusQuarter
    (A : CandidateSystem) :
    A.VirtualMoleculeResidual ⊆
      Metric.closedBall (0 : ℂ) 2 \ Metric.ball (0 : ℂ) (1 / 4 : ℝ) := by
  intro c hc
  refine ⟨A.residualSubsetClosedBall hc, ?_⟩
  intro hc_ball
  exact hc.2.1
    (MLC.Quadratic.ball_quarter_subset_interior_mandelbrot hc_ball)

theorem CandidateSystem.residualOuterArea_le_four_pi (A : CandidateSystem) :
    A.residualOuterArea ≤
      ENNReal.ofReal (2 : ℝ) ^ 2 * (NNReal.pi : ENNReal) := by
  have hmono :
      volume A.VirtualMoleculeResidual ≤
        volume (Metric.closedBall (0 : ℂ) 2) :=
    MeasureTheory.measure_mono (A.residualSubsetClosedBall)
  rw [Complex.volume_closedBall] at hmono
  simpa [CandidateSystem.residualOuterArea, ENNReal.ofReal_mul,
    ENNReal.ofReal_pow] using hmono

theorem CandidateSystem.residualOuterArea_le_sixty_three_pi_over_sixteen
    (A : CandidateSystem) :
    A.residualOuterArea ≤
      (ENNReal.ofReal (2 : ℝ) ^ 2 - ENNReal.ofReal (1 / 4 : ℝ) ^ 2) *
        (NNReal.pi : ENNReal) := by
  have hball :
      Metric.ball (0 : ℂ) (1 / 4 : ℝ) ⊆
        Metric.closedBall (0 : ℂ) 2 :=
    ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num))
  have hmono :
      volume A.VirtualMoleculeResidual ≤
        volume (Metric.closedBall (0 : ℂ) 2 \
          Metric.ball (0 : ℂ) (1 / 4 : ℝ)) :=
    MeasureTheory.measure_mono (A.residualSubsetClosedBallMinusQuarter)
  rw [MeasureTheory.measure_sdiff hball
      Metric.isOpen_ball.measurableSet.nullMeasurableSet
      (by
        rw [Complex.volume_ball]
        apply ENNReal.mul_ne_top
        · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
        · exact ENNReal.coe_ne_top),
    Complex.volume_closedBall, Complex.volume_ball] at hmono
  simpa [CandidateSystem.residualOuterArea,
    ENNReal.sub_mul (fun _ _ => ENNReal.coe_ne_top)] using hmono

theorem CandidateSystem.residualSubsetUnresolved (A : CandidateSystem) :
    A.VirtualMoleculeResidual ⊆ MLC.Certified.Unresolved :=
  fun _ hc => ⟨hc.1, hc.2.1⟩

/-- The checked grid bound: the residual area is at most the certified area of
the non-interior part of the Mandelbrot set. -/
theorem CandidateSystem.residualOuterArea_le_grid (A : CandidateSystem) :
    A.residualOuterArea ≤
      ENNReal.ofReal
        (2 * (MLC.Certified.gridCells : ℝ) / 4 ^ MLC.Certified.gridDepth) :=
  (MeasureTheory.measure_mono A.residualSubsetUnresolved).trans
    MLC.Certified.unresolved_volume_le_grid

structure CandidateSystem.VirtualMoleculeCompletion
    (A : CandidateSystem) : Prop where
  /-- Completion of the virtual-Molecule branch: every boundary parameter is
      already covered by Problem 4.3 or admits a virtual-Julia a priori
      control. -/
  classes :
    ∀ c ∈ MLC.Quadratic.MandelbrotSet,
      c ∈ interior MLC.Quadratic.MandelbrotSet ∨
        A.Eligible c ∨ Nonempty (VirtualMoleculeAPrioriControl c)
  mandelbrot_compact : IsCompact MLC.Quadratic.MandelbrotSet :=
    MLC.Quadratic.isCompact_mandelbrot
  residual_area_bound :
    A.residualOuterArea ≤
      (ENNReal.ofReal (2 : ℝ) ^ 2 - ENNReal.ofReal (1 / 4 : ℝ) ^ 2) *
        (NNReal.pi : ENNReal) :=
    A.residualOuterArea_le_sixty_three_pi_over_sixteen
  coarse_area_bound :
    A.residualOuterArea ≤
      ENNReal.ofReal (2 : ℝ) ^ 2 * (NNReal.pi : ENNReal) :=
    A.residualOuterArea_le_four_pi
  grid_area_bound :
    A.residualOuterArea ≤
      ENNReal.ofReal
        (2 * (MLC.Certified.gridCells : ℝ) / 4 ^ MLC.Certified.gridDepth) :=
    A.residualOuterArea_le_grid

/-- The completion above is exactly global coverage of the extended
    candidate system. -/
theorem CandidateSystem.withVirtualMolecule_coverage_iff_completion
    (A : CandidateSystem) :
    A.withVirtualMolecule.Coverage ↔ A.VirtualMoleculeCompletion := by
  constructor
  · intro hCoverage
    refine
      { classes := ?_
        mandelbrot_compact := MLC.Quadratic.isCompact_mandelbrot
        residual_area_bound :=
          A.residualOuterArea_le_sixty_three_pi_over_sixteen
        coarse_area_bound := A.residualOuterArea_le_four_pi }
    intro c hc
    rcases hCoverage c hc with hInterior | hEligible
    · exact Or.inl hInterior
    rcases hEligible with ⟨b, hAdmissible, hControl⟩
    rcases hAdmissible with hBase | hVirtual
    · exact Or.inr (Or.inl ⟨b, hBase, hControl⟩)
    · rcases hVirtual with ⟨V, -⟩
      exact Or.inr (Or.inr ⟨V⟩)
  · intro hCompletion c hc
    rcases hCompletion.classes c hc with hInterior | hResidual
    · exact Or.inl hInterior
    right
    rcases hResidual with hBase | hVirtual
    · rcases hBase with ⟨b, hAdmissible, hControl⟩
      exact ⟨b, Or.inl hAdmissible, hControl⟩
    · rcases hVirtual with ⟨V⟩
      exact ⟨V.budget, Or.inr ⟨V, rfl⟩, V.linearLossControl⟩

end

end MLC.Research
