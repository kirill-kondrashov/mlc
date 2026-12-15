import Mlc.Research.Wave.WALAttractor
import Mlc.Research.Wave.WALScaling
import Mlc.Research.VirtualNest
import Mathlib

/-!
# What Problem 3.1 would give for Problem 4.4: the logic of the a posteriori route

Dudko's survey (§4.5): *a posteriori, bounds for virtual Julia sets can be deduced by assuming a
uniform hyperbolicity of the renormalization associated with `M`; cf. Problem 3.1. The strategy
towards Problem 4.4 is to develop such control a priori.* Route H of the problem trees (Lyubich 1999,
Cheraghi–Shishikura, Dudko–Lyubich) says what such a hyperbolicity provides: a compact horseshoe
that attracts the renormalization orbits (so the widths of the levels are bounded), and an expanding
parameter renormalization (so the parameter pieces around `c` shrink). This module packages these two
consequences as data and proves that they give the conclusion of Problem 4.4 for the virtual levels.

* `AttractorDatum X T`: the renormalization orbit of the width tower `T`, in a metric space `X` of
  maps with a lower semicontinuous modulus `g`, is attracted to a compact set on which `g > 0`, and
  `W_k = 1 / g (z_k)`. `AttractorDatum.aPrioriBounds`: such a datum gives a priori bounds
  (`WALAttractor.lean`).
* `ScalingDatum S c`: a connected nest around `c` and straightening maps `R_k` that expand its closed
  pieces by a factor `lam > 1`, with straightened pieces of bounded diameter.
  `ScalingDatum.exists_divergentNest`: it gives a connected nest in `S` with divergent moduli
  (`WALScaling.lean`).
* `UniformHyperbolicity G`: at every boundary parameter of the virtual Molecule the virtual tower of
  the dictionary `G` carries both data. **`virtualNest_of_uniformHyperbolicity`** and
  **`virtualTransfer_of_uniformHyperbolicity`**: it gives the virtual phase–parameter relation in
  moduli form (`Geometry.VirtualNest`) and Lemma VT (`Geometry.VirtualTransfer`);
  `virtual_hasBound_of_uniformHyperbolicity`: it gives the degeneration bounds of the virtual
  towers, and `eligible_of_uniformHyperbolicity`: every virtual boundary parameter is eligible for the
  system of the towers with a priori bounds. Together these are what the root consumes from the
  virtual strategy.
* **The route is circular as a proof of bounds.** `UniformHyperbolicity` contains `AttractorDatum`,
  which contains the a priori bounds (`AttractorDatum.aPrioriBounds`): any proof of the hypothesis
  proves the bounds of Problem 4.4. The route is useful where the hyperbolicity is established
  independently of bounds (perturbatively, by stability from a computer-assisted base point; or for
  a subfamily), and the module records exactly what it would deliver. The hypothesis is the content
  of Question 3.1 and Conjecture 3.6 of the survey, which are open.
* `scalingDatum_concentric` and `attractorDatum_example` show that both structures are inhabited, so
  the hypotheses are not contradictory: the nest of the concentric disks `B(0, 2⁻ⁿ)` with `R_k z = 2 z`,
  and a bounded sequence of widths attracted to a point.

What is not proved: that the renormalization of the quadratic family is attracted to a compact set or
expanding in any metric, that the quadratic-like modulus is lower semicontinuous on the relevant space
of maps, and that the straightened pieces have bounded diameter. These are the open hyperbolicity
statements, here hypotheses; the data are a model of what hyperbolicity yields, with no assertion that
it holds.
-/

namespace MLC.Research.WAL

open Set Filter Topology Metric

noncomputable section

/-! ### The two consequences of a uniformly hyperbolic renormalization -/

/-- **The attractor datum of a width tower.** The renormalization orbit `z` of the tower `T`, in a
metric space `X` of maps with a lower semicontinuous modulus `g`, is attracted to a nonempty compact
set `K` of genuine maps (`g > 0` on `K`: the renormalization horseshoe), and the widths are the
reciprocal moduli of the orbit, `W_k = 1 / g (z_k)`. -/
structure AttractorDatum (X : Type*) [PseudoMetricSpace X] (T : WidthTower) where
  g : X → ℝ
  g_lsc : LowerSemicontinuous g
  K : Set X
  K_compact : IsCompact K
  K_nonempty : K.Nonempty
  K_pos : ∀ x ∈ K, 0 < g x
  orbit : ℕ → X
  orbit_pos : ∀ n, 0 < g (orbit n)
  attracted : Tendsto (fun n => infDist (orbit n) K) atTop (𝓝 0)
  width_eq : ∀ k, T.width k = 1 / g (orbit k)

/-- **An attractor datum gives a priori bounds** (the a posteriori bounds of the survey). -/
theorem AttractorDatum.aPrioriBounds {X : Type*} [PseudoMetricSpace X] {T : WidthTower}
    (D : AttractorDatum X T) : T.APrioriBounds := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_lower_bound_of_attracted D.g_lsc D.K_compact D.K_nonempty D.K_pos
    D.attracted D.orbit_pos
  refine ⟨1 / δ, fun k => ?_⟩
  rw [D.width_eq k]
  exact one_div_le_one_div_of_le hδ (h k)

/-- **The scaling datum at a parameter.** A connected nest around `c` in `S` whose closed pieces are
expanded by the straightening maps `R_k` with the factor `lam > 1`, the straightened pieces having
bounded diameter: the parameter scaling of a uniformly hyperbolic renormalization. -/
structure ScalingDatum (S : Set ℂ) (c : ℂ) where
  nest : ConnectedNest S c
  R : ℕ → ℂ → ℂ
  lam : ℝ
  one_lt : 1 < lam
  expand : ∀ k, ∀ x ∈ closure (nest.piece (k + 1)), ∀ y ∈ closure (nest.piece (k + 1)),
    lam * dist (chain R k x) (chain R k y) ≤ dist (chain R (k + 1) x) (chain R (k + 1) y)
  bound : ∃ B : ℝ, ∀ n, ∀ x ∈ closure (nest.piece n), ∀ y ∈ closure (nest.piece n),
    dist (chain R n x) (chain R n y) ≤ B

namespace ScalingDatum

variable {S : Set ℂ} {c : ℂ}

/-- A scaling datum shrinks its nest to the point: the kernel is `{c}`. -/
theorem kernel_eq (D : ScalingDatum S c) : D.nest.kernel = {c} := by
  obtain ⟨B, hB⟩ := D.bound
  exact nest_kernel_eq_singleton_of_scaling D.nest D.R D.one_lt D.expand hB

/-- A scaling datum gives local connectivity at `c`. -/
theorem locallyConnectedAt (D : ScalingDatum S c) (hc : c ∈ S) :
    LocallyConnectedAtSet S ⟨c, hc⟩ :=
  D.nest.locallyConnectedAt_of_singleton hc D.kernel_eq

/-- A scaling datum gives a connected nest in `S` around `c` whose moduli add up to infinity. -/
theorem exists_divergentNest (D : ScalingDatum S c) :
    ∃ D' : ConnectedNest S c, D'.DivergentModuli := by
  obtain ⟨B, hB⟩ := D.bound
  exact nest_exists_divergentSubnest_of_scaling D.nest D.R D.one_lt D.expand hB

end ScalingDatum

/-! ### Uniform hyperbolicity for the virtual Molecule -/

/-- **Uniform hyperbolicity of the renormalization at the virtual Molecule** (Question 3.1 of the
survey, in the form that the programme can use): at every boundary parameter of the two virtual
subcases, the virtual tower of the dictionary `G` carries an attractor datum and the parameter
carries a scaling datum in the Mandelbrot set. -/
def UniformHyperbolicity (G : Geometry) : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet → G.IsVirtual c →
    ∃ T, G.vtower c = some T ∧
      (∃ (X : Type) (_ : PseudoMetricSpace X), Nonempty (AttractorDatum X T)) ∧
      Nonempty (ScalingDatum MLC.Quadratic.MandelbrotSet c)

variable {G : Geometry}

/-- **Hyperbolicity gives the degeneration bounds of the virtual towers.** -/
theorem virtual_hasBound_of_uniformHyperbolicity (h : UniformHyperbolicity G) {c : ℂ}
    (hc : c ∈ MLC.Quadratic.MandelbrotSet) (hi : c ∉ interior MLC.Quadratic.MandelbrotSet)
    (hv : G.IsVirtual c) :
    ∃ B : ℝ, 0 < B ∧ ∃ T, G.vtower c = some T ∧ ∀ k, T.width k ≤ B := by
  obtain ⟨T, hT, ⟨X, _, ⟨D⟩⟩, -⟩ := h c hc hi hv
  obtain ⟨B, hB⟩ := D.aPrioriBounds
  exact ⟨B, lt_of_lt_of_le (T.width_pos 0) (hB 0), T, hT, hB⟩

/-- **Hyperbolicity gives the virtual phase–parameter relation in moduli form.** -/
theorem virtualNest_of_uniformHyperbolicity (h : UniformHyperbolicity G) : G.VirtualNest := by
  intro c hc hi hv B _ _
  obtain ⟨T, _, _, ⟨D⟩⟩ := h c hc hi hv
  exact D.exists_divergentNest

/-- **Hyperbolicity gives Lemma VT.** -/
theorem virtualTransfer_of_uniformHyperbolicity (h : UniformHyperbolicity G) :
    G.VirtualTransfer :=
  (G.virtualTransfer_iff_virtualNest).mpr (virtualNest_of_uniformHyperbolicity h)

/-- **Hyperbolicity makes every virtual boundary parameter eligible** for the system of the towers
with a priori bounds: the bounds from the attractor datum, the nest from the scaling datum. -/
theorem eligible_of_uniformHyperbolicity (h : UniformHyperbolicity G) {c : ℂ}
    (hc : c ∈ MLC.Quadratic.MandelbrotSet) (hi : c ∉ interior MLC.Quadratic.MandelbrotSet)
    (hv : G.IsVirtual c) : G.system.Eligible c := by
  obtain ⟨B, hB, T, hT, hbound⟩ := virtual_hasBound_of_uniformHyperbolicity h hc hi hv
  exact G.eligible_of_virtualTransfer (virtualTransfer_of_uniformHyperbolicity h) hc hi hv hB
    ⟨T, hT, hbound⟩

/-! ### The data are not contradictory -/

/-- The straightening `z ↦ 2 z` iterated `k` times is multiplication by `2 ^ k`. -/
theorem chain_double (k : ℕ) (z : ℂ) : chain (fun _ w => 2 * w) k z = 2 ^ k * z := by
  induction k with
  | zero => simp
  | succ k ih => rw [chain_succ, ih, pow_succ]; ring

/-- **A scaling datum exists**: the concentric disks `B(0, 2⁻ⁿ)` with the straightening `z ↦ 2 z`
(a model of parameter scaling by a constant factor, as for a Feigenbaum-type renormalization). -/
theorem scalingDatum_concentric : Nonempty (ScalingDatum Set.univ (0 : ℂ)) := by
  refine ⟨⟨concentricNest, fun _ w => 2 * w, 2, one_lt_two, ?_, ⟨2, ?_⟩⟩⟩
  · intro k x _ y _
    simp only [chain_double, dist_eq_norm, ← mul_sub, norm_mul, norm_pow, pow_succ]
    norm_num
    ring_nf
    exact le_refl _
  · intro n x hx y hy
    have hcl : closure (concentricNest.piece n) = closedBall (0 : ℂ) ((1 / 2 : ℝ) ^ n) := by
      show closure (ball (0 : ℂ) ((1 / 2 : ℝ) ^ n)) = _
      exact closure_ball _ (by positivity)
    rw [hcl] at hx hy
    simp only [chain_double, dist_eq_norm, ← mul_sub, norm_mul, norm_pow]
    have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    have hx' : ‖x‖ ≤ (1 / 2 : ℝ) ^ n := by simpa using hx
    have hy' : ‖y‖ ≤ (1 / 2 : ℝ) ^ n := by simpa using hy
    have h2 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    have h3 : ‖(2 : ℂ)‖ ^ n = 2 ^ n := by simp
    rw [h3]
    calc (2 : ℝ) ^ n * ‖x - y‖ ≤ 2 ^ n * ((1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n) := by
          gcongr
          linarith
      _ = 2 := by nlinarith [h2]

/-- A width tower with the widths `1 + 1/(k+1)²`. -/
def exampleTower : WidthTower :=
  WidthTower.ofModulus (fun _ => 2) (fun _ => le_refl 2) (fun _ => LevelKind.satellite)
    (fun k => 1 / (1 + (1 / ((k : ℝ) + 1)) ^ 2)) fun k => by positivity

/-- **An attractor datum exists**: the orbit `z_k = 1/(k+1)` of the real line is attracted to the
point `0`, where the modulus `g x = 1 / (1 + x²)` is positive and continuous. -/
theorem attractorDatum_example : Nonempty (AttractorDatum ℝ exampleTower) := by
  refine ⟨{ g := fun x => 1 / (1 + x ^ 2)
            g_lsc := ?_
            K := {0}
            K_compact := isCompact_singleton
            K_nonempty := singleton_nonempty 0
            K_pos := ?_
            orbit := fun k => 1 / ((k : ℝ) + 1)
            orbit_pos := fun k => by positivity
            attracted := ?_
            width_eq := fun k => ?_ }⟩
  · refine Continuous.lowerSemicontinuous ?_
    exact continuous_const.div (continuous_const.add (continuous_pow 2)) fun x => by show (1 : ℝ) + x ^ 2 ≠ 0; positivity
  · intro x hx
    rw [mem_singleton_iff] at hx
    subst hx
    norm_num
  · simp only [infDist_singleton, Real.dist_eq, sub_zero]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).abs
  · simp [exampleTower, WidthTower.ofModulus]

end

end MLC.Research.WAL
