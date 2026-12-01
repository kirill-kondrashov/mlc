import Mlc.Research.VirtualShrinking

/-!
# The phase–parameter chart of the hull route is trivial

`VirtualPhaseParameter c V D` (`Mlc/Research/VirtualMolecule.lean`) asks for a continuous chart from
the closures of the pieces of the parameter nest `D` into the virtual hulls of `V`, sending `c` to the
origin of every hull, with `dist z c ≤ Cd · dist (chart z, origin)`.  This module shows that the chart
carries no phase–parameter geometry:

* **`VirtualPhaseParameter.radius_le`**: a chart bounds the radius of every piece by `Cd` times the
  radius of the hull around its origin (necessity: *pieces are not larger than hulls*).
* **`VirtualPhaseParameter.pieces_shrink`**: if the hulls shrink to their origins, the pieces shrink
  to `c`.
* **`VirtualPhaseParameter.ChordArcData.toChart`** and `nonempty_of_chordArcs` (sufficiency): if the `n`-th hull contains a path
  `arc n` from its origin, parametrized by `[0, len n]` with `t ≤ λ · dist (arc n t, origin)` and
  `len n` at least the radius of the closure of the `n`-th piece, then
  `chart n z := arc n (min (dist z c) (len n))` is a chart with `Cd = λ`.

The converse of the sufficiency statement needs the hull to be joined to its origin by such a path,
which is a property of the hull and not of the chart.

So the real content of the route `Geometry.VirtualHullRoute` is the shrinking of the hulls
(`VirtualJuliaNest.separationEstimate_iff`), and the chart only compares the radius of a piece with
the radius of a hull.  Nothing here constructs a path in a virtual hull: hulls are continua, which in
general are not arcwise connected, and a path with the chord estimate `t ≤ λ · dist (arc t, arc 0)` is
a strong form of bounded turning that is not known for the hulls of Julia sets (node
`VT.3.2.3` of the tree).  The chord estimate is removed in `WVTArcChart.lean` (node `VT.3.2.4`): a
path that leaves the origin and reaches a definite fraction of the radius of the piece is enough.
-/

namespace MLC.Research.WVT

open Set Metric Topology

noncomputable section

namespace VirtualPhaseParameter

variable {c : ℂ} {V : VirtualJuliaNest c} {D : ConnectedNest MLC.Quadratic.MandelbrotSet c}

/-- **A chart bounds the radius of every piece by the radius of its hull.** If every point of the
closure of the `n`-th hull is within `r` of its origin, every point of the closure of the `n`-th
piece is within `Cd · r` of `c`. -/
theorem radius_le (P : MLC.Research.VirtualPhaseParameter c V D) {n : ℕ} {r : ℝ}
    (hr : ∀ w ∈ closure (V.carrier n), dist w (V.returns.origin c n) ≤ r) {z : ℂ}
    (hz : z ∈ closure (D.piece n)) : dist z c ≤ P.parameterDistanceBound * r := by
  have hzC : P.chart n z ∈ closure (V.carrier n) :=
    (P.mapsTo_carrier n).closure (P.continuous_chart n) hz
  exact (P.parameterDistance_le n z hz).trans
    (mul_le_mul_of_nonneg_left (hr _ hzC) P.parameterDistanceBound_pos.le)

/-- **If the hulls shrink to their origins, the pieces shrink to `c`.** This is the only way in which
the chart is used: it reduces the shrinking of the parameter nest to the shrinking of the hulls. -/
theorem pieces_shrink (P : MLC.Research.VirtualPhaseParameter c V D)
    (hshrink : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n →
      closure (V.carrier n) ⊆ ball (V.returns.origin c n) ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → closure (D.piece n) ⊆ ball c ε := by
  intro ε hε
  have hCd := P.parameterDistanceBound_pos
  obtain ⟨N, hN⟩ := hshrink (ε / (2 * P.parameterDistanceBound)) (by positivity)
  refine ⟨N, fun n hn z hz => ?_⟩
  have hr : ∀ w ∈ closure (V.carrier n),
      dist w (V.returns.origin c n) ≤ ε / (2 * P.parameterDistanceBound) :=
    fun w hw => (mem_ball.1 (hN n hn hw)).le
  have h1 := radius_le P hr hz
  rw [mem_ball]
  calc dist z c ≤ P.parameterDistanceBound * (ε / (2 * P.parameterDistanceBound)) := h1
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- **Data of the sufficiency statement: a path in each hull.** For every `n` the hull contains a path
`arc n` on `[0, len n]` that starts at the origin of the hull and satisfies the chord estimate
`t ≤ lam * dist (arc n t) (arc n 0)`, and `len n` is at least the radius of the closure of the `n`-th
piece around `c`. -/
structure ChordArcData (V : VirtualJuliaNest c) (D : ConnectedNest MLC.Quadratic.MandelbrotSet c)
    (lam : ℝ) where
  lam_pos : 0 < lam
  len : ℕ → ℝ
  arc : ℕ → ℝ → ℂ
  len_nonneg : ∀ n, 0 ≤ len n
  continuousOn_arc : ∀ n, ContinuousOn (arc n) (Icc 0 (len n))
  arc_zero : ∀ n, arc n 0 = V.returns.origin c n
  arc_mem : ∀ n t, t ∈ Icc 0 (len n) → arc n t ∈ V.carrier n
  chord : ∀ n t, t ∈ Icc 0 (len n) → t ≤ lam * dist (arc n t) (arc n 0)
  radius_le_len : ∀ n z, z ∈ closure (D.piece n) → dist z c ≤ len n

namespace ChordArcData

variable {lam : ℝ} (A : ChordArcData V D lam)

theorem min_mem (n : ℕ) (z : ℂ) : min (dist z c) (A.len n) ∈ Icc 0 (A.len n) :=
  ⟨le_min dist_nonneg (A.len_nonneg n), min_le_right _ _⟩

/-- **The chart of the paths**: `chart n z = arc n (min (dist z c) (len n))`, with `Cd = lam`. -/
def toChart : MLC.Research.VirtualPhaseParameter c V D where
  chart := fun n z => A.arc n (min (dist z c) (A.len n))
  continuous_chart := fun n => (A.continuousOn_arc n).comp_continuous
    (by fun_prop : Continuous fun z : ℂ => min (dist z c) (A.len n)) (A.min_mem n)
  mapsTo_carrier := fun n z _ => A.arc_mem n _ (A.min_mem n z)
  chart_center := fun n => by
    simp only [dist_self]
    rw [min_eq_left (A.len_nonneg n)]
    exact A.arc_zero n
  parameterDistanceBound := lam
  parameterDistanceBound_pos := A.lam_pos
  parameterDistance_le := fun n z hz => by
    have hz' : dist z c ≤ A.len n := A.radius_le_len n z hz
    have h1 := A.chord n _ (A.min_mem n z)
    rw [min_eq_left hz', A.arc_zero n] at h1
    show dist z c ≤ lam * dist (A.arc n (min (dist z c) (A.len n))) (V.returns.origin c n)
    rw [min_eq_left hz']
    exact h1

theorem toChart_chart (n : ℕ) (z : ℂ) :
    A.toChart.chart n z = A.arc n (min (dist z c) (A.len n)) := rfl

theorem toChart_bound : A.toChart.parameterDistanceBound = lam := rfl

end ChordArcData

/-- **Sufficiency: a path in each hull gives a chart.** With the data of `ChordArcData`,
`z ↦ arc n (min (dist z c) (len n))` is a chart with `Cd = lam`. -/
theorem nonempty_of_chordArcs {lam : ℝ} (hlam : 0 < lam) (len : ℕ → ℝ) (arc : ℕ → ℝ → ℂ)
    (hlen : ∀ n, 0 ≤ len n) (hcont : ∀ n, ContinuousOn (arc n) (Icc 0 (len n)))
    (h0 : ∀ n, arc n 0 = V.returns.origin c n)
    (hmem : ∀ n t, t ∈ Icc 0 (len n) → arc n t ∈ V.carrier n)
    (hchord : ∀ n t, t ∈ Icc 0 (len n) → t ≤ lam * dist (arc n t) (arc n 0))
    (hrad : ∀ n z, z ∈ closure (D.piece n) → dist z c ≤ len n) :
    Nonempty (MLC.Research.VirtualPhaseParameter c V D) :=
  ⟨(ChordArcData.mk hlam len arc hlen hcont h0 hmem hchord hrad).toChart⟩

end VirtualPhaseParameter

end

end MLC.Research.WVT
