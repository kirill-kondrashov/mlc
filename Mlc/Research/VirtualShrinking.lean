import Mlc.Research.Problem44

/-!
# What the virtual separation estimate says

`VirtualJuliaNest.SeparationEstimate cost` is the dynamical estimate that the survey's route to
Problem 4.4 (`Geometry.VirtualHullRoute`) supplies on the virtual hulls: for every `ε` there is a
bound `C` such that a point of the closure of the `n`-th hull that is `ε`-far from its origin forces
the partial cost sum `∑_{j<n} cost j` below `C`. For a cost with non-negative terms and divergent
partial sums, such as the canonical cost of a degeneration bound, the estimate is equivalent to the
shrinking of the hulls to their origins (`VirtualJuliaNest.separationEstimate_iff`): every
neighbourhood of the origin of the `n`-th hull contains its closure for `n` large. So the dynamical
content of the route is that the virtual hulls have diameters that tend to zero
(`Geometry.virtualTransfer_hulls_shrink`), the analogue of the shrinking of the parameter pieces
for Lemma T (`ConnectedNest.separationEstimate_of_shrinking`).

**The estimate fails for a degenerate nest, so it cannot be asked of every nest.** A virtual Julia
nest records its small Julia sets and its critical windows inside `J_c`, and nothing ties them to
the dynamics; its hulls are minimal connected hulls in `K_c` of these sets, and lying inside `J_c`
is the hypothesis `HullWithinJulia`. The nest with one constant Cantor set `S ⊆ K_c` and one-point
windows (`VirtualJuliaNest.constant`) has `S` in every hull. A hull that contains two fixed points
violates the separation estimate of every cost with divergent partial sums
(`VirtualJuliaNest.not_separationEstimate_of_two_points`). Hence the statement that a degeneration
bound gives the separation estimate for *every* virtual Julia nest with its hulls inside `J_c` and
partial invariance is false at each `c ∈ M` with `interior K_c = ∅` such that `K_c` contains a
Cantor set (`not_forall_virtualJuliaNest_separation`), and at `c = -2` with no further hypothesis
(`not_forall_virtualJuliaNest_separation_neg_two` in `ChebyshevWitness.lean`, where `K = [-2, 2]`).
This was the form of the virtual transfer in an earlier version of the programme; a field of that
form is false for a dictionary that gives such a parameter a virtual class and a degeneration bound
on its virtual levels. Lemma VT now asks for a nest of parameter pieces and says nothing about hulls
(`Problem44.lean`), and the survey's route chooses the virtual Julia nest
(`Geometry.VirtualHullRoute`). In general the theorem has the hypotheses `interior K_c = ∅` and a
Cantor set in `K_c` (compact, totally disconnected, without isolated points); the first holds when
`f_c` has no attracting or parabolic cycle and no Siegel disk, and the second because `J_c` is
perfect, both classical and not formalized here.
-/

namespace MLC.Research

open Set Metric

noncomputable section

namespace VirtualJuliaNest

variable {c : ℂ} (V : VirtualJuliaNest c)

/-- **The separation estimate of the virtual hulls is their shrinking.** For a cost with
non-negative terms and divergent partial sums, the estimate holds exactly when, for every `ε`, the
closure of the `n`-th hull lies in the `ε`-ball around its origin for `n` large. -/
theorem separationEstimate_iff {cost : ℕ → ℝ} (hnn : ∀ n, 0 ≤ cost n)
    (hunb : UnboundedBudget cost) :
    V.SeparationEstimate cost ↔ ∀ ε : ℝ, 0 < ε →
      ∃ N, ∀ n, N ≤ n → closure (V.carrier n) ⊆ ball (V.returns.origin c n) ε := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC⟩ := h ε hε
    obtain ⟨N, hN⟩ := hunb C
    refine ⟨N, fun n hn z hz => ?_⟩
    by_contra hzε
    have hle : ε ≤ dist z (V.returns.origin c n) := not_lt.1 (mem_ball.not.1 hzε)
    have hmono : ∑ j ∈ Finset.range N, cost j ≤ ∑ j ∈ Finset.range n, cost j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun j _ _ => hnn j
    exact absurd (hC n z hz hle) (not_le.2 (lt_of_lt_of_le hN hmono))
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨∑ j ∈ Finset.range N, |cost j|, fun n z hz hzε => ?_⟩
    have hnN : n < N := by
      by_contra hn
      exact absurd (mem_ball.1 (hN n (not_lt.1 hn) hz)) (not_lt.2 hzε)
    calc ∑ j ∈ Finset.range n, cost j ≤ ∑ j ∈ Finset.range n, |cost j| :=
          Finset.sum_le_sum fun j _ => le_abs_self _
      _ ≤ ∑ j ∈ Finset.range N, |cost j| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnN.le)
            fun j _ _ => abs_nonneg _

end VirtualJuliaNest

/-! ### A degenerate virtual Julia nest -/

/-- The schedule with one-point windows: the window of the level `n` is the critical orbit point
`f_c^n(0)`. -/
def FirstReturnSchedule.single : FirstReturnSchedule where
  start := id
  stop := id
  start_le_stop := fun _ => le_rfl
  disjoint_successive := fun n => Nat.lt_succ_self n

/-- The critical orbit of a parameter of `M` lies in the filled Julia set. -/
theorem orbit_zero_mem_filledJulia {c : ℂ} (hc : c ∈ MLC.Quadratic.MandelbrotSet) (n : ℕ) :
    MLC.Quadratic.orbit c 0 n ∈ MLC.Quadratic.K c := by
  obtain ⟨M, hM⟩ := hc
  refine ⟨M, fun m => ?_⟩
  have h : MLC.Quadratic.orbit c (MLC.Quadratic.orbit c 0 n) m = MLC.Quadratic.orbit c 0 (m + n) := by
    simp only [MLC.Quadratic.orbit]
    rw [Function.iterate_add_apply]
  rw [h]
  exact hM _

/-- If the filled Julia set has no interior, it is the Julia set. -/
theorem julia_eq_filledJulia_of_interior_eq_empty {c : ℂ}
    (hint : interior (MLC.Quadratic.K c) = ∅) :
    MLC.Quadratic.J c = MLC.Quadratic.K c := by
  unfold MLC.Quadratic.J
  rw [(MLC.Quadratic.filled_julia_set_compact c).isClosed.frontier_eq, hint, sdiff_empty]

/-- **The constant virtual Julia nest.** For a parameter `c ∈ M` whose filled Julia set has no
interior and a Cantor set `S ⊆ K_c` (compact, totally disconnected, without isolated points), the
nest whose small Julia sets are all `S` and whose windows are the points of the critical orbit. -/
def VirtualJuliaNest.constant {c : ℂ} (hc : c ∈ MLC.Quadratic.MandelbrotSet)
    (hint : interior (MLC.Quadratic.K c) = ∅) {S : Set ℂ} (hSK : S ⊆ MLC.Quadratic.K c)
    (hne : S.Nonempty) (hcpt : IsCompact S) (htd : TotallyDisconnectedSpace S)
    (hperf : ∀ x ∈ S, x ∈ closure (S \ {x})) : VirtualJuliaNest c where
  smallJulia := fun _ => S
  returns := FirstReturnSchedule.single
  parameter_mem := hc
  smallJulia_nonempty := fun _ => hne
  smallJulia_compact := fun _ => hcpt
  smallJulia_totallyDisconnected := fun _ => htd
  smallJulia_no_isolated := fun _ x hx => hperf x hx
  smallJulia_subset_julia := fun _ => by
    rw [julia_eq_filledJulia_of_interior_eq_empty hint]
    exact hSK
  critical_window_subset_julia := fun _ => by
    rintro _ ⟨m, -, rfl⟩
    rw [julia_eq_filledJulia_of_interior_eq_empty hint]
    exact orbit_zero_mem_filledJulia hc m
  invariantPart := fun n => CriticalOrbitWindow c FirstReturnSchedule.single n
  critical_window_subset_invariant := fun _ => subset_rfl

namespace VirtualJuliaNest

variable {c : ℂ} (V : VirtualJuliaNest c)

/-- The hull of a level contains its generating set and lies in the filled Julia set. -/
theorem carrier_spec (n : ℕ) :
    V.generatingSet n ⊆ V.carrier n ∧ V.carrier n ⊆ MLC.Quadratic.K c :=
  let h := Classical.choose_spec (exists_minimal_connected_hull
      (C := MLC.Quadratic.K c) (A := V.generatingSet n)
      (MLC.Quadratic.filled_julia_set_compact c)
      (MLC.Quadratic.filled_julia_set_connected_proved V.parameter_mem)
      (V.smallJulia_nonempty n |>.mono Set.subset_union_left)
      (Set.union_subset
        ((V.smallJulia_subset_julia n).trans (MLC.Quadratic.julia_subset_filled_julia c))
        ((V.critical_window_subset_julia n).trans (MLC.Quadratic.julia_subset_filled_julia c))))
  ⟨h.2.2.1, h.2.2.2.1⟩

/-- **Two fixed points in every hull violate the separation estimate.** If two distinct points lie
in the hull of every level, the separation estimate fails for every cost with divergent partial
sums: one of the two points is at distance at least half their distance from the origin of the
level, for every level. -/
theorem not_separationEstimate_of_two_points {x y : ℂ} (hxy : x ≠ y)
    (hx : ∀ n, x ∈ V.carrier n) (hy : ∀ n, y ∈ V.carrier n) {cost : ℕ → ℝ}
    (hunb : UnboundedBudget cost) : ¬ V.SeparationEstimate cost := by
  intro h
  have hpos : 0 < dist x y := dist_pos.2 hxy
  obtain ⟨C, hC⟩ := h (dist x y / 2) (by positivity)
  obtain ⟨n, hn⟩ := hunb C
  by_cases hx' : dist x y / 2 ≤ dist x (V.returns.origin c n)
  · exact absurd (hC n x (subset_closure (hx n)) hx') (not_le.2 hn)
  · have hy' : dist x y / 2 ≤ dist y (V.returns.origin c n) := by
      have := dist_triangle_right x y (V.returns.origin c n)
      linarith [not_le.1 hx']
    exact absurd (hC n y (subset_closure (hy n)) hy') (not_le.2 hn)

end VirtualJuliaNest

/-- **The separation estimate cannot be asked of every virtual Julia nest.** Let `c ∈ M` have a
filled Julia set without interior that contains a Cantor set `S` with two distinct points. Then
for every `B > 0` the statement that every virtual Julia nest with its hulls inside `J_c` and
partial invariance has a connected nest in `M` around `c`, a phase–parameter chart into its hulls
and the separation estimate of the canonical budget of `B` is false: the constant nest of `S` is a
counterexample. -/
theorem not_forall_virtualJuliaNest_separation {c : ℂ} (hc : c ∈ MLC.Quadratic.MandelbrotSet)
    (hint : interior (MLC.Quadratic.K c) = ∅) {S : Set ℂ} (hSK : S ⊆ MLC.Quadratic.K c)
    (hcpt : IsCompact S) (htd : TotallyDisconnectedSpace S)
    (hperf : ∀ x ∈ S, x ∈ closure (S \ {x})) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    {B : ℝ} (hB : 0 < B) :
    ¬ ∀ V : VirtualJuliaNest c, V.HullWithinJulia → V.PartialInvariance →
        ∃ (D : ConnectedNest MLC.Quadratic.MandelbrotSet c) (_ : VirtualPhaseParameter c V D),
          V.SeparationEstimate (ReturnBudget.ofBound B hB).cost := by
  intro h
  let V := VirtualJuliaNest.constant hc hint hSK ⟨x, hx⟩ hcpt htd hperf
  have hhull : V.HullWithinJulia := fun n => by
    rw [julia_eq_filledJulia_of_interior_eq_empty hint]
    exact (V.carrier_spec n).2
  have hpart : V.PartialInvariance := fun n z hz => by
    have h0 : V.returns.stop n - V.returns.start n = 0 := Nat.sub_self _
    rw [h0, Function.iterate_zero, id_eq]
    exact (V.carrier_spec n).1 (Or.inr hz)
  obtain ⟨D, P, hsep⟩ := h V hhull hpart
  have hunb := (ReturnBudget.ofBound B hB).unbounded_of_linearLossControl
    (ReturnBudget.ofBound_linearLossControl B hB)
  exact V.not_separationEstimate_of_two_points hxy (fun n => (V.carrier_spec n).1 (Or.inl hx))
    (fun n => (V.carrier_spec n).1 (Or.inl hy)) hunb hsep

namespace Geometry

variable (G : Geometry)

/-- **The survey's route shrinks the virtual hulls.** If the route holds, then for a boundary
parameter of the virtual Molecule with a degeneration bound on the virtual levels, one virtual
Julia nest with its hulls inside `J_c` and partial invariance has, for every `ε > 0`, the closure of
its `n`-th hull inside the `ε`-ball around its origin for `n` large. -/
theorem virtualTransfer_hulls_shrink (hR : G.VirtualHullRoute) {c : ℂ}
    (hc : c ∈ MLC.Quadratic.MandelbrotSet) (hi : c ∉ interior MLC.Quadratic.MandelbrotSet)
    (hv : G.IsVirtual c) {B : ℝ} (hB : 0 < B)
    (hbound : ∃ T, G.vtower c = some T ∧ ∀ k, T.width k ≤ B) :
    ∃ V : VirtualJuliaNest c, V.HullWithinJulia ∧ V.PartialInvariance ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ N, ∀ n, N ≤ n → closure (V.carrier n) ⊆ ball (V.returns.origin c n) ε := by
  obtain ⟨V, h1, h2, hroute⟩ := hR c hc hi hv
  obtain ⟨D, P, hsep⟩ := hroute B hB hbound
  have hnn : ∀ n, 0 ≤ (ReturnBudget.ofBound B hB).cost n := fun n =>
    div_nonneg ((ReturnBudget.ofBound B hB).modulus_nonneg _)
      ((ReturnBudget.ofBound B hB).distortion_pos n).le
  have hunb := (ReturnBudget.ofBound B hB).unbounded_of_linearLossControl
    (ReturnBudget.ofBound_linearLossControl B hB)
  exact ⟨V, h1, h2, fun ε hε => (V.separationEstimate_iff hnn hunb).1 hsep ε hε⟩

end Geometry

end

end MLC.Research
