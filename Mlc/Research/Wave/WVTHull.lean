import Mlc.Research.VirtualShrinking
import Mlc.Research.NestModulus

/-!
# When the virtual hulls shrink: locally connected carriers and unique hulls

`Geometry.VirtualHullRoute` (`Mlc/Research/Problem44.lean`) asks for a virtual Julia nest `V` whose
hulls lie in `J_c` and satisfy the separation estimate, which for a cost with divergent partial sums
is the shrinking of the hulls to their origins (`VirtualJuliaNest.separationEstimate_iff`).  The hull
`V.carrier n` is `Classical.choose` of an inclusion-minimal compact connected subset of `K_c` that
contains the generating set (the `n`-th small Julia set and the critical window).  This module
analyses that clause.

* **`VirtualJuliaNest.carrier_isMinHull`**: the hull is a minimal hull in the sense of `IsMinHull`.
  Minimal hulls are not unique in general (a circle and the two endpoints of a diameter), so the hull
  is a choice, and a clause about it is a clause about the choice.
* **`subset_of_continuum_of_unique`**: if the minimal hull of `A` in `K` is unique, it lies in every
  compact connected set between `A` and `K`.
* **`exists_delta_connected_of_lc`**: a compact locally connected subset `K` of the plane is
  uniformly locally connected: for every `ε` there is `δ` such that, around every point `x ∈ K`, the
  set `K ∩ B(x, δ)` lies in a connected subset of `K` contained in `B(x, ε)`.
* **`hulls_shrink_of_generating_shrink`**: if `K_c` is locally connected, the minimal hulls of the
  generating sets are unique, and the generating sets shrink to the origins, then the hulls shrink to
  the origins.  With `hulls_shrink_iff_generating_shrink` and
  `separationEstimate_iff_generating_shrink`: under these two hypotheses the dynamical clause of the
  route is equivalent to the shrinking of the small Julia sets and the critical windows themselves.

* **`separationEstimate_of_shrinking`**: shrinking hulls satisfy the separation estimate of every
  cost, so the virtual Julia nest of the route does not depend on the budget `B`.
* **`hulls_shrink_of_divergent_nest`** (dynamical Grötzsch): if the hulls lie in the pieces of a
  nest of open connected sets of the plane whose annuli have moduli with an infinite sum, the hulls
  shrink to their origins; with `separationEstimate_of_divergent_nest` this gives the dynamical clause
  of the route from the conformal geometry of a nest around the hulls (the form that a priori bounds
  of the virtual levels would take), by the Grötzsch–Teichmüller estimate of `NestModulus.lean`.

What this says about node `VT.3.1`.  Where `J_c` is locally connected (and hulls are unique, as in
a dendrite), the clause involves only the small Cantor sets and the windows, so a nest whose small
sets shrink satisfies it whatever the dynamics: the clause is not faithful to virtual
renormalization (point (ii)).  Where `K_c` is not locally connected there is no such reduction, and a
hull of a small set can be large (point (i)).  What is not proved: that `K_c` is locally connected at
any parameter of the virtual Molecule, that the hulls of `K_c` are unique (this holds when `K_c` is a
dendrite, which needs plane topology), and that a nest with shrinking small sets exists.  The
statements are about the topology of `K_c` and use no dynamics.
-/

namespace MLC.Research.WVT

open Set Metric Topology

noncomputable section

/-- **An inclusion-minimal compact connected hull** of `A` in `K`. -/
def IsMinHull (K A H : Set ℂ) : Prop :=
  IsCompact H ∧ IsConnected H ∧ A ⊆ H ∧ H ⊆ K ∧
    ∀ L : Set ℂ, IsCompact L → IsConnected L → A ⊆ L → L ⊆ H → L = H

/-- **The hull of a virtual Julia nest is a minimal hull.** -/
theorem VirtualJuliaNest.carrier_isMinHull {c : ℂ} (V : VirtualJuliaNest c) (n : ℕ) :
    IsMinHull (MLC.Quadratic.K c) (V.generatingSet n) (V.carrier n) :=
  Classical.choose_spec (exists_minimal_connected_hull
      (C := MLC.Quadratic.K c) (A := V.generatingSet n)
      (MLC.Quadratic.filled_julia_set_compact c)
      (MLC.Quadratic.filled_julia_set_connected_proved V.parameter_mem)
      (V.smallJulia_nonempty n |>.mono Set.subset_union_left)
      (Set.union_subset
        ((V.smallJulia_subset_julia n).trans (MLC.Quadratic.julia_subset_filled_julia c))
        ((V.critical_window_subset_julia n).trans
          (MLC.Quadratic.julia_subset_filled_julia c))))

/-- **A unique minimal hull lies in every continuum between the set and the ambient set.** -/
theorem subset_of_continuum_of_unique {K A H C : Set ℂ}
    (huniq : ∀ H', IsMinHull K A H' → H' = H) (hA : A.Nonempty) (hC : IsCompact C)
    (hCc : IsConnected C) (hAC : A ⊆ C) (hCK : C ⊆ K) : H ⊆ C := by
  obtain ⟨H', hH'c, hH'conn, hAH', hH'C, hmin⟩ := exists_minimal_connected_hull hC hCc hA hAC
  have hmin' : IsMinHull K A H' :=
    ⟨hH'c, hH'conn, hAH', hH'C.trans hCK, fun L hL hLc hAL hLH' => hmin L hL hLc hAL hLH'⟩
  rw [← huniq H' hmin']
  exact hH'C

/-- **Compact locally connected sets of the plane are uniformly locally connected.** For every `ε`
there is `δ` such that for every `x ∈ K` the set `K ∩ B(x, δ)` lies in a connected subset of `K`
contained in `B(x, ε)`. -/
theorem exists_delta_connected_of_lc {K : Set ℂ} (hK : IsCompact K) [LocallyConnectedSpace K]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∃ C : Set ℂ, C ⊆ K ∧ IsConnected C ∧ K ∩ ball x δ ⊆ C ∧
      ∀ u ∈ C, dist u x < ε := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hbasis : ∀ y : K, ∃ U : Set K, IsOpen U ∧ y ∈ U ∧ IsConnected U ∧ U ⊆ ball y (ε / 2) := by
    intro y
    obtain ⟨U, ⟨hU1, hU2, hU3⟩, hUsub⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.1
      (ball_mem_nhds y (by positivity : 0 < ε / 2))
    exact ⟨U, hU1, hU2, hU3, hUsub⟩
  choose U hUo hUy hUc hUs using hbasis
  obtain ⟨δ, hδ, hδU⟩ := lebesgue_number_lemma_of_metric (s := (Set.univ : Set K))
    isCompact_univ (c := U) hUo (fun y _ => Set.mem_iUnion.2 ⟨y, hUy y⟩)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := hδU ⟨x, hx⟩ (Set.mem_univ _)
  refine ⟨Subtype.val '' U y, ?_, (hUc y).image _ continuous_subtype_val.continuousOn, ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · rintro z ⟨hzK, hzb⟩
    refine ⟨⟨z, hzK⟩, hy ?_, rfl⟩
    rw [mem_ball] at hzb ⊢
    simpa [Subtype.dist_eq] using hzb
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : dist z y < ε / 2 := hUs y hz
    have h2 : dist (⟨x, hx⟩ : K) y < ε / 2 := hUs y (hy (mem_ball_self hδ))
    have h3 : dist (z : ℂ) x ≤ dist (z : ℂ) (y : ℂ) + dist (y : ℂ) x := dist_triangle _ _ _
    have h4 : dist (y : ℂ) x = dist (⟨x, hx⟩ : K) y := by
      rw [dist_comm, Subtype.dist_eq]
    have h5 : dist (z : ℂ) (y : ℂ) = dist z y := (Subtype.dist_eq z y).symm
    linarith

namespace VirtualJuliaNest

variable {c : ℂ} (V : VirtualJuliaNest c)

/-- The minimal hull of the `n`-th generating set in `K_c` is unique, so the choice of the hull is
immaterial. -/
def UniqueHull (n : ℕ) : Prop :=
  ∀ H, IsMinHull (MLC.Quadratic.K c) (V.generatingSet n) H → H = V.carrier n

/-- The origin of a hull lies in the filled Julia set. -/
theorem origin_mem_K (n : ℕ) : V.returns.origin c n ∈ MLC.Quadratic.K c :=
  orbit_zero_mem_filledJulia V.parameter_mem _

/-- **The hulls shrink if the generating sets do** (locally connected `K_c`, unique minimal hulls). -/
theorem hulls_shrink_of_generating_shrink [LocallyConnectedSpace (MLC.Quadratic.K c)]
    (hU : ∀ n, UniqueHull V n)
    (hgen : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n →
      V.generatingSet n ⊆ ball (V.returns.origin c n) ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n →
      closure (V.carrier n) ⊆ ball (V.returns.origin c n) ε := by
  intro ε hε
  have hKc := MLC.Quadratic.filled_julia_set_compact c
  obtain ⟨δ, hδ, hδC⟩ := exists_delta_connected_of_lc hKc (half_pos hε)
  obtain ⟨N, hN⟩ := hgen δ hδ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨C, hCK, hCc, hCb, hCd⟩ := hδC _ (origin_mem_K V n)
  have hgenK : V.generatingSet n ⊆ MLC.Quadratic.K c :=
    (V.carrier_spec n).1.trans (V.carrier_spec n).2
  have hgenC : V.generatingSet n ⊆ C := fun z hz => hCb ⟨hgenK hz, hN n hn hz⟩
  have hclK : closure C ⊆ MLC.Quadratic.K c := closure_minimal hCK hKc.isClosed
  have hclC : IsCompact (closure C) := hKc.of_isClosed_subset isClosed_closure hclK
  have hne : (V.generatingSet n).Nonempty :=
    (V.smallJulia_nonempty n).mono Set.subset_union_left
  have hsub : V.carrier n ⊆ closure C :=
    subset_of_continuum_of_unique (hU n) hne hclC hCc.closure
      (hgenC.trans subset_closure) hclK
  have hcl : closure (V.carrier n) ⊆ closure C := closure_minimal hsub isClosed_closure
  have hball : closure C ⊆ closedBall (V.returns.origin c n) (ε / 2) :=
    closure_minimal (fun u hu => (hCd u hu).le) isClosed_closedBall
  intro z hz
  exact closedBall_subset_ball (by linarith) (hball (hcl hz))

/-- **Shrinking of the hulls is shrinking of the generating sets** (locally connected `K_c`, unique
minimal hulls): the generating set lies in the hull, and conversely by
`hulls_shrink_of_generating_shrink`. -/
theorem hulls_shrink_iff_generating_shrink [LocallyConnectedSpace (MLC.Quadratic.K c)]
    (hU : ∀ n, UniqueHull V n) :
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → closure (V.carrier n) ⊆ ball (V.returns.origin c n) ε) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → V.generatingSet n ⊆ ball (V.returns.origin c n) ε := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => ((V.carrier_spec n).1.trans subset_closure).trans (hN n hn)⟩
  · exact hulls_shrink_of_generating_shrink V hU

/-- **The separation estimate of the hulls is the shrinking of the small Julia sets and critical
windows** (locally connected `K_c`, unique minimal hulls, a cost with non-negative terms and
divergent partial sums). -/
theorem separationEstimate_iff_generating_shrink [LocallyConnectedSpace (MLC.Quadratic.K c)]
    (hU : ∀ n, UniqueHull V n) {cost : ℕ → ℝ} (hnn : ∀ n, 0 ≤ cost n)
    (hunb : UnboundedBudget cost) :
    V.SeparationEstimate cost ↔
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → V.generatingSet n ⊆ ball (V.returns.origin c n) ε :=
  (V.separationEstimate_iff hnn hunb).trans (hulls_shrink_iff_generating_shrink V hU)

/-- **Shrinking hulls satisfy the separation estimate of every cost.** The nest of the route is
chosen before the budget `B`: the clause does not depend on it. -/
theorem separationEstimate_of_shrinking
    (h : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → closure (V.carrier n) ⊆ ball (V.returns.origin c n) ε)
    (cost : ℕ → ℝ) : V.SeparationEstimate cost := by
  intro ε hε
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

/-- The origin of a hull lies in the hull. -/
theorem origin_mem_carrier (n : ℕ) : V.returns.origin c n ∈ V.carrier n :=
  (V.carrier_spec n).1
    (Or.inr ⟨V.returns.start n, ⟨le_rfl, V.returns.start_le_stop n⟩, rfl⟩)

/-- **The hull lies in the Julia set where the filled Julia set has empty interior.** -/
theorem hullWithinJulia_of_interior_eq_empty (hint : interior (MLC.Quadratic.K c) = ∅) :
    V.HullWithinJulia := fun n => by
  rw [julia_eq_filledJulia_of_interior_eq_empty hint]
  exact (V.carrier_spec n).2

/-- **Dynamical Grötzsch for the hulls.** If the `n`-th hull lies in the `n`-th piece of a nest of
open connected sets of the plane whose annuli have moduli with an infinite sum, the hulls shrink to
their origins. -/
theorem hulls_shrink_of_divergent_nest (D : ConnectedNest Set.univ c) (hD : D.DivergentModuli)
    (hhull : ∀ n, V.carrier n ⊆ D.piece n) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n →
      closure (V.carrier n) ⊆ ball (V.returns.origin c n) ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := hD.shrinking (half_pos hε)
  refine ⟨N, fun n hn z hz => ?_⟩
  have hz' : z ∈ closure (D.piece n) := closure_mono (hhull n) hz
  have hzc : dist z c < ε / 2 := mem_ball.1 (hN n hn hz')
  have hoc : dist (V.returns.origin c n) c < ε / 2 :=
    mem_ball.1 (hN n hn (subset_closure (hhull n (origin_mem_carrier V n))))
  rw [mem_ball]
  calc dist z (V.returns.origin c n) ≤ dist z c + dist c (V.returns.origin c n) :=
        dist_triangle _ _ _
    _ < ε := by rw [dist_comm c]; linarith

/-- **The separation estimate of the hulls from a divergent nest around them.** -/
theorem separationEstimate_of_divergent_nest (D : ConnectedNest Set.univ c)
    (hD : D.DivergentModuli) (hhull : ∀ n, V.carrier n ⊆ D.piece n) (cost : ℕ → ℝ) :
    V.SeparationEstimate cost :=
  separationEstimate_of_shrinking V (hulls_shrink_of_divergent_nest V D hD hhull) cost

end VirtualJuliaNest

end

end MLC.Research.WVT
