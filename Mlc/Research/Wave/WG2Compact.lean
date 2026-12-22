import Mlc.Research.RecordArgument

/-!
# Route D: sectorial bounds as precompactness of the renormalization orbit

The survey (Dudko, arXiv:2512.24171, §3.4) calls the condition `mod(D ∖ orb^{q₁}(S)) ≥ δ` for the
sector prerenormalizations `f_n` of a neutral polynomial the *sectorial bounds* (3.8) and says that
they imply the compactness of the sector renormalization operator `R_sec`; §3.3 says that for a
renormalization orbit with geometric bounds the `ω`-limit set `H_f` of `(f_n)` is compact. The
quantity `W(f_n) = 1 / mod(D ∖ orb^{q₁}(S))` is the degeneration of the level `n`, so the sectorial
bounds are the a priori bounds of the tower of an orbit of an abstract renormalization map `R` with
the abstract width `W`. This module proves the soft part of that implication, with no dynamics:

* `aPrioriBounds_iff_precompact_orbit`: if the sublevel sets of `W` are compact (the compactness of
  the space of maps with `mod ≥ δ`, §3.2) and `W` is upper semicontinuous, then the tower of the
  orbit has a priori bounds if and only if the orbit lies in a compact set.
* `isCompact_omegaOrbit`, `nonempty_omegaOrbit`, `mapsTo_omegaOrbit`: the `ω`-limit set of an orbit
  in a compact set is a nonempty compact set that a continuous `R` maps into itself (the
  renormalization horseshoe of §3.3).

What is not modelled: the space of sector maps, the properness of `W` on it (a normal-family
argument for maps with a modulus bound, whose limits are `σ`-proper maps rather than sector maps),
the pullback argument, and the passage from the compactness of `R_sec` to rigidity.
-/

namespace MLC.Research.WG2

open Set Filter Topology

noncomputable section

section Orbit

variable {X : Type*} (R : X → X) (W : X → ℝ) (hW : ∀ y, 0 < W y)

/-- The degeneration tower of the orbit `x, R x, R² x, …` for the positive width `W`. -/
def orbitTower (x : X) : WidthTower where
  rel := fun _ => 2
  two_le := fun _ => le_rfl
  kind := fun _ => LevelKind.satellite
  width := fun n => W (R^[n] x)
  width_pos := fun _ => hW _

variable {R W hW}

/-- A priori bounds for the tower of the orbit put the orbit in a sublevel set of `W`, which is
compact when `W` is proper. -/
theorem orbit_mem_compact_of_bounds [TopologicalSpace X] (hproper : ∀ B, IsCompact {y | W y ≤ B})
    {x : X} (hb : (orbitTower R W hW x).APrioriBounds) :
    ∃ K, IsCompact K ∧ ∀ n, R^[n] x ∈ K := by
  obtain ⟨B, hB⟩ := hb
  exact ⟨{y | W y ≤ B}, hproper B, fun n => hB n⟩

/-- An orbit in a compact set has a priori bounds when `W` is upper semicontinuous: `W` attains
its maximum on the compact set. -/
theorem aPrioriBounds_of_orbit_mem_compact [TopologicalSpace X] (hW' : UpperSemicontinuous W)
    {x : X} {K : Set X} (hK : IsCompact K) (hx : ∀ n, R^[n] x ∈ K) :
    (orbitTower R W hW x).APrioriBounds := by
  obtain ⟨a, -, ha⟩ := (hW'.upperSemicontinuousOn K).exists_isMaxOn ⟨x, hx 0⟩ hK
  exact ⟨W a, fun n => ha (hx n)⟩

/-- **A priori bounds are the precompactness of the orbit.** With a proper, upper semicontinuous
width, the tower of the orbit of `x` is bounded if and only if the orbit lies in a compact set. -/
theorem aPrioriBounds_iff_precompact_orbit [TopologicalSpace X]
    (hproper : ∀ B, IsCompact {y | W y ≤ B}) (hW' : UpperSemicontinuous W) (x : X) :
    (orbitTower R W hW x).APrioriBounds ↔ ∃ K, IsCompact K ∧ ∀ n, R^[n] x ∈ K :=
  ⟨orbit_mem_compact_of_bounds hproper, fun ⟨_, hK, hx⟩ =>
    aPrioriBounds_of_orbit_mem_compact hW' hK hx⟩

/-- The `ω`-limit set of the orbit of `x`: the cluster points of `(R^[n] x)`. -/
def omegaOrbit [TopologicalSpace X] (R : X → X) (x : X) : Set X :=
  {z | MapClusterPt z atTop fun n => R^[n] x}

/-- The `ω`-limit set of an orbit in a compact set is compact. -/
theorem isCompact_omegaOrbit [TopologicalSpace X] [T2Space X] {x : X} {K : Set X} (hK : IsCompact K)
    (hx : ∀ n, R^[n] x ∈ K) : IsCompact (omegaOrbit R x) := by
  refine hK.of_isClosed_subset isClosed_setOfPred_clusterPt fun z hz => ?_
  exact hK.isClosed.mem_of_mapClusterPt hz (Eventually.of_forall hx)

/-- The `ω`-limit set of an orbit in a compact set is nonempty. -/
theorem nonempty_omegaOrbit [TopologicalSpace X] {x : X} {K : Set X} (hK : IsCompact K)
    (hx : ∀ n, R^[n] x ∈ K) : (omegaOrbit R x).Nonempty := by
  obtain ⟨z, -, hz⟩ := hK.exists_mapClusterPt (f := (atTop : Filter ℕ))
    (u := fun n => R^[n] x) (by
      rw [le_principal_iff, mem_map]
      exact Eventually.of_forall hx)
  exact ⟨z, hz⟩

/-- A continuous map sends the `ω`-limit set of an orbit into itself. -/
theorem mapsTo_omegaOrbit [TopologicalSpace X] (hR : Continuous R) (x : X) :
    MapsTo R (omegaOrbit R x) (omegaOrbit R x) := by
  intro z hz
  have h1 : MapClusterPt (R z) atTop (R ∘ fun n => R^[n] x) :=
    ClusterPt.map hz hR.continuousAt (by rw [Tendsto, map_map])
  have h2 : (R ∘ fun n => R^[n] x) = (fun n => R^[n] x) ∘ Nat.succ := by
    funext n
    simp [Function.iterate_succ_apply']
  rw [h2] at h1
  exact MapClusterPt.of_comp (φ := Nat.succ) (tendsto_add_atTop_nat 1) h1

end Orbit

end

end MLC.Research.WG2
