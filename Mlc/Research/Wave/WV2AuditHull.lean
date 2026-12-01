import Mlc.Research.Wave.WV2Shrink
import Mlc.Research.VirtualShrinking

/-!
# Audit of the hull route: the hull, the partial invariance and the chart (V.9)

`Geometry.VirtualHullRoute` asks for a virtual Julia nest `V` with `V.HullWithinJulia`,
`V.PartialInvariance` and, for every bound `B`, a connected nest `D` of parameter pieces with a
chart `VirtualPhaseParameter c V D` and `V.SeparationEstimate`. This module records what the
definitions of `VirtualMolecule.lean` do and do not say.

* **The hull is a choice** (`carrier_isMinimal`, `exists_two_minimal_hulls`). `V.carrier n` is
  `Classical.choose` of an inclusion-minimal compact connected hull of the generating set in the
  filled Julia set. Minimal hulls are not unique: in the unit circle the two closed half circles
  are two distinct minimal hulls of `{1, -1}`. So `V.HullWithinJulia` and the separation estimate
  of `V` speak about a minimal hull that no proof can single out, and a proof of the route has to
  show them for every minimal hull (`hullWithinJulia_of_all_minimal`): the existential statement
  `∃ V, V.HullWithinJulia ∧ …` is, as a Lean statement, a universal statement over the hulls of
  the generating set. A faithful statement would carry the hull as data with the hypothesis that it
  is minimal, or as an arbitrary compact connected carrier.
* **Partial invariance can be bypassed** (`partialInvariance_of_single`). For the schedule with
  one-point windows, `FirstReturnSchedule.single`, the iterate in `PartialInvariance` is the
  identity, and the condition says that the invariant part lies in the hull; the invariant part is
  data, and the window itself is allowed. So `∃ V, … V.PartialInvariance` carries no information
  about first returns. For windows with `stop > start` the condition is stronger than the survey's
  (it pushes the window forward by `stop - start`, outside the window).
* **The chart is free** (`virtualPhaseParameter_of_segments`). `VirtualPhaseParameter` asks for a
  continuous map of the plane that sends the pieces into the hulls, the center to the origin, and
  satisfies `|z - c| ≤ K |chart z - origin|`. It does not ask the chart to be injective,
  conformal, holomorphic in the parameter or of bounded dilatation. If the hull of the level `n`
  contains a straight segment of length `L_n` from its origin and the closure of the `n`-th piece
  lies in the disk of radius `L_n` around `c`, the radial map onto the segment is a chart with
  `K = 1`. So the chart carries no phase–parameter content, and the hull route is Lemma VT plus the
  shrinking of the hulls to their origins.

What is not proved: that no faithful definition exists. The module identifies what the existing
definitions leave out; it proves statements about the Lean definitions.
-/

namespace MLC.Research.WV2

open MLC.Research Set Metric
open scoped ComplexConjugate

noncomputable section

/-! ### The hull is a choice -/

/-- `H` is an inclusion-minimal compact connected hull of `A` in `C`. -/
def IsMinimalHull {X : Type*} [TopologicalSpace X] (C A H : Set X) : Prop :=
  IsCompact H ∧ IsConnected H ∧ A ⊆ H ∧ H ⊆ C ∧
    ∀ L : Set X, IsCompact L → IsConnected L → A ⊆ L → L ⊆ H → L = H

/-- **The carrier of a virtual Julia nest is a minimal hull**, and nothing more is known of it. -/
theorem carrier_isMinimal {c : ℂ} (V : VirtualJuliaNest c) (n : ℕ) :
    IsMinimalHull (MLC.Quadratic.K c) (V.generatingSet n) (V.carrier n) :=
  Classical.choose_spec (exists_minimal_connected_hull
    (C := MLC.Quadratic.K c) (A := V.generatingSet n)
    (MLC.Quadratic.filled_julia_set_compact c)
    (MLC.Quadratic.filled_julia_set_connected_proved V.parameter_mem)
    (V.smallJulia_nonempty n |>.mono Set.subset_union_left)
    (Set.union_subset
      ((V.smallJulia_subset_julia n).trans (MLC.Quadratic.julia_subset_filled_julia c))
      ((V.critical_window_subset_julia n).trans (MLC.Quadratic.julia_subset_filled_julia c))))

/-- **A statement about the hull of a virtual Julia nest follows from the statement for every
minimal hull.** -/
theorem hullWithinJulia_of_all_minimal {c : ℂ} (V : VirtualJuliaNest c)
    (h : ∀ n H, IsMinimalHull (MLC.Quadratic.K c) (V.generatingSet n) H → H ⊆ MLC.Quadratic.J c) :
    V.HullWithinJulia := fun n => h n _ (carrier_isMinimal V n)

/-- If the minimal hull is unique, it is the carrier. -/
theorem carrier_eq_of_unique {c : ℂ} (V : VirtualJuliaNest c) (n : ℕ) {H : Set ℂ}
    (huniq : ∀ H', IsMinimalHull (MLC.Quadratic.K c) (V.generatingSet n) H' → H' = H) :
    V.carrier n = H := huniq _ (carrier_isMinimal V n)

section Circle

/-- The closed upper half circle. -/
def upperArc : Set ℂ := {z | ‖z‖ = 1 ∧ 0 ≤ z.im}

/-- The closed lower half circle. -/
def lowerArc : Set ℂ := conj '' upperArc

lemma isCompact_upperArc : IsCompact upperArc := by
  have hc : IsClosed upperArc :=
    (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => ?_
  simp [mem_closedBall, hz.1]

lemma upperArc_eq_image : upperArc = (fun θ : ℝ => Complex.exp (θ * Complex.I)) '' Icc 0 Real.pi := by
  ext z
  constructor
  · rintro ⟨hz1, hz2⟩
    refine ⟨Complex.arg z, ⟨Complex.arg_nonneg_iff.2 hz2, Complex.arg_le_pi z⟩, ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz1, Complex.ofReal_one, one_mul] at this
  · rintro ⟨θ, ⟨h0, hπ⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_exp_ofReal_mul_I]
    · rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ

lemma isConnected_upperArc : IsConnected upperArc := by
  rw [upperArc_eq_image]
  exact isConnected_Icc Real.pi_pos.le |>.image _
    (by fun_prop : Continuous fun θ : ℝ => Complex.exp (θ * Complex.I)).continuousOn

lemma one_mem_upperArc : (1 : ℂ) ∈ upperArc := by simp [upperArc]

lemma neg_one_mem_upperArc : (-1 : ℂ) ∈ upperArc := by simp [upperArc]

lemma upperArc_subset_sphere : upperArc ⊆ Metric.sphere (0 : ℂ) 1 := fun z hz => by
  simpa using hz.1

lemma re_mem_Icc_of_mem_upperArc {z : ℂ} (hz : z ∈ upperArc) : z.re ∈ Icc (-1 : ℝ) 1 := by
  have h := Complex.abs_re_le_norm z
  rw [hz.1] at h
  exact abs_le.1 h

/-- **The upper half circle is a minimal hull of `{1, -1}`**: a compact connected subset of it that
contains `1` and `-1` has a connected real part that contains `[-1, 1]`, and a point of the upper
half circle is determined by its real part. -/
lemma upperArc_minimal : IsMinimalHull (Metric.sphere (0 : ℂ) 1) {1, -1} upperArc := by
  refine ⟨isCompact_upperArc, isConnected_upperArc, ?_, upperArc_subset_sphere, ?_⟩
  · intro z hz
    rcases hz with rfl | rfl
    · exact one_mem_upperArc
    · exact neg_one_mem_upperArc
  · intro L _ hLc hAL hLU
    refine Set.Subset.antisymm hLU fun z hz => ?_
    have h1 : (1 : ℂ) ∈ L := hAL (by simp)
    have h2 : (-1 : ℂ) ∈ L := hAL (by simp)
    have hconn : IsPreconnected (Complex.re '' L) :=
      hLc.isPreconnected.image _ Complex.continuous_re.continuousOn
    have hIcc : Icc (-1 : ℝ) 1 ⊆ Complex.re '' L :=
      hconn.Icc_subset ⟨(-1 : ℂ), h2, by simp⟩ ⟨(1 : ℂ), h1, by simp⟩
    obtain ⟨w, hw, hwz⟩ := hIcc (re_mem_Icc_of_mem_upperArc hz)
    have hwU := hLU hw
    have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hz.1, Complex.normSq_apply] at this
      nlinarith
    have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := Complex.sq_norm w
      rw [hwU.1, Complex.normSq_apply] at this
      nlinarith
    have him : w.im = z.im := by
      have hsq : w.im ^ 2 = z.im ^ 2 := by rw [hwz] at hw2; linarith
      exact (sq_eq_sq₀ hwU.2 hz.2).1 hsq
    have : w = z := Complex.ext hwz him
    exact this ▸ hw

lemma lowerArc_minimal : IsMinimalHull (Metric.sphere (0 : ℂ) 1) {1, -1} lowerArc := by
  obtain ⟨hc, hconn, hA, hsub, hmin⟩ := upperArc_minimal
  have hconj : Function.Involutive (conj : ℂ → ℂ) := fun z => by simp
  refine ⟨hc.image Complex.continuous_conj, hconn.image _ Complex.continuous_conj.continuousOn,
    ?_, ?_, ?_⟩
  · intro z hz
    rcases hz with rfl | rfl
    · exact ⟨1, one_mem_upperArc, by simp⟩
    · exact ⟨-1, neg_one_mem_upperArc, by simp⟩
  · rintro _ ⟨z, hz, rfl⟩
    simpa using hsub hz
  · intro L hLc hLconn hAL hLU
    have hL' : conj '' L = upperArc := by
      refine hmin _ (hLc.image Complex.continuous_conj)
        (hLconn.image _ Complex.continuous_conj.continuousOn) ?_ ?_
      · intro z hz
        rcases hz with rfl | rfl
        · exact ⟨1, hAL (by simp), by simp⟩
        · exact ⟨-1, hAL (by simp), by simp⟩
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hLU hw
        simpa [hconj u] using hu
    calc L = conj '' (conj '' L) := by
          rw [Set.image_image]; simp
      _ = lowerArc := by rw [hL']; rfl

/-- **Minimal hulls are not unique.** In the unit circle, a compact connected set, the pair
`{1, -1}` has two distinct inclusion-minimal compact connected hulls: the two closed half circles.
So `Classical.choose` in the definition of `VirtualJuliaNest.carrier` selects a hull that no proof
can single out. -/
theorem exists_two_minimal_hulls :
    ∃ (C A H₁ H₂ : Set ℂ), IsCompact C ∧ IsConnected C ∧ IsMinimalHull C A H₁ ∧
      IsMinimalHull C A H₂ ∧ H₁ ≠ H₂ := by
  refine ⟨Metric.sphere (0 : ℂ) 1, {1, -1}, upperArc, lowerArc, isCompact_sphere _ _, ?_,
    upperArc_minimal, lowerArc_minimal, ?_⟩
  · exact isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one
  · intro h
    have hI : (Complex.I : ℂ) ∈ upperArc := by simp [upperArc]
    rw [h] at hI
    obtain ⟨z, hz, hzI⟩ := hI
    have : z = conj Complex.I := by
      rw [← hzI]; simp
    rw [this] at hz
    have h2 := hz.2
    simp at h2
    exact absurd h2 (by norm_num)

end Circle

/-! ### Partial invariance can be bypassed -/

/-- **With one-point windows, partial invariance says that the invariant part lies in the hull.**
The invariant part is data of the virtual Julia nest, constrained only to contain the window; the
window itself, which lies in the generating set and hence in the hull, is allowed. -/
theorem partialInvariance_of_single {c : ℂ} (V : VirtualJuliaNest c)
    (hs : ∀ n, V.returns.stop n = V.returns.start n)
    (hinv : ∀ n, V.invariantPart n ⊆ V.carrier n) : V.PartialInvariance := by
  intro n z hz
  rw [hs n, Nat.sub_self, Function.iterate_zero, id_eq]
  exact hinv n hz

/-- With one-point windows and the invariant part equal to the window, the partial invariance
holds for every virtual Julia nest, whatever its small Julia sets are. -/
theorem partialInvariance_window {c : ℂ} (V : VirtualJuliaNest c)
    (hs : ∀ n, V.returns.stop n = V.returns.start n)
    (hinv : ∀ n, V.invariantPart n = CriticalOrbitWindow c V.returns n) : V.PartialInvariance :=
  partialInvariance_of_single V hs fun n z hz => by
    rw [hinv n] at hz
    exact (V.carrier_spec n).1 (Or.inr hz)

/-! ### The chart is free -/

/-- **The chart of the hull route exists whenever the hulls contain long straight segments.** Let
`D` be a connected nest in `M` around `c`, and suppose that the hull of the level `n` contains the
segment `{origin n + t e_n : 0 ≤ t ≤ L_n}` with `|e_n| = 1`, and that the closure of the `n`-th piece
lies in the closed disk of radius `L_n` around `c`. Then `chart n z = origin n + min (|z - c|, L_n) e_n`
is a `VirtualPhaseParameter` with `K = 1`: it is continuous, sends the piece into the hull, `c` to
the origin, and `|z - c| = |chart n z - origin n|` on the closure of the piece. The chart is not
injective in general, and nothing in its definition is conformal. -/
theorem virtualPhaseParameter_of_segments {c : ℂ} (V : VirtualJuliaNest c)
    (D : ConnectedNest MLC.Quadratic.MandelbrotSet c) (L : ℕ → ℝ) (hL : ∀ n, 0 ≤ L n)
    (e : ℕ → ℂ) (he : ∀ n, ‖e n‖ = 1)
    (hseg : ∀ n, ∀ t ∈ Icc (0 : ℝ) (L n), V.returns.origin c n + (t : ℂ) * e n ∈ V.carrier n)
    (hD : ∀ n, closure (D.piece n) ⊆ closedBall c (L n)) :
    Nonempty (VirtualPhaseParameter c V D) := by
  have hmem : ∀ n z, z ∈ closure (D.piece n) → ‖z - c‖ ≤ L n := fun n z hz => by
    have := hD n hz
    rwa [mem_closedBall, dist_eq_norm] at this
  refine ⟨{ chart := fun n z => V.returns.origin c n + ((min ‖z - c‖ (L n) : ℝ) : ℂ) * e n
            continuous_chart := fun n => by fun_prop
            mapsTo_carrier := fun n z hz => ?_
            chart_center := fun n => ?_
            parameterDistanceBound := 1
            parameterDistanceBound_pos := one_pos
            parameterDistance_le := fun n z hz => ?_ }⟩
  · have hz' := hmem n z (subset_closure hz)
    refine hseg n _ ⟨le_min (norm_nonneg _) (hL n), min_le_right _ _⟩
  · simp [min_eq_left (hL n)]
  · have hz' := hmem n z hz
    simp only [one_mul, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, he n,
      mul_one, Real.norm_eq_abs]
    rw [min_eq_left hz', abs_of_nonneg (norm_nonneg _)]

end

end MLC.Research.WV2
