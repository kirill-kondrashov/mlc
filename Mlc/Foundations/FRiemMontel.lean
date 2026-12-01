import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Montel's theorem

A family of holomorphic functions on an open set `U ⊆ ℂ` that is *locally uniformly bounded*
(uniformly bounded on every compact subset of `U`; Ahlfors, *Complex Analysis*, §5.5.1; Conway,
*Functions of one complex variable*, VII.2.8) is *normal*: every sequence of the family has a
subsequence that converges locally uniformly on `U`, and the limit is holomorphic on `U`.

Proved here:

* `LocallyUniformlyBoundedOn F U`: the standard definition, together with its equivalence with
  the pointwise-neighbourhood version (`locallyUniformlyBoundedOn_iff_nhds`);
* `equicontinuousAt_of_locallyUniformlyBoundedOn`: a locally bounded family of holomorphic functions
  is equicontinuous at every point of `U` (Cauchy estimate plus the mean value inequality);
* `exhaustion U n`: an explicit monotone exhaustion of `U` by compact sets whose interiors cover `U`;
* `montel`: **Montel's theorem**, via Mathlib's Arzelà–Ascoli theorem in the space of functions with
  the topology of uniform convergence on the members of the exhaustion (a metrizable topology).

The limit of a sequence of the family is holomorphic by Mathlib's
`TendstoLocallyUniformlyOn.differentiableOn`.
-/

open Set Filter Topology Metric

namespace MLC.Foundations.Riem

variable {ι : Type*}

/-- A family `F` of functions is *locally uniformly bounded* on `U` if it is uniformly bounded on
every compact subset of `U` (Ahlfors, *Complex Analysis*, Ch. 5, §5.1). -/
def LocallyUniformlyBoundedOn (F : ι → ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∃ M, ∀ i, ∀ z ∈ K, ‖F i z‖ ≤ M

/-- The neighbourhood form of local boundedness (Conway, VII.2.8) is equivalent to the compact form. -/
theorem locallyUniformlyBoundedOn_iff_nhds {F : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) :
    LocallyUniformlyBoundedOn F U ↔
      ∀ z ∈ U, ∃ V ∈ 𝓝 z, ∃ M, ∀ i, ∀ w ∈ V, ‖F i w‖ ≤ M := by
  constructor
  · intro h z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
    obtain ⟨M, hM⟩ := h (closedBall z (ε / 2))
      ((closedBall_subset_ball (by linarith)).trans hball) (isCompact_closedBall z _)
    exact ⟨closedBall z (ε / 2), closedBall_mem_nhds z (by positivity), M, hM⟩
  · intro h K hKU hK
    refine hK.induction_on (p := fun t => ∃ M, ∀ i, ∀ w ∈ t, ‖F i w‖ ≤ M) ⟨0, by simp⟩
      (fun s t hst ⟨M, hM⟩ => ⟨M, fun i w hw => hM i w (hst hw)⟩)
      (fun s t ⟨M, hM⟩ ⟨N, hN⟩ => ⟨max M N, fun i w hw => hw.elim
        (fun hs => (hM i w hs).trans (le_max_left _ _))
        (fun ht => (hN i w ht).trans (le_max_right _ _))⟩) ?_
    intro x hx
    obtain ⟨V, hV, M, hM⟩ := h x (hKU hx)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, M, hM⟩

/-- Non-vacuity: the family of monomials `z ↦ z ^ n` is locally uniformly bounded on the unit
disc. -/
theorem locallyUniformlyBoundedOn_pow :
    LocallyUniformlyBoundedOn (fun n : ℕ => fun z : ℂ => z ^ n) (ball 0 1) := by
  intro K hK _
  refine ⟨1, fun n z hz => ?_⟩
  have : ‖z‖ < 1 := by simpa using hK hz
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) this.le

/-- A locally uniformly bounded family of holomorphic functions is equicontinuous at every point
of the (open) domain. -/
theorem equicontinuousAt_of_locallyUniformlyBoundedOn {F : ι → ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hd : ∀ i, DifferentiableOn ℂ (F i) U) (hb : LocallyUniformlyBoundedOn F U)
    {x : ℂ} (hx : x ∈ U) : EquicontinuousAt F x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  set r := ε / 2 with hr_def
  have hr : 0 < r := by positivity
  have hcl : closedBall x r ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨M, hM⟩ := hb _ hcl (isCompact_closedBall x r)
  set L := (|M| + 1) / (r / 2) with hL_def
  have hL : 0 < L := by positivity
  have hderiv : ∀ i, ∀ y ∈ ball x (r / 2), ‖deriv (F i) y‖ ≤ L := by
    intro i y hy
    have hsub : closedBall y (r / 2) ⊆ closedBall x r := by
      intro w hw
      rw [mem_closedBall] at hw ⊢
      rw [mem_ball] at hy
      linarith [dist_triangle w y x]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      ((hd i).diffContOnCl_ball (hsub.trans hcl)) (fun z hz => ?_)
    have := hM i z (hsub (sphere_subset_closedBall hz))
    linarith [le_abs_self M]
  have hdiff : ∀ i, ∀ y ∈ ball x (r / 2), DifferentiableAt ℂ (F i) y := fun i y hy =>
    (hd i).differentiableAt (hU.mem_nhds (hball (ball_subset_ball (by linarith) hy)))
  rw [Metric.equicontinuousAt_iff]
  intro δ hδ
  refine ⟨min (r / 2) (δ / (2 * L)), by positivity, fun y hy i => ?_⟩
  have hy1 : y ∈ ball x (r / 2) := lt_of_lt_of_le hy (min_le_left _ _)
  have h := (convex_ball x (r / 2)).norm_image_sub_le_of_norm_deriv_le (hdiff i) (hderiv i) hy1
    (mem_ball_self (by positivity))
  have hxy : ‖x - y‖ < δ / (2 * L) := by
    rw [← dist_eq_norm, dist_comm]; exact lt_of_lt_of_le hy (min_le_right _ _)
  rw [dist_eq_norm]
  calc ‖F i x - F i y‖ ≤ L * ‖x - y‖ := h
    _ ≤ L * (δ / (2 * L)) := by gcongr
    _ = δ / 2 := by field_simp
    _ < δ := by linarith

/-- An explicit exhaustion of a set `U ⊆ ℂ` by compact sets: the points of norm at most `n` at
distance at least `1 / (n + 1)` from the complement of `U`. -/
def exhaustion (U : Set ℂ) (n : ℕ) : Set ℂ :=
  {z | ‖z‖ ≤ n ∧ ∀ w ∉ U, ((n : ℝ) + 1)⁻¹ ≤ dist z w}

theorem isCompact_exhaustion (U : Set ℂ) (n : ℕ) : IsCompact (exhaustion U n) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {z : ℂ | ‖z‖ ≤ n} := isClosed_le continuous_norm continuous_const
    have h2 : IsClosed {z : ℂ | ∀ w ∉ U, ((n : ℝ) + 1)⁻¹ ≤ dist z w} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.dist continuous_const)
    exact h1.inter h2
  · refine (isBounded_closedBall (x := (0 : ℂ)) (r := n)).subset fun z hz => ?_
    simpa using hz.1

theorem exhaustion_subset (U : Set ℂ) (n : ℕ) : exhaustion U n ⊆ U := by
  intro z hz
  by_contra h
  have := hz.2 z h
  rw [dist_self] at this
  have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  linarith

theorem exhaustion_mono (U : Set ℂ) : Monotone (exhaustion U) := by
  intro m n hmn z hz
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  refine ⟨hz.1.trans hmn', fun w hw => le_trans ?_ (hz.2 w hw)⟩
  gcongr

theorem exhaustion_mem_nhds {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ n, exhaustion U n ∈ 𝓝 z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨n, hn⟩ := exists_nat_gt (max (‖z‖ + 1) (2 / ε))
  have hn1 : ‖z‖ + 1 < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : 2 / ε < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg z])
  have hinv2 : 2 * ((n : ℝ) + 1)⁻¹ < ε := by
    rw [div_lt_iff₀ hε] at hn2
    rw [← div_eq_mul_inv, div_lt_iff₀ hpos]
    nlinarith
  refine ⟨n, Filter.mem_of_superset (ball_mem_nhds z (inv_pos.mpr hpos)) fun y hy => ?_⟩
  rw [mem_ball] at hy
  refine ⟨?_, fun w hw => ?_⟩
  · have : ‖y‖ ≤ ‖z‖ + dist y z := by
      rw [dist_eq_norm]; linarith [norm_le_insert' y z]
    linarith
  · have hzw : ε ≤ dist z w := by
      by_contra h
      exact hw (hball (by rw [mem_ball, dist_comm]; linarith))
    linarith [dist_triangle z y w, dist_comm y z]

/-- **Montel's theorem.** A locally uniformly bounded sequence of holomorphic functions on an open
set `U ⊆ ℂ` has a subsequence that converges locally uniformly on `U`; the limit is holomorphic. -/
theorem montel {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → ℂ}
    (hd : ∀ n, DifferentiableOn ℂ (f n) U) (hb : LocallyUniformlyBoundedOn f U) :
    ∃ g : ℂ → ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U ∧ DifferentiableOn ℂ g U := by
  set 𝔖 : Set (Set ℂ) := range (exhaustion U) with h𝔖
  haveI : IsCountablyGenerated (uniformity (UniformOnFun ℂ ℂ 𝔖)) :=
    UniformOnFun.isCountablyGenerated_uniformity 𝔖 (t := exhaustion U)
      (fun n => mem_range_self n) (exhaustion_mono U) (by rintro _ ⟨n, rfl⟩; exact ⟨n, le_rfl⟩)
  set s : Set (UniformOnFun ℂ ℂ 𝔖) := range (fun n => UniformOnFun.ofFun 𝔖 (f n)) with hs
  have hcomp : IsCompact (closure s) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := UniformOnFun.toFun 𝔖)
      (X := ℂ) (α := ℂ) (𝔖 := 𝔖) ?_ ?_ ?_ ?_
    · rintro _ ⟨n, rfl⟩; exact isCompact_exhaustion U n
    · exact IsClosedEmbedding.id
    · rintro _ ⟨n, rfl⟩ x hx
      refine EquicontinuousAt.equicontinuousWithinAt ?_ _
      refine equicontinuousAt_of_locallyUniformlyBoundedOn hU ?_ ?_ (exhaustion_subset U n hx)
      · rintro ⟨_, ⟨m, rfl⟩⟩; exact hd m
      · intro K hK hKc
        obtain ⟨M, hM⟩ := hb K hK hKc
        exact ⟨M, by rintro ⟨_, ⟨m, rfl⟩⟩ z hz; exact hM m z hz⟩
    · rintro _ ⟨n, rfl⟩ x hx
      obtain ⟨M, hM⟩ := hb {x} (singleton_subset_iff.2 (exhaustion_subset U n hx))
        isCompact_singleton
      refine ⟨closedBall 0 M, isCompact_closedBall 0 M, ?_⟩
      rintro _ ⟨m, rfl⟩
      simpa using hM m x rfl
  obtain ⟨a, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq
    (x := fun n => UniformOnFun.ofFun 𝔖 (f n)) (fun n => subset_closure (mem_range_self n))
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn] at hlim
  have hloc : TendstoLocallyUniformlyOn (fun n => f (φ n)) (UniformOnFun.toFun 𝔖 a) atTop U := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro z hz
    obtain ⟨n, hn⟩ := exhaustion_mem_nhds hU hz
    exact ⟨exhaustion U n, mem_nhdsWithin_of_mem_nhds hn, hlim _ (mem_range_self n)⟩
  exact ⟨_, φ, hφ, hloc, hloc.differentiableOn (Eventually.of_forall fun n => hd (φ n)) hU⟩

/-- **Montel's theorem**, uniformly bounded version: a sequence of holomorphic functions on an open
set bounded by a common constant has a locally uniformly convergent subsequence. -/
theorem montel_of_bounded {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → ℂ}
    (hd : ∀ n, DifferentiableOn ℂ (f n) U) {M : ℝ} (hM : ∀ n, ∀ z ∈ U, ‖f n z‖ ≤ M) :
    ∃ g : ℂ → ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U ∧ DifferentiableOn ℂ g U :=
  montel hU hd fun _ hK _ => ⟨M, fun n z hz => hM n z (hK hz)⟩

end MLC.Foundations.Riem
