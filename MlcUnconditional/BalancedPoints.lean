import MlcUnconditional.MarkedLine
import Mlc.Foundations.FQcLoops
import Mlc.Research.AnnulusModulus

/-!
# Widths between closed sets, counted by discs at balanced points

For stage 4 of `docs/plans/bounded_satellites.md`, without hyperbolic geometry (`docs/plans/literature_gaps.md`). No code of Kurik, no result of Jaswal, no quasiconformal maps.

Let `A`, `B` be disjoint closed sets, for example one hole of a plane domain and the union of the others. A point is *balanced* if its distances to `A` and `B` are equal.

* `exists_balanced`: every connected set that comes to `A` and to `B` comes to a balanced point.
* **`width_le_card`**: if at most `N` of the discs `closedBall z (d z / 8)`, `z` balanced, `d z` the distance to `A`, are disjoint, the arcs from `A` to `B` have width at most `4 π N`. The factor is absolute; in the argument of Dudko and Lyubich it must not depend on the level.
* `sum_width_le`: families of arcs in disjoint sets have widths whose sum is at most the width of the union.
* **`le_width_of_circles`**: if two sets are both met by every circle around `z` with the radius between `r` and `R`, the arcs of these circles between them have width at least `log (R / r) / (2 π)`. So long rows of balanced points between two holes give wide families.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

open MLC.Research MLC.Foundations

noncomputable section

/-- The points at equal distance from two sets. -/
def balanced (A B : Set ℂ) : Set ℂ := {z | infDist z A = infDist z B}

lemma isClosed_balanced (A B : Set ℂ) : IsClosed (balanced A B) := isClosed_eq (continuous_infDist_pt A) (continuous_infDist_pt B)

/-- A connected set that comes to `A` and to `B` comes to a balanced point. -/
theorem exists_balanced {A B T : Set ℂ} (hT : IsPreconnected T) (hA : (closure T ∩ A).Nonempty) (hB : (closure T ∩ B).Nonempty) : (closure T ∩ balanced A B).Nonempty := by
  obtain ⟨x, hx, hxA⟩ := hA
  obtain ⟨y, hy, hyB⟩ := hB
  have h1 : ContinuousOn (fun z => infDist z A - infDist z B) (closure T) := ((continuous_infDist_pt A).sub (continuous_infDist_pt B)).continuousOn
  obtain ⟨z, hz, hz0⟩ := hT.closure.intermediate_value hx hy h1 (show (0 : ℝ) ∈ Icc _ _ by
    constructor
    · rw [infDist_zero_of_mem hxA, zero_sub, neg_nonpos]; exact infDist_nonneg
    · rw [infDist_zero_of_mem hyB, sub_zero]; exact infDist_nonneg)
  exact ⟨z, hz, sub_eq_zero.1 hz0⟩

/-- A balanced point of disjoint closed sets is off them. -/
lemma infDist_pos_of_balanced {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hAne : A.Nonempty) (hBne : B.Nonempty) (hAB : Disjoint A B) {z : ℂ} (hz : z ∈ balanced A B) : 0 < infDist z A := by
  refine (hA.notMem_iff_infDist_pos hAne).1 fun h => ?_
  have h1 : infDist z B = 0 := by rw [← (hz : infDist z A = infDist z B), infDist_zero_of_mem h]
  exact disjoint_left.1 hAB h ((hB.mem_iff_infDist_zero hBne).2 h1)

/-- The arcs from `A` to `B` that pass near one balanced point. -/
lemma width_near_le {G A B : Set ℂ} {z : ℂ} (hz : 0 < infDist z A) :
    width {T | T ∈ joining G A B ∧ ∃ w ∈ closure T, dist w z ≤ infDist z A / 2} ≤ ENNReal.ofReal (4 * π) := by
  set d := infDist z A with hd
  have h1 := width_joining_le (G := G) (I := A) (J := closedBall z (d / 2)) (m := z) (r := d / 2) (g := d / 2) (half_pos hz) Subset.rfl fun x hx y hy => by
    have h2 : d ≤ dist z x := infDist_le_dist_of_mem hx
    have h3 := mem_closedBall.1 hy
    linarith [dist_triangle z y x, dist_comm z y, dist_comm x y]
  refine (width_mono fun T hT => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  · obtain ⟨⟨h2, h3, -⟩, w, hw, hwz⟩ := hT
    exact ⟨h2, h3, w, hw, mem_closedBall.2 hwz⟩
  · have : d / 2 ≠ 0 := (half_pos hz).ne'
    field_simp; ring

/-- **The width between two closed sets is at most `4 π` times the number of disjoint discs at balanced points.** -/
theorem width_le_card {G A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hAne : A.Nonempty) (hBne : B.Nonempty) (hAB : Disjoint A B) {N : ℕ}
    (hN : ∀ Z : Finset ℂ, (∀ z ∈ Z, z ∈ balanced A B) → (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → Disjoint (closedBall z (infDist z A / 8)) (closedBall w (infDist w A / 8))) → Z.card ≤ N) :
    width (joining G A B) ≤ ENNReal.ofReal (4 * π) * N := by
  classical
  -- a family with the largest number of discs
  set P : ℕ → Prop := fun m => ∃ Z : Finset ℂ, (∀ z ∈ Z, z ∈ balanced A B) ∧ (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → Disjoint (closedBall z (infDist z A / 8)) (closedBall w (infDist w A / 8))) ∧ Z.card = m with hP
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  have hPN : ∀ m, P m → m ≤ N := fun m ⟨Z, h1, h2, h3⟩ => h3 ▸ hN Z h1 h2
  obtain ⟨Z, hZ1, hZ2, hZ3⟩ : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le N) hP0
  -- every balanced point is near a centre
  have hnet : ∀ w ∈ balanced A B, ∃ z ∈ Z, dist w z ≤ infDist z A / 2 := by
    intro w hw
    by_contra hno
    push Not at hno
    have hwZ : w ∉ Z := fun h => by
      have := hno w h
      rw [dist_self] at this
      linarith [infDist_nonneg (x := w) (s := A)]
    have hdisj : ∀ z ∈ Z, Disjoint (closedBall w (infDist w A / 8)) (closedBall z (infDist z A / 8)) := fun z hz => by
      refine closedBall_disjoint_closedBall ?_
      have h1 := hno z hz
      have h2 : infDist w A ≤ infDist z A + dist w z := infDist_le_infDist_add_dist
      have h3 : 0 ≤ infDist z A := infDist_nonneg
      linarith
    have h3 : P (Z.card + 1) := by
      refine ⟨insert w Z, fun z hz => ?_, fun z hz x hx hzx => ?_, Finset.card_insert_of_notMem hwZ⟩
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hw
        · exact hZ1 z hz
      · rcases Finset.mem_insert.1 hz with hz | hz <;> rcases Finset.mem_insert.1 hx with hx | hx
        · exact absurd (hz.trans hx.symm) hzx
        · rw [hz]; exact hdisj x hx
        · rw [hx]; exact (hdisj z hz).symm
        · exact hZ2 z hz x hx hzx
    have h4 := Nat.le_findGreatest (hPN _ h3) h3
    omega
  -- so the family is a union of `Z.card` families
  have hcov : ∀ T ∈ joining G A B, IsArc T → ∃ S ∈ ⋃ z ∈ Z, {T | T ∈ joining G A B ∧ ∃ w ∈ closure T, dist w z ≤ infDist z A / 2}, IsArc S ∧ S ⊆ T := by
    intro T hT hTa
    obtain ⟨w, hw, hwb⟩ := exists_balanced hTa.connected hT.2.1 hT.2.2
    obtain ⟨z, hz, hwz⟩ := hnet w hwb
    exact ⟨T, mem_iUnion₂.2 ⟨z, hz, hT, w, hw, hwz⟩, hTa, Subset.rfl⟩
  calc width (joining G A B) ≤ ∑ z ∈ Z, width {T | T ∈ joining G A B ∧ ∃ w ∈ closure T, dist w z ≤ infDist z A / 2} := (width_le_of_overflow hcov).trans (width_biUnion_le Z _)
    _ ≤ ∑ _z ∈ Z, ENNReal.ofReal (4 * π) := Finset.sum_le_sum fun z hz => width_near_le (infDist_pos_of_balanced hA hB hAne hBne hAB (hZ1 z hz))
    _ = ENNReal.ofReal (4 * π) * Z.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by gcongr; exact hN Z hZ1 hZ2

/-- **Families in disjoint sets**: the sum of the widths is at most the width of the union. -/
theorem sum_width_le {ι : Type*} (s : Finset ι) {U : ι → Set ℂ} (hU : ∀ i ∈ s, MeasurableSet (U i)) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j)) {𝒮 : ι → Set (Set ℂ)} (h𝒮 : ∀ i ∈ s, ∀ T ∈ 𝒮 i, T ⊆ U i) {𝒯 : Set (Set ℂ)} (h : ∀ i ∈ s, 𝒮 i ⊆ 𝒯) :
    ∑ i ∈ s, width (𝒮 i) ≤ width 𝒯 := by
  by_cases hw : width 𝒯 = ⊤
  · rw [hw]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := exists_metric hw (ENNReal.coe_ne_zero.2 hε.ne')
  refine le_trans ?_ hρ2
  have h1 : ∀ i ∈ s, width (𝒮 i) ≤ ∫⁻ z in U i, ρ z ^ 2 := fun i hi => by
    have hm : Measurable ((U i).indicator ρ) := hρ.indicator (hU i hi)
    refine (width_le_rhoArea hm fun T hT hTa => ?_).trans (le_of_eq ?_)
    · refine (hρ1 T (h i hi hT) hTa).trans (le_of_eq (setLIntegral_congr_fun hTa.measurable fun z hz => ?_))
      rw [indicator_of_mem (h𝒮 i hi T hT hz)]
    · rw [rhoArea, ← lintegral_indicator (hU i hi)]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ U i
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
  calc ∑ i ∈ s, width (𝒮 i) ≤ ∑ i ∈ s, ∫⁻ z in U i, ρ z ^ 2 := Finset.sum_le_sum h1
    _ = ∫⁻ z in ⋃ i ∈ s, U i, ρ z ^ 2 := (lintegral_biUnion_finset (fun i hi j hj hij => hd i hi j hj hij) hU _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- On an interval with one end in a closed set and the other end in another there is a free part between them. -/
lemma exists_free_interval {P Q : Set ℝ} (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : Disjoint P Q) {x y : ℝ} (hxy : x ≤ y) (hx : x ∈ P) (hy : y ∈ Q) : ∃ s t, x ≤ s ∧ s < t ∧ t ≤ y ∧ s ∈ P ∧ t ∈ Q ∧ ∀ u ∈ Ioo s t, u ∉ P ∧ u ∉ Q := by
  -- the first point of `Q`, then the last point of `P` before it
  have h1 : IsCompact (Icc x y ∩ Q) := isCompact_Icc.inter_right hQ
  obtain ⟨t, ⟨ht, htQ⟩, htmin⟩ := h1.exists_isLeast ⟨y, ⟨hxy, le_rfl⟩, hy⟩
  have h2 : IsCompact (Icc x t ∩ P) := isCompact_Icc.inter_right hP
  obtain ⟨s, ⟨hs, hsP⟩, hsmax⟩ := h2.exists_isGreatest ⟨x, ⟨le_rfl, ht.1⟩, hx⟩
  have hst : s < t := lt_of_le_of_ne hs.2 fun e => disjoint_left.1 hPQ hsP (e ▸ htQ)
  refine ⟨s, t, hs.1, hst, ht.2, hsP, htQ, fun u hu => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact absurd (hsmax ⟨⟨hs.1.trans hu.1.le, hu.2.le⟩, h⟩) (not_le.2 hu.1)
  · exact absurd (htmin ⟨⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩, h⟩) (not_le.2 hu.2)

/-- An arc of a circle. -/
lemma isArc_circle {s : ℝ} (hs : 0 < s) (x y : ℝ) : IsArc ((fun θ : ℝ => pol (s, θ)) '' Ioo x y) := by
  have hd : ∀ θ, HasDerivAt (fun θ : ℝ => pol (s, θ)) (deriv (fun θ : ℝ => pol (s, θ)) θ) θ := fun θ => by
    have := Foundations.Qc.hasDerivAt_pol_right s θ
    rwa [this.deriv]
  have hl : LipschitzWith s.toNNReal fun θ : ℝ => pol (s, θ) := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun θ => (hd θ).differentiableAt) fun θ => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, (Foundations.Qc.hasDerivAt_pol_right s θ).deriv, norm_pol hs.le, Real.coe_toNNReal _ hs.le]
  have h1 : IsSigmaCompact (Ioo x y) := by
    have : LocallyCompactSpace (Ioo x y) := isOpen_Ioo.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
  refine ⟨h1.image hl.continuous, isPreconnected_Ioo.image _ hl.continuous.continuousOn, ?_⟩
  have h2 : μH[1] ((fun θ : ℝ => pol (s, θ)) '' Ioo x y) ≠ ⊤ := by
    refine ((hl.hausdorffMeasure_image_le zero_le_one (Ioo x y)).trans_lt ?_).ne
    rw [hausdorffMeasure_real, Real.volume_Ioo]
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ((μH[1] : Measure ℂ).restrict ((fun θ : ℝ => pol (s, θ)) '' Ioo x y)) := isFiniteMeasure_restrict.2 h2
  infer_instance

/-- On a circle that meets two disjoint closed sets there is an arc between them. -/
lemma exists_circle_arc {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) {s : ℝ} (hs : 0 < s) (h1 : (sphere (0 : ℂ) s ∩ A).Nonempty) (h2 : (sphere (0 : ℂ) s ∩ B).Nonempty) :
    ∃ T ⊆ sphere (0 : ℂ) s, IsArc T ∧ T ∈ joining (sphere 0 s \ (A ∪ B)) A B := by
  have hc : Continuous fun θ : ℝ => pol (s, θ) := continuous_pol.comp (by fun_prop)
  have hsph : ∀ θ, pol (s, θ) ∈ sphere (0 : ℂ) s := fun θ => mem_sphere_zero_iff_norm.2 (norm_pol hs.le θ)
  have hpar : ∀ w ∈ sphere (0 : ℂ) s, ∃ θ : ℝ, pol (s, θ) = w := fun w hw => ⟨Complex.arg w, by
    rw [mem_sphere_zero_iff_norm] at hw
    simp only [pol]; rw [← hw]; exact_mod_cast Complex.norm_mul_cos_add_sin_mul_I w⟩
  -- the case in which the point of the first set comes first
  have key : ∀ {A B : Set ℂ}, IsClosed A → IsClosed B → Disjoint A B → ∀ α β : ℝ, α ≤ β → pol (s, α) ∈ A → pol (s, β) ∈ B → ∃ T ⊆ sphere (0 : ℂ) s, IsArc T ∧ T ∈ joining (sphere 0 s \ (A ∪ B)) A B := by
    intro A B hA hB hAB α β hαβ ha hb
    obtain ⟨x, y, -, hxy, -, hx, hy, hfree⟩ := exists_free_interval (hA.preimage hc) (hB.preimage hc) (hAB.preimage _) hαβ ha hb
    have hcl : ∀ θ ∈ Icc x y, pol (s, θ) ∈ closure ((fun θ : ℝ => pol (s, θ)) '' Ioo x y) := fun θ hθ => by
      have : θ ∈ closure (Ioo x y) := by rwa [closure_Ioo hxy.ne]
      exact image_closure_subset_closure_image hc (mem_image_of_mem _ this)
    refine ⟨_, by rintro _ ⟨θ, -, rfl⟩; exact hsph θ, isArc_circle hs x y, ?_, ⟨_, hcl x ⟨le_rfl, hxy.le⟩, hx⟩, ⟨_, hcl y ⟨hxy.le, le_rfl⟩, hy⟩⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨hsph θ, fun h => h.elim (hfree θ hθ).1 (hfree θ hθ).2⟩
  obtain ⟨a, has, ha⟩ := h1
  obtain ⟨b, hbs, hb⟩ := h2
  obtain ⟨α, rfl⟩ := hpar a has
  obtain ⟨β, rfl⟩ := hpar b hbs
  rcases le_total α β with h | h
  · exact key hA hB hAB α β h ha hb
  · obtain ⟨T, t1, t2, t3⟩ := key hB hA hAB.symm β α h hb ha
    exact ⟨T, t1, t2, by rwa [joining_comm, union_comm] at t3⟩

/-- **The arcs of circles between two sets**, around `0`. -/
theorem le_width_of_circles_zero {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) {r R : ℝ} (hr : 0 < r) (hrR : r < R) (h1 : ∀ s ∈ Ioc r R, (sphere (0 : ℂ) s ∩ A).Nonempty) (h2 : ∀ s ∈ Ioc r R, (sphere (0 : ℂ) s ∩ B).Nonempty) :
    ENNReal.ofReal (Real.log (R / r) / (2 * π)) ≤ width (joining ({z | r < ‖z‖ ∧ ‖z‖ ≤ R} \ (A ∪ B)) A B) := by
  set 𝒯 := joining ({z | r < ‖z‖ ∧ ‖z‖ ≤ R} \ (A ∪ B)) A B with h𝒯
  have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 hrR)
  by_cases hw : width 𝒯 = ⊤
  · rw [hw]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := exists_metric hw (ENNReal.coe_ne_zero.2 hε.ne')
  refine le_trans ?_ hρ2
  -- every circle has length at least `1`
  have hmin : 1 ≤ minLength ρ (circleFamily r R) := le_minLength fun μ hμ => by
    obtain ⟨s, hs, rfl⟩ := hμ
    have hs0 : 0 < s := hr.trans hs.1
    obtain ⟨T, t1, t2, t3⟩ := exists_circle_arc hA hB hAB hs0 (h1 s hs) (h2 s hs)
    have hT : T ∈ 𝒯 := ⟨fun z hz => ⟨by
      have := mem_sphere_zero_iff_norm.1 (t1 hz)
      exact ⟨by rw [this]; exact hs.1, by rw [this]; exact hs.2⟩, (t3.1 hz).2⟩, t3.2.1, t3.2.2⟩
    refine (hρ1 T hT t2).trans ?_
    have hle : (μH[1] : Measure ℂ).restrict T ≤ circleCurve s := by
      refine le_trans ?_ (Foundations.Qc.curveMeasure_circleLoop'_le hs0)
      rw [Foundations.Qc.curveMeasure, Foundations.Qc.trace_circleLoop' hs0]
      exact Measure.restrict_mono t1 le_rfl
    exact lintegral_mono' hle le_rfl
  have h3 := ratio_circleFamily_le hr hrR hρ
  have h4 : 1 / rhoArea volume ρ ≤ ENNReal.ofReal (2 * π / Real.log (R / r)) := by
    refine le_trans ?_ h3
    gcongr
    exact one_le_pow₀ hmin
  have h5 : ENNReal.ofReal (Real.log (R / r) / (2 * π)) = (ENNReal.ofReal (2 * π / Real.log (R / r)))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  rw [h5]
  rw [one_div] at h4
  exact ENNReal.inv_le_iff_inv_le.1 h4

/-- **The arcs of circles between two sets**, around `c`. -/
theorem le_width_of_circles {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (c : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) (h1 : ∀ s ∈ Ioc r R, (sphere c s ∩ A).Nonempty) (h2 : ∀ s ∈ Ioc r R, (sphere c s ∩ B).Nonempty) :
    ENNReal.ofReal (Real.log (R / r) / (2 * π)) ≤ width (joining ({z | r < dist z c ∧ dist z c ≤ R} \ (A ∪ B)) A B) := by
  have hc : Continuous fun z : ℂ => z + c := by fun_prop
  have hmem : ∀ {X : Set ℂ}, (∀ s ∈ Ioc r R, (sphere c s ∩ X).Nonempty) → ∀ s ∈ Ioc r R, (sphere (0 : ℂ) s ∩ (fun z => z + c) ⁻¹' X).Nonempty := fun h s hs => by
    obtain ⟨x, hx, hxX⟩ := h s hs
    exact ⟨x - c, by rw [mem_sphere_zero_iff_norm, ← dist_eq_norm]; exact hx, by rw [mem_preimage, sub_add_cancel]; exact hxX⟩
  have h := le_width_of_circles_zero (hA.preimage hc) (hB.preimage hc) (hAB.preimage _) hr hrR (hmem h1) (hmem h2)
  refine h.trans ?_
  rw [← width_eq_of_conformal isOpen_univ (f := fun z => z + c) (by fun_prop) (add_left_injective c).injOn fun T _ => subset_univ T]
  refine width_mono ?_
  rintro _ ⟨T, ⟨t1, ⟨x, hx, hxA⟩, y, hy, hyB⟩, rfl⟩
  refine ⟨?_, ⟨x + c, image_closure_subset_closure_image hc (mem_image_of_mem _ hx), hxA⟩, y + c, image_closure_subset_closure_image hc (mem_image_of_mem _ hy), hyB⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hz1, hz2⟩ := t1 hz
  refine ⟨by simpa [dist_eq_norm] using hz1, fun h => hz2 h⟩

/-- A connected set that comes near `c` and goes away from it meets the circles between. -/
lemma sphere_inter_nonempty {K : Set ℂ} (hK : IsPreconnected K) {c x y : ℂ} {r R : ℝ} (hx : x ∈ K) (hxr : dist x c ≤ r) (hy : y ∈ K) (hyR : R ≤ dist y c) : ∀ s ∈ Ioc r R, (sphere c s ∩ K).Nonempty := fun s hs => by
  obtain ⟨z, hz, e⟩ := hK.intermediate_value hx hy (continuous_id.dist continuous_const).continuousOn (show s ∈ Icc (dist x c) (dist y c) from ⟨hxr.trans hs.1.le, hs.2.trans hyR⟩)
  exact ⟨z, e, hz⟩

end

end MLC.Waves
