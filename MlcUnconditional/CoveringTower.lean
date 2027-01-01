import MlcUnconditional.CoveringLemma
import MlcUnconditional.QuasiAdditivity

/-!
# The Covering Lemma and the Quasi-Additivity Law in one step

For stages 7 and 11 of `docs/plans/bounded_satellites.md`; Theorem "Both laws in one step" of `docs/independent`, Section 6. No code of Kurik, no result of Jaswal.

In the Covering Lemma the capacity has to be large with respect to the degree of the whole map, which is `2 ^ m` for an iterate of a quadratic map. Here many sets are treated at the same time, and the iterate one map after the other. Every map `f k` of the tower is a self-map of the half plane that increases the hyperbolic area by at most `N` in total (`HasGain`); for a map of degree two `N` is an absolute constant. The gains of the disjoint pieces of one level add up to at most `N`, so after `m` maps the error is `m N`, and not `4 ^ m`.

* `HasGain`, `hasGain_ratMap`.
* **`area_step`**: the areas of disjoint sets under one map.
* **`exists_pull`**: the test functions are pulled back through the tower.
* **`exists_tests`**: there are test functions `h a`, `1` on the sets `Λ a` of the first level, with `∑ E(h a) ≤ C (p + B √((E(v) + ∑ E(β a)) (E(v) + m N)))`, where `B` bounds the degrees of the tower on the pieces.
-/

open Set Filter Topology MeasureTheory Complex
open scoped ENNReal

namespace MLC.Covering

/-- The hyperbolic area. -/
noncomputable def hArea (E : Set ℂ) : ℝ≥0∞ := ∫⁻ z in E, ENNReal.ofReal (1 / z.im ^ 2)

/-- A holomorphic self-map of the half plane for which the difference of the hyperbolic density and its pull-back has integral at most `N`. -/
structure HasGain (f : ℂ → ℂ) (N : ℝ≥0∞) : Prop where
  holo : DifferentiableOn ℂ f {z | 0 < z.im}
  gain : ∃ g : ℂ → ℝ≥0∞, Measurable g ∧ ∫⁻ z in {z : ℂ | 0 < z.im}, g z ≤ N ∧ ∀ z : ℂ, 0 < z.im → ENNReal.ofReal (1 / z.im ^ 2) ≤ ENNReal.ofReal (‖deriv f z‖ ^ 2 / (f z).im ^ 2) + g z

theorem hasGain_ratMap {ι : Type*} [Fintype ι] {a b : ℝ} {c ξ : ι → ℝ} (ha : 0 ≤ a) (hc : ∀ j, 0 ≤ c j) (hne : 0 < a + ∑ j, c j) : HasGain (ratMap a b c ξ) ((Fintype.card ι + 1) ^ 2 * ENNReal.ofReal (2 * Real.pi)) := by
  refine ⟨differentiableOn_ratMap ha hc, fun z => ENNReal.ofReal (∑ p : Option ι × Option ι, pairTerm a c ξ p.1 p.2 z), (Finset.measurable_sum _ fun p _ => measurable_pairTerm p.1 p.2).ennreal_ofReal, lintegral_sum_pairTerm_le ha hc Subset.rfl, fun z hz => le_of_eq ?_⟩
  have h2 := density_eq (b := b) ha hc hz (genSum_pos (ξ := ξ) ha hc hne hz)
  rw [← Fintype.sum_prod_type' (f := fun k l => pairTerm a c ξ k l z)] at h2
  rw [h2, ENNReal.ofReal_add (div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.sum_nonneg fun p _ => pairTerm_nonneg p.1 p.2)]

/-- The image area of a set, with multiplicity at most `d`. -/
lemma lintegral_density_le {U E F : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {d : ℕ} (hd : ∀ w : ℂ, {z : ℂ | z ∈ U ∧ f z = w}.encard ≤ d) (hE : MeasurableSet E) (hEU : E ⊆ U) (hF : MeasurableSet F) (hEF : MapsTo f E F) :
    ∫⁻ z in E, ENNReal.ofReal (‖deriv f z‖ ^ 2 / (f z).im ^ 2) ≤ d * hArea F := by
  set G : ℂ → ℝ≥0∞ := F.indicator fun w => ENNReal.ofReal (1 / w.im ^ 2) with hGd
  have hG : Measurable G := ((measurable_const.div (Complex.measurable_im.pow_const 2)).ennreal_ofReal).indicator hF
  calc ∫⁻ z in E, ENNReal.ofReal (‖deriv f z‖ ^ 2 / (f z).im ^ 2) = ∫⁻ z in E, ENNReal.ofReal ‖deriv f z‖ ^ 2 * G (f z) := by
        refine setLIntegral_congr_fun hE fun z hz => ?_
        show _ = ENNReal.ofReal ‖deriv f z‖ ^ 2 * F.indicator _ (f z)
        rw [indicator_of_mem (hEF hz), ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity), mul_one_div]
    _ ≤ ∫⁻ z in U, ENNReal.ofReal ‖deriv f z‖ ^ 2 * G (f z) := lintegral_mono_set hEU
    _ ≤ d * ∫⁻ w, G w := lintegral_deriv_sq_mul_le hU hf hd hG
    _ = d * hArea F := by rw [hGd, lintegral_indicator hF, hArea]

/-- **The areas of disjoint sets under one map.** The gain is counted once for all of them. -/
theorem area_step {ι : Type*} [Fintype ι] {f : ℂ → ℂ} {N : ℝ≥0∞} (hf : HasGain f N) {U E F : ι → Set ℂ} (hU : ∀ a, IsOpen (U a)) (hUu : ∀ a, U a ⊆ {z | 0 < z.im}) {d : ι → ℕ} (hd : ∀ a, ∀ w : ℂ, {z : ℂ | z ∈ U a ∧ f z = w}.encard ≤ d a)
    (hE : ∀ a, MeasurableSet (E a)) (hEU : ∀ a, E a ⊆ U a) (hF : ∀ a, MeasurableSet (F a)) (hEF : ∀ a, MapsTo f (E a) (F a)) (hdis : Pairwise (Function.onFun Disjoint E)) (c : ι → ℕ) {B : ℕ} (hB : ∀ a, c a ≤ B) :
    ∑ a, (c a : ℝ≥0∞) * hArea (E a) ≤ ∑ a, ((c a * d a : ℕ) : ℝ≥0∞) * hArea (F a) + B * N := by
  obtain ⟨g, hg, hgN, hgain⟩ := hf.gain
  have h1 : ∀ a, hArea (E a) ≤ d a * hArea (F a) + ∫⁻ z in E a, g z := fun a => by
    calc hArea (E a) ≤ ∫⁻ z in E a, (ENNReal.ofReal (‖deriv f z‖ ^ 2 / (f z).im ^ 2) + g z) := setLIntegral_mono' (hE a) fun z hz => hgain z (hUu a (hEU a hz))
      _ = (∫⁻ z in E a, ENNReal.ofReal (‖deriv f z‖ ^ 2 / (f z).im ^ 2)) + ∫⁻ z in E a, g z := lintegral_add_right _ hg
      _ ≤ _ := by gcongr; exact lintegral_density_le (hU a) (hf.holo.mono (hUu a)) (hd a) (hE a) (hEU a) (hF a) (hEF a)
  have h2 : ∑ a, ∫⁻ z in E a, g z ≤ N := by
    rw [← tsum_fintype (L := .unconditional _), ← lintegral_iUnion hE hdis]
    exact (lintegral_mono_set (iUnion_subset fun a => (hEU a).trans (hUu a))).trans hgN
  calc ∑ a, (c a : ℝ≥0∞) * hArea (E a) ≤ ∑ a, (((c a * d a : ℕ) : ℝ≥0∞) * hArea (F a) + B * ∫⁻ z in E a, g z) := Finset.sum_le_sum fun a _ => by
        calc (c a : ℝ≥0∞) * hArea (E a) ≤ c a * (d a * hArea (F a) + ∫⁻ z in E a, g z) := by gcongr; exact h1 a
          _ = ((c a * d a : ℕ) : ℝ≥0∞) * hArea (F a) + c a * ∫⁻ z in E a, g z := by push_cast; ring
          _ ≤ _ := by gcongr; exact hB a
    _ = ∑ a, ((c a * d a : ℕ) : ℝ≥0∞) * hArea (F a) + B * ∑ a, ∫⁻ z in E a, g z := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by gcongr

/-- A tower of `m` maps with open pieces `U k a` at every level. -/
structure Tower {ι : Type*} (m : ℕ) (f : ℕ → ℂ → ℂ) (N : ℝ≥0∞) (U : ℕ → ι → Set ℂ) (d : ℕ → ι → ℕ) : Prop where
  gain : ∀ k < m, HasGain (f k) N
  isOpen : ∀ k ≤ m, ∀ a, IsOpen (U k a)
  sub : ∀ k ≤ m, ∀ a, U k a ⊆ {z | 0 < z.im}
  maps : ∀ k < m, ∀ a, MapsTo (f k) (U k a) (U (k + 1) a)
  proper : ∀ k < m, ∀ a, ∀ K ⊆ U (k + 1) a, IsCompact K → IsCompact (U k a ∩ f k ⁻¹' K)
  deg : ∀ k < m, ∀ a, ∀ w : ℂ, {z : ℂ | z ∈ U k a ∧ f k z = w}.encard ≤ d k a
  disj : ∀ a b, a ≠ b → Disjoint (U m a) (U m b)

variable {ι : Type*} {m : ℕ} {f : ℕ → ℂ → ℂ} {N : ℝ≥0∞} {U : ℕ → ι → Set ℂ} {d : ℕ → ι → ℕ}

lemma Tower.tail (T : Tower (m + 1) f N U d) : Tower m (fun k => f (k + 1)) N (fun k => U (k + 1)) (fun k => d (k + 1)) :=
  ⟨fun k hk => T.gain _ (by omega), fun k hk => T.isOpen _ (by omega), fun k hk => T.sub _ (by omega), fun k hk => T.maps _ (by omega), fun k hk => T.proper _ (by omega), fun k hk => T.deg _ (by omega), T.disj⟩

/-- The pieces of the first level are disjoint. -/
lemma Tower.disj_zero (T : Tower m f N U d) {a b : ι} (hab : a ≠ b) : Disjoint (U 0 a) (U 0 b) := by
  induction m generalizing f U d with
  | zero => exact T.disj a b hab
  | succ m ih =>
    have h := ih T.tail
    exact disjoint_left.2 fun z hz hz' => disjoint_left.1 h (T.maps 0 (by omega) a hz) (T.maps 0 (by omega) b hz')

/-- **The pull-back through the tower.** `w a` are functions of the last level with support in `U m a`, and `Λ k a` sets with `f k (Λ k a) ⊆ Λ (k + 1) a`. -/
theorem exists_pull [Fintype ι] (T : Tower m f N U d) {w : ι → ℂ → ℝ} (hw : ∀ a, ContDiff ℝ 1 (w a)) (hwc : ∀ a, HasCompactSupport (w a)) (hws : ∀ a, tsupport (w a) ⊆ U m a) {Λ : ℕ → ι → Set ℂ} (hΛ : ∀ k ≤ m, ∀ a, Λ k a ⊆ U k a) (hΛm : ∀ k < m, ∀ a, MapsTo (f k) (Λ k a) (Λ (k + 1) a))
    (hw1 : ∀ a, ∀ z ∈ Λ m a, w a z = 1) (c : ι → ℕ) {B : ℕ} (hB : ∀ a, ∀ k ≤ m, c a * ∏ j ∈ Finset.range k, d j a ≤ B) :
    ∃ u : ι → ℂ → ℝ, (∀ a, ContDiff ℝ 1 (u a) ∧ HasCompactSupport (u a) ∧ tsupport (u a) ⊆ U 0 a ∧ (∀ z ∈ Λ 0 a, u a z = 1) ∧ energy (u a) ≤ (∏ j ∈ Finset.range m, d j a : ℕ) * energy (w a)) ∧
      ∑ a, (c a : ℝ≥0∞) * hArea {z | 1 / 2 < u a z} ≤ B * ∑ a, hArea {z | 1 / 2 < w a z} + m * (B * N) := by
  induction m generalizing f U d Λ c with
  | zero =>
    refine ⟨w, fun a => ⟨hw a, hwc a, hws a, hw1 a, by simp⟩, ?_⟩
    rw [Finset.mul_sum, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_le_sum fun a _ => ?_
    have := hB a 0 le_rfl
    rw [Finset.range_zero, Finset.prod_empty, mul_one] at this
    gcongr
  | succ m ih =>
    obtain ⟨u, hu, hA⟩ := ih T.tail hws (Λ := fun k => Λ (k + 1)) (fun k hk => hΛ _ (by omega)) (fun k hk => hΛm _ (by omega)) hw1 (fun a => c a * d 0 a) fun a k hk => by
      have := hB a (k + 1) (by omega)
      rwa [Finset.prod_range_succ', mul_comm (∏ j ∈ Finset.range k, d (j + 1) a), ← mul_assoc] at this
    have hUo := fun a => T.isOpen 0 (by omega) a
    have hfd := fun a => ((T.gain 0 (by omega)).holo.mono (T.sub 0 (by omega) a))
    have hK := fun a => T.proper 0 (by omega) a _ (hu a).2.2.1 (hu a).2.1.isCompact
    have hs := fun a => tsupport_pull_subset (hK a)
    refine ⟨fun a => pull (U 0 a) (f 0) (u a), fun a => ⟨contDiff_pull (hUo a) (hfd a) (hu a).1 (hK a), (hK a).of_isClosed_subset (isClosed_tsupport _) (hs a), (hs a).trans inter_subset_left, fun z hz => ?_, ?_⟩, ?_⟩
    · show pull (U 0 a) (f 0) (u a) z = 1
      rw [pull_of_mem (hΛ 0 (by omega) a hz)]; exact (hu a).2.2.2.1 _ (hΛm 0 (by omega) a hz)
    · refine (energy_pull_le (hUo a) (hfd a) (hu a).1 (hK a) (T.deg 0 (by omega) a)).trans ?_
      rw [Finset.prod_range_succ', Nat.cast_mul, mul_comm (((∏ j ∈ Finset.range m, d (j + 1) a : ℕ)) : ℝ≥0∞), mul_assoc]
      gcongr
      exact (hu a).2.2.2.2
    · have hEU : ∀ a, {z | 1 / 2 < pull (U 0 a) (f 0) (u a) z} ⊆ U 0 a := fun a z hz => by_contra fun hz' => by
        have h4 : pull (U 0 a) (f 0) (u a) z = 0 := indicator_of_notMem hz' _
        have h5 : 1 / 2 < pull (U 0 a) (f 0) (u a) z := hz
        linarith
      have h := area_step (T.gain 0 (by omega)) hUo (T.sub 0 (by omega)) (T.deg 0 (by omega)) (E := fun a => {z | 1 / 2 < pull (U 0 a) (f 0) (u a) z}) (F := fun a => {z | 1 / 2 < u a z})
        (fun a => (isOpen_lt continuous_const (contDiff_pull (hUo a) (hfd a) (hu a).1 (hK a)).continuous).measurableSet) hEU (fun a => (isOpen_lt continuous_const (hu a).1.continuous).measurableSet)
        (fun a z hz => by have h5 : 1 / 2 < pull (U 0 a) (f 0) (u a) z := hz; rwa [pull_of_mem (hEU a hz)] at h5) (fun a b hab => (T.disj_zero hab).mono (hEU a) (hEU b)) c (B := B) fun a => by simpa using hB a 0 (by omega)
      refine h.trans ((add_le_add hA le_rfl).trans (le_of_eq ?_))
      push_cast; ring

/-- The energy of a product, where the first factor lives. -/
lemma energy_mul_le_on {v β : ℂ → ℝ} (hv : Test v) (hβ : Test β) : energy (fun z => β z * v z) ≤ 2 * (energy β + ∫⁻ z in tsupport β, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2)) := by
  have hm : ∀ {g : ℂ → ℝ}, Test g → Measurable fun y => ENNReal.ofReal (‖fderiv ℝ g y‖ ^ 2) := fun hg =>
    ((hg.smooth.continuous_fderiv one_ne_zero).norm.pow 2).measurable.ennreal_ofReal
  have hT : MeasurableSet (tsupport β) := (isClosed_tsupport β).measurableSet
  rw [← lintegral_indicator hT, energy, energy, ← lintegral_add_left (hm hβ), ← lintegral_const_mul 2 (by exact (hm hβ).add ((hm hv).indicator hT))]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ tsupport β
  · rw [indicator_of_mem hz, ← ENNReal.ofReal_add (by positivity) (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖fderiv ℝ (fun z => β z * v z) z‖ ≤ ‖fderiv ℝ v z‖ + ‖fderiv ℝ β z‖ := by
      rw [fderiv_fun_mul (hβ.smooth.differentiable one_ne_zero z) (hv.smooth.differentiable one_ne_zero z)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (hβ.nonneg z)]; exact mul_le_of_le_one_left (norm_nonneg _) (hβ.le_one z)
      · rw [norm_smul, Real.norm_of_nonneg (hv.nonneg z)]; exact mul_le_of_le_one_left (norm_nonneg _) (hv.le_one z)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖fderiv ℝ v z‖ - ‖fderiv ℝ β z‖)]
  · have h1 : (fun z => β z * v z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [h1.fderiv_eq]; simp

/-- **Both laws in one step.** `v` is a test function that is `1` on all sets `Λ m a` of the last level, `β a` one with support in `U m a` that is `1` on `Λ m a`, and `B` bounds the products of the degrees. -/
theorem exists_tests : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ι : Type) [Fintype ι] (m : ℕ) (f : ℕ → ℂ → ℂ) (N : ℝ≥0∞) (U : ℕ → ι → Set ℂ) (d : ℕ → ι → ℕ), Tower m f N U d → ∀ (Λ : ℕ → ι → Set ℂ) (v : ℂ → ℝ) (β : ι → ℂ → ℝ) (B : ℕ),
    (∀ k ≤ m, ∀ a, Λ k a ⊆ U k a) → (∀ k < m, ∀ a, MapsTo (f k) (Λ k a) (Λ (k + 1) a)) → (∀ a, IsPreconnected (Λ 0 a)) → (∀ a, (Λ 0 a).Nonempty) → Test v → (∀ a, Test (β a)) → (∀ a, tsupport (β a) ⊆ U m a) →
    (∀ a, ∀ z ∈ Λ m a, v z = 1) → (∀ a, ∀ z ∈ Λ m a, β a z = 1) → (∀ a, ∀ k ≤ m, ∏ j ∈ Finset.range k, d j a ≤ B) →
    ∃ h : ι → ℂ → ℝ, (∀ a, Test (h a) ∧ ∀ z ∈ Λ 0 a, h a z = 1) ∧ ∑ a, energy (h a) ≤ C * (Fintype.card ι + B * ((energy v + ∑ a, energy (β a)) * (energy v + m * N)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, H⟩ := exists_ring
  refine ⟨C * 12, ENNReal.mul_ne_top hC (by norm_num), fun ι _ m f N U d T Λ v β B hΛ hΛm hΛc hΛn hv hβ hβU hv1 hβ1 hB => ?_⟩
  set w : ι → ℂ → ℝ := fun a z => β a z * v z with hw
  have hwd : ∀ a, ContDiff ℝ 1 (w a) := fun a => (hβ a).smooth.mul hv.smooth
  have hwβ : ∀ a, tsupport (w a) ⊆ tsupport (β a) := fun a => closure_mono fun z hz h => hz (by show β a z * v z = 0; rw [h, zero_mul])
  have hwc : ∀ a, HasCompactSupport (w a) := fun a => (hβ a).compact.isCompact.of_isClosed_subset (isClosed_tsupport _) (hwβ a)
  obtain ⟨u, hu, hA⟩ := exists_pull T hwd hwc (fun a => (hwβ a).trans (hβU a)) hΛ hΛm (fun a z hz => by show β a z * v z = 1; rw [hβ1 a z hz, hv1 a z hz, one_mul]) (fun _ => 1) (B := B) fun a k hk => by rw [one_mul]; exact hB a k hk
  have hUu : ∀ a, U 0 a ⊆ {z | 0 < z.im} := T.sub 0 (Nat.zero_le _)
  choose h h1 h2 h3 using fun a => H (u a) (hu a).1 (hu a).2.1 ((hu a).2.2.1.trans (hUu a)) (1 / 2) 1 (by norm_num) (by norm_num) (Λ 0 a) (hΛc a) (hΛn a) fun z hz => ((hu a).2.2.2.1 z hz).ge
  refine ⟨h, fun a => ⟨h1 a, h2 a⟩, ?_⟩
  -- the supports of the `β a` are disjoint
  have hdisj : Pairwise (Function.onFun Disjoint fun a => tsupport (β a)) := fun a b hab => (T.disj a b hab).mono (hβU a) (hβU b)
  have hEw : ∑ a, energy (w a) ≤ 2 * (energy v + ∑ a, energy (β a)) := by
    calc ∑ a, energy (w a) ≤ ∑ a, 2 * (energy (β a) + ∫⁻ z in tsupport (β a), ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2)) := Finset.sum_le_sum fun a _ => energy_mul_le_on hv (hβ a)
      _ = 2 * (∑ a, energy (β a) + ∑ a, ∫⁻ z in tsupport (β a), ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2)) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (∑ a, energy (β a) + energy v) := by
        gcongr
        rw [← tsum_fintype (L := .unconditional _), ← lintegral_iUnion (fun a => (isClosed_tsupport (β a)).measurableSet) hdisj]
        exact setLIntegral_le_lintegral _ _
      _ = _ := by rw [add_comm]
  have hAw : ∑ a, hArea {z | 1 / 2 < w a z} ≤ 16 * energy v := by
    have e1 : ∀ a, {z | 1 / 2 < w a z} ⊆ tsupport (β a) := fun a z hz => by_contra fun h0 => by
      have h5 : 1 / 2 < β a z * v z := hz
      rw [image_eq_zero_of_notMem_tsupport h0, zero_mul] at h5
      norm_num at h5
    have e2 : ∀ a, {z | 1 / 2 < w a z} ⊆ {y | 1 / 2 ≤ v y} := fun a z hz => by
      have h5 : 1 / 2 < β a z * v z := hz
      show 1 / 2 ≤ v z
      nlinarith [(hβ a).le_one z, hv.nonneg z]
    simp only [hArea]
    rw [← tsum_fintype (L := .unconditional _), ← lintegral_iUnion (fun a => (isOpen_lt continuous_const (hwd a).continuous).measurableSet) fun a b hab => (hdisj hab).mono (e1 a) (e1 b)]
    refine (lintegral_mono_set (iUnion_subset e2)).trans ((area_le_energy hv.smooth hv.compact hv.upper (t := 1 / 2) (by norm_num)).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal (integrable_energy hv.smooth hv.compact) (Eventually.of_forall fun z => by positivity)]
    norm_num [energy]
  set R : ℝ≥0∞ := (energy v + ∑ a, energy (β a)) * (energy v + m * N) with hR
  have hEu : ∑ a, energy (u a) ≤ B * (2 * (energy v + ∑ a, energy (β a))) := by
    calc ∑ a, energy (u a) ≤ ∑ a, B * energy (w a) := Finset.sum_le_sum fun a _ => (hu a).2.2.2.2.trans (by gcongr; exact hB a m le_rfl)
      _ = B * ∑ a, energy (w a) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by gcongr
  have hAu : ∑ a, hArea {z | 1 / 2 < u a z} ≤ B * (16 * (energy v + m * N)) := by
    simp only [Nat.cast_one, one_mul] at hA
    calc _ ≤ B * (16 * energy v) + m * (B * N) := hA.trans (by gcongr)
      _ ≤ B * (16 * energy v) + 16 * (m * (B * N)) := add_le_add le_rfl (le_mul_of_one_le_left zero_le (by norm_num))
      _ = _ := by ring
  -- Cauchy and Schwarz over all sets
  have hsum : ∑ a, lengthInt (u a) (1 / 2) 1 ≤ 6 * (B * R ^ (1 / 2 : ℝ)) := by
    have h4 : ∀ a ∈ Finset.univ, lengthInt (u a) (1 / 2) 1 ≤ energy (u a) ^ (1 / 2 : ℝ) * hArea {z | 1 / 2 < u a z} ^ (1 / 2 : ℝ) := fun a _ => by
      have h0 : {z | u a z ∈ Ioo (1 / 2 : ℝ) 1} ⊆ {z | 0 < z.im} := fun z hz => by_contra fun h0 => by
        have h5 : 1 / 2 < u a z := hz.1
        rw [image_eq_zero_of_notMem_tsupport fun h' => h0 (hUu a ((hu a).2.2.1 h'))] at h5
        norm_num at h5
      have h6 : ∫⁻ z in {z | u a z ∈ Ioo (1 / 2 : ℝ) 1}, ENNReal.ofReal (1 / z.im ^ 2) ≤ hArea {z | 1 / 2 < u a z} := lintegral_mono_set fun z (hz : u a z ∈ Ioo (1 / 2 : ℝ) 1) => hz.1
      have h5 := (lengthInt_sq_le (hu a).1 (1 / 2) 1 h0).trans (mul_le_mul_right h6 _)
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h5.trans (le_of_eq ?_))
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      rw [show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one]
    refine (Finset.sum_le_sum h4).trans ?_
    have h5 := ENNReal.inner_le_Lp_mul_Lq Finset.univ (fun a => energy (u a) ^ (1 / 2 : ℝ)) (fun a => hArea {z | 1 / 2 < u a z} ^ (1 / 2 : ℝ)) Real.HolderConjugate.two_two
    simp only [← ENNReal.rpow_mul] at h5
    rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num] at h5
    simp only [ENNReal.rpow_one] at h5
    refine h5.trans ?_
    calc (∑ a, energy (u a)) ^ (1 / 2 : ℝ) * (∑ a, hArea {z | 1 / 2 < u a z}) ^ (1 / 2 : ℝ) ≤ (B * (2 * (energy v + ∑ a, energy (β a)))) ^ (1 / 2 : ℝ) * (B * (16 * (energy v + m * N))) ^ (1 / 2 : ℝ) := by gcongr
      _ = (32 * (B ^ 2 * R)) ^ (1 / 2 : ℝ) := by rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; congr 1; rw [hR]; ring
      _ ≤ (36 * (B ^ 2 * R)) ^ (1 / 2 : ℝ) := by gcongr; norm_num
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show (36 : ℝ≥0∞) = 6 ^ (2 : ℝ) by rw [ENNReal.rpow_two]; norm_num, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num
  have e5 : ENNReal.ofReal (1 - 1 / 2) = 2⁻¹ := by
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  calc ∑ a, energy (h a) ≤ ∑ a, C * (1 + lengthInt (u a) (1 / 2) 1 / ENNReal.ofReal (1 - 1 / 2)) := Finset.sum_le_sum fun a _ => h3 a
    _ = C * (Fintype.card ι + (∑ a, lengthInt (u a) (1 / 2) 1) * 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, e5]
      simp only [div_eq_mul_inv, inv_inv]
      rw [← Finset.sum_mul]
    _ ≤ C * (Fintype.card ι + 6 * (B * R ^ (1 / 2 : ℝ)) * 2) := by gcongr
    _ ≤ C * (12 * Fintype.card ι + 12 * (B * R ^ (1 / 2 : ℝ))) := by
      refine mul_le_mul_right (add_le_add (le_mul_of_one_le_left zero_le (by norm_num)) (le_of_eq ?_)) C
      ring
    _ = _ := by ring

end MLC.Covering
