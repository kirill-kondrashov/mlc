import TauCeti.Analysis.Normed.Module.Ball.Exterior
import MlcUnconditional.CoveringBumps
import MlcUnconditional.CoveringLevel
import MlcUnconditional.CoveringCircles

/-!
# A short level gives a test function of small energy

The second step to the Covering Lemma of Kahn and Lyubich (`docs/plans/covering_lemma.md`). Together with `CoveringDiscs`, `CoveringLevel`, `CoveringCircles`, `CoveringBumps` it has the role of Lemma 3 of K. Drach (arXiv:2611.17326) and of the co-area formula there. Nothing of the external
project is imported.

**`exists_ring`**: there is an absolute constant `C`: if `u` is a `C¹` function with compact support in the upper half plane, `0 ≤ a < b`, and `u ≥ b` on a connected set `Λ`, then some `C¹` function `h` with compact support in the half plane and values in `[0, 1]` is `1` on `Λ` and has

  `∫ |∇h|² ≤ C (1 + (b - a)⁻¹ ∫_{a < u < b} |∇u| / y)`.

The integral on the right is the mean hyperbolic length of the levels of `u`. The proof: for some level `t` few discs meet the outer boundary of the component of `{t < u}` at `Λ`, because `u` takes the value `t` on all circles in a ring around such a disc. The function `h` is `1` inside, and a join
of bump functions of these discs outside.
-/

open Set MeasureTheory Complex Metric Filter Topology
open scoped ENNReal

namespace MLC.Covering

/-- The class of test functions: `C¹`, compact support in the upper half plane, values in `[0, 1]`. -/
structure Test (h : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 h
  compact : HasCompactSupport h
  upper : tsupport h ⊆ {z | 0 < z.im}
  nonneg : ∀ z, 0 ≤ h z
  le_one : ∀ z, h z ≤ 1

/-- The bump function of the small case. -/
noncomputable def B₀ : ContDiffBump (0 : ℂ) := ⟨3 / 4, 1, by norm_num, by norm_num⟩
/-- The bump function of the case of one disc. -/
noncomputable def B₁ : ContDiffBump (0 : ℂ) := ⟨5 / 4, 11 / 8, by norm_num, by norm_num⟩

lemma closedBall_subset_upper {i : ℤ × ℤ} {r : ℝ} (hr : r < 3 / 2) : closedBall (ctr i) (r * sz i) ⊆ {z | 0 < z.im} := fun z hz => by
  have h1 := (abs_im_le_norm (z - ctr i)).trans (dist_eq_norm z _ ▸ mem_closedBall.1 hz)
  rw [sub_im, abs_le] at h1
  have h2 : (ctr i).im = sz i * (3 / 2) := rfl
  have h3 := sz_pos i
  have h4 : 0 < (3 / 2 - r) * sz i := mul_pos (by linarith) h3
  show 0 < z.im
  nlinarith [h1.1]

lemma test_bump₁ (i : ℤ × ℤ) : Test (bump B₁ i) where
  smooth := contDiff_bump _ _
  compact := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_bump_subset _ _)
  upper := (tsupport_bump_subset _ _).trans (closedBall_subset_upper (by show (11 : ℝ) / 8 < 3 / 2; norm_num))
  nonneg := bump_nonneg _ _
  le_one := bump_le_one _ _

section glue
variable {O : Set ℂ} {N : Finset (ℤ × ℤ)}

open Classical in
/-- `1` off `O`, and the join of the bump functions on `O`. -/
noncomputable def glue (O : Set ℂ) (N : Finset (ℤ × ℤ)) (z : ℂ) : ℝ := if z ∈ O then join B₀ N z else 1

lemma glue_local (hO : IsClosed O) (hN : ∀ p ∈ O, p ∈ closure Oᶜ → ∃ i ∈ N, p ∈ ball (ctr i) (3 / 4 * sz i)) (z : ℂ) : glue O N =ᶠ[𝓝 z] join B₀ N ∨ glue O N =ᶠ[𝓝 z] fun _ => 1 := by
  by_cases hz : z ∈ O
  · by_cases hc : z ∈ closure Oᶜ
    · obtain ⟨i, hi, hzi⟩ := hN z hz hc
      right
      filter_upwards [isOpen_ball.mem_nhds hzi] with w hw
      unfold glue
      split_ifs
      · exact join_eq_one hi (mem_ball.1 hw).le
      · rfl
    · left
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with w hw
      have : w ∈ O := by by_contra h; exact hw (subset_closure h)
      unfold glue; rw [ite_eq_left this]
  · right
    filter_upwards [hO.isOpen_compl.mem_nhds hz] with w hw
    unfold glue; rw [ite_eq_right hw]

lemma contDiff_glue (hO : IsClosed O) (hN : ∀ p ∈ O, p ∈ closure Oᶜ → ∃ i ∈ N, p ∈ ball (ctr i) (3 / 4 * sz i)) : ContDiff ℝ 1 (glue O N) := contDiff_iff_contDiffAt.2 fun z => by
  rcases glue_local hO hN z with h | h
  · exact (contDiff_join N).contDiffAt.congr_of_eventuallyEq h
  · exact contDiffAt_const.congr_of_eventuallyEq h

lemma tsupport_glue_subset : tsupport (glue O N) ⊆ closure Oᶜ ∪ ⋃ i ∈ N, closedBall (ctr i) (1 * sz i) := by
  refine closure_minimal (fun z hz => ?_) (isClosed_closure.union (N.finite_toSet.isClosed_biUnion fun i _ => isClosed_closedBall))
  by_cases h : z ∈ O
  · right
    have h1 : join B₀ N z ≠ 0 := by have h2 : glue O N z ≠ 0 := hz; unfold glue at h2; rwa [ite_eq_left h] at h2
    obtain ⟨i, hi, hd⟩ := exists_of_join_ne_zero h1
    exact mem_iUnion₂.2 ⟨i, hi, mem_closedBall.2 (le_of_lt hd)⟩
  · exact .inl (subset_closure h)

lemma test_glue (hO : IsClosed O) (hN : ∀ p ∈ O, p ∈ closure Oᶜ → ∃ i ∈ N, p ∈ ball (ctr i) (3 / 4 * sz i)) (hb : Bornology.IsBounded Oᶜ) (hu : closure Oᶜ ⊆ {z | 0 < z.im}) : Test (glue O N) where
  smooth := contDiff_glue hO hN
  compact := by
    have h1 : IsCompact (closure Oᶜ ∪ ⋃ i ∈ N, closedBall (ctr i) (1 * sz i)) := hb.isCompact_closure.union (N.isCompact_biUnion fun i _ => isCompact_closedBall _ _)
    exact h1.of_isClosed_subset (isClosed_tsupport _) tsupport_glue_subset
  upper := tsupport_glue_subset.trans (union_subset hu (iUnion₂_subset fun i _ => closedBall_subset_upper (by norm_num)))
  nonneg z := by unfold glue; split_ifs <;> [exact Real.smoothTransition.nonneg _; exact zero_le_one]
  le_one z := by unfold glue; split_ifs <;> [exact Real.smoothTransition.le_one _; exact le_rfl]

lemma energy_glue_le (hO : IsClosed O) (hN : ∀ p ∈ O, p ∈ closure Oᶜ → ∃ i ∈ N, p ∈ ball (ctr i) (3 / 4 * sz i)) {L : ℝ} (hL : ∀ x, |deriv Real.smoothTransition x| ≤ L) :
    ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ (glue O N) z‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2 * 12) * (N.card * bumpEnergy B₀) := by
  rw [← lintegral_sum_bump_le L N]
  refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
  rcases glue_local hO hN z with h | h
  · rw [h.fderiv_eq]; exact norm_fderiv_join_sq_le (by show (1 : ℝ) ≤ 5 / 4; norm_num) hL N z
  · rw [h.fderiv_eq]; simp; positivity
end glue

/-- The levels that `u` takes on all circles in the ring of the disc `i`. -/
def levels (u : ℂ → ℝ) (a b : ℝ) (i : ℤ × ℤ) : Set ℝ := {t ∈ Ioo a b | ∀ r ∈ Ioo (3 / 4 * sz i) (5 / 4 * sz i), t ∈ u '' sphere (ctr i) r}

/-- The mean hyperbolic length of the levels, times `b - a`. -/
noncomputable def lengthInt (u : ℂ → ℝ) (a b : ℝ) : ℝ≥0∞ := ∫⁻ z in {z | u z ∈ Ioo a b}, ENNReal.ofReal (‖fderiv ℝ u z‖ / z.im)

lemma volume_levels_le {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (a b : ℝ) (i : ℤ × ℤ) :
    volume (levels u a b i) ≤ ∫⁻ z in ball (ctr i) (5 / 4 * sz i), {z | u z ∈ Ioo a b}.indicator (fun z => ENNReal.ofReal (6 * (‖fderiv ℝ u z‖ / z.im))) z := by
  have hs := sz_pos i
  have hV : MeasurableSet {z | u z ∈ Ioo a b} := hu.continuous.measurable measurableSet_Ioo
  have h1 := volume_values_le hu (measurableSet_Ioo (a := a) (b := b)) (ctr i) (r₁ := 3 / 4 * sz i) (r₂ := 5 / 4 * sz i) (by positivity) (T := levels u a b i) (fun t ht => ht.1) fun r hr t ht => ht.2 r hr
  have e : 5 / 4 * sz i - 3 / 4 * sz i = sz i / 2 := by ring
  rw [e] at h1
  have h0 : ENNReal.ofReal (sz i / 2) ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 (h1.trans ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, inter_comm, ← Measure.restrict_restrict hV, ← lintegral_indicator hV]
  refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
  by_cases hzV : z ∈ {z | u z ∈ Ioo a b}
  · rw [indicator_of_mem hzV, indicator_of_mem hzV, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨h2, h3⟩ := im_mem (r := 5 / 4) (mem_ball.1 hz)
    norm_num at h2 h3
    have h4 : 0 < z.im := by linarith
    have h5 : sz i / 2 * (6 * (‖fderiv ℝ u z‖ / z.im)) = ‖fderiv ℝ u z‖ * (3 * sz i / z.im) := by field_simp; ring
    rw [h5]
    exact le_mul_of_one_le_right (norm_nonneg _) (by rw [one_le_div h4]; linarith)
  · rw [indicator_of_notMem hzV]; exact zero_le

/-- **Some level is on few rings.** -/
lemma exists_level {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ N : Finset (ℤ × ℤ), (∀ i ∈ N, t ∈ levels u a b i) → (N.card : ℝ≥0∞) ≤ 72 * lengthInt u a b / ENNReal.ofReal (b - a) := by
  let T : ℤ × ℤ → Set ℝ := fun i => toMeasurable volume (levels u a b i)
  have hT : ∀ i, MeasurableSet (T i) := fun i => measurableSet_toMeasurable _ _
  have hF : Measurable fun t : ℝ => ∑' i, (T i).indicator (fun _ => (1 : ℝ≥0∞)) t := Measurable.tsum fun i => measurable_const.indicator (hT i)
  have hV : MeasurableSet {z | u z ∈ Ioo a b} := hu.continuous.measurable measurableSet_Ioo
  have hvol : volume (Ioo a b) = ENNReal.ofReal (b - a) := Real.volume_Ioo
  obtain ⟨t, ht, hle⟩ := exists_le_setLAverage (μ := volume) (s := Ioo a b) (by rw [hvol, Ne, ENNReal.ofReal_eq_zero, not_le]; linarith) (by rw [hvol]; exact ENNReal.ofReal_ne_top) hF.aemeasurable
  refine ⟨t, ht, fun N hN => ?_⟩
  have h1 : (N.card : ℝ≥0∞) ≤ ∑' i, (T i).indicator (fun _ => (1 : ℝ≥0∞)) t := by
    refine le_trans (le_of_eq ?_) (sum_le_tsum N)
    rw [Finset.sum_congr rfl fun i hi => indicator_of_mem (subset_toMeasurable _ _ (hN i hi)) _]
    simp
  have h2 : ∫⁻ t in Ioo a b, ∑' i, (T i).indicator (fun _ => (1 : ℝ≥0∞)) t ≤ 72 * lengthInt u a b := by
    have hw : Measurable fun z => {z | u z ∈ Ioo a b}.indicator (fun z => ENNReal.ofReal (6 * (‖fderiv ℝ u z‖ / z.im))) z :=
      (((((hu.continuous_fderiv one_ne_zero).norm.measurable).div Complex.measurable_im).const_mul 6).ennreal_ofReal).indicator hV
    calc _ = ∑' i, ∫⁻ t in Ioo a b, (T i).indicator (fun _ => (1 : ℝ≥0∞)) t := lintegral_tsum fun i => (measurable_const.indicator (hT i)).aemeasurable
      _ ≤ ∑' i, volume (levels u a b i) := tsum_le_tsum fun i => by
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [lintegral_indicator (hT i), lintegral_const, one_mul, Measure.restrict_apply_univ, measure_toMeasurable]
      _ ≤ ∑' i, ∫⁻ z in ball (ctr i) (5 / 4 * sz i), {z | u z ∈ Ioo a b}.indicator (fun z => ENNReal.ofReal (6 * (‖fderiv ℝ u z‖ / z.im))) z := tsum_le_tsum fun i => volume_levels_le hu a b i
      _ ≤ 12 * ∫⁻ z, {z | u z ∈ Ioo a b}.indicator (fun z => ENNReal.ofReal (6 * (‖fderiv ℝ u z‖ / z.im))) z := tsum_lintegral_discs_le hw
      _ = 72 * lengthInt u a b := by
          rw [lintegral_indicator hV, lengthInt]
          have : ∀ z, ENNReal.ofReal (6 * (‖fderiv ℝ u z‖ / z.im)) = 6 * ENNReal.ofReal (‖fderiv ℝ u z‖ / z.im) := fun z => by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
          simp_rw [this]
          rw [lintegral_const_mul' _ _ (by norm_num), ← mul_assoc]; norm_num
  rw [setLAverage_eq, hvol] at hle
  exact h1.trans (hle.trans (ENNReal.div_le_div_right h2 _))

/-- The complement of the outer component is bounded. -/
lemma isBounded_compl_outer {G : Set ℂ} (hG : Bornology.IsBounded G) (hu : G ⊆ {z | 0 < z.im}) : Bornology.IsBounded (outer G)ᶜ := by
  obtain ⟨R, hR⟩ := hG.subset_closedBall 0
  set R' := max R 0
  have h1 : G ⊆ closedBall 0 R' := hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  have h2 : IsPreconnected (closedBall (0 : ℂ) R')ᶜ := (TauCeti.isPathConnected_compl_closedBall (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0 R').isConnected.isPreconnected
  -- a far point below
  have h3 : (-((R' + 1 : ℝ) : ℂ) * I) ∈ (closedBall (0 : ℂ) R')ᶜ := by
    have : 0 ≤ R' := le_max_right _ _
    rw [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have h4 : (-((R' + 1 : ℝ) : ℂ) * I) ∈ outer G := lower_subset_outer hu (by
    have : 0 ≤ R' := le_max_right _ _
    show (-((R' + 1 : ℝ) : ℂ) * I).im ≤ 0
    simp; linarith)
  have h5 : (closedBall (0 : ℂ) R')ᶜ ⊆ outer G := by
    have h6 : connectedComponentIn Gᶜ 0 = connectedComponentIn Gᶜ (-((R' + 1 : ℝ) : ℂ) * I) := connectedComponentIn_eq h4
    unfold outer; rw [h6]
    exact h2.subset_connectedComponentIn h3 (compl_subset_compl.2 h1)
  exact isBounded_closedBall.subset (compl_subset_comm.1 h5)

/-- **A short level gives a test function of small energy.** -/
theorem exists_ring : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : ℂ → ℝ) (_ : ContDiff ℝ 1 u) (_ : HasCompactSupport u) (_ : tsupport u ⊆ {z | 0 < z.im}) (a b : ℝ) (_ : 0 ≤ a) (_ : a < b) (Λ : Set ℂ) (_ : IsPreconnected Λ)
    (_ : Λ.Nonempty) (_ : ∀ z ∈ Λ, b ≤ u z), ∃ h : ℂ → ℝ, Test h ∧ (∀ z ∈ Λ, h z = 1) ∧ ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ h z‖ ^ 2) ≤ C * (1 + lengthInt u a b / ENNReal.ofReal (b - a)) := by
  obtain ⟨L, hL0, hL⟩ := exists_deriv_step_le
  set C₂ := ENNReal.ofReal (L ^ 2 * 12) * bumpEnergy B₀ * 72 with hC₂
  refine ⟨bumpEnergy B₁ + C₂, ENNReal.add_ne_top.2 ⟨bumpEnergy_ne_top _, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (bumpEnergy_ne_top _)) (by norm_num)⟩, fun u hu hc hs a b ha hab Λ hΛ hne hb => ?_⟩
  obtain ⟨t, ht, hcount⟩ := exists_level hu hab
  obtain ⟨x₀, hx₀⟩ := hne
  set G := inner u t x₀ with hG
  have ht0 : 0 < t := ha.trans_lt ht.1
  have h0 : t < u x₀ := ht.2.trans_le (hb x₀ hx₀)
  have hGo : IsOpen G := isOpen_inner hu.continuous
  have hΛG : Λ ⊆ G := subset_inner hΛ hx₀ fun z hz => ht.2.trans_le (hb z hz)
  have hGs : G ⊆ tsupport u := fun z hz => subset_closure (show u z ≠ 0 from (ht0.trans (inner_subset hz)).ne')
  have hGc : closure G ⊆ tsupport u := closure_minimal hGs (isClosed_tsupport u)
  have hGu : G ⊆ {z | 0 < z.im} := hGs.trans hs
  by_cases hone : ∃ i, G ⊆ ball (ctr i) (5 / 4 * sz i)
  · -- one disc
    obtain ⟨i, hi⟩ := hone
    refine ⟨bump B₁ i, test_bump₁ i, fun z hz => bump_eq_one _ _ (le_of_lt (hi (hΛG hz))), ?_⟩
    rw [lintegral_energy_bump]
    calc bumpEnergy B₁ = bumpEnergy B₁ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul' le_self_add le_self_add
  · push Not at hone
    set O := outer G with hO
    have hOc : IsClosed O := isClosed_outer hGo
    -- finitely many discs cover the boundary
    have hK : IsCompact (O ∩ closure G) := (hc.of_isClosed_subset isClosed_closure hGc).inter_left hOc
    obtain ⟨N₀, hN₀⟩ := hK.elim_finite_subcover (fun i => ball (ctr i) (3 / 4 * sz i)) (fun i => isOpen_ball) fun z hz => mem_iUnion.2 (exists_disc (hs (hGc hz.2)))
    classical
    set N := N₀.filter fun i => ∃ p ∈ O ∩ closure G, p ∈ ball (ctr i) (3 / 4 * sz i) with hN
    have hcov : ∀ p ∈ O, p ∈ closure Oᶜ → ∃ i ∈ N, p ∈ ball (ctr i) (3 / 4 * sz i) := fun p hp hpc => by
      have h1 : p ∈ O ∩ closure G := ⟨hp, mem_closure_of_boundary hp hpc⟩
      obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (hN₀ h1)
      exact ⟨i, Finset.mem_filter.2 ⟨hi, p, h1, hpi⟩, hpi⟩
    have hlev : ∀ i ∈ N, t ∈ levels u a b i := fun i hi => by
      obtain ⟨-, p, ⟨hp1, hp2⟩, hpi⟩ := Finset.mem_filter.1 hi
      refine ⟨ht, fun r hr => ?_⟩
      have him : (ctr i).im = sz i * (3 / 2) := rfl
      obtain ⟨z, hz1, hz2⟩ := exists_level_on_sphere hu.continuous h0 hGu (x := ctr i) (r := r) (R := 5 / 4 * sz i) hr.2 (by rw [him]; have := sz_pos i; linarith) hp1 hp2 ((mem_ball.1 hpi).trans hr.1) (hone i)
      exact ⟨z, hz1, hz2⟩
    have hup : closure Oᶜ ⊆ {z | 0 < z.im} := fun z hz => by
      by_contra h
      have hzO : z ∈ O := lower_subset_outer hGu (show z.im ≤ 0 from not_lt.1 h)
      exact h (hs (hGc (mem_closure_of_boundary hzO hz)))
    refine ⟨glue O N, test_glue hOc hcov (isBounded_compl_outer (hc.isBounded.subset hGs) hGu) hup, fun z hz => ?_, (energy_glue_le hOc hcov hL).trans ?_⟩
    · have : z ∉ O := fun h => outer_subset h (hΛG hz)
      unfold glue; rw [ite_eq_right this]
    · calc ENNReal.ofReal (L ^ 2 * 12) * (N.card * bumpEnergy B₀) ≤ ENNReal.ofReal (L ^ 2 * 12) * (72 * lengthInt u a b / ENNReal.ofReal (b - a) * bumpEnergy B₀) := by gcongr; exact hcount N hlev
        _ = C₂ * (lengthInt u a b / ENNReal.ofReal (b - a)) := by rw [hC₂, mul_div_assoc]; ring
        _ ≤ _ := mul_le_mul' le_add_self le_add_self

end MLC.Covering
