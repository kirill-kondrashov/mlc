import MlcUnconditional.CompareCovers
import MlcUnconditional.HalfDiscs
import MlcUnconditional.RayLifts
import Mlc.Research.Wave.WDYQuadratic

/-!
# Lifts under iterates of `z² + c`

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "The return map of a bush". No code of Kurik, no result of Jaswal.

* `exists_iter_lift`, `iter_lift_unique`: a holomorphic function on the half plane that avoids the critical values of `f ^ q` has a lift under `f ^ q` with a given value at one point, and only one.
* `exists_lift_period`: if the function is invariant under the dilation by `l`, the lift is invariant under a power of it.
* **`arg_lt_of_lift`**: the lift to the annular covering decreases the argument strictly, unless the map is onto.
-/

open Set Filter Topology Metric Complex MeasureTheory

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

variable {c : ℂ}

lemma upper_conn : IsPreconnected upper := (convex_halfSpace_im_gt 0).isPreconnected

lemma upper_sc : IsSimplyConnected upper := MLC.Foundations.Riem.isSimplyConnected_of_convex (convex_halfSpace_im_gt 0) ⟨I, by simp [upper]⟩

/-- **A square root with a given value.** -/
lemma exists_root_from {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upper) (hc : ∀ z ∈ upper, h z ≠ c) {a y : ℂ} (ha : a ∈ upper) (hy : fc c y = h a) : ∃ S : ℂ → ℂ, DifferentiableOn ℂ S upper ∧ (∀ z ∈ upper, fc c (S z) = h z) ∧ S a = y := by
  obtain ⟨S, s1, s2⟩ := MLC.Foundations.Riem.exists_sqrt_of_isSimplyConnected isOpen_upper upper_sc (hh.sub_const c) fun z hz => sub_ne_zero.2 (hc z hz)
  have s3 : ∀ z ∈ upper, fc c (S z) = h z := fun z hz => by rw [fc_eq, s2 z hz]; ring
  have h1 : S a = y ∨ S a = -y := by
    have h2 : fc c (S a) = fc c y := by rw [s3 a ha, hy]
    rw [fc_eq, fc_eq, add_left_inj] at h2
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h2
  rcases h1 with h1 | h1
  · exact ⟨S, s1, s3, h1⟩
  · exact ⟨fun z => -S z, s1.neg, fun z hz => by rw [fc_neg]; exact s3 z hz, by show -S a = y; rw [h1, neg_neg]⟩

lemma fc_zero' : fc c 0 = c := by rw [fc_eq]; ring

/-- **A lift under the iterate with a given value.** -/
theorem exists_iter_lift (q : ℕ) : ∀ {h : ℂ → ℂ}, DifferentiableOn ℂ h upper → (∀ j, 1 ≤ j → j ≤ q → ∀ z ∈ upper, h z ≠ (fc c)^[j] 0) → ∀ {a y : ℂ}, a ∈ upper → (fc c)^[q] y = h a →
    ∃ S : ℂ → ℂ, DifferentiableOn ℂ S upper ∧ (∀ z ∈ upper, (fc c)^[q] (S z) = h z) ∧ S a = y := by
  induction q with
  | zero => exact fun {h} hh _ {a y} _ hy => ⟨h, hh, fun _ _ => rfl, hy.symm⟩
  | succ q ih =>
    intro h hh hav a y ha hy
    obtain ⟨S₁, t1, t2, t3⟩ := ih hh (fun j h1 h2 => hav j h1 (by omega)) (y := fc c y) ha (by rw [← Function.iterate_succ_apply]; exact hy)
    have t4 : ∀ z ∈ upper, S₁ z ≠ c := fun z hz e => hav (q + 1) (by omega) le_rfl z hz (by rw [← t2 z hz, e, Function.iterate_succ_apply, fc_zero'])
    obtain ⟨S, s1, s2, s3⟩ := exists_root_from t1 t4 ha t3.symm
    exact ⟨S, s1, fun z hz => by rw [Function.iterate_succ_apply, s2 z hz]; exact t2 z hz, s3⟩

lemma deriv_iter_ne {q : ℕ} {h : ℂ → ℂ} (hav : ∀ j, 1 ≤ j → j ≤ q → ∀ z ∈ upper, h z ≠ (fc c)^[j] 0) {S : ℂ → ℂ} (hS : ∀ z ∈ upper, (fc c)^[q] (S z) = h z) {z : ℂ} (hz : z ∈ upper) : deriv (fc c)^[q] (S z) ≠ 0 := fun h0 => by
  obtain ⟨j, hj, e⟩ := (Research.WDY.deriv_iterate_fc_eq_zero_iff c q (S z)).1 h0
  refine hav (q - j) (by omega) (by omega) z hz ?_
  rw [← hS z hz, ← e, ← Function.iterate_add_apply]; congr 2; omega

/-- **The lift is unique.** -/
theorem iter_lift_unique {q : ℕ} {h : ℂ → ℂ} (hav : ∀ j, 1 ≤ j → j ≤ q → ∀ z ∈ upper, h z ≠ (fc c)^[j] 0) {S S' : ℂ → ℂ} (h1 : DifferentiableOn ℂ S upper) (h2 : DifferentiableOn ℂ S' upper) (e1 : ∀ z ∈ upper, (fc c)^[q] (S z) = h z) (e2 : ∀ z ∈ upper, (fc c)^[q] (S' z) = h z)
    {a : ℂ} (ha : a ∈ upper) (e : S a = S' a) : EqOn S S' upper := by
  have hs := (((differentiable_fc c).iterate q).analyticAt (S a)).hasStrictDerivAt.eventually_left_inverse (deriv_iter_ne hav e1 ha)
  have c1 : Tendsto S (𝓝 a) (𝓝 (S a)) := (h1.differentiableAt (isOpen_upper.mem_nhds ha)).continuousAt
  have c2 : Tendsto S' (𝓝 a) (𝓝 (S a)) := by rw [e]; exact (h2.differentiableAt (isOpen_upper.mem_nhds ha)).continuousAt
  refine (h1.analyticOnNhd isOpen_upper).eqOn_of_preconnected_of_eventuallyEq (h2.analyticOnNhd isOpen_upper) upper_conn ha ?_
  filter_upwards [c1.eventually hs, c2.eventually hs, isOpen_upper.mem_nhds ha] with z k1 k2 hz
  rw [← k1, ← k2, e1 z hz, e2 z hz]

/-- The fibres of the iterates are finite. -/
lemma finite_iter_fiber (q : ℕ) : ∀ w : ℂ, {y | (fc c)^[q] y = w}.Finite := by
  induction q with
  | zero => exact fun w => (finite_singleton w).subset fun y hy => hy
  | succ q ih =>
    intro w
    have h1 : ∀ v : ℂ, {y | fc c y = v}.Finite := fun v => by
      obtain ⟨s, hs⟩ := exists_fc_eq c v
      refine ((finite_singleton (-s)).insert s).subset fun y hy => ?_
      have h2 : fc c y = fc c s := by rw [hs]; exact hy
      rw [fc_eq, fc_eq, add_left_inj] at h2
      exact sq_eq_sq_iff_eq_or_eq_neg.1 h2
    refine ((ih w).biUnion fun v _ => h1 v).subset fun y hy => ?_
    exact mem_iUnion₂.2 ⟨fc c y, by show (fc c)^[q] (fc c y) = w; rw [← Function.iterate_succ_apply]; exact hy, rfl⟩

/-- **The lift is invariant under a power of the dilation.** -/
theorem exists_lift_period {q : ℕ} {h : ℂ → ℂ} (hav : ∀ j, 1 ≤ j → j ≤ q → ∀ z ∈ upper, h z ≠ (fc c)^[j] 0) {l : ℝ} (hl : 1 < l) (hhl : ∀ z ∈ upper, h (l * z) = h z) {S : ℂ → ℂ} (hS : DifferentiableOn ℂ S upper) (e : ∀ z ∈ upper, (fc c)^[q] (S z) = h z) :
    ∃ lam : ℝ, 1 < lam ∧ ∀ z ∈ upper, S (lam * z) = S z := by
  have hl0 : 0 < l := one_pos.trans hl
  have hpow : ∀ (n : ℕ), ∀ z ∈ upper, h (((l ^ n : ℝ) : ℂ) * z) = h z := fun n => by
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      have e1 : ((l ^ (n + 1) : ℝ) : ℂ) * z = l * (((l ^ n : ℝ) : ℂ) * z) := by push_cast; ring
      rw [e1, hhl _ (dil_mem (pow_pos hl0 n) hz), ih z hz]
  have hdm : ∀ (n : ℕ) {z : ℂ}, z ∈ upper → ((l ^ n : ℝ) : ℂ) * z ∈ upper := fun n z hz => dil_mem (pow_pos hl0 n) hz
  -- the values at the points over one point
  have hI : I ∈ upper := I_mem_upper
  obtain ⟨m, -, n, -, hmn, e2⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo (s := (univ : Set ℕ)) (f := fun n : ℕ => S (((l ^ n : ℝ) : ℂ) * I)) (fun n _ => show S (((l ^ n : ℝ) : ℂ) * I) ∈ {y | (fc c)^[q] y = h I} by
    show (fc c)^[q] (S _) = h I
    rw [e _ (hdm n hI), hpow n I hI]) (finite_iter_fiber q (h I))
  wlog hlt : m < n generalizing m n
  · exact this n m (Ne.symm hmn) e2.symm (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hmn))
  refine ⟨l ^ (n - m), one_lt_pow₀ hl (by omega), fun z hz => ?_⟩
  -- the two lifts
  have h1 : DifferentiableOn ℂ (fun z => S (((l ^ m : ℝ) : ℂ) * z)) upper := hS.comp (by fun_prop) fun z hz => hdm m hz
  have h2 : DifferentiableOn ℂ (fun z => S (((l ^ n : ℝ) : ℂ) * z)) upper := hS.comp (by fun_prop) fun z hz => hdm n hz
  have h3 := iter_lift_unique hav h1 h2 (fun z hz => by rw [e _ (hdm m hz), hpow m z hz]) (fun z hz => by rw [e _ (hdm n hz), hpow n z hz]) hI e2
  have hz' : (((l ^ m)⁻¹ : ℝ) : ℂ) * z ∈ upper := dil_mem (inv_pos.2 (pow_pos hl0 m)) hz
  have h4 := h3 hz'
  dsimp only at h4
  have hm0 : l ^ m ≠ 0 := (pow_pos hl0 m).ne'
  rw [← mul_assoc, ← mul_assoc, ← ofReal_mul, ← ofReal_mul, mul_inv_cancel₀ hm0, ofReal_one, one_mul, ← pow_sub₀ l hl0.ne' (by omega : m ≤ n)] at h4
  exact h4.symm

/-- **The argument decreases strictly.** -/
theorem arg_lt_of_lift {J : ℂ → ℂ} (hJ : DifferentiableOn ℂ J upper) (hm : MapsTo J upper upper) (hc : ∀ θ > 0, ∃ θ' > 0, ∀ z ∈ upper, arg z < θ' → arg (J z) < θ) (hno : ¬ ∃ τ : ℝ, 0 < τ ∧ ∀ z ∈ upper, J z = τ * z) {z : ℂ} (hz : z ∈ upper) : arg (J z) < arg z := by
  refine lt_of_le_of_ne (arg_le_of_collars hJ hm hc hz) fun h => hno ?_
  have hne : ∀ {w : ℂ}, w ∈ upper → w ≠ 0 := fun hw => slitPlane_ne_zero (upper_subset_slit hw)
  set F : ℂ → ℂ := fun w => J w / w with hF
  have hFd : DifferentiableOn ℂ F upper := hJ.div differentiableOn_id fun w hw => hne hw
  have hFarg : ∀ w ∈ upper, arg (F w) = arg (J w) - arg w := fun w hw => by
    have h1 := arg_mem (hm hw)
    have h2 := arg_mem hw
    have h3 : (arg (J w) - arg w : ℝ) ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    rw [← Real.Angle.toReal_coe_eq_self_iff_mem_Ioc] at h3
    rw [← h3, ← arg_coe_angle_toReal_eq_arg, arg_div_coe_angle (hne (hm hw)) (hne hw), Real.Angle.coe_sub]
  have hFim : ∀ w ∈ upper, (F w).im ≤ 0 := fun w hw => by
    have h1 := hFarg w hw
    have h2 := arg_le_of_collars hJ hm hc hw
    by_contra hpos
    rw [not_le] at hpos
    have h3 : 0 < arg (F w) := (arg_mem (show F w ∈ upper from hpos)).1
    linarith
  rcases (hFd.analyticOnNhd isOpen_upper).is_constant_or_isOpen upper_conn with ⟨w, hw⟩ | hop
  · -- constant
    have h1 : arg w = 0 := by rw [← hw z hz, hFarg z hz, h, sub_self]
    have hw0 : w ≠ 0 := by rw [← hw z hz]; exact div_ne_zero (hne (hm hz)) (hne hz)
    refine ⟨‖w‖, norm_pos_iff.2 hw0, fun u hu => ?_⟩
    have h2 : (‖w‖ : ℂ) = w := by rw [← norm_mul_exp_arg_mul_I w, h1]; simp
    rw [h2, ← hw u hu, hF]; exact (div_mul_cancel₀ _ (hne hu)).symm
  · exfalso
    have h1 : IsOpen (F '' upper) := hop upper Subset.rfl isOpen_upper
    have h2 : F z ∈ F '' upper := ⟨z, hz, rfl⟩
    have h3 : arg (F z) = 0 := by rw [hFarg z hz, h, sub_self]
    have h4 : (F z).im = 0 := (arg_eq_zero_iff.1 h3).2
    obtain ⟨ε, hε, h5⟩ := Metric.isOpen_iff.1 h1 _ h2
    obtain ⟨u, hu, e⟩ := h5 (show F z + (ε / 2 : ℝ) * I ∈ ball (F z) ε by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
    have h6 := hFim u hu
    rw [e, add_im, h4, im_ofReal_mul, I_im] at h6
    linarith

end

end MLC.Waves
