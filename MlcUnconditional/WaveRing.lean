import MlcUnconditional.WaveLemma

/-!
# The lift of an interval from a map of a ring

Stage 3 of `docs/plans/bounded_satellites.md`. Nothing of the external project is imported.

`V ∖ T` and `V' ∖ T'`, for `V' = f⁻¹(V)` and `T' = f⁻¹(T) ⊇ T`, are conformal rings; in their round coordinates the iterate `f` is `s ↦ s^D`, and the inclusion is an injective holomorphic map `θ` of the ring `ρ < |s| < 1` into the unit disc, of degree one on the circles (`RingMap`). For the whole plane `ρ = 0`.

* `line Λ D`: the lift `G w = w / D + Λ(s) / 2πi`, `s = exp (2πi w / D)`, `Λ = log (θ(s) / s)`, of the inclusion to the half plane; `G (w + D) = G w + 1`, and `G` is injective.
* `volume_seven_le`: the points of the strip of height `h` that `G` maps over an interval of length `7` have area at most `7 D h`.
* `exists_lift_of_map`: a `Lift` from an injective map `G` of the strip with `G (w + D) = G w + 1` and a height function `v`.
* **`exists_lift_of_radius`**: a `Lift` from `θ` and a continuous extension `m` of the radius `|θ⁻¹|` to the plane.
-/

open Set Filter Topology MeasureTheory Complex Metric
open scoped ENNReal Real

namespace MLC.Waves

open MLC.Foundations

noncomputable section

/-- The ring `ρ < |s| < 1`; for `ρ = 0` the punctured disc. -/
def ring (ρ : ℝ) : Set ℂ := {s | ρ < ‖s‖ ∧ ‖s‖ < 1}

lemma isOpen_ring (ρ : ℝ) : IsOpen (ring ρ) := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- An injective holomorphic map of the ring into the unit disc, with a logarithm of `θ(s) / s`: so its degree on the circles is one. -/
structure RingMap (ρ : ℝ) (θ Λ : ℂ → ℂ) : Prop where
  nonneg : 0 ≤ ρ
  inj : InjOn θ (ring ρ)
  lt : ∀ s ∈ ring ρ, ‖θ s‖ < 1
  logHolo : DifferentiableOn ℂ Λ (ring ρ)
  log : ∀ s ∈ ring ρ, s * exp (Λ s) = θ s

/-- The coordinate `exp (2πi w / D)`. -/
def coord (D : ℕ) (w : ℂ) : ℂ := exp (2 * π * I * (w / D))

/-- **The lift of `θ` to the half plane**, for a logarithm `Λ` of `θ(s) / s`. -/
def line (Λ : ℂ → ℂ) (D : ℕ) (w : ℂ) : ℂ := w / D + Λ (coord D w) / (2 * π * I)

lemma two_pi_I_ne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

lemma norm_exp_two_pi (z : ℂ) : ‖exp (2 * π * I * z)‖ = Real.exp (-(2 * π * z.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [mul_re, mul_im]

lemma norm_exp_lt_one {z : ℂ} (hz : 0 < z.im) : ‖exp (2 * π * I * z)‖ < 1 := by
  rw [norm_exp_two_pi, Real.exp_lt_one_iff]
  have := mul_pos Real.two_pi_pos hz
  linarith

namespace RingMap

variable {ρ : ℝ} {θ Λ : ℂ → ℂ} (T : RingMap ρ θ Λ) {D : ℕ} (hD : 0 < D)

lemma im_div (w : ℂ) : (w / (D : ℂ)).im = w.im / D := by
  rw [← ofReal_natCast, div_ofReal_im]

/-- The strip in which the coordinate has absolute value more than `ρ`. -/
lemma coord_mem {h : ℝ} (hρ : ρ ≤ Real.exp (-(2 * π * (h / D)))) (hD : 0 < D) {w : ℂ} (hw : w ∈ strip h) : coord D w ∈ ring ρ := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨hρ.trans_lt ?_, norm_exp_lt_one (by rw [im_div]; exact div_pos hw.1 hD')⟩
  rw [coord, norm_exp_two_pi, Real.exp_lt_exp, im_div, neg_lt_neg_iff]
  have : w.im / D < h / D := div_lt_div_of_pos_right hw.2 hD'
  exact mul_lt_mul_of_pos_left this Real.two_pi_pos

include T

/-- The lift covers `θ`. -/
lemma exp_line {w : ℂ} (hw : coord D w ∈ ring ρ) : exp (2 * π * I * line Λ D w) = θ (coord D w) := by
  rw [← T.log _ hw, line, mul_add, mul_div_cancel₀ _ two_pi_I_ne, exp_add]
  rfl

lemma line_im_pos {w : ℂ} (hw : coord D w ∈ ring ρ) : 0 < (line Λ D w).im := by
  have h1 : ‖exp (2 * π * I * line Λ D w)‖ < 1 := by
    rw [T.exp_line hw]
    exact T.lt _ hw
  rw [norm_exp_two_pi, Real.exp_lt_one_iff] at h1
  by_contra h
  have := mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le (not_lt.1 h)
  linarith

include hD

omit T in
lemma coord_add (w : ℂ) (m : ℤ) : coord D (w + (m : ℂ) * D) = coord D w := by
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [coord, coord, add_div, mul_div_cancel_right₀ _ hD', mul_add, exp_add, mul_comm (2 * π * I : ℂ) (m : ℂ), exp_int_mul_two_pi_mul_I, mul_one]

omit T in
/-- The lift commutes with the translations. -/
lemma line_add (w : ℂ) (m : ℤ) : line Λ D (w + (m : ℂ) * D) = line Λ D w + m := by
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [line, line, coord_add hD, add_div, mul_div_cancel_right₀ _ hD']
  ring

omit hD in
lemma line_holo {S : Set ℂ} (hS : MapsTo (coord D) S (ring ρ)) : DifferentiableOn ℂ (line Λ D) S := by
  have h1 : DifferentiableOn ℂ (coord D) S := by unfold coord; fun_prop
  exact (differentiableOn_id.div_const _).add ((T.logHolo.comp h1 hS).div_const _)

omit T in
lemma exists_add_of_coord_eq {w w' : ℂ} (h : coord D w = coord D w') : ∃ m : ℤ, w = w' + (m : ℂ) * D := by
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨m, ?_⟩
  have h1 : 2 * π * I * (w / D) = 2 * π * I * (w' / D + m) := by rw [hm]; ring
  have h2 := mul_left_cancel₀ two_pi_I_ne h1
  field_simp at h2
  rw [h2]
  ring

lemma line_inj {S : Set ℂ} (hS : MapsTo (coord D) S (ring ρ)) : InjOn (line Λ D) S := by
  intro w hw w' hw' h
  have h1 : θ (coord D w) = θ (coord D w') := by rw [← T.exp_line (hS hw), ← T.exp_line (hS hw'), h]
  obtain ⟨m, hm⟩ := exists_add_of_coord_eq hD (T.inj (hS hw) (hS hw') h1)
  rw [hm, line_add hD] at h
  have h2 : (m : ℂ) = 0 := by simpa using h
  rw [hm, h2, zero_mul, add_zero]

/-- A point that `θ` covers is in the image of the lift. -/
lemma exists_line_eq {z s : ℂ} (hs : s ∈ ring ρ) (h : exp (2 * π * I * z) = θ s) : ∃ w ∈ upper, line Λ D w = z ∧ coord D w = s := by
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hs0 : s ≠ 0 := norm_pos_iff.1 (T.nonneg.trans_lt hs.1)
  set w₀ : ℂ := D * (Complex.log s / (2 * π * I)) with hw₀
  have hc : coord D w₀ = s := by
    rw [coord, hw₀, mul_div_cancel_left₀ _ hD', mul_div_cancel₀ _ two_pi_I_ne, exp_log hs0]
  have hw₀' : 0 < w₀.im := by
    have h1 : ‖coord D w₀‖ < 1 := by rw [hc]; exact hs.2
    rw [coord, norm_exp_two_pi, Real.exp_lt_one_iff, im_div] at h1
    by_contra h2
    have h3 : w₀.im / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 h2) (Nat.cast_nonneg D)
    have := mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le h3
    linarith
  have h1 : exp (2 * π * I * z) = exp (2 * π * I * line Λ D w₀) := by rw [T.exp_line (by rw [hc]; exact hs), hc, h]
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h1
  have h2 : z = line Λ D w₀ + m := by
    have : 2 * π * I * z = 2 * π * I * (line Λ D w₀ + m) := by rw [hm]; ring
    exact mul_left_cancel₀ two_pi_I_ne this
  refine ⟨w₀ + (m : ℂ) * D, ?_, by rw [line_add hD, h2], by rw [coord_add hD, hc]⟩
  have : (w₀ + (m : ℂ) * D).im = w₀.im := by simp
  rw [upper, mem_ofPred_eq, this]
  exact hw₀'

end RingMap

/-! ### The area -/

section Area

variable {G : ℂ → ℂ} {D : ℕ} (hD : 0 < D) {h : ℝ} (hc : ContinuousOn G (strip h)) (hadd : ∀ w ∈ strip h, ∀ m : ℤ, G (w + (m : ℂ) * D) = G w + m)
include hD hc hadd

/-- The points of the strip that `G` maps over one period have area at most `D h`. -/
lemma volume_period_le (c : ℝ) : volume {w | w ∈ strip h ∧ (G w).re ∈ Ico c (c + 1)} ≤ ENNReal.ofReal (D * h) := by
  classical
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  set E : Set ℂ := {w | w ∈ strip h ∧ (G w).re ∈ Ico c (c + 1)} with hE
  have hEm : MeasurableSet E := by
    have h1 : ContinuousOn (fun w => (G w).re) (strip h) := Complex.continuous_re.comp_continuousOn hc
    have h2 : E = strip h ∩ (((strip h).piecewise (fun w => (G w).re) 0) ⁻¹' Ico c (c + 1)) := by
      ext w
      constructor
      · rintro ⟨hw, hw'⟩
        exact ⟨hw, by rw [mem_preimage, piecewise_eq_of_mem _ _ _ hw]; exact hw'⟩
      · rintro ⟨hw, hw'⟩
        rw [mem_preimage, piecewise_eq_of_mem _ _ _ hw] at hw'
        exact ⟨hw, hw'⟩
    have hsm := (isOpen_strip h).measurableSet
    rw [h2]
    refine hsm.inter (measurableSet_Ico.preimage (measurable_of_restrict_of_restrict_compl hsm ?_ ?_))
    · have : (strip h).domRestrict ((strip h).piecewise (fun w => (G w).re) 0) = (strip h).domRestrict fun w => (G w).re := funext fun w => piecewise_eq_of_mem _ _ _ w.2
      rw [this]
      exact (continuousOn_iff_continuous_domRestrict.1 h1).measurable
    · have : (strip h)ᶜ.domRestrict ((strip h).piecewise (fun w => (G w).re) 0) = fun _ => 0 := funext fun w => piecewise_eq_of_notMem _ _ _ w.2
      rw [this]
      exact measurable_const
  -- cut into pieces and move them into one rectangle
  set P : ℤ → Set ℂ := fun m => {w | w.re ∈ Ico (m * D : ℝ) ((m + 1) * D)} with hP
  have hPm : ∀ m, MeasurableSet (P m) := fun m => measurableSet_Ico.preimage Complex.measurable_re
  set S : ℤ → Set ℂ := fun m => (fun w : ℂ => w + (m : ℂ) * D) ⁻¹' (E ∩ P m) with hS
  have hSm : ∀ m, MeasurableSet (S m) := fun m => (hEm.inter (hPm m)).preimage (measurable_id.add_const _)
  have hSE : ∀ m, ∀ w ∈ S m, w ∈ Qc.closedRect 0 D 0 h ∧ (G w).re + m ∈ Ico c (c + 1) := by
    rintro m w ⟨⟨h1, h2⟩, h3⟩
    simp only [strip, mem_ofPred_eq, add_im, mul_im, intCast_re, natCast_im, mul_zero, intCast_im, zero_mul, add_zero] at h1
    simp only [hP, mem_ofPred_eq, add_re, mul_re, intCast_re, natCast_re, intCast_im, zero_mul, sub_zero, mem_Ico] at h3
    have hws : w ∈ strip h := by simpa [strip] using h1
    rw [hadd w hws] at h2
    refine ⟨⟨⟨by linarith [h3.1], by nlinarith [h3.2]⟩, h1.1.le, h1.2.le⟩, by simpa using h2⟩
  have hSd : Pairwise (Function.onFun Disjoint S) := by
    intro m n hmn
    refine disjoint_left.2 fun w hm hn => hmn ?_
    have h1 := (hSE m w hm).2
    have h2 := (hSE n w hn).2
    have h3 : (m : ℝ) < n + 1 := by linarith [h1.2, h2.1, h1.1, h2.2]
    have h4 : (n : ℝ) < m + 1 := by linarith [h1.2, h2.1, h1.1, h2.2]
    have h5 : m < n + 1 := by exact_mod_cast h3
    have h6 : n < m + 1 := by exact_mod_cast h4
    omega
  have hcov : E ⊆ ⋃ m, E ∩ P m := fun w hw => by
    refine mem_iUnion.2 ⟨⌊w.re / D⌋, hw, ?_, ?_⟩
    · have := Int.floor_le (w.re / D)
      rwa [le_div_iff₀ hD'] at this
    · have := Int.lt_floor_add_one (w.re / D)
      rwa [div_lt_iff₀ hD'] at this
  calc volume E ≤ ∑' m, volume (E ∩ P m) := (measure_mono hcov).trans (measure_iUnion_le _)
    _ = ∑' m, volume (S m) := by
        congr 1
        ext m
        exact (measure_preimage_add_right volume _ _).symm
    _ = volume (⋃ m, S m) := (measure_iUnion hSd hSm).symm
    _ ≤ volume (Qc.closedRect 0 D 0 h) := measure_mono (iUnion_subset fun m w hw => (hSE m w hw).1)
    _ ≤ ENNReal.ofReal (D * h) := by rw [Qc.volume_closedRect, sub_zero, sub_zero, ENNReal.ofReal_mul hD'.le]

/-- The points of the strip that `G` maps over an interval of length at most `7`. -/
lemma volume_seven_le {c d : ℝ} (hcd : d ≤ c + 7) : volume {w | w ∈ strip h ∧ (G w).re ∈ Ioo c d} ≤ ENNReal.ofReal (7 * (D * h)) := by
  have hsub : {w | w ∈ strip h ∧ (G w).re ∈ Ioo c d} ⊆ ⋃ i ∈ Finset.range 7, {w | w ∈ strip h ∧ (G w).re ∈ Ico (c + i) (c + i + 1)} := by
    rintro w ⟨hw, hw1, hw2⟩
    have h0 : 0 ≤ (G w).re - c := by linarith
    refine mem_iUnion₂.2 ⟨⌊(G w).re - c⌋₊, Finset.mem_range.2 ((Nat.floor_lt h0).2 (by push_cast; linarith)), hw, ?_, ?_⟩
    · linarith [Nat.floor_le h0]
    · linarith [Nat.lt_floor_add_one ((G w).re - c)]
  calc _ ≤ ∑ i ∈ Finset.range 7, volume {w | w ∈ strip h ∧ (G w).re ∈ Ico (c + i) (c + i + 1)} := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _i ∈ Finset.range 7, ENNReal.ofReal (D * h) := Finset.sum_le_sum fun i _ => volume_period_le hD hc hadd (c + i)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]; norm_num

end Area

/-! ### The lift -/

/-- **The lift from a map of the strip.** `G` is an injective map of the strip into the half plane with `G (w + D) = G w + 1`, and `v` is a continuous function with `v (G w) = im w`, whose values lie in `(0, h)` only on the image of `G`. -/
theorem exists_lift_of_map {G : ℂ → ℂ} {v : ℂ → ℝ} {D : ℕ} (hD : 0 < D) {κ h a b a₁ b₁ a₂ b₂ : ℝ} (hκh : κ < h) (hab : b ≤ a + 1)
    (hGh : DifferentiableOn ℂ G (strip h)) (hGi : InjOn G (strip h)) (hGu : MapsTo G (strip h) upper) (hadd : ∀ w ∈ strip h, ∀ m : ℤ, G (w + (m : ℂ) * D) = G w + m)
    (hvG : ∀ w ∈ strip h, v (G w) = w.im) (hvm : ∀ z ∈ upper, 0 < v z → v z < h → z ∈ G '' strip h) (hvc : ContinuousOn v upper) (hv0 : ∀ x : ℝ, Tendsto v (𝓝[upper] (x : ℂ)) (𝓝 0))
    (hconn : IsPreconnected {z | z ∈ upper ∧ κ < v z}) (hmeet : ∃ z ∈ upper, κ < v z ∧ κ < z.im)
    (land₁ : ∀ τ ∈ Ioo a₁ b₁, ∃ t ∈ Ioo a b, Tendsto G (𝓝[strip h] (τ : ℂ)) (𝓝 (t : ℂ)))
    (land₂ : ∀ τ ∈ Ioo a₂ b₂, ∃ t ∈ Ioo a b, Tendsto G (𝓝[strip h] (τ : ℂ)) (𝓝 (t : ℂ)))
    (hull : 1 ≤ max b₁ b₂ - min a₁ a₂) : Nonempty (Lift κ h (7 * (D * h)) a b a₁ b₁ a₂ b₂) := by
  set F := Function.invFunOn G (strip h) with hF
  have hFG : ∀ w ∈ strip h, F (G w) = w := fun w hw => hGi.leftInvOn_invFunOn hw
  have hFi : InjOn F (G '' strip h) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    rw [hFG x hx, hFG y hy] at he
    rw [he]
  have hFim : F '' (G '' strip h) = strip h := by
    rw [← image_comp]
    exact (image_congr fun w hw => hFG w hw).trans (image_id _)
  -- the inverse of `F` is `G`
  have hback : ∀ w ∈ strip h, Function.invFunOn F (G '' strip h) w = G w := fun w hw => by
    have h1 := hFi.leftInvOn_invFunOn (mem_image_of_mem G hw)
    rwa [hFG w hw] at h1
  have hland : ∀ {τ : ℝ} {t : ℂ}, Tendsto G (𝓝[strip h] (τ : ℂ)) (𝓝 t) → Tendsto (Function.invFunOn F (G '' strip h)) (𝓝[strip h] (τ : ℂ)) (𝓝 t) := fun ht =>
    ht.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using (hback w hw).symm)
  refine ⟨⟨G '' strip h, F, v, hκh, TauCeti.isOpen_image_of_differentiableOn_of_injOn (isOpen_strip h) hGh hGi, image_subset_iff.2 hGu, hGh.invFunOn (isOpen_strip h) hGi, hFi, hFim, ?_, hvm, hvc, hv0, hconn, hmeet,
    fun τ hτ => ?_, fun τ hτ => ?_, hull, ?_⟩⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [hvG w hw, hFG w hw]
  · obtain ⟨t, ht, hlt⟩ := land₁ τ hτ
    exact ⟨t, ht, hland hlt⟩
  · obtain ⟨t, ht, hlt⟩ := land₂ τ hτ
    exact ⟨t, ht, hland hlt⟩
  · refine (measure_mono ?_).trans (volume_seven_le hD hGh.continuousOn hadd (c := a - 3) (d := b + 3) (by linarith))
    rintro _ ⟨_, ⟨⟨w, hw, rfl⟩, hwr⟩, rfl⟩
    rw [hFG w hw]
    exact ⟨hw, hwr⟩

/-- **The lift from a ring.** `m` is the radius of the preimage under `θ`, extended to the plane: `≥ 1` or at most the inner radius off the image. -/
theorem exists_lift_of_radius {ρ : ℝ} {θ Λ : ℂ → ℂ} (T : RingMap ρ θ Λ) {D : ℕ} (hD : 0 < D) {κ h a b a₁ b₁ a₂ b₂ : ℝ} (hκh : κ < h) (hab : b ≤ a + 1)
    (hρ : ρ ≤ Real.exp (-(2 * π * (h / D)))) {m : ℂ → ℝ} (hmc : ContinuousOn m {0}ᶜ) (hm0 : ∀ t, t ≠ 0 → 0 < m t) (hmθ : ∀ s ∈ ring ρ, m (θ s) = ‖s‖)
    (hmem : ∀ t, t ≠ 0 → Real.exp (-(2 * π * (h / D))) < m t → m t < 1 → t ∈ θ '' ring ρ) (hm1 : ∀ t, ‖t‖ = 1 → m t = 1)
    (hconn : IsPreconnected {z | z ∈ upper ∧ κ < -(D / (2 * π)) * Real.log (m (exp (2 * π * I * z)))}) (hmeet : ∃ z ∈ upper, κ < -(D / (2 * π)) * Real.log (m (exp (2 * π * I * z))) ∧ κ < z.im)
    (land₁ : ∀ τ ∈ Ioo a₁ b₁, ∃ t ∈ Ioo a b, Tendsto (line Λ D) (𝓝[strip h] (τ : ℂ)) (𝓝 (t : ℂ)))
    (land₂ : ∀ τ ∈ Ioo a₂ b₂, ∃ t ∈ Ioo a b, Tendsto (line Λ D) (𝓝[strip h] (τ : ℂ)) (𝓝 (t : ℂ)))
    (hull : 1 ≤ max b₁ b₂ - min a₁ a₂) : Nonempty (Lift κ h (7 * (D * h)) a b a₁ b₁ a₂ b₂) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hpi := Real.two_pi_pos
  set G := line Λ D with hG
  have hS : MapsTo (coord D) (strip h) (ring ρ) := fun w hw => RingMap.coord_mem hρ hD hw
  have hGh : DifferentiableOn ℂ G (strip h) := T.line_holo hS
  have hGi : InjOn G (strip h) := T.line_inj hD hS
  have hGu : MapsTo G (strip h) upper := fun w hw => T.line_im_pos (hS hw)
  -- the height after `F`
  set v : ℂ → ℝ := fun z => -(D / (2 * π)) * Real.log (m (exp (2 * π * I * z))) with hv
  have hvs : ∀ (w : ℂ) (z : ℂ), coord D w ∈ ring ρ → exp (2 * π * I * z) = θ (coord D w) → v z = w.im := fun w z hw he => by
    simp only [hv]
    rw [he, hmθ _ hw, coord, norm_exp_two_pi, Real.log_exp, RingMap.im_div]
    field_simp
  have hvG : ∀ w ∈ strip h, v (G w) = w.im := fun w hw => hvs w _ (hS hw) (T.exp_line (hS hw))
  have hvc : Continuous v := by
    refine continuous_const.mul (Continuous.log ?_ fun z => (hm0 _ (exp_ne_zero _)).ne')
    exact hmc.comp_continuous (by fun_prop) fun z => exp_ne_zero _
  have hvreal : ∀ x : ℝ, v x = 0 := fun x => by
    have h1 : ‖exp (2 * π * I * (x : ℂ))‖ = 1 := by rw [norm_exp_two_pi]; simp
    simp [hv, hm1 _ h1]
  refine exists_lift_of_map hD hκh hab hGh hGi hGu (fun w _ m => RingMap.line_add hD w m) hvG (fun z _ hz1 hz2 => ?_) hvc.continuousOn (fun x => ?_) hconn hmeet land₁ land₂ hull
  · set t := exp (2 * π * I * z) with ht
    have ht0 : t ≠ 0 := exp_ne_zero _
    have hmt := hm0 t ht0
    have hz1' : 0 < -(D / (2 * π)) * Real.log (m t) := hz1
    have hz2' : -(D / (2 * π)) * Real.log (m t) < h := hz2
    have hq : 0 < D / (2 * π) := div_pos hD' hpi
    have h1 : m t < 1 := by
      by_contra hcon
      have := Real.log_nonneg (not_lt.1 hcon)
      nlinarith
    have h2 : Real.exp (-(2 * π * (h / D))) < m t := by
      rw [← Real.lt_log_iff_exp_lt hmt]
      have h3 : 2 * π * (h / D) = h / (D / (2 * π)) := by field_simp
      rw [h3, neg_lt, lt_div_iff₀ hq]
      linarith
    obtain ⟨s, hs, hst⟩ := hmem t ht0 h2 h1
    obtain ⟨w, hw, hw', hws⟩ := T.exists_line_eq hD hs hst.symm
    have h3 : v z = w.im := hvs w z (by rw [hws]; exact hs) (by rw [hws]; exact hst.symm)
    exact ⟨w, ⟨hw, h3 ▸ hz2⟩, hw'⟩
  · have := (hvc.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := upper))
    rwa [hvreal] at this

end

end MLC.Waves
