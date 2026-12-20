import Mlc.Foundations.FDynConj

/-!
# The Chebyshev parameter `c = -2`: filled Julia set, Böttcher coordinate and rays

* The orbit of `u + u⁻¹` under `f_{-2}` is `u^(2^n) + u^(-2^n)` (`neg_two_orbit_joukowski`), so for
  `‖u‖ > 1` it is unbounded (`neg_two_not_boundedOrbit_of_one_lt`). Every point of the plane is
  `u + u⁻¹` for some `u` with `‖u‖ ≥ 1`; the points of `K(-2)` have `‖u‖ = 1`
  (`neg_two_exists_unit_of_mem_K`), so the filled Julia set is the interval `[-2, 2]`
  (`neg_two_K_eq`) and has no interior (`neg_two_interior_K`); `-2 ∈ M` (`neg_two_mem_mandelbrot`).
* The Joukowski map `w ↦ w + w⁻¹` is an inverse Böttcher coordinate of `f_{-2}`
  (`isInvBottcher_joukowski`), so by uniqueness it is `psiU (-2)` on `{‖w‖ > 1}`
  (`psiU_neg_two`), and the dynamical ray of angle `θ` of `f_{-2}` lands at `2 cos 2πθ`
  (`dynRay_neg_two_lands`).
-/

namespace MLC.Research

open MLC.Quadratic Complex Topology Filter Set Metric

noncomputable section

/-- The Joukowski form of the orbit of `c = -2`: `f_{-2}(u + u⁻¹) = u² + u⁻²`. -/
theorem neg_two_orbit_joukowski {u : ℂ} (hu : u ≠ 0) (n : ℕ) :
    orbit (-2) (u + u⁻¹) n = u ^ (2 ^ n) + (u ^ (2 ^ n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbit_succ, ih]
    simp only [fc]
    have hv : u ^ (2 ^ n) ≠ 0 := pow_ne_zero _ hu
    rw [pow_succ 2 n, pow_mul]
    field_simp
    ring

/-- A point `u + u⁻¹` with `‖u‖ > 1` has an unbounded orbit under `f_{-2}`. -/
theorem neg_two_not_boundedOrbit_of_one_lt {u : ℂ} (hu : 1 < ‖u‖) :
    ¬ boundedOrbit (-2) (u + u⁻¹) := by
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; linarith
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + 1) / (‖u‖ - 1))
  have h1 := hM n
  rw [neg_two_orbit_joukowski hu0] at h1
  set v := u ^ (2 ^ n) with hv
  have hvn : ‖v‖ = ‖u‖ ^ (2 ^ n) := by rw [hv, norm_pow]
  have hbern : 1 + (2 ^ n : ℕ) * (‖u‖ - 1) ≤ ‖u‖ ^ (2 ^ n) := by
    have := one_add_mul_le_pow (a := ‖u‖ - 1) (by linarith) (2 ^ n)
    simpa using this
  have hn2 : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hpos : 0 < ‖u‖ - 1 := by linarith
  have hv1 : 1 ≤ ‖v‖ := by
    rw [hvn]; exact one_le_pow₀ hu.le
  have hinv : ‖v⁻¹‖ ≤ 1 := by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ hv1
  have hlow : ‖v‖ - 1 ≤ ‖v + v⁻¹‖ := by
    have := norm_sub_norm_le v (-v⁻¹)
    rw [norm_neg, sub_neg_eq_add] at this
    linarith
  have h3 : (M + 1) < n * (‖u‖ - 1) := by
    have := (div_lt_iff₀ hpos).1 hn
    linarith
  have h4 : (n : ℝ) * (‖u‖ - 1) ≤ ((2 ^ n : ℕ) : ℝ) * (‖u‖ - 1) :=
    mul_le_mul_of_nonneg_right hn2 hpos.le
  linarith

/-- Every point of the filled Julia set of `-2` is `u + ū` for a point `u` of the unit circle. -/
theorem neg_two_exists_unit_of_mem_K {z : ℂ} (hz : z ∈ K (-2)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ z = u + (starRingEnd ℂ) u := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 4) (by norm_num : 0 < 2)
  set w : ℂ := (z + s) / 2 with hw
  have hww : w * ((z - s) / 2) = 1 := by
    rw [hw]; field_simp; linear_combination (-1 : ℂ) * hs
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hww
  have hw' : (z - s) / 2 = w⁻¹ := eq_inv_of_mul_eq_one_right hww
  have hzw : z = w + w⁻¹ := by
    rw [← hw', hw]; ring
  obtain ⟨u, hu1, hzu⟩ : ∃ u : ℂ, 1 ≤ ‖u‖ ∧ z = u + u⁻¹ := by
    by_cases h : 1 ≤ ‖w‖
    · exact ⟨w, h, hzw⟩
    · refine ⟨w⁻¹, ?_, by rw [hzw, inv_inv, add_comm]⟩
      rw [norm_inv]
      have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
      exact (one_le_inv₀ hnw).2 (not_le.1 h).le
  have hnorm : ‖u‖ = 1 := by
    refine le_antisymm (not_lt.1 fun h => ?_) hu1
    rw [hzu] at hz
    exact neg_two_not_boundedOrbit_of_one_lt h hz
  have hinv : u⁻¹ = (starRingEnd ℂ) u := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; simp
  exact ⟨u, hnorm, by rw [hzu, hinv]⟩

/-- Every point of the filled Julia set of `-2` is real. -/
theorem neg_two_im_eq_zero_of_mem_K {z : ℂ} (hz : z ∈ K (-2)) : z.im = 0 := by
  obtain ⟨u, -, hzu⟩ := neg_two_exists_unit_of_mem_K hz
  rw [hzu]
  simp

/-- Every point of the filled Julia set of `-2` lies in `[-2, 2]`. -/
theorem neg_two_abs_re_le_two_of_mem_K {z : ℂ} (hz : z ∈ K (-2)) : |z.re| ≤ 2 := by
  obtain ⟨u, hu, hzu⟩ := neg_two_exists_unit_of_mem_K hz
  have h1 : |u.re| ≤ 1 := hu ▸ Complex.abs_re_le_norm u
  have h2 : z.re = 2 * u.re := by rw [hzu]; simp; ring
  rw [h2, abs_mul, abs_two]
  linarith

/-- The filled Julia set of `-2` has no interior. -/
theorem neg_two_interior_K : interior (K (-2)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  have h0 : z.im = 0 := neg_two_im_eq_zero_of_mem_K (interior_subset hz)
  have hmem : z + ((ε / 2 : ℝ) : ℂ) * I ∈ ball z ε := by
    rw [mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith
  have h1 := neg_two_im_eq_zero_of_mem_K (interior_subset (hball hmem))
  simp [h0] at h1
  linarith

/-- A real point of `[-2, 2]` has a bounded orbit under `f_{-2}`. -/
theorem neg_two_ofReal_mem_K {r : ℝ} (hr : |r| ≤ 2) : (r : ℂ) ∈ K (-2) := by
  have key : ∀ n : ℕ, ∃ s : ℝ, |s| ≤ 2 ∧ orbit (-2) (r : ℂ) n = (s : ℂ) := by
    intro n
    induction n with
    | zero => exact ⟨r, hr, rfl⟩
    | succ n ih =>
      obtain ⟨s, hs, hsn⟩ := ih
      refine ⟨s ^ 2 - 2, ?_, ?_⟩
      · rw [abs_le] at hs ⊢
        constructor <;> nlinarith [sq_nonneg s]
      · rw [orbit_succ, hsn]
        simp [fc]
        ring
  refine ⟨2, fun n => ?_⟩
  obtain ⟨s, hs, h⟩ := key n
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  exact hs

/-- The critical value `-2` is a parameter of the Mandelbrot set. -/
theorem neg_two_mem_mandelbrot : (-2 : ℂ) ∈ MandelbrotSet := by
  have := neg_two_ofReal_mem_K (r := 0) (by simp)
  simpa [K, MandelbrotSet] using this

/-- **The filled Julia set of `-2` is the interval `[-2, 2]`.** -/
theorem neg_two_K_eq : K (-2) = ((↑) : ℝ → ℂ) '' Icc (-2 : ℝ) 2 := by
  ext z
  constructor
  · intro hz
    refine ⟨z.re, abs_le.1 (neg_two_abs_re_le_two_of_mem_K hz) |> fun h => ⟨h.1, h.2⟩, ?_⟩
    exact Complex.ext (by simp) (by simp [neg_two_im_eq_zero_of_mem_K hz])
  · rintro ⟨r, hr, rfl⟩
    exact neg_two_ofReal_mem_K (abs_le.2 ⟨hr.1, hr.2⟩)

/-! ## The Böttcher coordinate and the rays of `f_{-2}` -/

lemma norm_inv_lt_one_of_one_lt {w : ℂ} (hw : 1 < ‖w‖) : ‖w⁻¹‖ < 1 := by
  rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw

/-- **The Joukowski map is an inverse Böttcher coordinate of `f_{-2}`.** -/
theorem isInvBottcher_joukowski : IsInvBottcher (-2) (fun w => w + w⁻¹) := by
  have hne : ∀ w : ℂ, 1 < ‖w‖ → w ≠ 0 := fun w hw h => by rw [h, norm_zero] at hw; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact (differentiableAt_id.add (differentiableAt_inv (hne w hw))).differentiableWithinAt
  · intro w hw
    exact neg_two_not_boundedOrbit_of_one_lt hw
  · intro w hw
    have hw0 := hne w hw
    set r := ‖w‖
    have hr0 : 0 < r := by linarith
    have hlogr : 0 < Real.log r := Real.log_pos hw
    -- `‖v + v⁻¹‖` is between `(1 - 1/r) ‖v‖` and `2 ‖v‖` for `v = w^(2^n)`
    have hbounds : ∀ n : ℕ, (1 - r⁻¹) * r ^ (2 ^ n) ≤ ‖orbit (-2) (w + w⁻¹) n‖ ∧
        ‖orbit (-2) (w + w⁻¹) n‖ ≤ 2 * r ^ (2 ^ n) := by
      intro n
      rw [neg_two_orbit_joukowski hw0]
      set v := w ^ (2 ^ n)
      have hv : ‖v‖ = r ^ (2 ^ n) := norm_pow _ _
      have hrv : r ≤ ‖v‖ := by
        rw [hv]; exact le_self_pow₀ hw.le (pow_ne_zero _ two_ne_zero)
      have hv1 : 1 < ‖v‖ := lt_of_lt_of_le hw hrv
      have hinv : ‖v⁻¹‖ ≤ 1 := (norm_inv_lt_one_of_one_lt hv1).le
      constructor
      · have h1 := norm_sub_norm_le v (-v⁻¹)
        rw [norm_neg, sub_neg_eq_add] at h1
        have h2 : r⁻¹ * ‖v‖ ≥ 1 := by
          rw [ge_iff_le, inv_mul_eq_div, le_div_iff₀ hr0, one_mul]; exact hrv
        rw [← hv]; nlinarith
      · have := norm_add_le v v⁻¹
        rw [← hv]; linarith
    have hpos : 0 < 1 - r⁻¹ := by
      have := inv_lt_one_of_one_lt₀ hw; linarith
    have hseq : ∀ n : ℕ, Real.log (1 - r⁻¹) / 2 ^ n + Real.log r ≤ potential_seq (-2) (w + w⁻¹) n ∧
        potential_seq (-2) (w + w⁻¹) n ≤ Real.log 2 / 2 ^ n + Real.log r := by
      intro n
      obtain ⟨hl, hu⟩ := hbounds n
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      have hrn : 0 < r ^ (2 ^ n) := by positivity
      have hlogpow : Real.log (r ^ (2 ^ n)) = (2 : ℝ) ^ n * Real.log r := by
        rw [Real.log_pow]; push_cast; ring
      unfold potential_seq
      constructor
      · have hmax : Real.log ((1 - r⁻¹) * r ^ (2 ^ n)) ≤ Real.log (max 1 ‖orbit (-2) (w + w⁻¹) n‖) :=
          Real.log_le_log (by positivity) (le_trans hl (le_max_right _ _))
        rw [Real.log_mul hpos.ne' hrn.ne', hlogpow] at hmax
        rw [div_add' _ _ _ h2n.ne', one_div_mul_eq_div, div_le_div_iff_of_pos_right h2n]
        linarith
      · have hmax : Real.log (max 1 ‖orbit (-2) (w + w⁻¹) n‖) ≤ Real.log (2 * r ^ (2 ^ n)) := by
          refine Real.log_le_log (by positivity) (max_le ?_ hu)
          have : 1 ≤ r ^ (2 ^ n) := one_le_pow₀ hw.le
          linarith
        rw [Real.log_mul two_ne_zero hrn.ne', hlogpow] at hmax
        rw [div_add' _ _ _ h2n.ne', one_div_mul_eq_div, div_le_div_iff_of_pos_right h2n]
        linarith
    have hlim0 : ∀ a : ℝ, Tendsto (fun n : ℕ => a / 2 ^ n + Real.log r) atTop (𝓝 (Real.log r)) := by
      intro a
      have : Tendsto (fun n : ℕ => a / (2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      simpa using this.add_const (Real.log r)
    exact tendsto_nhds_unique (green_function_eq_lim (-2) (w + w⁻¹))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim0 _) (hlim0 _) (fun n => (hseq n).1)
        (fun n => (hseq n).2))
  · intro w hw
    have hw0 := hne w hw
    simp only [fc]
    field_simp
    ring
  · intro w hw v hv h
    have hw0 := hne w hw
    have hv0 := hne v hv
    simp only at h
    have hprod : (w - v) * (w * v - 1) = 0 := by
      field_simp at h
      linear_combination h
    rcases mul_eq_zero.1 hprod with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      have : ‖w * v‖ = 1 := by rw [sub_eq_zero.1 h, norm_one]
      rw [norm_mul] at this
      have : 1 < ‖w‖ * ‖v‖ := one_lt_mul_of_lt_of_le hw hv.le
      linarith
  · intro ε hε
    refine ⟨max 1 (1 / ε), fun w hw => ?_⟩
    have hw1 : 1 < ‖w‖ := lt_of_le_of_lt (le_max_left _ _) hw
    have hwε : 1 / ε < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) hw
    have hw0 := hne w hw1
    have e : (w + w⁻¹) / w - 1 = (w ^ 2)⁻¹ := by field_simp; ring
    rw [e, norm_inv, norm_pow]
    have h1 : ‖w‖ ≤ ‖w‖ ^ 2 := by nlinarith
    have h2 : 1 / ε < ‖w‖ ^ 2 := lt_of_lt_of_le hwε h1
    rw [inv_lt_comm₀ (by positivity) hε, ← one_div]
    exact h2
  · intro z hz
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 4) (by norm_num : 0 < 2)
    set u : ℂ := (z + s) / 2 with hu
    have huu : u * ((z - s) / 2) = 1 := by
      rw [hu]; field_simp; linear_combination (-1 : ℂ) * hs
    have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one huu
    have hu' : (z - s) / 2 = u⁻¹ := eq_inv_of_mul_eq_one_right huu
    have hzu : z = u + u⁻¹ := by rw [← hu', hu]; ring
    have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu0
    rcases lt_trichotomy ‖u‖ 1 with h | h | h
    · refine ⟨u⁻¹, ?_, by rw [hzu, inv_inv, add_comm]⟩
      rw [norm_inv]; exact (one_lt_inv₀ hnu).2 h
    · exfalso
      apply hz
      refine ⟨2, fun n => ?_⟩
      rw [hzu, neg_two_orbit_joukowski hu0]
      have hn : ‖u ^ (2 ^ n)‖ = 1 := by rw [norm_pow, h, one_pow]
      calc ‖u ^ (2 ^ n) + (u ^ (2 ^ n))⁻¹‖ ≤ ‖u ^ (2 ^ n)‖ + ‖(u ^ (2 ^ n))⁻¹‖ := norm_add_le _ _
        _ = 2 := by rw [norm_inv, hn]; norm_num
    · exact ⟨u, h, hzu.symm⟩

/-- **The inverse Böttcher coordinate of `f_{-2}` is the Joukowski map.** -/
theorem psiU_neg_two {w : ℂ} (hw : 1 < ‖w‖) : psiU (-2) w = w + w⁻¹ :=
  IsInvBottcher.eqOn neg_two_mem_mandelbrot (isInvBottcher_psiU neg_two_mem_mandelbrot)
    isInvBottcher_joukowski hw

/-- **The dynamical ray of angle `θ` of `f_{-2}` lands at `2 cos 2πθ`.** -/
theorem dynRay_neg_two_lands (θ : ℝ) :
    Tendsto (fun s : ℝ => dynRay (-2) θ s) (𝓝[>] 1) (𝓝 ((2 * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ)) := by
  set e : ℂ := Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * I)
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hpt : Tendsto (fun s : ℝ => paraRayPt θ s) (𝓝[>] 1) (𝓝 e) := by
    have hc : Continuous (fun s : ℝ => paraRayPt θ s) := by
      unfold paraRayPt; fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    simpa [paraRayPt, e] using this
  have hJ : Tendsto (fun s : ℝ => paraRayPt θ s + (paraRayPt θ s)⁻¹) (𝓝[>] 1) (𝓝 (e + e⁻¹)) :=
    hpt.add (hpt.inv₀ he)
  have hval : e + e⁻¹ = ((2 * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) := by
    rw [← Complex.exp_neg]
    push_cast
    rw [Complex.cos, show -(2 * (Real.pi : ℂ) * θ) * I = -(2 * (Real.pi : ℂ) * θ * I) by ring]
    simp only [e]
    push_cast
    ring
  rw [← hval]
  refine hJ.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : (1 : ℝ) < s := hs
  show _ = psiU (-2) (paraRayPt θ s)
  rw [psiU_neg_two (by rw [norm_paraRayPt θ (by linarith)]; exact hs1)]

end

end MLC.Research
