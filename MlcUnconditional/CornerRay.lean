import MlcUnconditional.StableReach

/-!
# A ray in the corner between two arcs

For stage 7 of `docs/plans/bounded_satellites.md`; the vertical arcs of `docs/independent`, Sections 10 and 11. No code of Kurik, no result of Jaswal.

In the coordinate in which a mark is `(0, ∞)`, let `G` be a family of geodesics that do not cross, invariant under a dilation, with no geodesic that has both ends in the mark. A point `z₀` with positive real part, off the geodesics, can be joined with a point of the mark without crossing one of them.

* `sideOf u v z`: on which side of the geodesic from `u` to `v` the point `z` is.
* `slide x z₀`: an arc of a circle from `x` to `z₀`. Along it `sideOf u v` is an affine function of the parameter, for all `u`, `v`.
* **`exists_slide`**: the arc to a suitable point of the mark does not meet the geodesics. No discreteness is needed.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

noncomputable section

/-- The side of the geodesic from `u` to `v`. -/
def sideOf (u v : ℝ) (z : ℂ) : ℝ := normSq z - z.re * (u + v) + u * v

lemma mem_geod_iff_side {u v : ℝ} {z : ℂ} (hz : z ∈ upper) : z ∈ geod u v ↔ sideOf u v z = 0 := by
  have hz' : 0 < z.im := hz
  constructor
  · rintro ⟨-, h⟩; rw [sideOf, normSq_apply]; linarith
  · intro h; rw [sideOf, normSq_apply] at h; exact ⟨hz', by linarith⟩

/-- The arc from the real point `x` to `z₀`. -/
def slide (x : ℝ) (z₀ : ℂ) (s : ℝ) : ℂ := ((x + s * (z₀.re - x) : ℝ) : ℂ) + ((√(s * z₀.im ^ 2 + s * (1 - s) * (z₀.re - x) ^ 2) : ℝ) : ℂ) * I

variable {x : ℝ} {z₀ : ℂ}

lemma slide_re (s : ℝ) : (slide x z₀ s).re = x + s * (z₀.re - x) := by simp [slide]
lemma slide_im (s : ℝ) : (slide x z₀ s).im = √(s * z₀.im ^ 2 + s * (1 - s) * (z₀.re - x) ^ 2) := by simp [slide]

lemma continuous_slide : Continuous (slide x z₀) := by unfold slide; fun_prop

lemma slide_upper (hz₀ : z₀ ∈ upper) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : slide x z₀ s ∈ upper := by
  have hz' : 0 < z₀.im := hz₀
  show 0 < (slide x z₀ s).im
  rw [slide_im]
  refine Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (mul_pos hs.1 (pow_pos hz' 2)) (mul_nonneg (mul_nonneg hs.1.le (by linarith [hs.2])) (sq_nonneg _)))

lemma slide_one (hz₀ : z₀ ∈ upper) : slide x z₀ 1 = z₀ := by
  have hz' : 0 < z₀.im := hz₀
  apply Complex.ext
  · rw [slide_re]; ring
  · rw [slide_im, sub_self, mul_zero, zero_mul, add_zero, one_mul, Real.sqrt_sq hz'.le]

lemma slide_zero : slide x z₀ 0 = x := by
  apply Complex.ext
  · rw [slide_re]; simp
  · rw [slide_im]; simp

/-- **Along the arc the side is an affine function.** -/
lemma sideOf_slide (u v : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : sideOf u v (slide x z₀ s) = (1 - s) * sideOf u v x + s * sideOf u v z₀ := by
  have h1 : 0 ≤ s * z₀.im ^ 2 + s * (1 - s) * (z₀.re - x) ^ 2 := add_nonneg (mul_nonneg hs.1 (sq_nonneg _)) (mul_nonneg (mul_nonneg hs.1 (by linarith [hs.2])) (sq_nonneg _))
  have h2 := Real.mul_self_sqrt h1
  simp only [sideOf, normSq_apply, slide_re, slide_im, ofReal_re, ofReal_im]
  rw [h2]; ring

lemma sideOf_real (u v x : ℝ) : sideOf u v (x : ℂ) = (x - u) * (x - v) := by
  simp only [sideOf, normSq_apply, ofReal_re, ofReal_im]; ring

/-- Two geodesics whose ends interleave meet. -/
lemma exists_common {u v u' v' : ℝ} (h1 : v' < v) (h2 : v < u') (h3 : u' < u) : ∃ z ∈ upper, sideOf u v z = 0 ∧ sideOf u' v' z = 0 := by
  set D := u + v - (u' + v') with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  set r := (u * v - u' * v') / D with hr
  have e : r * D = u * v - u' * v' := div_mul_cancel₀ _ hD0.ne'
  have e1 : (r - v) * D = (v - v') * (u' - v) := by rw [sub_mul, e, hD]; ring
  have e2 : (u - r) * D = (u - u') * (u - v') := by rw [sub_mul, e, hD]; ring
  have p1 : 0 < r - v := by
    have : 0 < (r - v) * D := by rw [e1]; exact mul_pos (by linarith) (by linarith)
    exact (pos_iff_pos_of_mul_pos this).2 hD0
  have p2 : 0 < u - r := by
    have : 0 < (u - r) * D := by rw [e2]; exact mul_pos (by linarith) (by linarith)
    exact (pos_iff_pos_of_mul_pos this).2 hD0
  have hq : 0 < (r - v) * (u - r) := mul_pos p1 p2
  refine ⟨⟨r, √((r - v) * (u - r))⟩, Real.sqrt_pos.2 hq, ?_, ?_⟩
  · simp only [sideOf, normSq_apply]; rw [Real.mul_self_sqrt hq.le]; ring
  · simp only [sideOf, normSq_apply]; rw [Real.mul_self_sqrt hq.le]
    rw [hD] at e; linear_combination e

/-- **A point of the mark that can be reached.** -/
theorem exists_slide {G : Set (ℝ × ℝ)} (hpos : ∀ q ∈ G, ¬ (0 < q.1 ∧ 0 < q.2)) (h0 : ∀ q ∈ G, q.1 ≠ 0 ∧ q.2 ≠ 0) (hcr : ∀ q ∈ G, ∀ r ∈ G, ∀ z ∈ upper, sideOf q.1 q.2 z = 0 → sideOf r.1 r.2 z = 0 → q = r)
    {l : ℝ} (hl : 1 < l) (hdil : ∀ q ∈ G, ∀ n : ℤ, (l ^ n * q.1, l ^ n * q.2) ∈ G) (hz₀ : z₀ ∈ upper) (hre : 0 < z₀.re) (hoff : ∀ q ∈ G, sideOf q.1 q.2 z₀ ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ G, sideOf q.1 q.2 (slide x z₀ s) ≠ 0 := by
  have hz' : 0 < z₀.im := hz₀
  have hns : 0 < normSq z₀ := normSq_pos.2 fun e => by rw [e] at hre; simp at hre
  -- it is enough that the end is on the same side, or on the geodesic
  suffices h : ∃ x : ℝ, 0 < x ∧ ∀ q ∈ G, 0 ≤ sideOf q.1 q.2 (x : ℂ) * sideOf q.1 q.2 z₀ by
    obtain ⟨x, hx, h1⟩ := h
    refine ⟨x, hx, fun s hs q hq h2 => ?_⟩
    rw [sideOf_slide _ _ ⟨hs.1.le, hs.2⟩] at h2
    have h3 := h1 q hq
    have h4 : 0 < sideOf q.1 q.2 z₀ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (hoff q hq)).symm
    have h5 : ((1 - s) * sideOf q.1 q.2 x + s * sideOf q.1 q.2 z₀) * sideOf q.1 q.2 z₀ = 0 := by rw [h2, zero_mul]
    nlinarith [mul_nonneg (by linarith [hs.2] : 0 ≤ 1 - s) h3, mul_pos hs.1 h4]
  -- the two ends in their order
  set top : ℝ × ℝ → ℝ := fun q => max q.1 q.2 with htop
  set bot : ℝ × ℝ → ℝ := fun q => min q.1 q.2 with hbot
  have hside : ∀ q : ℝ × ℝ, ∀ z, sideOf q.1 q.2 z = sideOf (top q) (bot q) z := fun q z => by
    simp only [htop, hbot]
    rcases le_total q.1 q.2 with h | h
    · rw [max_eq_right h, min_eq_left h]; simp only [sideOf]; ring
    · rw [max_eq_left h, min_eq_right h]
  have hbotneg : ∀ q ∈ G, bot q < 0 := fun q hq => by
    by_contra h
    have h1 : 0 ≤ bot q := not_lt.1 h
    exact hpos q hq ⟨lt_of_le_of_ne (h1.trans (min_le_left _ _)) (h0 q hq).1.symm, lt_of_le_of_ne (h1.trans (min_le_right _ _)) (h0 q hq).2.symm⟩
  have htop0 : ∀ q ∈ G, top q ≠ 0 := fun q hq h => by
    rcases max_choice q.1 q.2 with h1 | h1
    · exact (h0 q hq).1 (h1.symm.trans h)
    · exact (h0 q hq).2 (h1.symm.trans h)
  -- geodesics that do not end at the mark
  have hneg : ∀ q ∈ G, top q < 0 → ∀ x : ℝ, 0 < x → 0 ≤ sideOf q.1 q.2 (x : ℂ) * sideOf q.1 q.2 z₀ := fun q hq ht x hx => by
    have hb := hbotneg q hq
    rw [hside, hside, sideOf_real]
    refine mul_nonneg (mul_nonneg (by linarith) (by linarith)) ?_
    simp only [sideOf]
    nlinarith [mul_pos_of_neg_of_neg ht hb, mul_pos hre (neg_pos.2 ht), mul_pos hre (neg_pos.2 hb)]
  by_cases hex : ∃ q ∈ G, 0 < top q
  swap
  · push Not at hex
    exact ⟨1, one_pos, fun q hq => hneg q hq (lt_of_le_of_ne (hex q hq) (htop0 q hq)) 1 one_pos⟩
  obtain ⟨q₀, hq₀, ht₀⟩ := hex
  have hb₀ := hbotneg q₀ hq₀
  -- the geodesics below the point, and those above it
  set A : Set ℝ := {t | ∃ q ∈ G, 0 < top q ∧ 0 < sideOf q.1 q.2 z₀ ∧ t = top q} with hA
  have horder : ∀ q ∈ G, ∀ r ∈ G, 0 < top q → 0 < top r → 0 < sideOf q.1 q.2 z₀ → sideOf r.1 r.2 z₀ < 0 → top q ≤ top r := by
    intro q hq r hr hqt hrt hqs hrs
    by_contra hlt
    have h1 : top r < top q := not_le.1 hlt
    have hbq := hbotneg q hq
    by_cases hbb : bot r < bot q
    · -- the ends interleave
      obtain ⟨z, hz, z1, z2⟩ := exists_common hbb (hbq.trans hrt) h1
      rw [← hside] at z1 z2
      have := hcr q hq r hr z hz z1 z2
      rw [this] at hqs; linarith
    · -- the disc of `r` is in the disc of `q`
      have h2 : bot q ≤ bot r := not_lt.1 hbb
      rw [hside] at hqs hrs
      simp only [sideOf, normSq_apply] at hqs hrs
      have k1 : z₀.im * z₀.im < (z₀.re - bot r) * (top r - z₀.re) := by linarith
      have k2 : (z₀.re - bot q) * (top q - z₀.re) < z₀.im * z₀.im := by linarith
      have hbr := hbotneg r hr
      have k3 : 0 < z₀.re - bot r := by linarith
      have k4 : 0 < top r - z₀.re := (pos_iff_pos_of_mul_pos ((mul_self_pos.2 hz'.ne').trans k1)).1 k3
      nlinarith [mul_le_mul (by linarith : z₀.re - bot r ≤ z₀.re - bot q) (by linarith : top r - z₀.re ≤ top q - z₀.re) k4.le (by linarith)]
  -- dilations give geodesics of both kinds
  have hl0 : 0 < l := by linarith
  have hdt : ∀ n : ℤ, top (l ^ n * q₀.1, l ^ n * q₀.2) = l ^ n * top q₀ ∧ bot (l ^ n * q₀.1, l ^ n * q₀.2) = l ^ n * bot q₀ := fun n =>
    ⟨(mul_max_of_nonneg _ _ (zpow_pos hl0 n).le).symm, (mul_min_of_nonneg _ _ (zpow_pos hl0 n).le).symm⟩
  have hsd : ∀ t : ℝ, sideOf (t * top q₀) (t * bot q₀) z₀ = normSq z₀ - t * (z₀.re * (top q₀ + bot q₀)) + t ^ 2 * (top q₀ * bot q₀) := fun t => by simp only [sideOf]; ring
  have hAne : A.Nonempty := by
    -- a small geodesic
    have hc : Tendsto (fun t : ℝ => normSq z₀ - t * (z₀.re * (top q₀ + bot q₀)) + t ^ 2 * (top q₀ * bot q₀)) (𝓝 0) (𝓝 (normSq z₀)) := by
      have : Continuous fun t : ℝ => normSq z₀ - t * (z₀.re * (top q₀ + bot q₀)) + t ^ 2 * (top q₀ * bot q₀) := by fun_prop
      simpa using this.tendsto 0
    have hln : Tendsto (fun n : ℕ => (l ^ n)⁻¹) atTop (𝓝 0) := (tendsto_pow_atTop_atTop_of_one_lt hl).inv_tendsto_atTop
    obtain ⟨n, hn⟩ := ((hc.comp hln).eventually (lt_mem_nhds hns)).exists
    have e : l ^ (-(n : ℤ)) = (l ^ n)⁻¹ := by rw [zpow_neg, zpow_natCast]
    refine ⟨_, _, hdil q₀ hq₀ (-(n : ℤ)), ?_, ?_, rfl⟩
    · rw [(hdt _).1]; exact mul_pos (zpow_pos hl0 _) ht₀
    · rw [hside, (hdt _).1, (hdt _).2, hsd, e]; exact hn
  obtain ⟨r₀, hr₀, hrt₀, hrs₀⟩ : ∃ r ∈ G, 0 < top r ∧ sideOf r.1 r.2 z₀ < 0 := by
    -- a large geodesic
    have hc : Tendsto (fun t : ℝ => normSq z₀ * t ^ 2 - t * (z₀.re * (top q₀ + bot q₀)) + top q₀ * bot q₀) (𝓝 0) (𝓝 (top q₀ * bot q₀)) := by
      have : Continuous fun t : ℝ => normSq z₀ * t ^ 2 - t * (z₀.re * (top q₀ + bot q₀)) + top q₀ * bot q₀ := by fun_prop
      simpa using this.tendsto 0
    have hln : Tendsto (fun n : ℕ => (l ^ n)⁻¹) atTop (𝓝 0) := (tendsto_pow_atTop_atTop_of_one_lt hl).inv_tendsto_atTop
    obtain ⟨n, hn⟩ := ((hc.comp hln).eventually (gt_mem_nhds (mul_neg_of_pos_of_neg ht₀ hb₀))).exists
    have hln0 : 0 < l ^ n := pow_pos hl0 n
    refine ⟨_, hdil q₀ hq₀ (n : ℤ), ?_, ?_⟩
    · rw [(hdt _).1]; exact mul_pos (zpow_pos hl0 _) ht₀
    · rw [hside, (hdt _).1, (hdt _).2, zpow_natCast, hsd]
      have e : normSq z₀ - l ^ n * (z₀.re * (top q₀ + bot q₀)) + (l ^ n) ^ 2 * (top q₀ * bot q₀) = (l ^ n) ^ 2 * (normSq z₀ * ((l ^ n)⁻¹) ^ 2 - (l ^ n)⁻¹ * (z₀.re * (top q₀ + bot q₀)) + top q₀ * bot q₀) := by field_simp
      rw [e]; exact mul_neg_of_pos_of_neg (pow_pos hln0 2) hn
  have hAb : BddAbove A := ⟨top r₀, by rintro _ ⟨q, hq, h1, h2, rfl⟩; exact horder q hq r₀ hr₀ h1 hrt₀ h2 hrs₀⟩
  obtain ⟨_, q₁, hq₁, h1, h2, rfl⟩ := hAne
  have hAne : A.Nonempty := ⟨_, q₁, hq₁, h1, h2, rfl⟩
  have hx0 : 0 < sSup A := h1.trans_le (le_csSup hAb ⟨q₁, hq₁, h1, h2, rfl⟩)
  refine ⟨sSup A, hx0, fun q hq => ?_⟩
  rcases lt_or_gt_of_ne (htop0 q hq) with h3 | h3
  · exact hneg q hq h3 _ hx0
  have hb := hbotneg q hq
  rcases lt_or_gt_of_ne (hoff q hq) with h4 | h4
  · -- above the point
    have h5 : sSup A ≤ top q := csSup_le hAne (by rintro _ ⟨r, hr, r1, r2, rfl⟩; exact horder r hr q hq r1 h3 r2 h4)
    refine mul_nonneg_of_nonpos_of_nonpos ?_ h4.le
    rw [hside, sideOf_real]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · -- below it
    have h5 : top q ≤ sSup A := le_csSup hAb ⟨q, hq, h3, h4, rfl⟩
    refine mul_nonneg ?_ h4.le
    rw [hside, sideOf_real]
    exact mul_nonneg (by linarith) (by linarith)

end

end MLC.Waves
