import Mlc.Research.YoccozTheorem
import Mlc.Research.TipFamily

/-!
# The hypotheses of the theorem of Yoccoz for real parameters

Let `x ∈ [-2, -3/4)`. The rays `1/3`, `2/3` land at the fixed point `α = -b`, `b = (√(1 - 4x) - 1)/2`. The points `±α` cut the real line into three
parts, and the letter of a real point is its part: `A` (`t < -b`), `C` (`-b < t < b`), `B` (`b < t`).

* `YoccozParam c`: `c` satisfies the hypotheses of `nonempty_parameterRealization_of_yoccoz`, for some datum.
* `thirdsAt_real`: the rays `1/3`, `2/3` land at `-b`.
* **`real_separation`**: the rays `1/3`, `2/3` with `α` separate the real points on the two sides of `α`.
* **`yoccozParam_of_letters`**: the hypotheses follow from conditions on the letters of the critical orbit.
* **`yoccozParam_neg_two`**: `c = -2` satisfies the hypotheses. So the theorem is not vacuous.

Steps X1–X3 of `docs/plans/yoccoz_example.md`.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

/-- The parameter `c` satisfies the hypotheses of `nonempty_parameterRealization_of_yoccoz`. -/
def YoccozParam (c : ℂ) : Prop :=
  ∃ (hc : c ∈ MandelbrotSet) (d : RayData c (psiU c)) (q : ℚ) (m : ℤ) (p : ℕ) (ρ : ℝ) (hρ : 0 < ρ), 1 ≤ p ∧ (2 : ℚ) ^ p * q = q + m ∧
    d.Θ = cycleAngles q p ∧ 1 < d.Θ.card ∧ 1 < ‖2 * d.α‖ ∧ (∀ N, (0 : ℂ) ∈ (d.toBase (isInvBottcher_psiU hc) hρ).domain N) ∧
    (∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (d.toBase (isInvBottcher_psiU hc) hρ).piece n 0) ∧
    ¬ CriticalTrapped (d.toBase (isInvBottcher_psiU hc) hρ)

theorem YoccozParam.nonempty_parameterRealization {c : ℂ} (h : YoccozParam c) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  obtain ⟨hc, d, q, m, p, ρ, hρ, hp, hm, hΘ, h2, hrep, hy, hfin, hgood⟩ := h
  exact nonempty_parameterRealization_of_yoccoz hc d hp hm hΘ h2 hrep hρ hy hfin hgood bud

/-! ## The fixed point `α` -/

/-- `-α`, for a real parameter. -/
def bR (x : ℝ) : ℝ := (Real.sqrt (1 - 4 * x) - 1) / 2

lemma continuous_bR : Continuous bR := by unfold bR; fun_prop

lemma bR_sq {x : ℝ} (hx : x ≤ 0) : bR x ^ 2 + x = -bR x := by
  have := Real.sq_sqrt (show 0 ≤ 1 - 4 * x by linarith)
  unfold bR; nlinarith

lemma bR_gt_half {x : ℝ} (hx : x < -3 / 4) : 1 / 2 < bR x := by
  have : (2 : ℝ) < Real.sqrt (1 - 4 * x) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  unfold bR; linarith

lemma bR_le_one {x : ℝ} (hx : -2 ≤ x) : bR x ≤ 1 := by
  have : Real.sqrt (1 - 4 * x) ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  unfold bR; linarith

/-- The fixed points. -/
lemma fixed_real {x : ℝ} (hx : x ≤ 0) {z : ℂ} (hz : fc (x : ℂ) z = z) : z = ((-bR x : ℝ) : ℂ) ∨ z = ((1 + bR x : ℝ) : ℂ) := by
  have h1 : (bR x : ℂ) ^ 2 + x = -bR x := by exact_mod_cast bR_sq hx
  rw [fc_eq] at hz
  have : (z + bR x) * (z - (1 + bR x)) = 0 := by linear_combination hz - h1
  rcases mul_eq_zero.1 this with h | h
  · left; push_cast; linear_combination h
  · right; push_cast; linear_combination h

/-! ## The real rays -/

section real
variable {x : ℝ}

lemma conj_real (x : ℝ) : conj (x : ℂ) = x := Complex.conj_ofReal x

lemma real_mem_M (hx : x ∈ Ico (-2 : ℝ) (-3 / 4)) : (x : ℂ) ∈ MandelbrotSet := mem_mandelbrot_of_real hx.1 (by linarith [hx.2])

lemma dynRay_zero_im (hM : (x : ℂ) ∈ MandelbrotSet) {s : ℝ} (hs : 1 < s) : (dynRay (x : ℂ) 0 s).im = 0 := by
  have h := dynRay_neg (conj_real x) hM 0 hs
  rw [neg_zero] at h
  exact Complex.conj_eq_iff_im.1 h.symm

lemma dynRay_half_im (hM : (x : ℂ) ∈ MandelbrotSet) {s : ℝ} (hs : 1 < s) : (dynRay (x : ℂ) (1 / 2) s).im = 0 := by
  have h := dynRay_neg (conj_real x) hM (1 / 2) hs
  have e := dynRay_add_int (x : ℂ) (-(1 / 2)) 1 (show 0 < s by linarith)
  rw [show (-(1 / 2) + ((1 : ℤ) : ℝ) : ℝ) = 1 / 2 by norm_num, h] at e
  exact Complex.conj_eq_iff_im.1 e.symm

/-- Far points of the two real rays. -/
lemma exists_far (hM : (x : ℂ) ∈ MandelbrotSet) (R : ℝ) :
    ∃ s : ℝ, 1 < s ∧ R < (dynRay (x : ℂ) 0 s).re ∧ (dynRay (x : ℂ) (1 / 2) s).re < -R := by
  obtain ⟨R', hR'⟩ := (isInvBottcher_psiU hM).asymp (1 / 2) (by norm_num)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, max (max 1 R') (2 * |R|) < s := exists_gt _
  have h1 : 1 < s := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hs
  have h2 : R' < s := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hs
  have h3 : 2 * |R| < s := (le_max_right _ _).trans_lt hs
  have h4 := le_abs_self R
  have key : ∀ ε : ℝ, |ε| = 1 → s / 2 < (psiU (x : ℂ) ((ε * s : ℝ) : ℂ)).re * ε := fun ε hε => by
    have hε2 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
    have hn : ‖((ε * s : ℝ) : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hε, one_mul, abs_of_pos (by linarith)]
    have h5 := hR' ((ε * s : ℝ) : ℂ) (by rw [hn]; exact h2)
    have h6 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h5)).1
    rw [Complex.sub_re, Complex.div_ofReal_re, Complex.one_re] at h6
    have hne : ε ≠ 0 := fun h => by rw [h, abs_zero] at hε; norm_num at hε
    have e : (psiU (x : ℂ) ((ε * s : ℝ) : ℂ)).re / (ε * s) = (psiU (x : ℂ) ((ε * s : ℝ) : ℂ)).re * ε / s := by
      have hs0 : s ≠ 0 := by linarith
      field_simp
      linear_combination -(psiU (x : ℂ) ((ε * s : ℝ) : ℂ)).re * hε2
    rw [e] at h6
    have h7 : 1 / 2 < (psiU (x : ℂ) ((ε * s : ℝ) : ℂ)).re * ε / s := by linarith
    rw [lt_div_iff₀ (by linarith)] at h7
    linarith
  refine ⟨s, h1, ?_, ?_⟩
  · have := key 1 (by norm_num)
    have e : dynRay (x : ℂ) 0 s = psiU (x : ℂ) ((1 * s : ℝ) : ℂ) := by
      show psiU _ (paraRayPt 0 s) = _
      congr 1; simp [paraRayPt]
    rw [e]; linarith
  · have := key (-1) (by norm_num)
    have e : dynRay (x : ℂ) (1 / 2) s = psiU (x : ℂ) ((-1 * s : ℝ) : ℂ) := by
      show psiU _ (paraRayPt (1 / 2) s) = _
      congr 1; unfold paraRayPt
      rw [show 2 * π * (1 / 2) = π by ring, Complex.exp_pi_mul_I]; push_cast; ring
    rw [e]; linarith

/-- **The rays `1/3`, `2/3` land at `α = -b`.** -/
theorem thirdsAt_real (hx : x ∈ Ico (-2 : ℝ) (-3 / 4)) : ThirdsAt (x : ℂ) ((-bR x : ℝ) : ℂ) := by
  have hM := real_mem_M hx
  obtain ⟨z, h1, h2, hz⟩ := third_rays_land_at_fixed_point_real hx
  have hT : ThirdsAt (x : ℂ) z := ⟨h1, h2, hz, one_lt_norm_deriv_two_of_fixed hx.2 hz⟩
  rcases fixed_real (by linarith [hx.2]) hz with e | e
  · exact e ▸ hT
  exfalso
  obtain ⟨β, hβ, -⟩ := exists_beta hM (fun h => by
    have := congrArg Complex.re h
    norm_num at this
    linarith [hx.2])
  have hβf : fc (x : ℂ) β = β := by
    have h3 := hβ.iterate hM 1
    rw [mul_zero, Function.iterate_one] at h3
    exact tendsto_nhds_unique h3 hβ
  have hb := bR_gt_half hx.2
  rcases fixed_real (by linarith [hx.2]) hβf with e' | e'
  swap
  · exact hT.not_zero hM (by rw [e, ← e']; exact hβ)
  -- the ray `0` is real and goes from `-b` to `+∞`
  have hG : eG (x : ℂ) = 1 := exp_green_zero_of_mem hM
  have hcont : ContinuousOn (fun s : ℝ => (dynRay (x : ℂ) 0 s).re) (Ioi 1) :=
    Complex.continuous_re.comp_continuousOn (hG ▸ continuousOn_dynRay_level (x : ℂ) 0)
  have hre : Tendsto (fun s : ℝ => (dynRay (x : ℂ) 0 s).re) (𝓝[>] 1) (𝓝 (-bR x)) := by
    have := (Complex.continuous_re.tendsto β).comp hβ
    rwa [e', Complex.ofReal_re] at this
  obtain ⟨s₀, h3, h4⟩ := ((hre.eventually (gt_mem_nhds (show -bR x < 0 by linarith))).and self_mem_nhdsWithin).exists
  obtain ⟨s₁, h5, h6, -⟩ := exists_far hM 0
  obtain ⟨s, hs, h0⟩ := (isPreconnected_Ioi.image _ hcont).Icc_subset ⟨s₀, h4, rfl⟩ ⟨s₁, h5, rfl⟩ (⟨h3.le, h6.le⟩ : (0 : ℝ) ∈ Icc _ _)
  have h7 : dynRay (x : ℂ) 0 s = 0 := Complex.ext h0 (dynRay_zero_im hM hs)
  have h8 := green_dynRay (c := (x : ℂ)) (ξ := 0) (s := s) (by rw [exp_green_zero_of_mem hM]; exact hs)
  rw [h7, (green_function_eq_zero_iff_mem_K _ 0).2 (zero_mem_K hM)] at h8
  exact (Real.log_pos hs).ne h8

/-! ## The star, and the separation of the real line -/

/-- The star of the rays `1/3`, `2/3`. -/
lemma star_real (hx : x ∈ Ico (-2 : ℝ) (-3 / 4)) :
    Star (x : ℂ) (1 / 3) 2 (fun i s => dynRay (x : ℂ) (2 ^ i * (1 / 3)) s) ((-bR x : ℝ) : ℂ) := by
  have hM := real_mem_M hx
  have hT := thirdsAt_real hx
  have hG : eG (x : ℂ) = 1 := exp_green_zero_of_mem hM
  have hG' : ∀ {s : ℝ}, 1 < s → Real.exp (green_function (x : ℂ) 0) < s := fun hs => by rw [exp_green_zero_of_mem hM]; exact hs
  refine ⟨fun i => hG ▸ continuousOn_dynRay_level (x : ℂ) _, fun i => ?_, fun i s _ => rfl, fun i s hs => ?_, fun i s hs => ?_, fun i s hs h0 => ?_,
    hT.one_lt_norm⟩
  · have h := Lands.iterate hM hT.1 i
    rwa [Function.iterate_fixed hT.2.2.1 i] at h
  · show fc (x : ℂ) (dynRay (x : ℂ) _ s) = _
    rw [fc_dynRay (hG' hs), pow_succ' (2 : ℝ) i, mul_assoc]
  · show dynRay (x : ℂ) _ s = dynRay (x : ℂ) _ s
    rw [show (2 : ℝ) ^ (i + 2) * (1 / 3) = 2 ^ i * (1 / 3) + ((2 ^ i : ℤ) : ℝ) by push_cast; ring]
    exact dynRay_add_int _ _ _ (by linarith)
  · have h8 := green_dynRay (c := (x : ℂ)) (ξ := 2 ^ i * (1 / 3)) (hG' hs)
    rw [h0, (green_function_eq_zero_iff_mem_K _ 0).2 (zero_mem_K hM)] at h8
    exact (Real.log_pos hs).ne h8

/-- The graph meets the real line only at `α`. -/
lemma real_mem_graph (hx : x ∈ Ico (-2 : ℝ) (-3 / 4)) {t : ℝ} (ht : (t : ℂ) ∈ alphaGraph (1 / 3) 2 (x : ℂ)) : t = -bR x := by
  have S := star_real hx
  rw [S.graph_eq] at ht
  rcases ht with h | ⟨i, s, hs, h⟩
  · exact_mod_cast h
  exfalso
  have him : ∀ θ : ℝ, Real.sin (2 * π * θ) ≠ 0 → (t : ℂ) ≠ dynRay (x : ℂ) θ s := fun θ hθ e =>
    dynRay_im_ne_zero (conj_real x) (real_mem_M hx) hs hθ (by rw [← e, Complex.ofReal_im])
  replace h := h.trans (S.mod i hs)
  have h2 : i % 2 < 2 := Nat.mod_lt _ two_pos
  interval_cases i % 2
  · exact him (2 ^ 0 * (1 / 3)) (by rw [pow_zero, one_mul]; exact sin_two_pi_third_ne_zero) h
  · exact him (2 ^ 1 * (1 / 3)) (by rw [show (2 : ℝ) ^ 1 * (1 / 3) = 2 / 3 by norm_num]; exact sin_two_pi_two_thirds_ne_zero) h

/-- A real segment on one side of `α` is in one component. -/
lemma segment_component (hx : x ∈ Ico (-2 : ℝ) (-3 / 4)) {t u : ℝ} (h : ∀ v ∈ uIcc t u, v ≠ -bR x) :
    (u : ℂ) ∈ connectedComponentIn (alphaGraph (1 / 3) 2 (x : ℂ))ᶜ t := by
  refine (isPreconnected_uIcc.image (fun v : ℝ => (v : ℂ)) Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
    ⟨t, left_mem_uIcc, rfl⟩ ?_ ⟨u, right_mem_uIcc, rfl⟩
  rintro _ ⟨v, hv, rfl⟩ hg
  exact h v hv (real_mem_graph hx hg)

/-- **The rays at `α` separate the real points on the two sides of `α`.** -/
theorem real_separation (hx : x ∈ Ico (-2 : ℝ) (-3 / 4)) {t u : ℝ} (ht : t < -bR x) (hu : -bR x < u) :
    (u : ℂ) ∉ connectedComponentIn (alphaGraph (1 / 3) 2 (x : ℂ))ᶜ t := by
  intro hmem
  have S := star_real hx
  have hM := real_mem_M hx
  have hG0 : green_function (x : ℂ) 0 = 0 := (green_function_eq_zero_iff_mem_K _ 0).2 (zero_mem_K hM)
  obtain ⟨s, hs, h1, h2⟩ := exists_far hM (|t| + |u|)
  have hO : IsOpen (alphaGraph (1 / 3) 2 (x : ℂ))ᶜ := by rw [S.graph_eq]; exact (S.isClosed_starSet (by norm_num)).isOpen_compl
  set v := (dynRay (x : ℂ) 0 s).re
  set w := (dynRay (x : ℂ) (1 / 2) s).re
  have ev : ((v : ℝ) : ℂ) = dynRay (x : ℂ) 0 s := Complex.ext rfl (by rw [Complex.ofReal_im, dynRay_zero_im hM hs])
  have ew : ((w : ℝ) : ℂ) = dynRay (x : ℂ) (1 / 2) s := Complex.ext rfl (by rw [Complex.ofReal_im, dynRay_half_im hM hs])
  have h3 : (w : ℂ) ∈ connectedComponentIn (alphaGraph (1 / 3) 2 (x : ℂ))ᶜ t := segment_component hx fun y hy => by
    have : y ≤ t := by
      have := hy.2
      rwa [sup_of_le_left (by linarith [neg_abs_le t, abs_nonneg u])] at this
    linarith
  have h4 : (v : ℂ) ∈ connectedComponentIn (alphaGraph (1 / 3) 2 (x : ℂ))ᶜ u := segment_component hx fun y hy => by
    have : u ≤ y := by
      have := hy.1
      rwa [inf_of_le_left (by linarith [le_abs_self u, abs_nonneg t])] at this
    linarith
  rw [← connectedComponentIn_eq hmem] at h4
  have hpc : IsPathConnected (connectedComponentIn (alphaGraph (1 / 3) 2 (x : ℂ))ᶜ t) :=
    hO.connectedComponentIn.isConnected_iff_isPathConnected.1 ⟨⟨_, hmem⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ h3 _ h4
  have hlog : Real.exp (Real.log s) = s := Real.exp_log (by linarith)
  refine continued_curves_noPath (x : ℂ) (θ₁ := 1 / 3) (θ₂ := 2 / 3) (by norm_num) (by norm_num) (S.cont 0) (S.cont 1) (S.lands 0) (S.lands 1)
    (fun s _ => by simp) (fun s _ => by norm_num) (fun s hs => S.green 0 hs) (fun s hs => S.green 1 hs) (φ₁ := 1 / 2) (φ₂ := 1)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (s₁ := Real.log s) (s₂ := Real.log s) (by rw [hG0]; exact Real.log_pos hs)
    (by rw [hG0]; exact Real.log_pos hs) ⟨γ.toContinuousMap, ?_, ?_, fun r hr => ?_⟩
  · rw [extRay_eq_dynRay, hlog, ← ew]; exact γ.source
  · rw [extRay_eq_dynRay, hlog, show (1 : ℝ) = 0 + ((1 : ℤ) : ℝ) by norm_num, dynRay_add_int _ _ _ (by linarith), ← ev]; exact γ.target
  · refine connectedComponentIn_subset _ _ (hγ r) ?_
    rw [S.graph_eq]
    rcases hr with (hr | ⟨r', hr', e⟩) | ⟨r', hr', e⟩
    · exact Or.inl hr
    · exact Or.inr ⟨0, r', hr', e.symm⟩
    · exact Or.inr ⟨1, r', hr', e.symm⟩

/-- Both orders. -/
lemma lt_of_mem_component (hx : x ∈ Ico (-2 : ℝ) (-3 / 4)) {t u : ℝ} (h : (u : ℂ) ∈ connectedComponentIn (alphaGraph (1 / 3) 2 (x : ℂ))ᶜ t) :
    t < -bR x ↔ u < -bR x := by
  have ht : t ≠ -bR x := fun e => by
    have := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
    exact this (by rw [(star_real hx).graph_eq]; exact Or.inl (by rw [e]))
  have hu : u ≠ -bR x := fun e => connectedComponentIn_subset _ _ h (by rw [(star_real hx).graph_eq]; exact Or.inl (by rw [e]))
  constructor
  · intro h1
    by_contra h2
    exact real_separation hx h1 (lt_of_le_of_ne (not_lt.1 h2) hu.symm) h
  · intro h1
    by_contra h2
    refine real_separation hx h1 (lt_of_le_of_ne (not_lt.1 h2) ht.symm) ?_
    rw [← connectedComponentIn_eq h]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)

/-! ## The pieces of depth `1` -/

variable {ρ : ℝ}

lemma piece_one_component (hx : x ∈ Ico (-2 : ℝ) (-3 / 4)) (hρ : 0 < ρ) {z w : ℂ}
    (hw : w ∈ ((star_real hx).base (by norm_num) hρ).piece 1 z) :
    w ∈ connectedComponentIn (alphaGraph (1 / 3) 2 (x : ℂ))ᶜ z ∧ -w ∈ connectedComponentIn (alphaGraph (1 / 3) 2 (x : ℂ))ᶜ (-z) := by
  set B := (star_real hx).base (by norm_num) hρ with hB
  have hz : z ∈ B.piece 1 z := B.mem_piece_self (connectedComponentIn_nonempty_iff.1 ⟨_, hw⟩)
  have hsub : ∀ y ∈ B.piece 1 z, y ∉ alphaGraph (1 / 3) 2 (x : ℂ) ∧ -y ∉ alphaGraph (1 / 3) 2 (x : ℂ) := fun y hy => by
    have h1 : fc (x : ℂ) y ∉ alphaGraph (1 / 3) 2 (x : ℂ) := (B.piece_subset_domain 1 z hy).2
    exact ⟨fun h => h1 (B.inv y h), fun h => h1 (by have := B.inv (-y) h; rwa [fc_neg] at this)⟩
  constructor
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hz (fun y hy => (hsub y hy).1) hw
  · exact (isPreconnected_connectedComponentIn.image (fun y : ℂ => -y) continuous_neg.continuousOn).subset_connectedComponentIn ⟨z, hz, rfl⟩
      (by rintro _ ⟨y, hy, rfl⟩; exact (hsub y hy).2) ⟨w, hw, rfl⟩

/-- **Real points of one piece of depth `1` have one letter.** -/
theorem same_letter (hx : x ∈ Ico (-2 : ℝ) (-3 / 4)) (hρ : 0 < ρ) {t u : ℝ}
    (h : (u : ℂ) ∈ ((star_real hx).base (by norm_num) hρ).piece 1 t) : (t < -bR x ↔ u < -bR x) ∧ (bR x < t ↔ bR x < u) := by
  obtain ⟨h1, h2⟩ := piece_one_component hx hρ h
  refine ⟨lt_of_mem_component hx h1, ?_⟩
  have := lt_of_mem_component hx (t := -t) (u := -u) (by push_cast; exact h2)
  rwa [neg_lt_neg_iff, neg_lt_neg_iff] at this

/-- **The closure of the piece of depth `1` of a point of `B` does not meet the rays.** -/
theorem closure_piece_disjoint (hx : x ∈ Ico (-2 : ℝ) (-3 / 4)) (hρ : 0 < ρ) {t : ℝ} (ht : bR x < t) :
    closure (((star_real hx).base (by norm_num) hρ).piece 1 (t : ℂ)) ∩ alphaGraph (1 / 3) 2 (x : ℂ) = ∅ := by
  have S := star_real hx
  have hO : IsOpen (alphaGraph (1 / 3) 2 (x : ℂ))ᶜ := by rw [S.graph_eq]; exact (S.isClosed_starSet (by norm_num)).isOpen_compl
  refine eq_empty_of_forall_notMem ?_
  rintro g ⟨hg, hgΓ⟩
  -- `-g` and `-α` are in one component
  have h1 : ((bR x : ℝ) : ℂ) ∈ connectedComponentIn (alphaGraph (1 / 3) 2 (x : ℂ))ᶜ (-g) := by
    have hneg : ∀ v ∈ alphaGraph (1 / 3) 2 (x : ℂ), -v ∈ (alphaGraph (1 / 3) 2 (x : ℂ))ᶜ := fun v hv => S.neg_not_mem (by norm_num) hv
    have hg' := hgΓ
    rw [S.graph_eq] at hg'
    rcases hg' with e | ⟨i, s, hs, e⟩
    · have := mem_connectedComponentIn (hneg g hgΓ)
      have e2 : ((bR x : ℝ) : ℂ) = -g := by rw [e]; push_cast; ring
      rwa [e2]
    · have hc := (continuousOn_closeAt (S.cont i) (S.lands i)).neg
      refine (isPreconnected_Ici.image _ hc).subset_connectedComponentIn ⟨s, mem_Ici.2 hs.le, by
        show -closeAt _ _ s = -g
        rw [closeAt_of_ne hs.ne', e]⟩ ?_ ⟨1, self_mem_Ici, by simp [closeAt]⟩
      rintro _ ⟨r, hr, rfl⟩
      refine hneg _ ?_
      rw [S.graph_eq]
      rcases (mem_Ici.1 hr).eq_or_lt with e' | h'
      · exact Or.inl (by simp [closeAt, ← e'])
      · exact Or.inr ⟨i, r, h', closeAt_of_ne h'.ne'⟩
  -- a point of the piece near `g`
  have h2 : -g ∈ connectedComponentIn (alphaGraph (1 / 3) 2 (x : ℂ))ᶜ (-g) := mem_connectedComponentIn (S.neg_not_mem (by norm_num) hgΓ)
  obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hg _ (hO.connectedComponentIn.preimage continuous_neg) h2
  have h3 := (piece_one_component hx hρ hv2).2
  rw [connectedComponentIn_eq hv1, ← connectedComponentIn_eq h3] at h1
  have := (lt_of_mem_component hx (t := -t) (u := bR x) (by push_cast; exact h1)).1 (by linarith)
  linarith [bR_gt_half hx.2]

/-! ## From the letters to the hypotheses -/

/-- The real critical orbit. -/
def rorb (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => rorb x n ^ 2 + x

lemma continuous_rorb (n : ℕ) : Continuous fun x : ℝ => rorb x n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (ih.pow 2).add continuous_id

lemma iterate_eq_rorb (x : ℝ) (n : ℕ) : (fc (x : ℂ))^[n] 0 = (rorb x n : ℂ) := by
  induction n with
  | zero => simp [rorb]
  | succ n ih => rw [Function.iterate_succ_apply', ih, fc_eq]; simp [rorb]

/-- **The hypotheses of the theorem of Yoccoz from the letters.** Let the critical orbit of `x ∈ [-2, -3/4)` miss `±α`, be infinitely often to the
right of `-α`, and let the letters of `z_j, z_{j+1}, …` differ from those of `z_0, z_1, …` for every `j ≥ 1`. -/
theorem yoccozParam_of_letters (hx : x ∈ Ico (-2 : ℝ) (-3 / 4)) (h0 : ∀ n, rorb x n ≠ -bR x) (hB : ∀ X, ∃ j, X ≤ j ∧ bR x < rorb x j)
    (hf : ∀ j, 1 ≤ j → ∃ i, ¬ ((rorb x i < -bR x ↔ rorb x (i + j) < -bR x) ∧ (bR x < rorb x i ↔ bR x < rorb x (i + j)))) :
    YoccozParam (x : ℂ) := by
  have hM := real_mem_M hx
  have hψ := isInvBottcher_psiU hM
  have hT := thirdsAt_real hx
  have S := star_real hx
  have hl : Tendsto (extRay (psiU (x : ℂ)) (((1 / 3 : ℚ)) : ℝ)) (𝓝[>] 0) (𝓝 ((-bR x : ℝ) : ℂ)) := by
    have := tendsto_extRay_of_dynRay hT.1
    simpa using this
  have hm : (2 : ℚ) ^ 2 * (1 / 3) = 1 / 3 + ((1 : ℤ) : ℚ) := by norm_num
  set d : RayData (x : ℂ) (psiU (x : ℂ)) := RayData.ofPeriodicLanding hψ (by norm_num) hm hT.2.2.1 hl
  have hcard : 1 < d.Θ.card := by
    show 1 < (cycleAngles (1 / 3) 2).card
    rw [Finset.one_lt_card]
    refine ⟨1 / 3, mem_cycleAngles.2 ⟨0, by norm_num, by norm_num⟩, 2 / 3, mem_cycleAngles.2 ⟨1, by norm_num, by norm_num⟩, by norm_num⟩
  have hΓ : d.Γ = alphaGraph (1 / 3) 2 (x : ℂ) :=
    rayData_graph_eq hM d (by norm_num) hm rfl (i := 0) (l := 0) (by norm_num) S
  have e : d.toBase hψ one_pos = S.base (by norm_num) one_pos := puzzleBase_ext hΓ rfl
  have hy : ∀ N, (0 : ℂ) ∈ (S.base (by norm_num) one_pos).domain N := fun N => by
    refine PuzzleBase.mem_domain_of_mem_K _ (zero_mem_K hM) fun h => ?_
    rw [iterate_eq_rorb] at h
    exact h0 N (real_mem_graph hx h)
  refine ⟨hM, d, 1 / 3, 1, 2, 1, one_pos, by norm_num, hm, rfl, hcard, hT.one_lt_norm, by rw [e]; exact hy, fun j hj => ?_, ?_⟩
  · rw [e]
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hf j hj
    refine hi (same_letter hx one_pos ?_)
    set B := S.base (by norm_num) one_pos
    -- `f^i` maps the piece of depth `i + 1` into the piece of depth `1`
    have key : ∀ i n : ℕ, ∀ z w : ℂ, z ∈ B.domain (n + i) → w ∈ B.piece (n + i) z → (fc (x : ℂ))^[i] w ∈ B.piece n ((fc (x : ℂ))^[i] z) := by
      intro i
      induction i with
      | zero => exact fun n z w _ h => h
      | succ i ih =>
        intro n z w hz hw
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        refine ih n _ _ ?_ ?_
        · have : z ∈ B.domain (n + i + 1) := hz
          rwa [B.domain_succ] at this
        · rw [← B.image_piece_succ (n := n + i) hz]; exact ⟨w, hw, rfl⟩
    have := key i 1 0 _ (hy _) (hcon (1 + i))
    rwa [← Function.iterate_add_apply, iterate_eq_rorb, iterate_eq_rorb] at this
  · rw [e, not_criticalTrapped_iff]
    intro X
    obtain ⟨j, hj, h⟩ := hB X
    exact ⟨j, hj, by rw [iterate_eq_rorb]; exact closure_piece_disjoint hx one_pos h⟩

end real

/-! ## The tip -/

/-- **The parameter `-2` satisfies the hypotheses of the theorem of Yoccoz**, so the theorem is not vacuous. -/
theorem yoccozParam_neg_two : YoccozParam (-2) := by
  have hb : bR (-2) = 1 := by
    unfold bR
    rw [show (1 - 4 * (-2) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have h2 : ∀ n, rorb (-2) (n + 2) = 2 := fun n => by
    induction n with
    | zero => norm_num [rorb]
    | succ n ih => show rorb (-2) (n + 2) ^ 2 + -2 = 2; rw [ih]; norm_num
  have h := yoccozParam_of_letters (x := -2) ⟨le_rfl, by norm_num⟩ (fun n => ?_) (fun X => ⟨X + 2, by omega, by rw [h2, hb]; norm_num⟩) (fun j hj => ⟨0, ?_⟩)
  · simpa using h
  · rw [hb]
    rcases n with _ | _ | n
    · norm_num [rorb]
    · norm_num [rorb]
    · rw [h2]; norm_num
  · rw [hb, zero_add]
    rcases j with _ | _ | j
    · omega
    · norm_num [rorb]
    · rw [h2]; norm_num [rorb]

end

end MLC.Quadratic
