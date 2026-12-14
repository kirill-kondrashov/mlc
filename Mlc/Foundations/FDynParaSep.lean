import Mathlib
import Mlc.Foundations.FExtCoord
import Mlc.Foundations.FDynRaySep
import Mlc.Foundations.FDynParaRay
import Mlc.Foundations.FDynMandelbrotConnected
import Mlc.Foundations.FRiemInverse
import Mlc.Foundations.FDynParabolicFinite

/-!
# The inverse Riemann map of the exterior of the Mandelbrot set is an exterior coordinate

`ψ_M = psiM` is the inverse of `Φ_M : ℂ ∖ M → {|w| > 1}`. We show that it is holomorphic and injective
on `{|w| > 1}`, that `G_M (ψ_M w) = log |w|` with `G_M = greenM`, and that `ψ_M w / w → ε` at `∞`
where `ε² = 1` is the sign of `phiMExt_eq_sign_phiM`. After the rotation `w ↦ ε w` this is
`IsExtCoord greenM ψ` (`isExtCoord_psiM'`), and its rays are the parameter rays
(`extRay_psiM'`: the ray of angle `θ` of `ψ` is `paraRay (θ + θ₀)`, `θ₀ ∈ {0, 1/2}`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

lemma image_phiMExt_compl : PhiMExt '' (MandelbrotSetᶜ : Set ℂ) = {w : ℂ | 1 < ‖w‖} := by
  ext w
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact one_lt_norm_phiMExt hc
  · intro hw
    obtain ⟨c, hc, rfl⟩ := phiMExt_surjective hw
    exact ⟨c, hc, rfl⟩

lemma psiM_differentiableOn : DifferentiableOn ℂ psiM {w : ℂ | 1 < ‖w‖} := by
  have := MLC.Foundations.Riem.differentiableOn_invFunOn (F := PhiMExt)
    (V := (MandelbrotSetᶜ : Set ℂ)) isClosed_mandelbrot.isOpen_compl phiMExt_differentiableOn
    phiMExt_injOn
  rwa [image_phiMExt_compl] at this

lemma psiM_injOn : InjOn psiM {w : ℂ | 1 < ‖w‖} := fun w hw w' hw' h => by
  rw [← (psiM_mem hw).2, ← (psiM_mem hw').2, h]

lemma greenM_psiM {w : ℂ} (hw : 1 < ‖w‖) : greenM (psiM w) = Real.log ‖w‖ := by
  have h := log_norm_phiMExt (psiM_mem hw).1
  rw [(psiM_mem hw).2] at h
  exact h.symm

/-- Far from the origin `ψ_M w` is far from the origin. -/
lemma exists_norm_psiM_gt (T : ℝ) : ∃ R : ℝ, ∀ w : ℂ, R < ‖w‖ → T < ‖psiM w‖ := by
  obtain ⟨c₁, -, hmax⟩ := (isCompact_closedBall (0 : ℂ) |T|).exists_isMaxOn
    ⟨0, mem_closedBall_self (abs_nonneg T)⟩ continuous_greenM.continuousOn
  refine ⟨max 1 (Real.exp (greenM c₁)), fun w hw => ?_⟩
  have hw1 : 1 < ‖w‖ := lt_of_le_of_lt (le_max_left _ _) hw
  by_contra hle
  have hc : psiM w ∈ closedBall (0 : ℂ) |T| := by
    rw [mem_closedBall, dist_zero_right]
    exact le_trans (not_lt.1 hle) (le_abs_self T)
  have h1 := hmax hc
  have h2 : greenM (psiM w) = Real.log ‖w‖ := greenM_psiM hw1
  have h3 : Real.exp (greenM c₁) < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) hw
  have h4 : greenM c₁ < Real.log ‖w‖ := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; exact h3
  have : greenM (psiM w) ≤ greenM c₁ := h1
  linarith

/-- `ψ_M w / w → ε` at `∞`, where `ε² = 1` is the sign of `Φ_M = ε Φ̃_M` near `∞`. -/
lemma psiM_asymp {ε : ℂ} (hε : ε ^ 2 = 1) (hΦ : ∀ c : ℂ, 50 < ‖c‖ → PhiMExt c = ε * PhiM c)
    {δ : ℝ} (hδ : 0 < δ) : ∃ R : ℝ, ∀ w : ℂ, R < ‖w‖ → ‖psiM w / w - ε‖ < δ := by
  have hεn : ‖ε‖ = 1 := by
    have h := congrArg norm hε
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hεne : ε ≠ 0 := by rintro rfl; simp at hε
  obtain ⟨R, hR⟩ := exists_norm_psiM_gt (max 50 (3 / δ + 4))
  refine ⟨max R 1, fun w hw => ?_⟩
  have hw1 : 1 < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) hw
  have hc := hR w (lt_of_le_of_lt (le_max_left _ _) hw)
  set c := psiM w with hcdef
  have hc50 : 50 < ‖c‖ := lt_of_le_of_lt (le_max_left _ _) hc
  have hcT : 3 / δ + 4 < ‖c‖ := lt_of_le_of_lt (le_max_right _ _) hc
  have hwP : w = ε * PhiM c := by rw [← hΦ c hc50, hcdef, (psiM_mem hw1).2]
  have hP := norm_phiM_sub_le (c := c) (by linarith)
  have hPge : ‖c‖ - 3 ≤ ‖PhiM c‖ := by
    have := norm_sub_norm_le c (PhiM c)
    rw [norm_sub_rev] at this
    linarith
  have hPne : PhiM c ≠ 0 := phiM_ne_zero (by linarith)
  have hkey : c / w - ε = ε * ((c - PhiM c) / PhiM c) := by
    rw [hwP]
    field_simp
    linear_combination (-c) * hε
  rw [hkey, norm_mul, hεn, one_mul, norm_div]
  have hPpos : 0 < ‖PhiM c‖ := norm_pos_iff.2 hPne
  rw [div_lt_iff₀ hPpos]
  have h3d : 3 / δ < ‖c‖ - 4 := by linarith
  have h3d' : 3 < δ * (‖c‖ - 4) := by
    rw [div_lt_iff₀ hδ] at h3d; linarith
  have hcP : ‖c - PhiM c‖ ≤ 3 := by rw [norm_sub_rev]; exact hP
  nlinarith [mul_le_mul_of_nonneg_left hPge hδ.le]

/-- **`ψ_M`, rotated by the sign `ε`, is an exterior coordinate, and its rays are the parameter
rays.** There is `θ₀ ∈ {0, 1/2}` and an `IsExtCoord greenM ψ` whose ray of angle `θ` at potential `s`
is the parameter ray `paraRay (θ + θ₀) (e^s)`. -/
theorem exists_isExtCoord_psiM :
    ∃ (θ₀ : ℝ) (ψ : ℂ → ℂ), IsExtCoord greenM ψ ∧
      ∀ θ s : ℝ, extRay ψ θ s = paraRay (θ + θ₀) (Real.exp s) := by
  obtain ⟨ε, hε, hΦ⟩ := phiMExt_eq_sign_phiM
  have hεn : ‖ε‖ = 1 := by
    have h := congrArg norm hε
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, ε = Complex.exp (((2 * π * θ₀ : ℝ) : ℂ) * I) := by
    have h : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
    rcases mul_eq_zero.1 h with h1 | h1
    · exact ⟨0, by simp [sub_eq_zero.1 h1]⟩
    · refine ⟨1 / 2, ?_⟩
      have : Complex.exp (((2 * π * (1 / 2) : ℝ) : ℂ) * I) = -1 := by
        have : ((2 * π * (1 / 2) : ℝ) : ℂ) = π := by push_cast; ring
        rw [this, Complex.exp_pi_mul_I]
      rw [this]; exact eq_neg_of_add_eq_zero_left h1
  have hεne : ε ≠ 0 := by rintro rfl; simp at hε
  have hmap : ∀ w : ℂ, 1 < ‖w‖ → 1 < ‖ε * w‖ := fun w hw => by rw [norm_mul, hεn, one_mul]; exact hw
  refine ⟨θ₀, fun w => psiM (ε * w), ⟨continuous_greenM, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact psiM_differentiableOn.comp (differentiable_const _ |>.mul differentiable_id).differentiableOn
      (fun w hw => hmap w hw)
  · intro w hw
    rw [greenM_psiM (hmap w hw), norm_mul, hεn, one_mul]
  · intro w hw w' hw' h
    have := psiM_injOn (hmap w hw) (hmap w' hw') h
    exact mul_left_cancel₀ hεne this
  · intro δ hδ
    obtain ⟨R, hR⟩ := psiM_asymp hε hΦ hδ
    refine ⟨max R 1, fun w hw => ?_⟩
    have hw1 : 1 < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) hw
    have hw' : R < ‖ε * w‖ := by
      rw [norm_mul, hεn, one_mul]; exact lt_of_le_of_lt (le_max_left _ _) hw
    have h1 := hR (ε * w) hw'
    have hwne : w ≠ 0 := norm_pos_iff.1 (by linarith)
    have : psiM (ε * w) / w - 1 = ε * (psiM (ε * w) / (ε * w) - ε) := by
      field_simp
      linear_combination w * hε
    rw [this, norm_mul, hεn, one_mul]
    exact h1
  · intro θ s
    unfold extRay paraRay paraRayPt
    show psiM (ε * _) = psiM _
    congr 1
    rw [hθ₀, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- **A parameter ray whose accumulation set is a point lands there.** -/
theorem paraRay_tendsto_of_subsingleton {θ : ℝ} {c : ℂ} (hc : c ∈ rayAccum θ)
    (hs : (rayAccum θ).Subsingleton) : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c) := by
  refine (isCompact_rayTail θ 0).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · have : ∀ᶠ r in 𝓝[>] (1 : ℝ), r < 1 + 1 / ((0 : ℕ) + 1 : ℝ) := by
      have h : (1 : ℝ) < 1 + 1 / ((0 : ℕ) + 1 : ℝ) := by norm_num
      exact nhdsWithin_le_nhds (Iio_mem_nhds h)
    filter_upwards [this, self_mem_nhdsWithin] with r hr1 hr2
    exact subset_closure ⟨r, ⟨hr2, hr1⟩, rfl⟩
  · intro x hx hcl
    refine hs ?_ hc
    rw [rayAccum, mem_iInter]
    intro n
    rw [mapClusterPt_iff_frequently] at hcl
    have hev : ∀ᶠ r in 𝓝[>] (1 : ℝ), r < 1 + 1 / ((n : ℝ) + 1) := by
      have h : (1 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact nhdsWithin_le_nhds (Iio_mem_nhds h)
    rw [rayTail, mem_closure_iff_nhds]
    intro t ht
    obtain ⟨r, hrt, hr1, hr2⟩ := ((hcl t ht).and_eventually (hev.and self_mem_nhdsWithin)).exists
    exact ⟨paraRay θ r, hrt, r, ⟨hr2, hr1⟩, rfl⟩

/-- Every rational parameter ray lands. -/
theorem exists_paraRay_landing (q : ℚ) :
    ∃ c : ℂ, Tendsto (paraRay (q : ℝ)) (𝓝[>] 1) (𝓝 c) := by
  obtain ⟨c, hc⟩ := (isConnected_rayAccum (q : ℝ)).nonempty
  exact ⟨c, paraRay_tendsto_of_subsingleton hc (rayAccum_subsingleton_of_rat q)⟩

/-- The union of two parameter rays and their common landing point. -/
def paraRayGraph (θ₁ θ₂ : ℝ) (c : ℂ) : Set ℂ :=
  {w | w = c ∨ ∃ r : ℝ, 1 < r ∧ (w = paraRay θ₁ r ∨ w = paraRay θ₂ r)}

/-- **Two parameter rays landing at one point separate the exterior sectors.** If the parameter rays
of angles `θ₁ < θ₂ < θ₁ + 1` (implied by the sector conditions) land at the same point `c`, no path from a point `paraRay φ₁ r₁` with
`θ₁ < φ₁ < θ₂` to a point `paraRay φ₂ r₂` with `θ₂ < φ₂ < θ₁ + 1` avoids the two rays and `c`. -/
theorem para_rays_separate {θ₁ θ₂ : ℝ} {c : ℂ}
    (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 c)) (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 c))
    {φ₁ φ₂ r₁ r₂ : ℝ} (hφ₁ : θ₁ < φ₁ ∧ φ₁ < θ₂) (hφ₂ : θ₂ < φ₂ ∧ φ₂ < θ₁ + 1)
    (hr₁ : 1 < r₁) (hr₂ : 1 < r₂) :
    NoPathAvoiding (paraRayGraph θ₁ θ₂ c) (paraRay φ₁ r₁) (paraRay φ₂ r₂) := by
  have h12 : θ₁ < θ₂ := by linarith [hφ₁.1, hφ₁.2]
  have h21 : θ₂ < θ₁ + 1 := by linarith [hφ₂.1, hφ₂.2]
  obtain ⟨θ₀, ψ, hψ, hray⟩ := exists_isExtCoord_psiM
  have hexp : Tendsto Real.exp (𝓝[>] (0 : ℝ)) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuous_exp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.one_lt_exp_iff.2 hs
  have hland : ∀ {θ : ℝ}, Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c) →
      Tendsto (extRay ψ (θ - θ₀)) (𝓝[>] 0) (𝓝 c) := fun {θ} h => by
    refine (h.comp hexp).congr' ?_
    filter_upwards with s
    simp only [Function.comp_apply, hray, sub_add_cancel]
  have hsep := hψ.noPathAvoiding_rayGraph (θ₁ := θ₁ - θ₀) (θ₂ := θ₂ - θ₀)
    (by linarith) (by linarith) (hland h₁) (hland h₂)
    (φ₁ := φ₁ - θ₀) (φ₂ := φ₂ - θ₀) (s₁ := Real.log r₁) (s₂ := Real.log r₂)
    ⟨by linarith [hφ₁.1], by linarith [hφ₁.2]⟩ ⟨by linarith [hφ₂.1], by linarith [hφ₂.2]⟩
    (Real.log_pos hr₁) (Real.log_pos hr₂)
  rw [hray, hray, sub_add_cancel, sub_add_cancel, Real.exp_log (by linarith),
    Real.exp_log (by linarith)] at hsep
  rintro ⟨p, hp0, hp1, hp⟩
  refine hsep ⟨p, hp0, hp1, fun t ht => hp t ?_⟩
  rcases ht with ht | ⟨s, hs, ht | ht⟩
  · exact Or.inl ht
  · refine Or.inr ⟨Real.exp s, Real.one_lt_exp_iff.2 hs, Or.inl ?_⟩
    rw [ht, hray, sub_add_cancel]
  · refine Or.inr ⟨Real.exp s, Real.one_lt_exp_iff.2 hs, Or.inr ?_⟩
    rw [ht, hray, sub_add_cancel]

end

end MLC.Quadratic
