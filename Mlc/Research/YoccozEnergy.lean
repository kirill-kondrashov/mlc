import Mlc.Research.YoccozCount
import Mlc.Foundations.FDynEnergyBox
import Mlc.Foundations.FFormArea

/-!
# The energy of the critical orbit over a parameter piece

Let `F_k(x) = f_x^k(x)` on the parameter piece `𝒫_{N+k}`, and let `D_k` bound the number of the solutions of `Φ_M(x)^(2^k) = w` in it.

* `differentiableAt_dynRay_param'`: the points of a dynamical ray are holomorphic in the parameter above the critical level.
* `exists_deriv_bound`: near a point `z₁` off `K_{c₁}`, `c₁ ∈ M`, `|F_k'| ≤ L (1 + |H_k'|)` with `H_k = Φ_M^(2^k)`, and `L` does not depend on `k`.
* **`GraphFamily.energy_bound`**: every point `(c₁, z₀)` of `𝒯_N` over `M` has a neighbourhood `B × Q` with
  `∫ |F_k'|² ≤ C D_k` over the `x ∈ 𝒫_{N+k} ∩ B` with `F_k(x) ∈ Q`, and `C` does not depend on `k`.
* **`GraphFamily.energy_bound_compact`**: the same for a compact subset of `𝒯_N`; `AlphaPair.exists_energy_bound_compact` for the star at `α`.

This is section 4 of `docs/plans/yoccoz_theorem_proof.md`, step Y4 of `docs/plans/yoccoz_theorem.md`.
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

variable {c c₀ c₁ y : ℂ} {a b ρ : ℝ} {p : ℕ}

/-- The critical orbit as a function of the parameter: `F_k(x) = f_x^k(x)`. -/
def critF (k : ℕ) (x : ℂ) : ℂ := (fc x)^[k] x

lemma differentiable_critF (k : ℕ) : Differentiable ℂ (critF k) := by
  induction k with
  | zero => exact differentiable_id
  | succ k ih =>
    have : critF (k + 1) = fun x => critF k x ^ 2 + x := by
      funext x; unfold critF; rw [Function.iterate_succ_apply', fc_eq]
    rw [this]; exact (ih.pow 2).add differentiable_id

/-! ## The rays are holomorphic in the parameter -/

lemma differentiableAt_nearSqrt {e : ℂ} {g : ℂ → ℂ} {x : ℂ} (hg : DifferentiableAt ℂ g x) (hx : g x / e ^ 2 ∈ slitPlane) :
    DifferentiableAt ℂ (fun t => nearSqrt e (g t)) x := by
  unfold nearSqrt
  exact (differentiableAt_const e).mul ((hg.div_const _).cpow_const hx)

lemma continuousAt_dynRay_param {θ s : ℝ} (hs : eG c₀ < s) : ContinuousAt (fun c => dynRay c θ s) c₀ := by
  have hO : IsOpen {q : ℂ × ℝ × ℝ | Real.exp (green_function q.1 0) < q.2.2} :=
    isOpen_lt (Real.continuous_exp.comp (continuous_green_zero.comp continuous_fst)) (by fun_prop)
  exact ContinuousAt.comp (g := fun q : ℂ × ℝ × ℝ => dynRay q.1 q.2.1 q.2.2) (f := fun c : ℂ => (c, θ, s))
    (continuousOn_dynRay.continuousAt (hO.mem_nhds hs)) (by fun_prop)

/-- **The points of a ray above the critical level are holomorphic in the parameter.** -/
theorem differentiableAt_dynRay_param' {θ s : ℝ} (hs : eG c₀ < s) : DifferentiableAt ℂ (fun c => dynRay c θ s) c₀ := by
  have key : ∀ n : ℕ, ∀ θ s, eG c₀ < s → farRadius c₀ < ‖(fc c₀)^[n] (dynRay c₀ θ s)‖ → DifferentiableAt ℂ (fun c => dynRay c θ s) c₀ := by
    intro n
    induction n with
    | zero => exact fun θ s hs hf => differentiableAt_dynRay_param hs hf
    | succ n ih =>
      intro θ s hs hf
      have h1 := one_le_eG c₀
      have hs2 : eG c₀ < s ^ 2 := hs.trans_le (le_self_pow₀ (h1.trans hs.le) two_ne_zero)
      have hd := ih (2 * θ) (s ^ 2) hs2 (by rwa [Function.iterate_succ_apply, fc_dynRay hs] at hf)
      set e := dynRay c₀ θ s with he
      have he0 : e ≠ 0 := fun h => by
        have h4 := green_dynRay (c := c₀) (ξ := θ) hs
        have h5 := Real.log_lt_log (eG_pos c₀) hs
        rw [← h4, ← he, h] at h5
        simp [eG] at h5
      have hg : DifferentiableAt ℂ (fun c => dynRay c (2 * θ) (s ^ 2) - c) c₀ := hd.sub differentiableAt_id
      have hge : dynRay c₀ (2 * θ) (s ^ 2) - c₀ = e ^ 2 := by rw [← fc_dynRay hs, fc_eq]; ring
      refine (differentiableAt_nearSqrt hg (by rw [hge, div_self (pow_ne_zero 2 he0)]; exact Complex.one_mem_slitPlane)).congr_of_eventuallyEq ?_
      have hn : 0 < ‖e‖ := norm_pos_iff.2 he0
      have e1 : ∀ᶠ c in 𝓝 c₀, eG c < s := ((Real.continuous_exp.comp continuous_green_zero).continuousAt (x := c₀)).eventually (gt_mem_nhds hs)
      have e2 : ∀ᶠ c in 𝓝 c₀, ‖dynRay c θ s - e‖ < ‖e‖ / 2 :=
        ((continuousAt_dynRay_param (θ := θ) hs).sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa [he] using hn))
      have e3 : ∀ᶠ c in 𝓝 c₀, ‖dynRay c (2 * θ) (s ^ 2) - c - e ^ 2‖ < ‖e‖ ^ 2 :=
        (hg.continuousAt.sub continuousAt_const).norm.eventually (gt_mem_nhds (by
          show ‖dynRay c₀ (2 * θ) (s ^ 2) - c₀ - e ^ 2‖ < ‖e‖ ^ 2
          rw [hge, sub_self, norm_zero]; positivity))
      filter_upwards [e1, e2, e3] with c q1 q2 q3
      exact eq_nearSqrt he0 (by rw [← fc_dynRay q1, fc_eq]; ring) q2 q3
  have hG : dynRay c₀ θ s ∈ Uc c₀ := (psiU_mem (paraRayPt_mem_Omc hs)).1
  obtain ⟨n, hn⟩ := exists_orbit_beyond_far (Uc_notMem_K hG)
  refine key n θ s hs ?_
  have : orbit c₀ (dynRay c₀ θ s) n = (fc c₀)^[n] (dynRay c₀ θ s) := rfl
  rwa [this] at hn

lemma differentiableAt_psiU_param {w : ℂ} (hw : w ∈ Omc c₀) : DifferentiableAt ℂ (fun c => psiU c w) c₀ := by
  have hw' : eG c₀ < ‖w‖ := hw
  have e : paraRayPt (Complex.arg w / (2 * π)) ‖w‖ = w := by
    unfold paraRayPt
    have h2 : (((2 * π * (Complex.arg w / (2 * π)) : ℝ)) : ℂ) = (Complex.arg w : ℂ) := by push_cast; field_simp
    rw [h2]; exact Complex.norm_mul_exp_arg_mul_I _
  have := differentiableAt_dynRay_param' (θ := Complex.arg w / (2 * π)) hw'
  unfold dynRay at this
  rwa [e] at this

/-- `ψ_x(w)` is Lipschitz in both variables, uniformly near `c₁ ∈ M` and `g₁ < log |w| < g₂`. -/
theorem exists_psiU_lipschitz (hc₁ : c₁ ∈ MandelbrotSet) {r₁ r₂ : ℝ} (hr₁ : 1 < r₁) :
    ∃ ε > 0, ∃ L : ℝ, 0 < L ∧ (∀ x ∈ ball c₁ ε, eG x < r₁) ∧ ∀ x ∈ ball c₁ ε, ∀ w, r₁ < ‖w‖ → ‖w‖ < r₂ →
      ∀ᶠ q : ℂ × ℂ in 𝓝 (x, w), ‖psiU q.1 q.2 - psiU x w‖ ≤ L * (‖q.1 - x‖ + ‖q.2 - w‖) := by
  -- a larger annulus
  obtain ⟨r₀, h01, h02⟩ := exists_between hr₁
  have hG1 : eG c₁ = 1 := by unfold eG; rw [(green_function_eq_zero_iff_mem_K c₁ 0).2 (zero_mem_K hc₁), Real.exp_zero]
  have hev : ∀ᶠ x in 𝓝 c₁, eG x < r₀ := ((Real.continuous_exp.comp continuous_green_zero).continuousAt (x := c₁)).eventually
    (gt_mem_nhds (by show eG c₁ < r₀; rwa [hG1]))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set A : Set ℂ := {w | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂ + 1} with hA
  have hAc : IsCompact A := (isCompact_closedBall (0 : ℂ) (r₂ + 1)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun w hw => by simpa using hw.2
  have hcont : ContinuousOn (fun q : ℂ × ℂ => psiU q.1 q.2) (closedBall c₁ (ε₀ / 2) ×ˢ A) := continuousOn_psiU.mono fun q hq =>
    (hball q.1 (closedBall_subset_ball (by linarith) hq.1)).trans_le hq.2.1
  obtain ⟨B, hB⟩ := ((isCompact_closedBall c₁ (ε₀ / 2)).prod hAc).exists_bound_of_continuousOn hcont
  set δ := min (ε₀ / 4) (min (r₁ - r₀) 1) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) one_pos)
  have hδ1 : δ ≤ ε₀ / 4 := min_le_left _ _
  have hδ2 : δ ≤ r₁ - r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε₀ / 4, by linarith, (2 * |B| + 1) / δ, by positivity, fun x hx => (hball x (ball_subset_ball (by linarith) hx)).trans h02, ?_⟩
  intro x hx w hw1 hw2
  have hxb : ∀ x', ‖x' - x‖ < δ → x' ∈ closedBall c₁ (ε₀ / 2) := fun x' h => by
    rw [mem_closedBall, dist_eq_norm, show x' - c₁ = (x' - x) + (x - c₁) by ring]
    rw [mem_ball, dist_eq_norm] at hx
    exact (norm_add_le _ _).trans (by linarith)
  have hwb : ∀ w', ‖w' - w‖ < δ → w' ∈ A := fun w' h => by
    have h1 := norm_sub_norm_le w w'
    have h2 := norm_sub_norm_le w' w
    rw [norm_sub_rev] at h1
    exact ⟨by linarith, by linarith⟩
  have hbd : ∀ x' w', ‖x' - x‖ < δ → ‖w' - w‖ < δ → ‖psiU x' w'‖ ≤ |B| := fun x' w' h1 h2 => (hB (x', w') ⟨hxb x' h1, hwb w' h2⟩).trans (le_abs_self B)
  have hx0 : ‖x - x‖ < δ := by simpa using hδ0
  have hw0 : ‖w - w‖ < δ := by simpa using hδ0
  have hOm : ∀ x' w', ‖x' - x‖ < δ → ‖w' - w‖ < δ → w' ∈ Omc x' := fun x' w' h1 h2 =>
    (hball x' (closedBall_subset_ball (by linarith) (hxb x' h1))).trans_le (hwb w' h2).1
  have hev' : ∀ᶠ q : ℂ × ℂ in 𝓝 (x, w), ‖q.1 - x‖ < δ ∧ ‖q.2 - w‖ < δ := by
    filter_upwards [ball_mem_nhds (x, w) hδ0] with q hq
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hq
    exact hq
  filter_upwards [hev'] with ⟨x', w'⟩ ⟨h1, h2⟩
  have i1 : dist (psiU x' w') (psiU x' w) ≤ (2 * |B| + 1) / δ * dist w' w := by
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun w => psiU x' w) (fun v hv => ?_) (fun v hv => ?_) (by simpa [dist_eq_norm] using h2)
    · rw [mem_ball, dist_eq_norm] at hv
      exact ((differentiableOn_psiU x').differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hOm x' v h1 hv))).differentiableWithinAt
    · rw [mem_ball, dist_eq_norm] at hv
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hbd x' v h1 hv, hbd x' w h1 hw0])
  have i2 : dist (psiU x' w) (psiU x w) ≤ (2 * |B| + 1) / δ * dist x' x := by
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun x => psiU x w) (fun v hv => ?_) (fun v hv => ?_) (by simpa [dist_eq_norm] using h1)
    · rw [mem_ball, dist_eq_norm] at hv
      exact (differentiableAt_psiU_param (hOm v w hv hw0)).differentiableWithinAt
    · rw [mem_ball, dist_eq_norm] at hv
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hbd v w hv hw0, hbd x w hx0 hw0])
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, mul_add]
  exact (dist_triangle _ (psiU x' w) _).trans (by linarith)

/-- The critical orbit in the exterior coordinate. -/
lemma critF_eq_psiU {x : ℂ} (hx : x ∉ MandelbrotSet) (k : ℕ) : critF k x = psiU x (PhiMExt x ^ 2 ^ k) := by
  obtain ⟨ξ, r, hr, rfl⟩ := exists_eq_paraRay hx
  have her := eG_lt_of_ray (ξ := ξ) hr
  unfold critF
  conv_lhs => rw [show (fc (paraRay ξ r))^[k] (paraRay ξ r) = (fc (paraRay ξ r))^[k] (dynRay (paraRay ξ r) ξ r) by rw [dynRay_paraRay hr]]
  rw [iterate_dynRay _ k ξ r her, phiMExt_paraRay hr]
  show psiU _ (paraRayPt (2 ^ k * ξ) (r ^ 2 ^ k)) = _
  congr 1
  unfold paraRayPt
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast
  congr 2; ring

/-- The derivative of a composition with a map that is Lipschitz in both variables. -/
lemma norm_deriv_le_of_lipschitz {g H : ℂ → ℂ} {x : ℂ} {L : ℝ} (hg : DifferentiableAt ℂ g x) (hH : DifferentiableAt ℂ H x)
    (h : ∀ᶠ x' in 𝓝 x, ‖g x' - g x‖ ≤ L * (‖x' - x‖ + ‖H x' - H x‖)) : ‖deriv g x‖ ≤ L * (1 + ‖deriv H x‖) := by
  have h1 := hg.hasDerivAt.tendsto_slope.norm
  have h2 := (hH.hasDerivAt.tendsto_slope.norm.const_add 1).const_mul L
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with x' hx' hne
  have hn : 0 < ‖x' - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [slope_def_field, slope_def_field, norm_div, norm_div, div_le_iff₀ hn]
  calc ‖g x' - g x‖ ≤ L * (‖x' - x‖ + ‖H x' - H x‖) := hx'
    _ = L * (1 + ‖H x' - H x‖ / ‖x' - x‖) * ‖x' - x‖ := by field_simp

/-- **The derivative of the critical orbit near an exterior point.** -/
theorem exists_deriv_bound (hc₁ : c₁ ∈ MandelbrotSet) {z₁ : ℂ} (hz₁ : 0 < green_function c₁ z₁) :
    ∃ ε > 0, ∃ R > 0, ∃ L > 0, ∃ T : ℝ, ∀ k x, x ∈ ball c₁ ε → critF k x ∈ ball z₁ R →
      x ∉ MandelbrotSet ∧ ‖PhiMExt x ^ 2 ^ k‖ ≤ T ∧ ‖deriv (critF k) x‖ ≤ L * (1 + ‖deriv (fun x => PhiMExt x ^ 2 ^ k) x‖) := by
  set g := green_function c₁ z₁ with hg
  have hr₁ : 1 < Real.exp (g / 2) := Real.one_lt_exp_iff.2 (by linarith)
  obtain ⟨ε₁, hε₁, L, hL, hG, H⟩ := exists_psiU_lipschitz hc₁ (r₂ := Real.exp (2 * g)) hr₁
  have hc := (continuous_green_joint.tendsto (c₁, z₁)).eventually (Ioo_mem_nhds (show g / 2 < green_function c₁ z₁ by linarith)
    (show green_function c₁ z₁ < 2 * g by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hc
  refine ⟨min ε₁ δ, lt_min hε₁ hδ, δ, hδ, L, hL, Real.exp (2 * g), fun k x hx hF => ?_⟩
  have hx1 : x ∈ ball c₁ ε₁ := ball_subset_ball (min_le_left _ _) hx
  have hx2 : x ∈ ball c₁ δ := ball_subset_ball (min_le_right _ _) hx
  have h1 : g / 2 < green_function x (critF k x) ∧ green_function x (critF k x) < 2 * g :=
    hball (x, critF k x) (by rw [mem_ball, Prod.dist_eq]; exact max_lt hx2 hF)
  have h2 : green_function x (critF k x) = 2 ^ k * greenM x := PuzzleBase.green_iterate k x
  have hxM : x ∉ MandelbrotSet := fun h => by
    rw [h2, greenM_eq_zero_iff.2 h, mul_zero] at h1; linarith [h1.1]
  have hn : ‖PhiMExt x ^ 2 ^ k‖ = Real.exp (green_function x (critF k x)) := by
    rw [norm_pow, norm_phiMExt hxM, ← Real.exp_nat_mul, h2]; push_cast; ring_nf
  have hlo : Real.exp (g / 2) < ‖PhiMExt x ^ 2 ^ k‖ := by rw [hn]; exact Real.exp_lt_exp.2 h1.1
  have hhi : ‖PhiMExt x ^ 2 ^ k‖ < Real.exp (2 * g) := by rw [hn]; exact Real.exp_lt_exp.2 h1.2
  have hHd : DifferentiableAt ℂ (fun x => PhiMExt x ^ 2 ^ k) x := (phiMExt_differentiableAt hxM).pow _
  refine ⟨hxM, hhi.le, norm_deriv_le_of_lipschitz (differentiable_critF k x) hHd ?_⟩
  have ht : Tendsto (fun x' => (x', PhiMExt x' ^ 2 ^ k)) (𝓝 x) (𝓝 (x, PhiMExt x ^ 2 ^ k)) := continuousAt_id.prodMk hHd.continuousAt
  filter_upwards [ht.eventually (H x hx1 _ hlo hhi), isClosed_mandelbrot.isOpen_compl.mem_nhds hxM] with x' q1 q2
  rw [critF_eq_psiU q2, critF_eq_psiU hxM]; exact q1

/-- The area formula with multiplicity: the energy over an open set is at most `d` times the area of a set that contains the image. -/
lemma lintegral_deriv_sq_le {U T : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {d : ℕ}
    (hcard : ∀ w : ℂ, {z : ℂ | z ∈ U ∧ f z = w}.encard ≤ d) (hT : MeasurableSet T) (hmaps : MapsTo f U T) :
    ∫⁻ x in U, ENNReal.ofReal (‖deriv f x‖ ^ 2) ≤ d * volume T := by
  have h := MLC.Foundations.Form.areaMultiplicity_of_fibre_bound hU hf hcard
  have h1 := h T
  have hae : AEMeasurable f ((volume.restrict U).withDensity fun x => ENNReal.ofReal ‖deriv f x‖ ^ 2) :=
    (hf.continuousOn.aemeasurable hU.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hmem : ∀ᵐ x ∂(volume.restrict U), x ∈ f ⁻¹' T := (ae_restrict_mem hU.measurableSet).mono fun x hx => hmaps hx
  rw [Measure.map_apply_of_aemeasurable hae hT, withDensity_apply', Measure.restrict_eq_self_of_ae_mem hmem] at h1
  refine le_trans (le_of_eq ?_) h1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _)]

namespace GraphFamily

variable {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop}

lemma isOpen_region (F : GraphFamily W Γ Θ) (n k : ℕ) (x z : ℂ) (ε R : ℝ) :
    IsOpen (famParaPiece Γ ρ W n c₀ ∩ (ball x ε ∩ critF k ⁻¹' ball z R)) :=
  (F.isOpen_famParaPiece n).inter (isOpen_ball.inter (isOpen_ball.preimage (differentiable_critF k).continuous))

/-- **The energy near a point off `K`.** -/
theorem energy_bound_exterior (F : GraphFamily W Γ Θ) {N : ℕ} {D : ℕ → ℕ} (hD1 : ∀ k, 1 ≤ D k)
    (hD : ∀ k w, {c ∈ famParaPiece Γ ρ W (N + k) c₀ | c ∉ MandelbrotSet ∧ PhiMExt c ^ 2 ^ k = w}.encard ≤ D k)
    (hc₁ : c₁ ∈ MandelbrotSet) {z₁ : ℂ} (hz₁ : 0 < green_function c₁ z₁) :
    ∃ ε > 0, ∃ R > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, ∫⁻ x in famParaPiece Γ ρ W (N + k) c₀ ∩ (ball c₁ ε ∩ critF k ⁻¹' ball z₁ R),
      ENNReal.ofReal (‖deriv (critF k) x‖ ^ 2) ≤ C * D k := by
  obtain ⟨ε, hε, R, hR, L, hL, T, HB⟩ := exists_deriv_bound hc₁ hz₁
  refine ⟨ε, hε, R, hR, ENNReal.ofReal (2 * L ^ 2) * (volume (ball c₁ ε) + volume (closedBall (0 : ℂ) T)), ?_, fun k => ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne, measure_closedBall_lt_top.ne⟩)
  set U := famParaPiece Γ ρ W (N + k) c₀ ∩ (ball c₁ ε ∩ critF k ⁻¹' ball z₁ R) with hU
  have hUo : IsOpen U := F.isOpen_region _ _ _ _ _ _
  set Hk : ℂ → ℂ := fun x => PhiMExt x ^ 2 ^ k with hHk
  have hHd : DifferentiableOn ℂ Hk U := fun x hx => ((phiMExt_differentiableAt (HB k x hx.2.1 hx.2.2).1).pow _).differentiableWithinAt
  have hsub : ∀ w, {x | x ∈ U ∧ Hk x = w} ⊆ {c ∈ famParaPiece Γ ρ W (N + k) c₀ | c ∉ MandelbrotSet ∧ PhiMExt c ^ 2 ^ k = w} :=
    fun w x hx => ⟨hx.1.1, (HB k x hx.1.2.1 hx.1.2.2).1, hx.2⟩
  have harea := lintegral_deriv_sq_le hUo hHd (d := D k) (fun w => (encard_le_encard (hsub w)).trans (hD k w)) (T := closedBall 0 T)
    measurableSet_closedBall (fun x hx => by rw [mem_closedBall, dist_zero_right]; exact (HB k x hx.2.1 hx.2.2).2.1)
  have hUb : U ⊆ ball c₁ ε := fun x hx => hx.2.1
  have hD1' : (1 : ℝ≥0∞) ≤ D k := by exact_mod_cast hD1 k
  calc ∫⁻ x in U, ENNReal.ofReal (‖deriv (critF k) x‖ ^ 2)
      ≤ ∫⁻ x in U, ENNReal.ofReal (2 * L ^ 2) * (1 + ENNReal.ofReal (‖deriv Hk x‖ ^ 2)) := by
        refine setLIntegral_mono' hUo.measurableSet fun x hx => ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := (HB k x hx.2.1 hx.2.2).2.2
        have h2 : ‖deriv (critF k) x‖ ^ 2 ≤ (L * (1 + ‖deriv Hk x‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (1 - ‖deriv Hk x‖), mul_nonneg (sq_nonneg L) (sq_nonneg (1 - ‖deriv Hk x‖))]
    _ = ENNReal.ofReal (2 * L ^ 2) * (volume U + ∫⁻ x in U, ENNReal.ofReal (‖deriv Hk x‖ ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const, setLIntegral_one]
    _ ≤ ENNReal.ofReal (2 * L ^ 2) * (volume (ball c₁ ε) * D k + D k * volume (closedBall (0 : ℂ) T)) := by
        gcongr
        exact (measure_mono hUb).trans (le_mul_of_one_le_right' hD1')
    _ = ENNReal.ofReal (2 * L ^ 2) * (volume (ball c₁ ε) + volume (closedBall (0 : ℂ) T)) * D k := by ring

/-- **Condition (P)** for a closed box in `𝒯_N`. -/
theorem boxProper (F : GraphFamily W Γ Θ) {N k : ℕ} {z : ℂ} {ε R : ℝ}
    (hbox : ∀ x ∈ closedBall c₁ ε, x ∈ W ∧ ∀ w ∈ closedBall z R, (x, w) ∈ famDom Γ ρ N) :
    BoxProper (famParaPiece Γ ρ W (N + k) c₀) (critF k) c₁ z ε R := by
  intro x hx hcl
  have h1 : critF k x ∈ closedBall z R := by
    have := closure_mono (inter_subset_right (s := famParaPiece Γ ρ W (N + k) c₀)) hcl
    rwa [(isClosed_closedBall.preimage (differentiable_critF k).continuous).closure_eq] at this
  refine F.mem_famParaPiece_of_closure (closure_mono inter_subset_left hcl) ⟨(hbox x hx).1, ?_⟩
  have h2 := (hbox x hx).2 _ h1
  unfold famDom critF at h2
  unfold famDom
  simp only [mem_ofPred_eq] at h2 ⊢
  rwa [Function.iterate_add_apply]

/-- **The energy near any point of `𝒯_N` over `M`.** -/
theorem energy_bound (F : GraphFamily W Γ Θ) (hρ : 0 < ρ) {N : ℕ} {D : ℕ → ℕ} (hD1 : ∀ k, 1 ≤ D k)
    (hD : ∀ k w, {c ∈ famParaPiece Γ ρ W (N + k) c₀ | c ∉ MandelbrotSet ∧ PhiMExt c ^ 2 ^ k = w}.encard ≤ D k)
    (hc₁ : c₁ ∈ MandelbrotSet) (hcW : c₁ ∈ W) {z₀ : ℂ} (hz₀ : (c₁, z₀) ∈ famDom Γ ρ N) :
    ∃ ε > 0, ∃ R > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, ∫⁻ x in famParaPiece Γ ρ W (N + k) c₀ ∩ (ball c₁ ε ∩ critF k ⁻¹' ball z₀ R),
      ENNReal.ofReal (‖deriv (critF k) x‖ ^ 2) ≤ C * D k := by
  set B := F.base hcW hρ with hB
  set G : Set ℂ := {z | ∃ ε > 0, ∃ R > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, ∫⁻ x in famParaPiece Γ ρ W (N + k) c₀ ∩ (ball c₁ ε ∩ critF k ⁻¹' ball z R),
      ENNReal.ofReal (‖deriv (critF k) x‖ ^ 2) ≤ C * D k} with hG
  have hGo : IsOpen G := by
    rw [Metric.isOpen_iff]
    rintro z ⟨ε, hε, R, hR, C, hC, hb⟩
    refine ⟨R / 2, half_pos hR, fun z' hz' => ⟨ε, hε, R / 2, half_pos hR, C, hC, fun k => le_trans (lintegral_mono_set ?_) (hb k)⟩⟩
    rintro x ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [mem_preimage, mem_ball] at h3 ⊢
    rw [mem_ball] at hz'
    linarith [dist_triangle (critF k x) z' z]
  -- the piece of `z₀` has a point off `K`
  obtain ⟨z₁, hz₁P, hz₁G⟩ : ∃ z₁ ∈ B.piece N z₀, 0 < green_function c₁ z₁ := by
    have hz₀D : z₀ ∈ B.domain N := hz₀
    have hG0 : green_function c₁ 0 = 0 := (green_function_eq_zero_iff_mem_K c₁ 0).2 (zero_mem_K hc₁)
    obtain ⟨φ, s, hs, -, -, hmem⟩ := F.point c₁ hcW ρ hρ (by rw [hG0]; exact hρ) ((fc c₁)^[N] z₀) hz₀D
    have hmem : dynRay c₁ φ s ∈ B.piece 0 ((fc c₁)^[N] z₀) := hmem
    rw [← B.image_piece_iterate hz₀D] at hmem
    obtain ⟨x, hx, e⟩ := hmem
    refine ⟨x, hx, ?_⟩
    have h1 := PuzzleBase.green_iterate (c := c₁) N x
    rw [e, green_dynRay hs] at h1
    have h2 := Real.log_pos ((one_le_eG c₁).trans_lt hs)
    rw [h1] at h2
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h2
  have hsub : B.piece N z₀ ⊆ G := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hGo
      ⟨z₁, hz₁P, F.energy_bound_exterior hD1 hD hc₁ hz₁G⟩ ?_
    rintro z ⟨hzcl, hzP⟩
    have hzD : (c₁, z) ∈ famDom Γ ρ N := B.piece_subset_domain N z₀ hzP
    -- a box in `𝒯_N`
    have hev : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₁, z), q.1 ∈ W ∧ q ∈ famDom Γ ρ N :=
      ((continuous_fst.tendsto (c₁, z)).eventually (F.isOpen.mem_nhds hcW)).and (F.mem_famDom_eventually hcW hzD)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    obtain ⟨z', ⟨ε, hε, R, hR, C, hC, hb⟩, hz'⟩ := Metric.mem_closure_iff.1 hzcl (δ / 8) (by linarith)
    set ε₁ := min (δ / 2) (ε / 2) with hε₁
    have hε₁0 : 0 < ε₁ := lt_min (by linarith) (by linarith)
    have hbox : ∀ x ∈ closedBall c₁ ε₁, x ∈ W ∧ ∀ w ∈ closedBall z' (δ / 2), (x, w) ∈ famDom Γ ρ N := by
      intro x hx
      have hx' : dist x c₁ < δ := (mem_closedBall.1 hx).trans_lt ((min_le_left _ _).trans_lt (by linarith))
      refine ⟨(hball (x, z) (by rw [mem_ball, Prod.dist_eq]; exact max_lt hx' (by simpa using hδ))).1, fun w hw => ?_⟩
      refine (hball (x, w) (by
        rw [mem_ball, Prod.dist_eq]
        refine max_lt hx' ?_
        have h1 := mem_closedBall.1 hw
        have h2 := dist_triangle w z' z
        rw [dist_comm z' z] at h2
        show dist w z < δ
        linarith)).2
    obtain ⟨C', hC', HE⟩ := energy_box c₁ z' (ε := ε₁) (ε' := ε₁ / 2) (R := δ / 2) (R' := δ / 4) (δ := R) (by linarith) (by linarith) (by linarith)
      (by linarith) hR
    refine ⟨ε₁ / 2, by linarith, δ / 8, by linarith, ENNReal.ofReal C' * (1 + C), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC⟩), fun k => ?_⟩
    have h1 := HE (famParaPiece Γ ρ W (N + k) c₀) (critF k) (F.isOpen_famParaPiece _) (differentiable_critF k).differentiableOn
      (F.boxProper hbox)
    have hD1' : (1 : ℝ≥0∞) ≤ D k := by exact_mod_cast hD1 k
    calc _ ≤ ∫⁻ x in famParaPiece Γ ρ W (N + k) c₀ ∩ (ball c₁ (ε₁ / 2) ∩ critF k ⁻¹' ball z' (δ / 4)), ENNReal.ofReal (‖deriv (critF k) x‖ ^ 2) := by
          refine lintegral_mono_set ?_
          rintro x ⟨q1, q2, q3⟩
          refine ⟨q1, q2, ?_⟩
          rw [mem_preimage, mem_ball] at q3 ⊢
          linarith [dist_triangle (critF k x) z z']
      _ ≤ _ := h1
      _ ≤ ENNReal.ofReal C' * (1 + C * D k) := by
          gcongr
          refine le_trans (lintegral_mono_set ?_) (hb k)
          rintro x ⟨q1, q2, q3⟩
          exact ⟨q1, ball_subset_ball ((min_le_right _ _).trans (by linarith)) q2, q3⟩
      _ ≤ ENNReal.ofReal C' * (1 * D k + C * D k) := by gcongr; rwa [one_mul]
      _ = _ := by ring
  exact hsub (B.mem_piece_self hz₀)

/-- **The energy over a neighbourhood of a compact subset of `𝒯_N`.** -/
theorem energy_bound_compact (F : GraphFamily W Γ Θ) (hρ : 0 < ρ) {N : ℕ} {D : ℕ → ℕ} (hD1 : ∀ k, 1 ≤ D k)
    (hD : ∀ k w, {c ∈ famParaPiece Γ ρ W (N + k) c₀ | c ∉ MandelbrotSet ∧ PhiMExt c ^ 2 ^ k = w}.encard ≤ D k)
    {A : Set (ℂ × ℂ)} (hA : IsCompact A) (hAD : ∀ q ∈ A, q.1 ∈ MandelbrotSet ∧ q.1 ∈ W ∧ q ∈ famDom Γ ρ N) :
    ∃ O : Set (ℂ × ℂ), IsOpen O ∧ A ⊆ O ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, ∫⁻ x in {x | x ∈ famParaPiece Γ ρ W (N + k) c₀ ∧ (x, critF k x) ∈ O},
      ENNReal.ofReal (‖deriv (critF k) x‖ ^ 2) ≤ C * D k := by
  refine hA.induction_on (p := fun A => ∃ O : Set (ℂ × ℂ), IsOpen O ∧ A ⊆ O ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ k, ∫⁻ x in {x | x ∈ famParaPiece Γ ρ W (N + k) c₀ ∧ (x, critF k x) ∈ O}, ENNReal.ofReal (‖deriv (critF k) x‖ ^ 2) ≤ C * D k)
    ⟨∅, isOpen_empty, subset_rfl, 0, ENNReal.zero_ne_top, fun k => by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨O, hO, htO, hC⟩
    exact ⟨O, hO, hst.trans htO, hC⟩
  · rintro s t ⟨O, hO, hsO, C, hC, h1⟩ ⟨O', hO', htO, C', hC', h2⟩
    refine ⟨O ∪ O', hO.union hO', union_subset_union hsO htO, C + C', ENNReal.add_ne_top.2 ⟨hC, hC'⟩, fun k => ?_⟩
    have e : {x | x ∈ famParaPiece Γ ρ W (N + k) c₀ ∧ (x, critF k x) ∈ O ∪ O'} =
        {x | x ∈ famParaPiece Γ ρ W (N + k) c₀ ∧ (x, critF k x) ∈ O} ∪ {x | x ∈ famParaPiece Γ ρ W (N + k) c₀ ∧ (x, critF k x) ∈ O'} := by
      ext x; simp only [mem_ofPred_eq, mem_union]; tauto
    rw [e, add_mul]
    exact (lintegral_union_le _ _ _).trans (add_le_add (h1 k) (h2 k))
  · rintro ⟨c₁, z₀⟩ hq
    obtain ⟨q1, q2, q3⟩ := hAD _ hq
    obtain ⟨ε, hε, R, hR, C, hC, hb⟩ := F.energy_bound hρ hD1 hD q1 q2 q3
    refine ⟨ball c₁ ε ×ˢ ball z₀ R, mem_nhdsWithin_of_mem_nhds ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hε, mem_ball_self hR⟩),
      _, isOpen_ball.prod isOpen_ball, subset_rfl, C, hC, hb⟩

end GraphFamily

namespace AlphaPair

variable (H : AlphaPair a b p y)
include H

/-- **The energy over a neighbourhood of a compact subset of `𝒯_N`.** -/
theorem exists_energy_bound_compact (hstar : ∀ c ∈ wake a b y, ∃ E α, Star c a p E α) (hρ : 0 < ρ) {N : ℕ} {D : ℕ → ℕ} (hD1 : ∀ k, 1 ≤ D k)
    (hD : ∀ k w, {c ∈ paraPiece a p ρ (wake a b y) (N + k) c₀ | c ∉ MandelbrotSet ∧ PhiMExt c ^ 2 ^ k = w}.encard ≤ D k)
    {A : Set (ℂ × ℂ)} (hA : IsCompact A) (hAD : ∀ q ∈ A, q.1 ∈ MandelbrotSet ∧ q.1 ∈ wake a b y ∧ q ∈ jointDom a p ρ N) :
    ∃ O : Set (ℂ × ℂ), IsOpen O ∧ A ⊆ O ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, ∫⁻ x in {x | x ∈ paraPiece a p ρ (wake a b y) (N + k) c₀ ∧ (x, critF k x) ∈ O},
      ENNReal.ofReal (‖deriv (critF k) x‖ ^ 2) ≤ C * D k :=
  (H.family hstar).energy_bound_compact hρ hD1 hD hA hAD

end AlphaPair

end

end MLC.Quadratic
