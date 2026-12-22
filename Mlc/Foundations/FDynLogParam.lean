import Mlc.Foundations.FDynGreenJoint

/-!
# Continuity of the logarithm `ℓ_c` in the parameter

For `c ∉ M` let `ℓ_c = ellOut c` be a logarithm of `1 + c/z²` on `U_c = {G_c > G_c(0)}`, principal
beyond `farRadius c` (`FDynLogLiftOutside`). We show `(c, z) ↦ ℓ_c(z)` is continuous at every
`(c₀, z)` with `c₀ ∉ M`, `z ∈ U_{c₀}`.

The proof is an open-closed argument along the connected set `U_{c₀}`. On a small disc `D` around
`z*` and for `c` near `c₀`, `D ⊂ U_c` and `ℓ_c(z) - Log((1+c/z²)/g₀)` is constant on `D`
(its exponential is the constant `g₀ = 1 + c₀/z*²`), so the differences `ℓ_c(z) - ℓ_c(z')` are given
by principal logarithms, continuous in `(c, z)`. Hence the set of `z` where `c ↦ ℓ_c(z)` is
continuous at `c₀` is open and closed in `U_{c₀}`, and it contains the points beyond `farRadius c₀`
where `ℓ_c` is the principal logarithm.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

open Classical in
/-- A choice of logarithm of `1 + c/z²` on `U_c`, principal near infinity (for `c ∉ M`). -/
def ellOut (c : ℂ) : ℂ → ℂ :=
  if h : c ∉ MandelbrotSet then Classical.choose (exists_isBottcherLogU h) else fun _ => 0

lemma ellOut_spec {c : ℂ} (hc : c ∉ MandelbrotSet) : IsBottcherLogU c (ellOut c) := by
  unfold ellOut
  rw [dite_eq_left hc]
  exact Classical.choose_spec (exists_isBottcherLogU hc)

lemma continuousAt_green_zero {c₀ : ℂ} (hc₀ : c₀ ∉ MandelbrotSet) :
    ContinuousAt (fun c : ℂ => green_function c 0) c₀ := by
  have := continuousAt_green_of_not_mem_K (c₀ := c₀) (z₀ := 0) hc₀
  have hh : ContinuousAt (fun p : ℂ × ℂ => green_function p.1 p.2)
      ((fun c : ℂ => (c, (0 : ℂ))) c₀) := this
  exact ContinuousAt.comp (f := fun c : ℂ => (c, (0 : ℂ))) (x := c₀) hh (by fun_prop)

lemma eventually_not_mem_M {c₀ : ℂ} (hc₀ : c₀ ∉ MandelbrotSet) :
    ∀ᶠ c in 𝓝 c₀, c ∉ MandelbrotSet := by
  have h := (continuousAt_green_zero hc₀).eventually (lt_mem_nhds (green_zero_pos hc₀))
  filter_upwards [h] with c hc
  exact (green_function_pos_iff_not_mem_K c 0).mp hc

lemma continuousAt_farRadius {c₀ : ℂ} (hc₀ : c₀ ∉ MandelbrotSet) :
    ContinuousAt farRadius c₀ := by
  unfold farRadius
  refine Filter.Tendsto.max (by fun_prop : ContinuousAt (fun c : ℂ => 48 * (1 + ‖c‖)) c₀) ?_
  exact ((Real.continuous_exp.continuousAt).comp (continuousAt_green_zero hc₀)).add
    continuousAt_const

lemma eventually_disc_data {c₀ z₀ : ℂ} (hc₀ : c₀ ∉ MandelbrotSet) (hz₀ : z₀ ∈ Uc c₀) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, z₀), p.1 ∉ MandelbrotSet ∧ p.2 ∈ Uc p.1 ∧
      (1 + p.1 / p.2 ^ 2) / (1 + c₀ / z₀ ^ 2) ∈ slitPlane := by
  have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, z₀), p.1 ∉ MandelbrotSet :=
    (continuousAt_fst (p := (c₀, z₀))).eventually (eventually_not_mem_M hc₀)
  have h2 := eventually_mem_Uc hc₀ hz₀
  have hz0 := ne_zero_of_mem_Uc hz₀
  have hg0 := one_add_div_sq_ne_zero_of_mem_Uc hz₀
  have hcont : ContinuousAt (fun p : ℂ × ℂ => (1 + p.1 / p.2 ^ 2) / (1 + c₀ / z₀ ^ 2))
      (c₀, z₀) := by
    refine ContinuousAt.div_const ?_ _
    have hq : ContinuousAt (fun p : ℂ × ℂ => p.1 / p.2 ^ 2) (c₀, z₀) :=
      ContinuousAt.div (f := fun p : ℂ × ℂ => p.1) (g := fun p : ℂ × ℂ => p.2 ^ 2)
        continuousAt_fst (continuousAt_snd.pow 2) (pow_ne_zero 2 hz0)
    exact continuousAt_const.add hq
  have h3 : (fun p : ℂ × ℂ => (1 + p.1 / p.2 ^ 2) / (1 + c₀ / z₀ ^ 2)) (c₀, z₀) ∈ slitPlane := by
    simp only
    rw [div_self hg0]
    exact one_mem_slitPlane
  exact h1.and (h2.and (hcont.eventually_mem (isOpen_slitPlane.mem_nhds h3)))

/-- On a disc `D ⊂ U_c` the difference `ℓ_c z - ℓ_c z'` is a difference of principal logarithms. -/
lemma ellOut_sub_eq {c₀ z₀ c : ℂ} {r : ℝ} (hc : c ∉ MandelbrotSet)
    (hD : ∀ z ∈ ball z₀ r, z ∈ Uc c ∧ (1 + c / z ^ 2) / (1 + c₀ / z₀ ^ 2) ∈ slitPlane)
    (hg0 : 1 + c₀ / z₀ ^ 2 ≠ 0) {z z' : ℂ} (hz : z ∈ ball z₀ r) (hz' : z' ∈ ball z₀ r) :
    ellOut c z - ellOut c z' =
      Complex.log ((1 + c / z ^ 2) / (1 + c₀ / z₀ ^ 2)) -
        Complex.log ((1 + c / z' ^ 2) / (1 + c₀ / z₀ ^ 2)) := by
  have h := ellOut_spec hc
  set g₀ : ℂ := 1 + c₀ / z₀ ^ 2 with hg₀
  have : PreconnectedSpace (ball z₀ r) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball _ _).isPreconnected
  have hlogc : ContinuousOn (fun x : ℂ => Complex.log ((1 + c / x ^ 2) / g₀)) (ball z₀ r) :=
    fun x hx => (((differentiableAt_one_add_div_sq (ne_zero_of_mem_Uc (hD x hx).1)).div_const
      g₀).clog (hD x hx).2).continuousAt.continuousWithinAt
  have hℓc : ContinuousOn (ellOut c) (ball z₀ r) :=
    h.diff.continuousOn.mono (fun x hx => (hD x hx).1)
  have hexp : ∀ x : ball z₀ r, Complex.exp (ellOut c x - Complex.log ((1 + c / (x : ℂ) ^ 2) / g₀)) =
      Complex.exp (Complex.log g₀) := by
    intro x
    have hgx := one_add_div_sq_ne_zero_of_mem_Uc (hD x x.2).1
    have hq : (1 + c / (x : ℂ) ^ 2) / g₀ ≠ 0 := slitPlane_ne_zero (hD x x.2).2
    rw [Complex.exp_sub, h.exp_eq x (hD x x.2).1, Complex.exp_log hq, Complex.exp_log hg0]
    field_simp
  obtain ⟨n, hn⟩ := MLC.Foundations.Wind.continuous_log_unique
    (X := ball z₀ r)
    (L₁ := fun x => ellOut c x - Complex.log ((1 + c / (x : ℂ) ^ 2) / g₀))
    (L₂ := fun _ => Complex.log g₀)
    ((hℓc.sub hlogc).domRestrict) continuous_const hexp
  have e1 := hn ⟨z, hz⟩
  have e2 := hn ⟨z', hz'⟩
  simp only at e1 e2
  linear_combination e1 - e2

/-- Beyond `farRadius c₀`, `c ↦ ℓ_c(z₁)` is the principal logarithm, hence continuous. -/
lemma continuousAt_ellOut_far {c₀ z₁ : ℂ} (hc₀ : c₀ ∉ MandelbrotSet)
    (hz₁ : farRadius c₀ < ‖z₁‖) : ContinuousAt (fun c => ellOut c z₁) c₀ := by
  have hev : ∀ᶠ c in 𝓝 c₀, farRadius c < ‖z₁‖ :=
    (continuousAt_farRadius hc₀).eventually (gt_mem_nhds hz₁)
  have hnm := eventually_not_mem_M hc₀
  have hlog : ContinuousAt (fun c : ℂ => Complex.log (1 + c / z₁ ^ 2)) c₀ :=
    ContinuousAt.clog (continuousAt_const.add (continuousAt_id.div_const _))
      (one_add_div_sq_mem_slitPlane (far_subset_dom hz₁))
  refine hlog.congr ?_
  filter_upwards [hev, hnm] with c h1 h2
  exact ((ellOut_spec h2).eq_log z₁ h1).symm

/-- Local data at `zs ∈ U_{c₀}`: a disc `D` and a neighbourhood `V` of `c₀` with `D ⊂ U_c` and
the quotients in the slit plane. -/
lemma disc_data {c₀ zs : ℂ} (hc₀ : c₀ ∉ MandelbrotSet) (hzs : zs ∈ Uc c₀) :
    ∃ r > 0, ∃ V ∈ 𝓝 c₀, (∀ c ∈ V, c ∉ MandelbrotSet) ∧
      ∀ c ∈ V, ∀ z ∈ ball zs r, z ∈ Uc c ∧ (1 + c / z ^ 2) / (1 + c₀ / zs ^ 2) ∈ slitPlane := by
  obtain ⟨u, hu, v, hv, hsub⟩ := mem_nhds_prod_iff.mp (eventually_disc_data hc₀ hzs)
  obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.mp hv
  exact ⟨r, hr, u, hu, fun c hc => (hsub (mk_mem_prod hc (hrv (mem_ball_self hr)))).1,
    fun c hc z hz => (hsub (mk_mem_prod hc (hrv hz))).2⟩

lemma continuousAt_log_quot {c₀ z g : ℂ} (_hz : z ≠ 0) (hq : (1 + c₀ / z ^ 2) / g ∈ slitPlane) :
    ContinuousAt (fun c : ℂ => Complex.log ((1 + c / z ^ 2) / g)) c₀ :=
  ContinuousAt.clog (((continuousAt_const.add (continuousAt_id.div_const _)).div_const _)) hq

/-- **Continuity in `c` of `ℓ_c(z)`** for `z ∈ U_{c₀}`. -/
theorem continuousAt_ellOut_param {c₀ z : ℂ} (hc₀ : c₀ ∉ MandelbrotSet) (hz : z ∈ Uc c₀) :
    ContinuousAt (fun c => ellOut c z) c₀ := by
  set B : Set ℂ := {z | z ∈ Uc c₀ ∧ ContinuousAt (fun c => ellOut c z) c₀} with hB
  -- propagation inside a disc
  have prop : ∀ zs ∈ Uc c₀, ∃ r > 0, ball zs r ⊆ Uc c₀ ∧ ∀ z' ∈ ball zs r,
      ContinuousAt (fun c => ellOut c z') c₀ → ∀ z ∈ ball zs r,
        ContinuousAt (fun c => ellOut c z) c₀ := by
    intro zs hzs
    obtain ⟨r, hr, V, hV, hnm, hD⟩ := disc_data hc₀ hzs
    have hc₀V : c₀ ∈ V := mem_of_mem_nhds hV
    have hg0 := one_add_div_sq_ne_zero_of_mem_Uc hzs
    refine ⟨r, hr, fun z hz => (hD c₀ hc₀V z hz).1, fun z' hz' hcz' z hz => ?_⟩
    have hz0 := ne_zero_of_mem_Uc (hD c₀ hc₀V z hz).1
    have hz'0 := ne_zero_of_mem_Uc (hD c₀ hc₀V z' hz').1
    have hcont : ContinuousAt (fun c : ℂ => ellOut c z' +
        (Complex.log ((1 + c / z ^ 2) / (1 + c₀ / zs ^ 2)) -
          Complex.log ((1 + c / z' ^ 2) / (1 + c₀ / zs ^ 2)))) c₀ :=
      hcz'.add ((continuousAt_log_quot hz0 (hD c₀ hc₀V z hz).2).sub
        (continuousAt_log_quot hz'0 (hD c₀ hc₀V z' hz').2))
    refine hcont.congr ?_
    filter_upwards [hV] with c hcV
    have := ellOut_sub_eq (c₀ := c₀) (z₀ := zs) (c := c) (r := r) (hnm c hcV) (hD c hcV) hg0 hz hz'
    rw [← this]; ring
  have hBo : IsOpen B := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzU, hzc⟩
    obtain ⟨r, hr, hsub, hp⟩ := prop z hzU
    exact ⟨r, hr, fun z' hz' => ⟨hsub hz', hp z (mem_ball_self hr) hzc z' hz'⟩⟩
  have hCo : IsOpen (Uc c₀ \ B) := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzU, hzB⟩
    obtain ⟨r, hr, hsub, hp⟩ := prop z hzU
    refine ⟨r, hr, fun z' hz' => ⟨hsub hz', fun hz'B => hzB ⟨hzU, ?_⟩⟩⟩
    exact hp z' hz' hz'B.2 z (mem_ball_self hr)
  set z₁ : ℂ := ((farRadius c₀ + 1 : ℝ) : ℂ) with hz₁
  have hz₁n : farRadius c₀ < ‖z₁‖ := by
    rw [hz₁, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [farRadius_nonneg c₀])]
    linarith
  have hz₁B : z₁ ∈ B := ⟨far_subset_Uc hz₁n, continuousAt_ellOut_far hc₀ hz₁n⟩
  have hall : Uc c₀ ⊆ B :=
    (isConnected_Uc hc₀).isPreconnected.subset_left_of_subset_union hBo hCo
      (disjoint_sdiff_self_right) (fun w hw => by
        by_cases h : w ∈ B
        · exact Or.inl h
        · exact Or.inr ⟨hw, h⟩)
      ⟨z₁, far_subset_Uc hz₁n, hz₁B⟩
  exact (hall hz).2

/-- **Joint continuity of `ℓ_c(z)`** at `(c₀, z)` for `c₀ ∉ M`, `z ∈ U_{c₀}`. -/
theorem continuousAt_ellOut {c₀ z : ℂ} (hc₀ : c₀ ∉ MandelbrotSet) (hz : z ∈ Uc c₀) :
    ContinuousAt (fun p : ℂ × ℂ => ellOut p.1 p.2) (c₀, z) := by
  obtain ⟨r, hr, V, hV, hnm, hD⟩ := disc_data hc₀ hz
  have hc₀V : c₀ ∈ V := mem_of_mem_nhds hV
  have hg0 := one_add_div_sq_ne_zero_of_mem_Uc hz
  have hz0 := ne_zero_of_mem_Uc hz
  have hw : ∀ w ∈ ball z r, w ≠ 0 := fun w hw => ne_zero_of_mem_Uc (hD c₀ hc₀V w hw).1
  have hq : ∀ w ∈ ball z r, (1 + c₀ / w ^ 2) / (1 + c₀ / z ^ 2) ∈ slitPlane :=
    fun w hw => (hD c₀ hc₀V w hw).2
  have hq0 := hq z (mem_ball_self hr)
  have hcont : ContinuousAt (fun p : ℂ × ℂ => ellOut p.1 z +
      (Complex.log ((1 + p.1 / p.2 ^ 2) / (1 + c₀ / z ^ 2)) -
        Complex.log ((1 + p.1 / z ^ 2) / (1 + c₀ / z ^ 2)))) (c₀, z) := by
    refine ((continuousAt_ellOut_param hc₀ hz).comp (f := fun p : ℂ × ℂ => p.1)
      (x := (c₀, z)) continuousAt_fst).add (ContinuousAt.sub ?_ ?_)
    · refine ContinuousAt.clog ?_ ?_
      · refine ContinuousAt.div_const (continuousAt_const.add
          (continuousAt_fst.div (continuousAt_snd.pow 2) (pow_ne_zero 2 hz0))) _
      · exact hq0
    · exact (continuousAt_log_quot hz0 hq0).comp (f := fun p : ℂ × ℂ => p.1) (x := (c₀, z))
        continuousAt_fst
  refine hcont.congr ?_
  have hVn : V ×ˢ ball z r ∈ 𝓝 (c₀, z) := prod_mem_nhds hV (ball_mem_nhds z hr)
  filter_upwards [hVn] with p hp
  have := ellOut_sub_eq (c₀ := c₀) (z₀ := z) (c := p.1) (r := r) (hnm p.1 hp.1) (hD p.1 hp.1)
    hg0 hp.2 (mem_ball_self hr)
  rw [← this]; ring

end

end MLC.Quadratic
