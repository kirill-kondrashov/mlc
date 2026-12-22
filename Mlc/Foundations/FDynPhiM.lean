import Mlc.Foundations.FDynBottcher

/-!
# The Douady-Hubbard coordinate of the parameter plane near infinity

The Böttcher coordinate of the critical value, `Φ_M(c) = φ_c(c)`, with the series of `FDynBottcher.lean`
evaluated at `z = c`:

  `Φ_M(c) = c · exp (∑_{j ≥ 0} 2^{-(j+1)} Log (1 + c / z_j²))`, `z_j = f_c^j(c)`.

For `‖c‖ > 4` the orbit of the critical value satisfies `‖z_j‖ ≥ ‖c‖`, so `‖c / z_j²‖ ≤ 1 / ‖c‖ < 1/4`, the series
converges uniformly on `{4 < ‖c‖}`, and:

* `phiM_differentiableOn`: `Φ_M` is holomorphic on `{4 < ‖c‖}` (Weierstrass, in the single variable `c`);
* `norm_phiM_sub_le`: `‖Φ_M(c) - c‖ ≤ 3`;
* `phiM_injOn`: `Φ_M` is injective on `{24 < ‖c‖}` (Cauchy's estimate for the derivative of `Φ_M - id`);
* `phiM_sq`: `φ_c(f_c(c)) = Φ_M(c)²`, with `f_c(c)` in the domain of `φ_c`;
* `log_norm_phiM`: `log ‖Φ_M(c)‖ = G_c(c)`, the Green function of the Mandelbrot set at `c`.

By hand: this is the first stage of the Douady-Hubbard parametrization of the exterior of `M`. The extension to
`ℂ ∖ M`, the connectedness of `M` and the conformality of `Φ_M` are not done. No improvement on the literature.
-/

namespace MLC.Quadratic

open Complex Filter Topology Metric

noncomputable section

/-- The Douady-Hubbard coordinate near infinity: the Böttcher coordinate of the critical value. -/
def PhiM (c : ℂ) : ℂ := bottcher c c

lemma norm_orbit_diag_ge {c : ℂ} (hc : 4 < ‖c‖) (j : ℕ) : ‖c‖ ≤ ‖orbit c c j‖ := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    rw [orbit_succ]
    unfold fc
    have h1 := norm_sub_norm_le (orbit c c j ^ 2) (-c)
    rw [sub_neg_eq_add, norm_pow, norm_neg] at h1
    nlinarith [norm_nonneg c]

lemma norm_div_orbit_diag_le {c : ℂ} (hc : 4 < ‖c‖) (j : ℕ) : ‖c / orbit c c j ^ 2‖ ≤ 1 / ‖c‖ := by
  have h0 : 0 < ‖c‖ := by linarith
  have h1 := norm_orbit_diag_ge hc j
  have hz : 0 < ‖orbit c c j‖ ^ 2 := by
    have : 0 < ‖orbit c c j‖ := by linarith
    positivity
  rw [norm_div, norm_pow, div_le_div_iff₀ hz h0]
  nlinarith [norm_nonneg c]

lemma one_div_norm_lt {c : ℂ} (hc : 4 < ‖c‖) : 1 / ‖c‖ < 1 / 4 := by
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

lemma norm_bottcherTerm_diag_le {c : ℂ} (hc : 4 < ‖c‖) (j : ℕ) :
    ‖bottcherTerm c c j‖ ≤ (1 / 2 : ℝ) ^ (j + 1) * (3 / 2 * (1 / ‖c‖)) := by
  unfold bottcherTerm
  rw [norm_mul, norm_pow]
  have hlt : ‖c / orbit c c j ^ 2‖ < 1 / 2 :=
    lt_of_le_of_lt (norm_div_orbit_diag_le hc j) (by linarith [one_div_norm_lt hc])
  have hlog := Complex.norm_log_one_add_half_le_self hlt.le
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [this]
  gcongr
  exact hlog.trans (by gcongr; exact norm_div_orbit_diag_le hc j)

lemma norm_bottcherTerm_diag_le_uniform {c : ℂ} (hc : 4 < ‖c‖) (j : ℕ) :
    ‖bottcherTerm c c j‖ ≤ (1 / 2 : ℝ) ^ (j + 1) * (3 / 8) := by
  refine (norm_bottcherTerm_diag_le hc j).trans ?_
  gcongr
  linarith [one_div_norm_lt hc]

lemma summable_diag_bound : Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (3 / 8) := by
  have hg : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ((hg.mul_right (3 / 8 : ℝ)).mul_left (1 / 2 : ℝ)).congr fun j => ?_
  ring

lemma summable_bottcherTerm_diag {c : ℂ} (hc : 4 < ‖c‖) : Summable fun j => bottcherTerm c c j :=
  Summable.of_norm_bounded summable_diag_bound fun j => norm_bottcherTerm_diag_le_uniform hc j

lemma norm_bottcherExp_diag_le {c : ℂ} (hc : 4 < ‖c‖) :
    ‖bottcherExp c c‖ ≤ 3 / 2 * (1 / ‖c‖) := by
  set K : ℝ := 3 / 2 * (1 / ‖c‖) with hK
  have hg : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * K) K := by
    have := hasSum_geometric_two.mul_left (1 / 2 * K)
    convert this using 1
    · funext j; ring
    · ring
  exact tsum_of_norm_bounded hg fun j => norm_bottcherTerm_diag_le hc j

lemma norm_phiM_exp_le {c : ℂ} (hc : 4 < ‖c‖) : ‖bottcherExp c c‖ ≤ 1 := by
  have := norm_bottcherExp_diag_le hc
  linarith [one_div_norm_lt hc]

/-- `‖Φ_M(c) - c‖ ≤ 3`. -/
theorem norm_phiM_sub_le {c : ℂ} (hc : 4 < ‖c‖) : ‖PhiM c - c‖ ≤ 3 := by
  have h0 : 0 < ‖c‖ := by linarith
  have h2 := Complex.norm_exp_sub_one_le (norm_phiM_exp_le hc)
  have : PhiM c - c = c * (Complex.exp (bottcherExp c c) - 1) := by unfold PhiM bottcher; ring
  rw [this, norm_mul]
  calc ‖c‖ * ‖Complex.exp (bottcherExp c c) - 1‖ ≤ ‖c‖ * (2 * (3 / 2 * (1 / ‖c‖))) := by
        gcongr; exact h2.trans (by gcongr; exact norm_bottcherExp_diag_le hc)
    _ = 3 := by field_simp

lemma norm_phiM_ge {c : ℂ} (hc : 4 < ‖c‖) : 1 ≤ ‖PhiM c‖ := by
  have := norm_phiM_sub_le hc
  have h2 := norm_sub_norm_le c (PhiM c)
  rw [norm_sub_rev] at h2
  linarith

lemma phiM_ne_zero {c : ℂ} (hc : 4 < ‖c‖) : PhiM c ≠ 0 := by
  intro h
  have := norm_phiM_ge hc
  rw [h, norm_zero] at this
  linarith

lemma differentiable_orbit_diag (j : ℕ) : Differentiable ℂ (fun c => orbit c c j) := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    have : (fun c => orbit c c (j + 1)) = fun c => (orbit c c j) ^ 2 + c := by
      funext c; simp [orbit_succ, fc]
    rw [this]
    exact (ih.pow 2).add differentiable_id

lemma differentiableOn_bottcherTerm_diag (j : ℕ) :
    DifferentiableOn ℂ (fun c => bottcherTerm c c j) {c : ℂ | 4 < ‖c‖} := by
  intro c hc
  have hc' : 4 < ‖c‖ := hc
  have hne : orbit c c j ≠ 0 := by
    intro h0
    have := norm_orbit_diag_ge hc' j
    rw [h0, norm_zero] at this
    linarith
  have h1 : DifferentiableAt ℂ (fun c => orbit c c j) c := (differentiable_orbit_diag j) c
  have hne2 : orbit c c j ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have h1sq : DifferentiableAt ℂ (fun c => orbit c c j ^ 2) c := h1.pow 2
  have h2 : DifferentiableAt ℂ (fun c => 1 + c / orbit c c j ^ 2) c :=
    (differentiableAt_const (1 : ℂ)).add ((differentiableAt_id (𝕜 := ℂ)).div h1sq hne2)
  have hslit : 1 + c / orbit c c j ^ 2 ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    exact lt_of_le_of_lt (norm_div_orbit_diag_le hc' j) (by linarith [one_div_norm_lt hc'])
  have h3 : DifferentiableAt ℂ (fun c => Complex.log (1 + c / orbit c c j ^ 2)) c := h2.clog hslit
  exact (((differentiableAt_const _).mul h3).differentiableWithinAt)

/-- **`Φ_M` is holomorphic on `{4 < ‖c‖}`.** -/
theorem phiM_differentiableOn : DifferentiableOn ℂ PhiM {c : ℂ | 4 < ‖c‖} := by
  have hU : IsOpen {c : ℂ | 4 < ‖c‖} := isOpen_lt continuous_const continuous_norm
  have hexp : DifferentiableOn ℂ (fun c => bottcherExp c c) {c : ℂ | 4 < ‖c‖} :=
    differentiableOn_tsum_of_summable_norm summable_diag_bound differentiableOn_bottcherTerm_diag hU
      fun j _ hc => norm_bottcherTerm_diag_le_uniform hc j
  exact differentiableOn_id.mul hexp.cexp

/-! ### Injectivity near infinity -/

/-- The derivative of `Φ_M - id` is small far away (Cauchy's estimate on the disc of radius `‖u‖/2`). -/
lemma norm_deriv_phiM_sub_le {u : ℂ} (hu : 12 < ‖u‖) :
    ‖deriv (fun v => PhiM v - v) u‖ ≤ 1 / 2 := by
  have hu0 : 0 < ‖u‖ := by linarith
  have hΦ : DifferentiableOn ℂ (fun v => PhiM v - v) {c : ℂ | 4 < ‖c‖} :=
    phiM_differentiableOn.sub differentiableOn_id
  have hsub : closedBall u (‖u‖ / 2) ⊆ {c : ℂ | 4 < ‖c‖} := fun v hv => by
    have h1 : ‖u‖ - ‖u‖ / 2 ≤ ‖v‖ := by
      have := norm_sub_norm_le u v
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hv
      linarith
    show 4 < ‖v‖
    linarith
  have hd := hΦ.diffContOnCl_ball hsub
  have hC : ∀ v ∈ sphere u (‖u‖ / 2), ‖PhiM v - v‖ ≤ 3 := fun v hv =>
    norm_phiM_sub_le (hsub (sphere_subset_closedBall hv))
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < ‖u‖ / 2) hd hC
  refine this.trans ?_
  rw [div_le_iff₀ (by linarith : 0 < ‖u‖ / 2)] 
  linarith

/-- **Injectivity near infinity**: `Φ_M` is injective on `{24 < ‖c‖}`. -/
theorem phiM_injOn : Set.InjOn PhiM {c : ℂ | 24 < ‖c‖} := by
  intro z hz w hw hzw
  simp only [Set.mem_ofPred_eq] at hz hw
  have hz4 : 4 < ‖z‖ := by linarith
  have hw4 : 4 < ‖w‖ := by linarith
  have hdist : ‖w - z‖ ≤ 6 := by
    have : w - z = (PhiM z - z) - (PhiM w - w) := by rw [hzw]; ring
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith [norm_phiM_sub_le hz4, norm_phiM_sub_le hw4])
  have hwmem : w ∈ ball z (‖z‖ / 4) := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hconv : Convex ℝ (ball z (‖z‖ / 4)) := convex_ball _ _
  have hΦ : DifferentiableOn ℂ (fun v => PhiM v - v) {c : ℂ | 4 < ‖c‖} :=
    phiM_differentiableOn.sub differentiableOn_id
  have hin : ∀ u ∈ ball z (‖z‖ / 4), 12 < ‖u‖ := fun u hu => by
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hu
    have := norm_sub_norm_le z u
    linarith
  have hLip := hconv.norm_image_sub_le_of_norm_deriv_le (f := fun v => PhiM v - v)
    (C := 1 / 2) (x := z) (y := w)
    (fun u hu => hΦ.differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (show 4 < ‖u‖ by linarith [hin u hu])))
    (fun u hu => norm_deriv_phiM_sub_le (hin u hu)) (mem_ball_self (by linarith)) hwmem
  have hform : PhiM w - w - (PhiM z - z) = -(w - z) := by rw [hzw]; ring
  rw [hform, norm_neg] at hLip
  have : ‖w - z‖ = 0 := by linarith [norm_nonneg (w - z)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

/-! ### The functional equation and the Green function -/

lemma bottcherExp_fc_of_summable {c z : ℂ} (hs : Summable fun j => bottcherTerm c z j) :
    bottcherExp c (fc c z) = 2 * bottcherExp c z - Complex.log (1 + c / z ^ 2) := by
  have h0 : bottcherTerm c z 0 = 1 / 2 * Complex.log (1 + c / z ^ 2) := by
    simp [bottcherTerm, orbit]
  have h1 : bottcherExp c z = bottcherTerm c z 0 + ∑' j, bottcherTerm c z (j + 1) :=
    hs.tsum_eq_zero_add
  have h2 : bottcherExp c (fc c z) = 2 * ∑' j, bottcherTerm c z (j + 1) := by
    unfold bottcherExp
    simp_rw [bottcherTerm_fc]
    exact tsum_mul_left
  rw [h2]
  rw [h0] at h1
  linear_combination (-2) * h1

lemma fc_critical_value_mem_dom {c : ℂ} (hc : 4 < ‖c‖) : fc c c ∈ bottcherDom c := by
  show R c < ‖fc c c‖
  have hR : R c = 1 + ‖c‖ := by
    unfold R; exact max_eq_right (by linarith)
  have h1 := norm_sub_norm_le (c ^ 2) (-c)
  rw [sub_neg_eq_add, norm_pow, norm_neg] at h1
  unfold fc
  rw [hR]
  nlinarith [norm_nonneg c]

/-- **The functional equation at the critical value**: `φ_c(f_c(c)) = Φ_M(c)²`. -/
theorem phiM_sq {c : ℂ} (hc : 4 < ‖c‖) : bottcher c (fc c c) = PhiM c ^ 2 := by
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; linarith
  have hne : 1 + c / c ^ 2 ≠ 0 := by
    have : 1 + c / c ^ 2 = 1 + c⁻¹ := by field_simp
    rw [this]
    intro h
    have h1 : c⁻¹ = -1 := by linear_combination h
    have : ‖c⁻¹‖ = 1 := by rw [h1]; simp
    rw [norm_inv] at this
    have h0 : 0 < ‖c‖ := by linarith
    field_simp at this
    linarith
  have e2 : Complex.exp (2 * bottcherExp c c) = Complex.exp (bottcherExp c c) ^ 2 := by
    rw [sq, ← Complex.exp_add]; ring_nf
  have hne2 : c ^ 2 + c ≠ 0 := by
    intro h
    apply hne
    rw [show 1 + c / c ^ 2 = (c ^ 2 + c) / c ^ 2 by field_simp, h, zero_div]
  have hc1 : c + 1 ≠ 0 := by
    intro h
    have : c = -1 := by linear_combination h
    rw [this] at hc; simp at hc
  unfold PhiM bottcher
  rw [bottcherExp_fc_of_summable (summable_bottcherTerm_diag hc), Complex.exp_sub,
    Complex.exp_log hne, e2]
  unfold fc
  field_simp

/-- **`log ‖Φ_M(c)‖ = G_c(c)`**: the modulus of the Douady-Hubbard coordinate is the exponential of the Green
function of the critical value. -/
theorem log_norm_phiM {c : ℂ} (hc : 4 < ‖c‖) : Real.log ‖PhiM c‖ = green_function c c := by
  have h1 := log_norm_bottcher (fc_critical_value_mem_dom hc)
  rw [phiM_sq hc, green_function_functional_eq, norm_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

end

end MLC.Quadratic
