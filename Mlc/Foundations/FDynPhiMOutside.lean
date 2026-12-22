import Mlc.Foundations.FDynLogParam
import Mlc.Foundations.FDynPhiM
import Mlc.MandelbrotCompact

/-!
# The Douady-Hubbard coordinate on `ℂ ∖ M`

For `c ∉ M` the critical value lies in `U_c = {G_c > G_c(0)}`, so `Φ_M(c) := Φ_c(c)` is defined
(`PhiMExt`), with `log |Φ_M(c)| = G_c(c)` and `Φ_M(c)^{2ⁿ} = φ_c(f_cⁿ(c))` as soon as `f_cⁿ(c)` is
beyond `farRadius c`.

* **Continuity** of `c ↦ Φ_M(c)` on `ℂ ∖ M`: for `n` large `Φ_M(c) = c · exp (Epart c ℓ_c c n)`, a finite
  sum of the continuous functions `c ↦ ℓ_c(f_c^j c)` (`FDynLogParam`) and a tail
  `2⁻ⁿ S_c(f_cⁿ c)` which is jointly continuous (uniform bound on the series).
* **Holomorphy**: `Φ_M(c)^{2ⁿ} = H(c) := φ_c(f_cⁿ c)`, and `H` is holomorphic in the single variable
  `c` (a series of holomorphic functions of `c`, on the open set `{R c < ‖f_cⁿ c‖}`). A continuous
  `2ⁿ`-th root of a nonvanishing holomorphic function is holomorphic (the ratio to a holomorphic
  root takes values in the finite set of roots of unity).
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

/-- The Douady-Hubbard coordinate `Φ_M(c) = Φ_c(c)` on `ℂ ∖ M`. -/
def PhiMExt (c : ℂ) : ℂ := bottcherU c (ellOut c) c

lemma self_mem_Uc {c : ℂ} (hc : c ∉ MandelbrotSet) : c ∈ Uc c := by
  have h := green_function_functional_eq c 0
  have h0 : fc c 0 = c := by simp [fc]
  rw [h0] at h
  have := green_zero_pos hc
  show green_function c 0 < green_function c c
  linarith

/-- `log |Φ_M(c)| = G_c(c)` on `ℂ ∖ M`. -/
theorem log_norm_phiMExt {c : ℂ} (hc : c ∉ MandelbrotSet) :
    Real.log ‖PhiMExt c‖ = green_function c c :=
  log_norm_bottcherU (ellOut_spec hc) (self_mem_Uc hc)

lemma phiMExt_ne_zero {c : ℂ} (hc : c ∉ MandelbrotSet) : PhiMExt c ≠ 0 :=
  bottcherU_ne_zero (self_mem_Uc hc)

/-! ## Joint continuity of the Böttcher exponent -/

lemma norm_div_R_sq_le (c : ℂ) : ‖c‖ / R c ^ 2 ≤ 1 / 4 := by
  have h1 : 1 + ‖c‖ ≤ R c := le_max_right _ _
  have h2 : (0 : ℝ) < R c ^ 2 := by have := R_ge_two c; positivity
  rw [div_le_iff₀ h2]
  nlinarith [norm_nonneg c, sq_nonneg (1 - ‖c‖)]

lemma continuousOn_bottcherExp_joint :
    ContinuousOn (fun p : ℂ × ℂ => bottcherExp p.1 p.2) {p : ℂ × ℂ | R p.1 < ‖p.2‖} := by
  refine continuousOn_tsum (u := fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (3 / 8)) (fun j => ?_) ?_
    (fun j p hp => ?_)
  · intro p hp
    have hpd : p.2 ∈ bottcherDom p.1 := hp
    have hj := norm_gt_of_mem_dom hpd j
    have hne : orbit p.1 p.2 j ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hj
      linarith [R_pos p.1]
    have hq : ContinuousAt (fun q : ℂ × ℂ => q.1 / orbit q.1 q.2 j ^ 2) p :=
      ContinuousAt.div (f := fun q : ℂ × ℂ => q.1) (g := fun q : ℂ × ℂ => orbit q.1 q.2 j ^ 2)
        continuousAt_fst (((continuous_orbit_joint j).continuousAt).pow 2) (pow_ne_zero 2 hne)
    have hcont : ContinuousAt (fun q : ℂ × ℂ => Complex.log (1 + q.1 / orbit q.1 q.2 j ^ 2)) p :=
      ContinuousAt.clog (continuousAt_const.add hq) (one_add_div_sq_mem_slitPlane hj)
    exact (continuousAt_const.mul hcont).continuousWithinAt
  · have hg : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine ((hg.mul_right (3 / 8 : ℝ)).mul_left (1 / 2 : ℝ)).congr fun j => ?_
    ring
  · have hpd : p.2 ∈ bottcherDom p.1 := hp
    refine (norm_bottcherTerm_le_uniform hpd j).trans ?_
    have := norm_div_R_sq_le p.1
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma isOpen_bottcherDom_joint : IsOpen {p : ℂ × ℂ | R p.1 < ‖p.2‖} :=
  isOpen_lt (continuous_R.comp continuous_fst) (continuous_norm.comp continuous_snd)

lemma continuous_orbit_diag (n : ℕ) : Continuous (fun c : ℂ => orbit c c n) :=
  (continuous_orbit_joint n).comp (continuous_id.prodMk continuous_id)

/-- `c ↦ S_c(f_cⁿ c)` is continuous where `f_cⁿ c` is in the domain of `φ_c`. -/
lemma continuousAt_bottcherExp_diag {c₀ : ℂ} {n : ℕ} (h : R c₀ < ‖orbit c₀ c₀ n‖) :
    ContinuousAt (fun c : ℂ => bottcherExp c (orbit c c n)) c₀ := by
  have hc : ContinuousAt (fun c : ℂ => (c, orbit c c n)) c₀ :=
    (continuous_id.prodMk (continuous_orbit_diag n)).continuousAt
  have h2 : ContinuousAt (fun p : ℂ × ℂ => bottcherExp p.1 p.2) ((fun c : ℂ => (c, orbit c c n)) c₀) :=
    continuousOn_bottcherExp_joint.continuousAt (isOpen_bottcherDom_joint.mem_nhds h)
  exact ContinuousAt.comp (f := fun c : ℂ => (c, orbit c c n)) (x := c₀) h2 hc

/-- `Φ_M(c) = c · exp (Epart c ℓ_c c n)` once `f_cⁿ(c)` is beyond `farRadius c`. -/
lemma phiMExt_eq_epart {c : ℂ} (hc : c ∉ MandelbrotSet) {n : ℕ}
    (hn : farRadius c < ‖orbit c c n‖) :
    PhiMExt c = c * Complex.exp (Epart c (ellOut c) c n) := by
  unfold PhiMExt bottcherU
  rw [LamF_eq (ellOut_spec hc).eq_log hn]

/-- `Φ_M(c)^{2ⁿ} = φ_c(f_cⁿ(c))` once `f_cⁿ(c)` is beyond `farRadius c`. -/
lemma phiMExt_pow_eq {c : ℂ} (hc : c ∉ MandelbrotSet) {n : ℕ}
    (hn : farRadius c < ‖orbit c c n‖) :
    PhiMExt c ^ (2 ^ n) = bottcher c (orbit c c n) := by
  have h := ellOut_spec hc
  rw [← bottcherU_eq_bottcher h.eq_log hn, bottcherU_orbit h (self_mem_Uc hc) n]
  rfl

/-- **Continuity of the Douady-Hubbard coordinate on `ℂ ∖ M`.** -/
theorem continuousAt_phiMExt {c₀ : ℂ} (hc₀ : c₀ ∉ MandelbrotSet) :
    ContinuousAt PhiMExt c₀ := by
  obtain ⟨n, hn⟩ := exists_orbit_beyond_far (Uc_notMem_K (self_mem_Uc hc₀))
  have hev1 : ∀ᶠ c in 𝓝 c₀, farRadius c < ‖orbit c c n‖ :=
    (continuousAt_farRadius hc₀).eventually_lt
      (continuous_norm.comp (continuous_orbit_diag n)).continuousAt hn
  have hev2 := eventually_not_mem_M hc₀
  have hRn : R c₀ < ‖orbit c₀ c₀ n‖ :=
    lt_of_le_of_lt (le_trans (R_le_big c₀) (le_max_left _ _)) hn
  have hterm : ∀ j ∈ Finset.range n, ContinuousAt
      (fun c : ℂ => (1 / 2 : ℂ) ^ (j + 1) * ellOut c (orbit c c j)) c₀ := by
    intro j _
    refine continuousAt_const.mul ?_
    have h1 : ContinuousAt (fun p : ℂ × ℂ => ellOut p.1 p.2)
        ((fun c : ℂ => (c, orbit c c j)) c₀) :=
      continuousAt_ellOut hc₀ (orbit_mem_Uc (self_mem_Uc hc₀) j)
    exact ContinuousAt.comp (f := fun c : ℂ => (c, orbit c c j)) (x := c₀) h1
      (continuous_id.prodMk (continuous_orbit_diag j)).continuousAt
  have hEpart : ContinuousAt (fun c : ℂ => Epart c (ellOut c) c n) c₀ := by
    unfold Epart
    exact (tendsto_finsetSum (Finset.range n) hterm).add
      (continuousAt_const.mul (continuousAt_bottcherExp_diag hRn))
  have hmain : ContinuousAt (fun c : ℂ => c * Complex.exp (Epart c (ellOut c) c n)) c₀ :=
    continuousAt_id.mul hEpart.cexp
  refine hmain.congr ?_
  filter_upwards [hev1, hev2] with c h1 h2
  exact (phiMExt_eq_epart h2 h1).symm

/-! ## Holomorphy -/

/-- **A continuous `m`-th root of a nonvanishing holomorphic function is holomorphic.** The ratio
to a holomorphic root takes values in the finite set of `m`-th roots of unity, so it is locally
constant. -/
theorem differentiableAt_of_pow_eq {F H : ℂ → ℂ} {c₀ : ℂ} {m : ℕ} (hm : 0 < m)
    (hF : ContinuousAt F c₀) (hH : DifferentiableAt ℂ H c₀) (hH0 : H c₀ ≠ 0)
    (hFH : ∀ᶠ c in 𝓝 c₀, F c ^ m = H c) : DifferentiableAt ℂ F c₀ := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ, ρ ^ m = H c₀ := IsAlgClosed.exists_pow_nat_eq _ hm
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hρ
    exact hH0 hρ.symm
  set r : ℂ → ℂ := fun c => ρ * Complex.exp (Complex.log (H c / H c₀) / m) with hr
  have hslit : H c₀ / H c₀ ∈ slitPlane := by rw [div_self hH0]; exact one_mem_slitPlane
  have hq : ContinuousAt (fun c => H c / H c₀) c₀ := hH.continuousAt.div_const _
  have hev_slit : ∀ᶠ c in 𝓝 c₀, H c / H c₀ ∈ slitPlane :=
    hq.eventually_mem (isOpen_slitPlane.mem_nhds hslit)
  have hrd : DifferentiableAt ℂ r c₀ :=
    (((hH.div_const _).clog hslit).div_const (m : ℂ)).cexp.const_mul ρ
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hrm : ∀ᶠ c in 𝓝 c₀, r c ^ m = H c := by
    filter_upwards [hev_slit] with c hc
    have hHc0 : H c / H c₀ ≠ 0 := slitPlane_ne_zero hc
    show (ρ * Complex.exp (Complex.log (H c / H c₀) / m)) ^ m = H c
    rw [mul_pow, hρ, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hm0, Complex.exp_log hHc0]
    field_simp
  have hr0 : ∀ c, r c ≠ 0 := fun c => mul_ne_zero hρ0 (Complex.exp_ne_zero _)
  set u : ℂ → ℂ := fun c => F c / r c with hu
  have hu_c : ContinuousAt u c₀ := hF.div hrd.continuousAt (hr0 c₀)
  have hupow : ∀ᶠ c in 𝓝 c₀, u c ^ m = 1 := by
    filter_upwards [hFH, hrm] with c h1 h2
    show (F c / r c) ^ m = 1
    rw [div_pow, h1, ← h2, div_self (pow_ne_zero m (hr0 c))]
  have hfin : Set.Finite {ζ : ℂ | ζ ^ m = 1} := by
    have : {ζ : ℂ | ζ ^ m = 1} = ↑(Polynomial.nthRoots m (1 : ℂ)).toFinset := by
      ext ζ; simp [Polynomial.mem_nthRoots hm]
    rw [this]; exact Finset.finite_toSet _
  have hclosed : IsClosed ({ζ : ℂ | ζ ^ m = 1} \ {u c₀}) := (hfin.sdiff).isClosed
  have hmem : ({ζ : ℂ | ζ ^ m = 1} \ {u c₀})ᶜ ∈ 𝓝 (u c₀) :=
    hclosed.isOpen_compl.mem_nhds (by simp)
  have hev_u : ∀ᶠ c in 𝓝 c₀, u c ∈ ({ζ : ℂ | ζ ^ m = 1} \ {u c₀})ᶜ := hu_c.eventually hmem
  have hconst : ∀ᶠ c in 𝓝 c₀, F c = u c₀ * r c := by
    filter_upwards [hupow, hev_u] with c h1 h2
    have huc : u c = u c₀ := by
      by_contra hne
      exact h2 ⟨h1, hne⟩
    have : F c = u c * r c := by simp only [hu]; field_simp [hr0 c]
    rw [this, huc]
  exact (hrd.const_mul (u c₀)).congr_of_eventuallyEq hconst

lemma isOpen_dom_diag (n : ℕ) : IsOpen {c : ℂ | R c < ‖orbit c c n‖} :=
  isOpen_lt continuous_R (continuous_norm.comp (continuous_orbit_diag n))

/-- `c ↦ φ_c(f_cⁿ c)` is holomorphic where `f_cⁿ c` is in the domain of `φ_c`: it is a series of
holomorphic functions of the single variable `c`. -/
lemma differentiableOn_bottcher_orbit_diag (n : ℕ) :
    DifferentiableOn ℂ (fun c : ℂ => bottcher c (orbit c c n)) {c : ℂ | R c < ‖orbit c c n‖} := by
  have hterm : ∀ j : ℕ, DifferentiableOn ℂ (fun c : ℂ => bottcherTerm c (orbit c c n) j)
      {c : ℂ | R c < ‖orbit c c n‖} := by
    intro j c hc
    have hcd : orbit c c n ∈ bottcherDom c := hc
    have hj := norm_gt_of_mem_dom hcd j
    rw [orbit_orbit] at hj
    have hne : orbit c c (j + n) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hj
      linarith [R_pos c]
    have h1 : DifferentiableAt ℂ (fun c : ℂ => orbit c c (j + n)) c := differentiable_orbit_diag _ c
    have hne2 : orbit c c (j + n) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have h1sq : DifferentiableAt ℂ (fun c : ℂ => orbit c c (j + n) ^ 2) c := h1.pow 2
    have h2 : DifferentiableAt ℂ (fun c : ℂ => 1 + c / orbit c c (j + n) ^ 2) c :=
      (differentiableAt_const (1 : ℂ)).add ((differentiableAt_id (𝕜 := ℂ)).div h1sq hne2)
    have h3 := h2.clog (one_add_div_sq_mem_slitPlane hj)
    simp only [bottcherTerm, orbit_orbit]
    exact ((differentiableAt_const _).mul h3).differentiableWithinAt
  have hexp : DifferentiableOn ℂ (fun c : ℂ => bottcherExp c (orbit c c n))
      {c : ℂ | R c < ‖orbit c c n‖} := by
    refine differentiableOn_tsum_of_summable_norm (u := fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (3 / 8))
      ?_ hterm (isOpen_dom_diag n) (fun j c hc => ?_)
    · have hg : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine ((hg.mul_right (3 / 8 : ℝ)).mul_left (1 / 2 : ℝ)).congr fun j => ?_
      ring
    · have hcd : orbit c c n ∈ bottcherDom c := hc
      refine (norm_bottcherTerm_le_uniform hcd j).trans ?_
      have := norm_div_R_sq_le c
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact (differentiable_orbit_diag n).differentiableOn.mul hexp.cexp

/-- **Holomorphy of the Douady-Hubbard coordinate on `ℂ ∖ M`.** -/
theorem phiMExt_differentiableAt {c₀ : ℂ} (hc₀ : c₀ ∉ MandelbrotSet) :
    DifferentiableAt ℂ PhiMExt c₀ := by
  obtain ⟨n, hn⟩ := exists_orbit_beyond_far (Uc_notMem_K (self_mem_Uc hc₀))
  have hev1 : ∀ᶠ c in 𝓝 c₀, farRadius c < ‖orbit c c n‖ :=
    (continuousAt_farRadius hc₀).eventually_lt
      (continuous_norm.comp (continuous_orbit_diag n)).continuousAt hn
  have hev2 := eventually_not_mem_M hc₀
  have hRn : R c₀ < ‖orbit c₀ c₀ n‖ :=
    lt_of_le_of_lt (le_trans (R_le_big c₀) (le_max_left _ _)) hn
  have hHd : DifferentiableAt ℂ (fun c : ℂ => bottcher c (orbit c c n)) c₀ :=
    (differentiableOn_bottcher_orbit_diag n).differentiableAt ((isOpen_dom_diag n).mem_nhds hRn)
  have hH0 : bottcher c₀ (orbit c₀ c₀ n) ≠ 0 :=
    mul_ne_zero (ne_zero_of_mem_dom hRn) (Complex.exp_ne_zero _)
  refine differentiableAt_of_pow_eq (m := 2 ^ n) (pow_pos two_pos n) (continuousAt_phiMExt hc₀)
    hHd hH0 ?_
  filter_upwards [hev1, hev2] with c h1 h2
  exact phiMExt_pow_eq h2 h1

theorem phiMExt_differentiableOn : DifferentiableOn ℂ PhiMExt MandelbrotSetᶜ :=
  fun _ hc => (phiMExt_differentiableAt hc).differentiableWithinAt

/-! ## Behaviour at infinity: `Φ_M = ± PhiM` for `‖c‖ > 50` -/

lemma not_mem_M_of_norm_gt {c : ℂ} (h : 2 < ‖c‖) : c ∉ MandelbrotSet := fun hc => by
  have := mandelbrot_subset_closedBall hc
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-- For `‖c‖ > 50` the second iterate of the critical value is beyond `farRadius c`. -/
lemma farRadius_lt_norm_fc_c {c : ℂ} (hc : 50 < ‖c‖) : farRadius c < ‖orbit c c 1‖ := by
  have hcR : R c ≤ 1 + ‖c‖ := max_le (by linarith) le_rfl
  have hfc : orbit c c 1 = fc c c := by simp [orbit_succ]
  have hnorm : ‖c‖ ^ 2 - ‖c‖ ≤ ‖fc c c‖ := by
    have h1 : ‖c ^ 2‖ - ‖c‖ ≤ ‖c ^ 2 + c‖ := by
      have := norm_sub_norm_le (c ^ 2) (-c)
      rw [sub_neg_eq_add, norm_neg] at this
      exact this
    simpa [norm_pow, fc] using h1
  have hbig : 48 * (1 + ‖c‖) < ‖c‖ ^ 2 - ‖c‖ := by nlinarith
  -- `G_c(0) ≤ log ‖c‖`
  have hG4 : green_function c (fc c c) = 4 * green_function c 0 := by
    have h2 : fc c c = orbit c 0 2 := by simp [orbit_succ, fc]
    rw [h2, green_function_iterate]; norm_num
  have hRfc : R c < ‖fc c c‖ := by nlinarith
  have hlog := green_le_log_of_norm hRfc
  have hcpos : 0 < ‖c‖ := by linarith
  have hfc_le : ‖fc c c‖ + 3 * ‖c‖ ≤ ‖c‖ ^ 4 := by
    have : ‖fc c c‖ ≤ ‖c‖ ^ 2 + ‖c‖ := by
      simpa [fc] using norm_add_le (c ^ 2) c |>.trans_eq (by simp [norm_pow])
    nlinarith [sq_nonneg ‖c‖]
  have hlog4 : green_function c (fc c c) ≤ Real.log (‖c‖ ^ 4) :=
    hlog.trans (Real.log_le_log (by nlinarith) hfc_le)
  rw [hG4, Real.log_pow] at hlog4
  have hG0 : green_function c 0 ≤ Real.log ‖c‖ := by push_cast at hlog4; linarith
  have hexp : Real.exp (green_function c 0) ≤ ‖c‖ := by
    calc _ ≤ Real.exp (Real.log ‖c‖) := Real.exp_le_exp.mpr hG0
      _ = ‖c‖ := Real.exp_log hcpos
  rw [hfc]
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hbig hnorm)
  exact max_le le_rfl (by linarith)

lemma phiMExt_sq_eq {c : ℂ} (hc : 50 < ‖c‖) : PhiMExt c ^ 2 = PhiM c ^ 2 := by
  have h := phiMExt_pow_eq (not_mem_M_of_norm_gt (by linarith)) (farRadius_lt_norm_fc_c hc)
  have hfc : orbit c c 1 = fc c c := by simp [orbit_succ]
  rw [hfc, phiM_sq (by linarith)] at h
  simpa using h

/-- **`Φ_M` is `± PhiM` near infinity** (the sign is constant on the connected set `{‖c‖ > 50}`). -/
theorem phiMExt_eq_sign_phiM :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ c : ℂ, 50 < ‖c‖ → PhiMExt c = ε * PhiM c := by
  set S : Set ℂ := {c : ℂ | 50 < ‖c‖} with hS
  have hSc : IsConnected S := by
    have := isConnected_norm_gt (r := 50) (by norm_num)
    simpa [hS] using this
  have hne : ∀ c ∈ S, PhiM c ≠ 0 := fun c hc => phiM_ne_zero (by have : 50 < ‖c‖ := hc; linarith)
  have hcontPhiM : ContinuousOn PhiM S := (phiM_differentiableOn.continuousOn).mono
    (fun c hc => by have : 50 < ‖c‖ := hc; show 4 < ‖c‖; linarith)
  have hcontExt : ContinuousOn PhiMExt S := fun c hc =>
    (continuousAt_phiMExt (not_mem_M_of_norm_gt (by have : 50 < ‖c‖ := hc; linarith))).continuousWithinAt
  set r : ℂ → ℂ := fun c => PhiMExt c / PhiM c with hr
  have hrc : ContinuousOn r S := hcontExt.div hcontPhiM hne
  have hsq : ∀ c ∈ S, r c ^ 2 = 1 := fun c hc => by
    show (PhiMExt c / PhiM c) ^ 2 = 1
    rw [div_pow, phiMExt_sq_eq hc, div_self (pow_ne_zero 2 (hne c hc))]
  have hmaps : Set.MapsTo r S {1, -1} := fun c hc => by
    have := hsq c hc
    have h2 : (r c - 1) * (r c + 1) = 0 := by linear_combination this
    rcases mul_eq_zero.mp h2 with h | h
    · left; linear_combination h
    · right; simp only [Set.mem_singleton_iff]; linear_combination h
  have hdisc : IsDiscrete ({1, -1} : Set ℂ) := (Set.toFinite _).isDiscrete
  obtain ⟨c₀, hc₀⟩ := hSc.nonempty
  refine ⟨r c₀, hsq c₀ hc₀, fun c hc => ?_⟩
  have : r c = r c₀ := hSc.isPreconnected.constant_of_mapsTo hdisc hrc hmaps hc hc₀
  have h3 : PhiMExt c = r c * PhiM c := by
    show PhiMExt c = PhiMExt c / PhiM c * PhiM c
    rw [div_mul_cancel₀ _ (hne c hc)]
  rw [h3, this]

end

end MLC.Quadratic
