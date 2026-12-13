import Mlc.Foundations.FDynParaRay

/-!
# The Böttcher coordinate on `{G_c > G_c(0)}` is a conformal isomorphism (c ∉ M)

For `c ∉ M` the coordinate `Φ_c = bottcherU c ℓ` is odd, injective and maps
`U_c = {G_c > G_c(0)}` onto `{|w| > exp G_c(0)}`.

* odd: `Φ_c(-z) = -Φ_c(z)` near infinity and on the connected set `U_c` by the identity theorem;
* injective: if `Φ_c z = Φ_c z'`, the functional equation propagates equality of `f^N z`, `f^N z'`
  (equal because `Φ_c` is injective far out) back to `z = ±z'`, and `z = -z'` is excluded by oddness
  and `Φ_c ≠ 0`;
* onto: the image is open (open mapping) and closed in `{|w| > exp G_c(0)}` (the bands
  `{a ≤ G_c ≤ b}` are compact), and the target is connected.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ℓ : ℂ → ℂ}

lemma green_neg (c z : ℂ) : green_function c (-z) = green_function c z := by
  have h1 := green_function_functional_eq c (-z)
  have h2 := green_function_functional_eq c z
  rw [fc_neg] at h1
  linarith

lemma neg_mem_Uc {z : ℂ} (hz : z ∈ Uc c) : -z ∈ Uc c := by
  show green_function c 0 < green_function c (-z)
  rw [green_neg]; exact hz

/-- `Φ_c(-z) = -Φ_c(z)` on `U_c`. -/
theorem bottcherU_neg (hc : c ∉ MandelbrotSet) (h : IsBottcherLogU c ℓ) {z : ℂ} (hz : z ∈ Uc c) :
    bottcherU c ℓ (-z) = -bottcherU c ℓ z := by
  have hd := bottcherU_differentiableOn h.eq_log h.diff
  have hU := isOpen_Uc c
  have hf : DifferentiableOn ℂ (fun w => bottcherU c ℓ (-w)) (Uc c) :=
    hd.comp (Differentiable.neg differentiable_id).differentiableOn (fun w hw => neg_mem_Uc hw)
  have hg : DifferentiableOn ℂ (fun w => -bottcherU c ℓ w) (Uc c) := hd.neg
  set z₁ : ℂ := ((farRadius c + 1 : ℝ) : ℂ) with hz₁
  have hz₁n : farRadius c < ‖z₁‖ := by
    rw [hz₁, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := farRadius_nonneg c; linarith)]
    linarith
  have hev : (fun w => bottcherU c ℓ (-w)) =ᶠ[𝓝 z₁] fun w => -bottcherU c ℓ w := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz₁n] with w hw
    have hw' : farRadius c < ‖-w‖ := by rwa [norm_neg]
    rw [bottcherU_eq_bottcher h.eq_log hw', bottcherU_eq_bottcher h.eq_log hw, bottcher_neg]
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU)
    (isConnected_Uc hc).isPreconnected (far_subset_Uc hz₁n) hev hz

/-- **`Φ_c` is injective on `U_c`.** -/
theorem bottcherU_injOn (hc : c ∉ MandelbrotSet) (h : IsBottcherLogU c ℓ) :
    Set.InjOn (bottcherU c ℓ) (Uc c) := by
  have key : ∀ N : ℕ, ∀ z z' : ℂ, z ∈ Uc c → z' ∈ Uc c →
      bottcherU c ℓ z = bottcherU c ℓ z' → orbit c z N = orbit c z' N → z = z' := by
    intro N
    induction N with
    | zero => intro z z' _ _ _ ho; simpa using ho
    | succ N ih =>
      intro z z' hz hz' hΦ ho
      have ho' : orbit c (fc c z) N = orbit c (fc c z') N := by
        rw [orbit_fc, orbit_fc]; exact ho
      have hΦ' : bottcherU c ℓ (fc c z) = bottcherU c ℓ (fc c z') := by
        rw [bottcherU_fc h hz, bottcherU_fc h hz', hΦ]
      have h1 := ih _ _ (fc_mem_Uc hz) (fc_mem_Uc hz') hΦ' ho'
      rw [fc_eq, fc_eq] at h1
      have h2 : z ^ 2 = z' ^ 2 := by linear_combination h1
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
      · exact h3
      · exfalso
        rw [h3, bottcherU_neg hc h hz'] at hΦ
        have h0 : bottcherU c ℓ z' = 0 := by linear_combination (-1 / 2 : ℂ) * hΦ
        exact bottcherU_ne_zero hz' h0
  intro z hz z' hz' hΦ
  have hfar : ∀ w : ℂ, w ∈ Uc c → ∃ n, ∀ m, n ≤ m → farRadius c < ‖orbit c w m‖ := fun w hw =>
    exists_orbit_far (Uc_notMem_K hw) (le_trans (R_le_big c) (le_max_left _ _))
  obtain ⟨n₁, hn₁⟩ := hfar z hz
  obtain ⟨n₂, hn₂⟩ := hfar z' hz'
  set N := max n₁ n₂
  have h1 := hn₁ N (le_max_left _ _)
  have h2 := hn₂ N (le_max_right _ _)
  refine key N z z' hz hz' hΦ ?_
  have hd : ∀ w : ℂ, farRadius c < ‖w‖ → 48 * (1 + ‖c‖) < ‖w‖ := fun w hw =>
    lt_of_le_of_lt (le_max_left _ _) hw
  refine bottcher_injOn c (hd _ h1) (hd _ h2) ?_
  rw [← bottcherU_eq_bottcher h.eq_log h1, ← bottcherU_eq_bottcher h.eq_log h2,
    bottcherU_orbit h hz, bottcherU_orbit h hz', hΦ]

/-- The target `{|w| > exp G_c(0)}`. -/
def Omc (c : ℂ) : Set ℂ := {w : ℂ | Real.exp (green_function c 0) < ‖w‖}

lemma isOpen_Omc (c : ℂ) : IsOpen (Omc c) := isOpen_lt continuous_const continuous_norm

lemma norm_bottcherU (h : IsBottcherLogU c ℓ) {z : ℂ} (hz : z ∈ Uc c) :
    ‖bottcherU c ℓ z‖ = Real.exp (green_function c z) := by
  have hpos : 0 < ‖bottcherU c ℓ z‖ := norm_pos_iff.mpr (bottcherU_ne_zero hz)
  rw [← Real.exp_log hpos, log_norm_bottcherU h hz]

lemma bottcherU_mem_Omc (h : IsBottcherLogU c ℓ) {z : ℂ} (hz : z ∈ Uc c) :
    bottcherU c ℓ z ∈ Omc c := by
  show Real.exp (green_function c 0) < ‖bottcherU c ℓ z‖
  rw [norm_bottcherU h hz]
  exact Real.exp_lt_exp.mpr hz

/-- **`Φ_c` is open on `U_c`.** -/
theorem isOpenMap_bottcherU (hc : c ∉ MandelbrotSet) (h : IsBottcherLogU c ℓ) {s : Set ℂ}
    (hs : IsOpen s) (hsU : s ⊆ Uc c) : IsOpen (bottcherU c ℓ '' s) := by
  have hAn : AnalyticOnNhd ℂ (bottcherU c ℓ) (Uc c) :=
    (bottcherU_differentiableOn h.eq_log h.diff).analyticOnNhd (isOpen_Uc c)
  rcases hAn.is_constant_or_isOpen (isConnected_Uc hc).isPreconnected with ⟨w, hw⟩ | hopen
  · exfalso
    set z₁ : ℂ := ((farRadius c + 1 : ℝ) : ℂ) with hz₁
    set z₂ : ℂ := ((farRadius c + 2 : ℝ) : ℂ) with hz₂
    have hn : ∀ t : ℝ, farRadius c < t → farRadius c < ‖((t : ℝ) : ℂ)‖ := fun t ht => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := farRadius_nonneg c; linarith)]
      exact ht
    have h1 := hn _ (by linarith : farRadius c < farRadius c + 1)
    have h2 := hn _ (by linarith : farRadius c < farRadius c + 2)
    have := bottcherU_injOn hc h (far_subset_Uc h1) (far_subset_Uc h2)
      ((hw _ (far_subset_Uc h1)).trans (hw _ (far_subset_Uc h2)).symm)
    have h3 := congrArg Complex.re this
    simp at h3
  · exact hopen s hsU hs

/-- **`Φ_c` maps `U_c` onto `{|w| > exp G_c(0)}`.** -/
theorem bottcherU_surjOn (hc : c ∉ MandelbrotSet) (h : IsBottcherLogU c ℓ) :
    Set.SurjOn (bottcherU c ℓ) (Uc c) (Omc c) := by
  set Φ := bottcherU c ℓ with hΦ
  have hg0 := green_zero_pos hc
  have hIo : IsOpen (Φ '' Uc c) := isOpenMap_bottcherU hc h (isOpen_Uc c) subset_rfl
  have hIΩ : Φ '' Uc c ⊆ Omc c := by
    rintro _ ⟨z, hz, rfl⟩; exact bottcherU_mem_Omc h hz
  have hΩc : IsConnected (Omc c) := isConnected_norm_gt (Real.exp_pos _).le
  have hcont : ContinuousOn Φ (Uc c) :=
    (bottcherU_differentiableOn h.eq_log h.diff).continuousOn
  have hcl : IsOpen (Omc c \ Φ '' Uc c) := by
    rw [Metric.isOpen_iff]
    rintro w' ⟨hw'Ω, hw'I⟩
    have hw'1 : Real.exp (green_function c 0) < ‖w'‖ := hw'Ω
    set e : ℝ := Real.exp (green_function c 0) with he
    set r : ℝ := (‖w'‖ - e) / 2 with hr
    have hrpos : 0 < r := by rw [hr]; linarith
    have hDΩ : closedBall w' r ⊆ Omc c := fun x hx => by
      have : ‖w'‖ - r ≤ ‖x‖ := by
        have := norm_sub_norm_le w' x
        rw [mem_closedBall, dist_eq_norm] at hx
        rw [norm_sub_rev] at this
        linarith
      show e < ‖x‖
      rw [hr] at this; linarith
    have hepos : 0 < e := Real.exp_pos _
    -- the preimage of the closed disc is compact
    set a : ℝ := Real.log (‖w'‖ - r) with ha
    set b : ℝ := Real.log (‖w'‖ + r) with hb
    have hwr : 0 < ‖w'‖ - r := by rw [hr]; linarith
    have hband : IsCompact {z : ℂ | a ≤ green_function c z ∧ green_function c z ≤ b} :=
      isCompact_green_band c
    have hbandU : {z : ℂ | a ≤ green_function c z ∧ green_function c z ≤ b} ⊆ Uc c := by
      intro z hz
      show green_function c 0 < green_function c z
      have h1 : green_function c 0 < a := by
        rw [ha]
        have : e < ‖w'‖ - r := by rw [hr]; linarith
        calc green_function c 0 = Real.log e := by rw [he, Real.log_exp]
          _ < Real.log (‖w'‖ - r) := Real.log_lt_log hepos this
      linarith [hz.1]
    have hpre : IsCompact {z : ℂ | z ∈ Uc c ∧ Φ z ∈ closedBall w' r} := by
      have hsub : {z : ℂ | z ∈ Uc c ∧ Φ z ∈ closedBall w' r} ⊆
          {z : ℂ | a ≤ green_function c z ∧ green_function c z ≤ b} := by
        rintro z ⟨hzU, hzb⟩
        have hn := norm_bottcherU h hzU
        rw [mem_closedBall, dist_eq_norm] at hzb
        have h1 : ‖w'‖ - r ≤ ‖Φ z‖ := by
          have := norm_sub_norm_le w' (Φ z); rw [norm_sub_rev] at this; linarith
        have h2 : ‖Φ z‖ ≤ ‖w'‖ + r := by
          have := norm_le_norm_add_norm_sub' (Φ z) w'
          have h3 := norm_sub_norm_le (Φ z) w'
          linarith
        rw [hn] at h1 h2
        constructor
        · rw [ha]
          have := Real.log_le_log hwr h1
          rwa [Real.log_exp] at this
        · rw [hb]
          have := Real.log_le_log (Real.exp_pos _) h2
          rwa [Real.log_exp] at this
      have hcl' : IsClosed {z : ℂ | z ∈ Uc c ∧ Φ z ∈ closedBall w' r} := by
        have : {z : ℂ | z ∈ Uc c ∧ Φ z ∈ closedBall w' r} =
            {z : ℂ | a ≤ green_function c z ∧ green_function c z ≤ b} ∩ Φ ⁻¹' closedBall w' r := by
          ext z
          constructor
          · rintro hz; exact ⟨hsub hz, hz.2⟩
          · rintro ⟨hz1, hz2⟩; exact ⟨hbandU hz1, hz2⟩
        rw [this]
        exact (hcont.mono hbandU).preimage_isClosed_of_isClosed hband.isClosed isClosed_closedBall
      exact hband.of_isClosed_subset hcl' hsub
    have himgc : IsCompact (Φ '' {z : ℂ | z ∈ Uc c ∧ Φ z ∈ closedBall w' r}) :=
      hpre.image_of_continuousOn (hcont.mono fun z hz => hz.1)
    have hnot : w' ∉ Φ '' {z : ℂ | z ∈ Uc c ∧ Φ z ∈ closedBall w' r} := by
      rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact hw'I ⟨z, hz1, rfl⟩
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (himgc.isClosed.isOpen_compl.mem_nhds hnot)
    refine ⟨min ε r, lt_min hε hrpos, fun x hx => ⟨hDΩ ?_, fun ⟨z, hz, hzx⟩ => ?_⟩⟩
    · exact mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le (mem_ball.mp hx) (min_le_right _ _)))
    · refine hεsub (ball_subset_ball (min_le_left _ _) hx) ⟨z, ⟨hz, ?_⟩, hzx⟩
      rw [hzx]
      exact mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le (mem_ball.mp hx) (min_le_right _ _)))
  obtain ⟨z₁, hz₁⟩ := (isConnected_Uc hc).nonempty
  intro w hw
  have hsub : Omc c ⊆ Φ '' Uc c := by
    refine hΩc.isPreconnected.subset_left_of_subset_union hIo hcl disjoint_sdiff_self_right
      (fun x hx => by by_cases hh : x ∈ Φ '' Uc c; exact Or.inl hh; exact Or.inr ⟨hx, hh⟩)
      ⟨Φ z₁, bottcherU_mem_Omc h hz₁, ⟨z₁, hz₁, rfl⟩⟩
  exact hsub hw

/-- The inverse of `Φ_c`, as a function on `ℂ`. -/
def psiC (c : ℂ) (ℓ : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn (bottcherU c ℓ) (Uc c)

lemma psiC_mem (hc : c ∉ MandelbrotSet) (h : IsBottcherLogU c ℓ) {w : ℂ} (hw : w ∈ Omc c) :
    psiC c ℓ w ∈ Uc c ∧ bottcherU c ℓ (psiC c ℓ w) = w := by
  obtain ⟨z, hz, rfl⟩ := bottcherU_surjOn hc h hw
  exact ⟨Function.invFunOn_mem (f := bottcherU c ℓ) (s := Uc c) ⟨z, hz, rfl⟩,
    Function.invFunOn_eq (f := bottcherU c ℓ) (s := Uc c) ⟨z, hz, rfl⟩⟩

lemma psiC_bottcherU (hc : c ∉ MandelbrotSet) (h : IsBottcherLogU c ℓ) {z : ℂ} (hz : z ∈ Uc c) :
    psiC c ℓ (bottcherU c ℓ z) = z :=
  bottcherU_injOn hc h (psiC_mem hc h (bottcherU_mem_Omc h hz)).1 hz
    (psiC_mem hc h (bottcherU_mem_Omc h hz)).2

/-- **The inverse Böttcher coordinate is continuous on `{|w| > exp G_c(0)}`.** -/
theorem continuousOn_psiC (hc : c ∉ MandelbrotSet) (h : IsBottcherLogU c ℓ) :
    ContinuousOn (psiC c ℓ) (Omc c) := by
  rw [continuousOn_open_iff (isOpen_Omc c)]
  intro t ht
  have hopen : IsOpen (bottcherU c ℓ '' (t ∩ Uc c)) :=
    isOpenMap_bottcherU hc h (ht.inter (isOpen_Uc c)) inter_subset_right
  convert hopen using 1
  ext w
  constructor
  · rintro ⟨hw, hwt⟩
    exact ⟨psiC c ℓ w, ⟨hwt, (psiC_mem hc h hw).1⟩, (psiC_mem hc h hw).2⟩
  · rintro ⟨z, ⟨hzt, hzU⟩, rfl⟩
    refine ⟨bottcherU_mem_Omc h hzU, ?_⟩
    show psiC c ℓ (bottcherU c ℓ z) ∈ t
    rw [psiC_bottcherU hc h hzU]; exact hzt

/-- The dynamical ray of angle `ξ` of `f_c` (`c ∉ M`) at potential `log s`, for `s > exp G_c(0)`. -/
def dynRayOut (c : ℂ) (ℓ : ℂ → ℂ) (ξ s : ℝ) : ℂ := psiC c ℓ (paraRayPt ξ s)

/-- **The dictionary between the parameter and the dynamical rays.** The point of the parameter
ray `R_θ(r)` is a parameter `c` whose critical value `c` lies on the dynamical ray of angle `θ` of
`f_c` at the level `r` (and `r = exp G_c(c)`). -/
theorem dynRayOut_paraRay {θ r : ℝ} (hr : 1 < r) :
    dynRayOut (paraRay θ r) (ellOut (paraRay θ r)) θ r = paraRay θ r := by
  set c := paraRay θ r with hcdef
  have hcW : c ∈ (MandelbrotSetᶜ : Set ℂ) := paraRay_mem hr
  have hc : c ∉ MandelbrotSet := hcW
  have h := ellOut_spec hc
  have hmem : c ∈ Uc c := self_mem_Uc hc
  have hΦ : bottcherU c (ellOut c) c = paraRayPt θ r := phiMExt_paraRay hr
  unfold dynRayOut
  rw [← hΦ]
  exact psiC_bottcherU hc h hmem

end

end MLC.Quadratic
