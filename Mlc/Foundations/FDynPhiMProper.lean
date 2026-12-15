import Mlc.Foundations.FDynGreenUniform

/-!
# `ℂ ∖ M` is connected, and `Φ_M : ℂ ∖ M → {|w| > 1}` is proper and onto

* `isConnected_compl_mandelbrot`: every component of `W = ℂ ∖ M` is unbounded. A bounded component
  `U` has its frontier in `M`, where every iterate `f_c^n(c)` is bounded by `R(c) ≤ 3`; the maximum
  modulus principle for the polynomial `c ↦ f_c^n(c)` bounds it by `3` on `U` for all `n`, so
  `U ⊂ M`, a contradiction. The set `{‖c‖ > 2}` is connected, so there is one component.
* `isCompact_phiMExt_preimage`: the preimage of a compact subset of `{|w| > 1}` is compact, since
  `|Φ_M(c)| = exp (G_c(c))` and the bands `{a ≤ G_c(c) ≤ b}` are compact.
* `phiMExt_surjective`: the image of `W` is open (open mapping theorem; `Φ_M` is not constant since
  it is unbounded) and closed in `{|w| > 1}` (properness), hence everything.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

/-- **The complement of the Mandelbrot set is connected.** -/
theorem isConnected_compl_mandelbrot : IsConnected (MandelbrotSetᶜ : Set ℂ) := by
  set W : Set ℂ := MandelbrotSetᶜ with hW
  have hWo : IsOpen W := isClosed_mandelbrot.isOpen_compl
  set E : Set ℂ := {c : ℂ | 2 < ‖c‖} with hE
  have hEc : IsConnected E := isConnected_norm_gt (by norm_num)
  have hEW : E ⊆ W := fun c hc => not_mem_M_of_norm_gt hc
  obtain ⟨z₀, hz₀⟩ := hEc.nonempty
  have hEcomp : E ⊆ connectedComponentIn W z₀ :=
    hEc.isPreconnected.subset_connectedComponentIn hz₀ hEW
  have hall : W ⊆ connectedComponentIn W z₀ := by
    intro z hz
    have hUo : IsOpen (connectedComponentIn W z) := hWo.connectedComponentIn
    by_cases hUE : (connectedComponentIn W z ∩ E).Nonempty
    · obtain ⟨y, hyU, hyE⟩ := hUE
      have e1 : connectedComponentIn W z = connectedComponentIn W y := connectedComponentIn_eq hyU
      have e2 : connectedComponentIn W z₀ = connectedComponentIn W y :=
        connectedComponentIn_eq (hEcomp hyE)
      rw [e2, ← e1]
      exact mem_connectedComponentIn hz
    · exfalso
      have hUsub : connectedComponentIn W z ⊆ closedBall (0 : ℂ) 2 := fun w hw => by
        rw [mem_closedBall, dist_zero_right]
        by_contra h
        exact hUE ⟨w, hw, not_le.mp h⟩
      have hUb : Bornology.IsBounded (connectedComponentIn W z) :=
        (isBounded_closedBall).subset hUsub
      have hfr : ∀ y ∈ frontier (connectedComponentIn W z), y ∈ MandelbrotSet := by
        intro y hy
        by_contra hyW
        have hynot : y ∉ connectedComponentIn W z := fun h => hy.2 (by rw [hUo.interior_eq]; exact h)
        have hn : (connectedComponentIn W y ∩ connectedComponentIn W z).Nonempty :=
          mem_closure_iff.mp hy.1 _ hWo.connectedComponentIn (mem_connectedComponentIn hyW)
        obtain ⟨y', h1, h2⟩ := hn
        have e1 : connectedComponentIn W z = connectedComponentIn W y' := connectedComponentIn_eq h2
        have e2 : connectedComponentIn W y = connectedComponentIn W y' := connectedComponentIn_eq h1
        exact hynot (by rw [e1, ← e2]; exact mem_connectedComponentIn hyW)
      have hb : ∀ n, ‖orbit z z n‖ ≤ 3 := by
        intro n
        refine Complex.norm_le_of_forall_mem_frontier_norm_le hUb
          ((differentiable_orbit_diag n).diffContOnCl) (fun y hy => ?_)
          (subset_closure (mem_connectedComponentIn hz))
        have hyM := hfr y hy
        have h1 : ‖orbit y y n‖ ≤ R y := by
          rw [← orbit_zero_succ y n]
          exact norm_orbit_le_R_of_mem_K (zero_mem_K hyM) (n + 1)
        have hy2 : ‖y‖ ≤ 2 := by
          have := mandelbrot_subset_closedBall hyM
          simpa using this
        have : R y ≤ 3 := max_le (by norm_num) (by linarith)
        linarith
      exact hz ⟨3, fun n => by
        cases n with
        | zero => simp
        | succ n => rw [orbit_zero_succ]; exact hb n⟩
  have : W = connectedComponentIn W z₀ := Subset.antisymm hall (connectedComponentIn_subset _ _)
  rw [this]
  exact isConnected_connectedComponentIn_iff.mpr (hEW hz₀)

/-- `|Φ_M(c)| = exp (G_c(c))` on `ℂ ∖ M`. -/
lemma norm_phiMExt {c : ℂ} (hc : c ∉ MandelbrotSet) : ‖PhiMExt c‖ = Real.exp (greenM c) := by
  have h := log_norm_phiMExt hc
  have hpos : 0 < ‖PhiMExt c‖ := norm_pos_iff.mpr (phiMExt_ne_zero hc)
  rw [← Real.exp_log hpos]
  exact congrArg Real.exp h

lemma one_lt_norm_phiMExt {c : ℂ} (hc : c ∉ MandelbrotSet) : 1 < ‖PhiMExt c‖ := by
  rw [norm_phiMExt hc]
  exact Real.one_lt_exp_iff.mpr (greenM_pos hc)

/-- **Properness of `Φ_M`.** -/
theorem isCompact_phiMExt_preimage {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ {w : ℂ | 1 < ‖w‖}) :
    IsCompact {c : ℂ | c ∉ MandelbrotSet ∧ PhiMExt c ∈ K} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨w₁, hw₁, hmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨w₂, hw₂, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  set a : ℝ := Real.log ‖w₁‖ with ha
  set b : ℝ := Real.log ‖w₂‖ with hb
  have hw₁1 : 1 < ‖w₁‖ := hKΩ hw₁
  have hapos : 0 < a := Real.log_pos hw₁1
  set B : Set ℂ := {c : ℂ | a ≤ greenM c ∧ greenM c ≤ b} with hB
  have hBc : IsCompact B := isCompact_greenM_band a b
  have hBW : B ⊆ MandelbrotSetᶜ := fun c hc hcM =>
    absurd ((greenM_eq_zero_iff.mpr hcM)) (ne_of_gt (lt_of_lt_of_le hapos hc.1))
  have hsub : {c : ℂ | c ∉ MandelbrotSet ∧ PhiMExt c ∈ K} = B ∩ PhiMExt ⁻¹' K := by
    ext c
    constructor
    · rintro ⟨hc, hcK⟩
      refine ⟨⟨?_, ?_⟩, hcK⟩
      · have h1 : ‖w₁‖ ≤ ‖PhiMExt c‖ := hmin hcK
        rw [norm_phiMExt hc] at h1
        have := Real.log_le_log (by linarith) h1
        rwa [Real.log_exp] at this
      · have h1 : ‖PhiMExt c‖ ≤ ‖w₂‖ := hmax hcK
        rw [norm_phiMExt hc] at h1
        have := Real.log_le_log (Real.exp_pos _) h1
        rw [Real.log_exp] at this
        exact this
    · rintro ⟨hcB, hcK⟩
      exact ⟨fun hcM => hBW hcB hcM, hcK⟩
  rw [hsub]
  have hcont : ContinuousOn PhiMExt B := fun c hc =>
    (continuousAt_phiMExt (fun hcM => hBW hc hcM)).continuousWithinAt
  exact hBc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hBc.isClosed hK.isClosed)
    inter_subset_left
  
/-- **`Φ_M` maps `ℂ ∖ M` onto the exterior of the unit disc.** -/
theorem phiMExt_surjective {w : ℂ} (hw : 1 < ‖w‖) :
    ∃ c : ℂ, c ∉ MandelbrotSet ∧ PhiMExt c = w := by
  set W : Set ℂ := MandelbrotSetᶜ with hW
  have hWo : IsOpen W := isClosed_mandelbrot.isOpen_compl
  have hWc : IsConnected W := isConnected_compl_mandelbrot
  set Ω : Set ℂ := {w : ℂ | 1 < ‖w‖} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hΩc : IsConnected Ω := isConnected_norm_gt (by norm_num)
  set I : Set ℂ := PhiMExt '' W with hI
  have hIΩ : I ⊆ Ω := by
    rintro _ ⟨c, hc, rfl⟩; exact one_lt_norm_phiMExt hc
  have hAn : AnalyticOnNhd ℂ PhiMExt W := phiMExt_differentiableOn.analyticOnNhd hWo
  have hIo : IsOpen I := by
    rcases hAn.is_constant_or_isOpen hWc.isPreconnected with ⟨w₀, hw₀⟩ | h
    · exfalso
      obtain ⟨c₁, hc₁⟩ := hWc.nonempty
      have hw₀1 : 1 < ‖w₀‖ := by rw [← hw₀ c₁ hc₁]; exact one_lt_norm_phiMExt hc₁
      set t : ℝ := 2 * ‖w₀‖ + 51 with ht
      have hcn : ‖((t : ℝ) : ℂ)‖ = t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h50 : 50 < ‖((t : ℝ) : ℂ)‖ := by rw [hcn]; linarith
      have hcW : ((t : ℝ) : ℂ) ∈ W := not_mem_M_of_norm_gt (by linarith)
      have h1 := sq_norm_div_two_le_exp_greenM h50
      have h2 : ‖PhiMExt ((t : ℝ) : ℂ)‖ ^ 2 = Real.exp (2 * greenM ((t : ℝ) : ℂ)) := by
        rw [norm_phiMExt hcW, ← Real.exp_nat_mul]; norm_num
      rw [hw₀ _ hcW, hcn] at *
      rw [← h2] at h1
      nlinarith
    · exact h W subset_rfl hWo
  have hcl : IsOpen (Ω \ I) := by
    rw [Metric.isOpen_iff]
    rintro w' ⟨hw'Ω, hw'I⟩
    have hw'1 : 1 < ‖w'‖ := hw'Ω
    set r : ℝ := (‖w'‖ - 1) / 2 with hr
    have hrpos : 0 < r := by rw [hr]; linarith
    have hDΩ : closedBall w' r ⊆ Ω := fun x hx => by
      have : ‖w'‖ - r ≤ ‖x‖ := by
        have := norm_sub_norm_le w' x
        rw [mem_closedBall, dist_eq_norm] at hx
        rw [norm_sub_rev] at this
        linarith
      show 1 < ‖x‖
      rw [hr] at this; linarith
    have hcomp := isCompact_phiMExt_preimage (isCompact_closedBall w' r) hDΩ
    have hcont : ContinuousOn PhiMExt {c : ℂ | c ∉ MandelbrotSet ∧ PhiMExt c ∈ closedBall w' r} :=
      fun c hc => (continuousAt_phiMExt hc.1).continuousWithinAt
    have himgc : IsCompact (PhiMExt '' {c : ℂ | c ∉ MandelbrotSet ∧ PhiMExt c ∈ closedBall w' r}) :=
      hcomp.image_of_continuousOn hcont
    have hnot : w' ∉ PhiMExt '' {c : ℂ | c ∉ MandelbrotSet ∧ PhiMExt c ∈ closedBall w' r} := by
      rintro ⟨c, ⟨hc1, hc2⟩, rfl⟩
      exact hw'I ⟨c, hc1, rfl⟩
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (himgc.isClosed.isOpen_compl.mem_nhds hnot)
    refine ⟨min ε r, lt_min hε hrpos, fun x hx => ⟨hDΩ ?_, fun ⟨c, hc, hcx⟩ => ?_⟩⟩
    · exact mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le (mem_ball.mp hx) (min_le_right _ _)))
    · refine hεsub (ball_subset_ball (min_le_left _ _) hx) ⟨c, ⟨hc, ?_⟩, hcx⟩
      rw [hcx]
      exact mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le (mem_ball.mp hx) (min_le_right _ _)))
  obtain ⟨c₁, hc₁⟩ := hWc.nonempty
  have hsub : Ω ⊆ I := by
    have := hΩc.isPreconnected.subset_left_of_subset_union hIo hcl
      disjoint_sdiff_self_right
      (fun x hx => by by_cases h : x ∈ I; exact Or.inl h; exact Or.inr ⟨hx, h⟩)
      ⟨PhiMExt c₁, hIΩ ⟨c₁, hc₁, rfl⟩, ⟨c₁, hc₁, rfl⟩⟩
    exact this
  obtain ⟨c, hc, hcw⟩ := hsub hw
  exact ⟨c, hc, hcw⟩

end

end MLC.Quadratic
