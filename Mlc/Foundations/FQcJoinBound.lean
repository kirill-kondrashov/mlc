import Mlc.Foundations.FQcRingSum
import Mlc.Research.AnnulusModulus

/-!
# A Teichmüller-type bound for the joining curves of a ring around a continuum

Geometry of the circles and rays about a point `p`, used to bound from above the extremal length
of the curves that join a connected set `E ∋ p` of diameter at least `D` to the outside of a disc.
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology MLC.Research Real

noncomputable section

/-- A connected set that contains `p` and a point at distance more than `s` from `p` meets the
circle of radius `s` about `p`. -/
lemma exists_mem_sphere_of_preconnected {E : Set ℂ} (hE : IsPreconnected E) {p q : ℂ} (hp : p ∈ E)
    (hq : q ∈ E) {s : ℝ} (hs : 0 < s) (hqs : s < dist q p) : ∃ e ∈ E, dist e p = s := by
  by_contra h
  push_neg at h
  have hsub : E ⊆ ball p s ∪ (closedBall p s)ᶜ := fun e he => by
    rcases lt_or_gt_of_ne (h e he) with h1 | h1
    · exact Or.inl (mem_ball.2 h1)
    · exact Or.inr (fun hc => absurd (mem_closedBall.1 hc) (not_le.2 h1))
  have hdis : Disjoint (ball p s) (closedBall p s)ᶜ :=
    disjoint_compl_right.mono_left ball_subset_closedBall
  have := hE.subset_left_of_subset_union isOpen_ball isClosed_closedBall.isOpen_compl hdis hsub
    ⟨p, hp, mem_ball_self hs⟩
  exact absurd (mem_ball.1 (this hq)) (not_lt.2 hqs.le)

/-- The polar representation of a point of the circle of radius `s` about `p`. -/
lemma exists_angle_of_dist {p e : ℂ} {s : ℝ} (h : dist e p = s) :
    ∃ θ ∈ Ioc (-π) π, e = p + pol (s, θ) := by
  refine ⟨Complex.arg (e - p), ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, ?_⟩
  have hn : ‖e - p‖ = s := by rw [← dist_eq_norm]; exact h
  have h1 := Complex.norm_mul_cos_add_sin_mul_I (e - p)
  rw [hn] at h1
  unfold pol
  simp only
  rw [Complex.ofReal_cos, Complex.ofReal_sin, h1]
  ring

/-- The point at distance `t` from `p` in the direction `α`. -/
def rayPt (p : ℂ) (α : ℝ) (t : ℝ) : ℂ := p + pol (t, α)

lemma pol_eq_mul (t α : ℝ) : pol (t, α) = (t : ℂ) * pol (1, α) := by
  unfold pol; push_cast; ring

lemma isometry_rayPt (p : ℂ) (α : ℝ) : Isometry (rayPt p α) := by
  refine Isometry.of_dist_eq fun t t' => ?_
  have hu : ‖pol (1, α)‖ = 1 := norm_pol zero_le_one α
  rw [dist_eq_norm, Real.dist_eq]
  unfold rayPt
  rw [add_sub_add_left_eq_sub, pol_eq_mul t, pol_eq_mul t', ← sub_mul, norm_mul, hu, mul_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- **The length measure of a ray segment**: the Hausdorff measure of the image of a set of radii
under `t ↦ p + t e^{iα}` is the push-forward of Lebesgue measure. -/
lemma hausdorff_restrict_ray (p : ℂ) (α : ℝ) (S : Set ℝ) :
    μH[1].restrict (rayPt p α '' S) = (volume.restrict S).map (rayPt p α) := by
  have hf := isometry_rayPt p α
  have hm : Measurable (rayPt p α) := hf.continuous.measurable
  refine Measure.ext fun T hT => ?_
  rw [Measure.restrict_apply hT, Measure.map_apply hm hT, Measure.restrict_apply (hm hT)]
  have : T ∩ rayPt p α '' S = rayPt p α '' (rayPt p α ⁻¹' T ∩ S) := by
    ext z
    constructor
    · rintro ⟨hzT, t, ht, rfl⟩
      exact ⟨t, ⟨hzT, ht⟩, rfl⟩
    · rintro ⟨t, ⟨htT, htS⟩, rfl⟩
      exact ⟨htT, t, htS, rfl⟩
  rw [this, hf.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]

/-- The circle of radius `s` about `p` is the `s`-Lipschitz image of an interval of angles. -/
lemma lipschitzWith_circlePt (p : ℂ) (s : ℝ) (hs : 0 ≤ s) :
    LipschitzWith s.toNNReal (fun θ : ℝ => p + pol (s, θ)) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  have e : ∀ θ : ℝ, pol (s, θ) = (s : ℂ) * Complex.exp (Complex.I * θ) := fun θ => by
    unfold pol
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [dist_eq_norm, Real.dist_eq, add_sub_add_left_eq_sub, e a, e b, ← mul_sub, norm_mul]
  have h1 : ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ ≤ |a - b| := by
    have : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b) =
        Complex.exp (Complex.I * b) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [this, norm_mul, Complex.norm_exp_I_mul_ofReal]
    simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  rw [Complex.norm_real, Real.norm_of_nonneg hs, Real.coe_toNNReal _ hs]
  exact mul_le_mul_of_nonneg_left h1 hs |>.trans_eq (by ring)

/-- **The length measure of a circle** is at most the push-forward of `s dθ` on `(-π, π]`. -/
lemma hausdorff_restrict_sphere_le (p : ℂ) {s : ℝ} (hs : 0 < s) :
    μH[1].restrict (sphere p s) ≤
      ENNReal.ofReal s • (volume.restrict (Ioc (-π) π)).map fun θ : ℝ => p + pol (s, θ) := by
  have hf := lipschitzWith_circlePt p s hs.le
  have hm : Measurable fun θ : ℝ => p + pol (s, θ) := by
    have := (measurable_pol_right s)
    fun_prop
  refine Measure.le_iff.2 fun T hT => ?_
  rw [Measure.restrict_apply hT, Measure.smul_apply, Measure.map_apply hm hT,
    Measure.restrict_apply (hm hT), smul_eq_mul]
  have hsub : T ∩ sphere p s ⊆ (fun θ : ℝ => p + pol (s, θ)) '' ((fun θ : ℝ => p + pol (s, θ)) ⁻¹' T ∩ Ioc (-π) π) := by
    rintro z ⟨hzT, hz⟩
    obtain ⟨θ, hθ, rfl⟩ := exists_angle_of_dist (mem_sphere.1 hz)
    exact ⟨θ, ⟨hzT, hθ⟩, rfl⟩
  calc μH[1] (T ∩ sphere p s)
      ≤ μH[1] ((fun θ : ℝ => p + pol (s, θ)) '' ((fun θ : ℝ => p + pol (s, θ)) ⁻¹' T ∩ Ioc (-π) π)) :=
        measure_mono hsub
    _ ≤ (s.toNNReal : ℝ≥0∞) ^ (1 : ℝ) * μH[1] ((fun θ : ℝ => p + pol (s, θ)) ⁻¹' T ∩ Ioc (-π) π) :=
        hf.hausdorffMeasure_image_le zero_le_one _
    _ = ENNReal.ofReal s * volume ((fun θ : ℝ => p + pol (s, θ)) ⁻¹' T ∩ Ioc (-π) π) := by
        rw [ENNReal.rpow_one, hausdorffMeasure_real]; rfl

/-! ### A path from inside to outside contains a joining arc of the ring -/

/-- **A joining arc inside a path.** A continuous path of finite length from a point of `Pin` to a
point outside `closure Pout` contains an arc of the ring `closure Pout ∖ Pin` joining `∂Pin` to
`∂Pout` (`closure Pin ⊆ Pout`): cut it at the first time it meets `∂Pout` and the last time before
that on `∂Pin`. -/
lemma exists_join_arc_of_path {Pin Pout : Set ℂ} (hin : IsOpen Pin) (hout : IsOpen Pout)
    (hsub : closure Pin ⊆ Pout) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hfin : μH[1] (trace γ) ≠ ⊤) (h0 : γ 0 ∈ Pin) (h1 : γ 1 ∉ closure Pout) :
    ∃ η : ℝ → ℂ, IsRectifiable η ∧ η 0 ∈ frontier Pin ∧ η 1 ∈ frontier Pout ∧
      trace η ⊆ trace γ ∧ trace η ⊆ closure Pout \ Pin := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h0out : γ 0 ∈ Pout := hsub (subset_closure h0)
  have h1out : γ 1 ∉ Pout := fun h => h1 (subset_closure h)
  -- the first time on `∂Pout`
  have hfirst : ∃ u, IsLeast (Icc (0 : ℝ) 1 ∩ γ ⁻¹' frontier Pout) u := by
    have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' frontier Pout) :=
      hγ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier
    refine (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast ?_
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    refine h1out (path_mem_of_no_frontier hout hγ (fun r hr hfr => ?_) h01 h0out 1
      ⟨zero_le_one, le_rfl⟩)
    have : r ∈ Icc (0 : ℝ) 1 ∩ γ ⁻¹' frontier Pout := ⟨hr, hfr⟩
    rw [hne] at this
    exact this
  obtain ⟨u, hu⟩ := hfirst
  have hu01 : u ∈ Icc (0 : ℝ) 1 := hu.1.1
  have huf : γ u ∈ frontier Pout := hu.1.2
  have hsubu : Icc (0 : ℝ) u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hu01.2
  have hbefore : ∀ t ∈ Icc (0 : ℝ) u, t ≠ u → γ t ∈ Pout := by
    intro t ht htu
    have htu' : t < u := lt_of_le_of_ne ht.2 htu
    have ht1 : t ≤ 1 := ht.2.trans hu01.2
    refine path_mem_of_no_frontier hout (hγ.mono (Icc_subset_Icc_right ht1))
      (fun r hr hfr => ?_) (r₀ := 0) ⟨le_rfl, ht.1⟩ h0out t ⟨ht.1, le_rfl⟩
    have := hu.2 ⟨⟨hr.1, hr.2.trans ht1⟩, hfr⟩
    exact absurd (lt_of_le_of_lt hr.2 htu') (not_lt.2 this)
  -- the last time on `∂Pin` before `u`
  have hlast : ∃ s, IsGreatest (Icc (0 : ℝ) u ∩ γ ⁻¹' frontier Pin) s := by
    have hclosed : IsClosed (Icc (0 : ℝ) u ∩ γ ⁻¹' frontier Pin) :=
      (hγ.mono hsubu).preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier
    refine (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isGreatest ?_
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have := path_mem_of_no_frontier hin (hγ.mono hsubu) (fun r hr hfr => ?_) (r₀ := 0)
      ⟨le_rfl, hu01.1⟩ h0 u ⟨hu01.1, le_rfl⟩
    · exact not_mem_of_mem_frontier hout huf (hsub (subset_closure this))
    · have : r ∈ Icc (0 : ℝ) u ∩ γ ⁻¹' frontier Pin := ⟨hr, hfr⟩
      rw [hne] at this
      exact this
  obtain ⟨s, hs⟩ := hlast
  have hs0 : (0 : ℝ) ≤ s := hs.1.1.1
  have hsu : s ≤ u := hs.1.1.2
  have hsf : γ s ∈ frontier Pin := hs.1.2
  have hsPout : γ s ∈ Pout := hsub (frontier_subset_closure hsf)
  have hsu' : s < u := lt_of_le_of_ne hsu fun h => not_mem_of_mem_frontier hout huf (h ▸ hsPout)
  -- after `s` the path is outside `closure Pin`
  have hafter : ∀ t ∈ Ioc s u, γ t ∉ closure Pin := by
    intro t ht
    have hQ : IsOpen (closure Pin)ᶜ := isClosed_closure.isOpen_compl
    have huQ : γ u ∈ (closure Pin)ᶜ := fun hc => not_mem_of_mem_frontier hout huf (hsub hc)
    have ht0 : (0 : ℝ) ≤ t := hs0.trans ht.1.le
    refine path_mem_of_no_frontier hQ (hγ.mono (Icc_subset_Icc ht0 hu01.2)) (fun r hr hfr => ?_)
      (r₀ := u) ⟨ht.2, le_rfl⟩ huQ t ⟨le_rfl, ht.2⟩
    rw [frontier_compl] at hfr
    have := hs.2 ⟨⟨hs0.trans (ht.1.le.trans hr.1), hr.2⟩, frontier_closure_subset hfr⟩
    exact absurd (lt_of_lt_of_le ht.1 hr.1) (not_lt.2 this)
  -- the arc
  have hne : γ s ≠ γ u := fun h => not_mem_of_mem_frontier hout huf (h ▸ hsPout)
  obtain ⟨η, hη, hinj, h0η, h1η, htr⟩ := exists_arc_between hγ hfin ⟨hs0, hsu.trans hu01.2⟩ hu01 hsu hne
  refine ⟨η, hη, h0η ▸ hsf, h1η ▸ huf, htr.trans ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ⟨hs0.trans ht.1, ht.2.trans hu01.2⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨r, hr, hrt⟩ := htr ⟨t, ht, rfl⟩
    rw [← hrt]
    refine ⟨?_, ?_⟩
    · by_cases hru : r = u
      · rw [hru]; exact frontier_subset_closure huf
      · exact subset_closure (hbefore r ⟨hs0.trans hr.1, hr.2⟩ hru)
    · by_cases hrs : r = s
      · rw [hrs]; exact not_mem_of_mem_frontier hin hsf
      · exact fun hP => hafter r ⟨lt_of_le_of_ne hr.1 (Ne.symm hrs), hr.2⟩ (subset_closure hP)

/-! ### The circle-and-ray path -/

/-- The path that follows the circle of radius `s` about `p` from the angle `θ` to the angle `α`
and then the ray in the direction `α` from radius `s` to radius `R`. -/
def circRayPath (p : ℂ) (s θ α R : ℝ) : ℝ → ℂ := fun u =>
  if u ≤ 1 / 2 then p + pol (s, θ + 2 * u * (α - θ)) else p + pol (s + (2 * u - 1) * (R - s), α)

lemma continuous_circRayPath (p : ℂ) (s θ α R : ℝ) : Continuous (circRayPath p s θ α R) := by
  unfold circRayPath
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
  · exact continuous_const.add (continuous_pol.comp (by fun_prop))
  · exact continuous_const.add (continuous_pol.comp (by fun_prop))
  · intro u hu
    have h2 : u = 1 / 2 := hu
    rw [h2, show θ + 2 * (1 / 2 : ℝ) * (α - θ) = α by ring,
      show s + (2 * (1 / 2 : ℝ) - 1) * (R - s) = s by ring]

lemma circRayPath_zero (p : ℂ) (s θ α R : ℝ) : circRayPath p s θ α R 0 = p + pol (s, θ) := by
  simp [circRayPath]

lemma circRayPath_one (p : ℂ) (s θ α R : ℝ) : circRayPath p s θ α R 1 = p + pol (R, α) := by
  have : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  simp only [circRayPath, if_neg this]
  rw [show s + (2 * (1 : ℝ) - 1) * (R - s) = R by ring]

lemma trace_circRayPath_subset (p : ℂ) {s R : ℝ} (hs : 0 < s) (hsR : s < R) (θ α : ℝ) :
    trace (circRayPath p s θ α R) ⊆ sphere p s ∪ rayPt p α '' Ioc s R := by
  rintro _ ⟨u, hu, rfl⟩
  unfold circRayPath
  split_ifs with h
  · left
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_pol hs.le]
  · right
    refine ⟨s + (2 * u - 1) * (R - s), ⟨?_, ?_⟩, rfl⟩
    · have : 0 < 2 * u - 1 := by linarith [not_le.1 h]
      nlinarith
    · have : 2 * u - 1 ≤ 1 := by linarith [hu.2]
      nlinarith

/-- The path has trace of finite length. -/
lemma hausdorff_trace_circRayPath_ne_top (p : ℂ) {s R : ℝ} (hs : 0 < s) (hsR : s < R) (θ α : ℝ) :
    μH[1] (trace (circRayPath p s θ α R)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (trace_circRayPath_subset p hs hsR θ α))
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (measure_union_le _ _)
  · have hm : Measurable fun θ : ℝ => p + pol (s, θ) := by
      have := measurable_pol_right s
      fun_prop
    have h := Measure.le_iff'.1 (hausdorff_restrict_sphere_le p hs) univ
    rw [Measure.restrict_apply_univ, Measure.smul_apply, Measure.map_apply hm MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul] at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ofReal_ne_top ofReal_ne_top) h
  · have h := Measure.ext_iff'.1 (hausdorff_restrict_ray p α (Ioc s R)) univ
    have hm : Measurable (rayPt p α) := (isometry_rayPt p α).continuous.measurable
    rw [Measure.restrict_apply_univ, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ioc] at h
    rw [h]
    exact ofReal_ne_top

/-- **One curve of the ring, from a circle and a ray.** Let `closure Pin ⊆ Pout` be open sets with
`closure Pout ⊆ B(p, R)`, and let `e ∈ Pin` lie on the circle of radius `s < R` about `p`. For
every direction `α`, the joining curves of the ring `closure Pout ∖ Pin` have least `ρ`-length at
most the `ρ`-length of the circle plus that of the ray in the direction `α`. -/
theorem minLength_le_sphere_add_ray {Pin Pout : Set ℂ} {p : ℂ} {R s : ℝ} (hin : IsOpen Pin)
    (hout : IsOpen Pout) (hsub : closure Pin ⊆ Pout) (hcl : closure Pout ⊆ ball p R)
    (hs : 0 < s) (hsR : s < R) {e : ℂ} (he : e ∈ Pin) (hes : dist e p = s) {ρ : ℂ → ℝ≥0∞}
    (hρ : Measurable ρ) (α : ℝ) :
    minLength ρ (joinFamilyMeasures (closure Pout \ Pin) (frontier Pin) (frontier Pout)) ≤
      ENNReal.ofReal s * (∫⁻ θ in Ioo (-π) π, ρ (p + pol (s, θ))) +
        ∫⁻ t in Ioc s R, ρ (p + pol (t, α)) := by
  obtain ⟨θ, hθ, rfl⟩ := exists_angle_of_dist hes
  have hγc : ContinuousOn (circRayPath p s θ α R) (Icc 0 1) :=
    (continuous_circRayPath p s θ α R).continuousOn
  have hfin := hausdorff_trace_circRayPath_ne_top p hs hsR θ α
  have h0 : circRayPath p s θ α R 0 ∈ Pin := by rw [circRayPath_zero]; exact he
  have h1 : circRayPath p s θ α R 1 ∉ closure Pout := by
    rw [circRayPath_one]
    intro hmem
    have := hcl hmem
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_pol (hs.le.trans hsR.le)] at this
    exact lt_irrefl _ this
  obtain ⟨η, hη, h0η, h1η, htr, hG⟩ := exists_join_arc_of_path hin hout hsub hγc hfin h0 h1
  have hmem : curveMeasure η ∈
      joinFamilyMeasures (closure Pout \ Pin) (frontier Pin) (frontier Pout) :=
    ⟨η, ⟨⟨hη.1, hG, ⟨η 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, h0η⟩,
      ⟨η 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, h1η⟩⟩, hη⟩, rfl⟩
  refine (minLength_le_rhoLength hmem).trans ?_
  have hle : curveMeasure η ≤
      μH[1].restrict (sphere p s) + μH[1].restrict (rayPt p α '' Ioc s R) :=
    calc curveMeasure η = μH[1].restrict (trace η) := rfl
      _ ≤ μH[1].restrict (trace (circRayPath p s θ α R)) := Measure.restrict_mono_set _ htr
      _ ≤ μH[1].restrict (sphere p s ∪ rayPt p α '' Ioc s R) :=
          Measure.restrict_mono_set _ (trace_circRayPath_subset p hs hsR θ α)
      _ ≤ _ := Measure.restrict_union_le _ _
  refine (rhoLength_mono hle ρ).trans ?_
  rw [rhoLength_add]
  have hm : Measurable fun θ : ℝ => p + pol (s, θ) := by
    have := measurable_pol_right s
    fun_prop
  have hA : rhoLength ρ (μH[1].restrict (sphere p s)) ≤
      ENNReal.ofReal s * (∫⁻ θ in Ioo (-π) π, ρ (p + pol (s, θ))) :=
    calc rhoLength ρ (μH[1].restrict (sphere p s))
        ≤ rhoLength ρ (ENNReal.ofReal s •
            (volume.restrict (Ioc (-π) π)).map fun θ : ℝ => p + pol (s, θ)) :=
          rhoLength_mono (hausdorff_restrict_sphere_le p hs) ρ
      _ = ENNReal.ofReal s * (∫⁻ θ in Ioc (-π) π, ρ (p + pol (s, θ))) := by
          unfold rhoLength
          rw [lintegral_smul_measure, lintegral_map hρ hm, smul_eq_mul]
      _ = ENNReal.ofReal s * (∫⁻ θ in Ioo (-π) π, ρ (p + pol (s, θ))) := by
          rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hB : rhoLength ρ (μH[1].restrict (rayPt p α '' Ioc s R)) =
      ∫⁻ t in Ioc s R, ρ (p + pol (t, α)) := by
    rw [hausdorff_restrict_ray]
    unfold rhoLength
    rw [lintegral_map hρ (isometry_rayPt p α).continuous.measurable]
    rfl
  rw [hB] at *
  exact add_le_add hA le_rfl

/-! ### Cauchy–Schwarz in polar coordinates -/

/-- `(x + y)² ≤ 2 (x² + y²)` in `ℝ≥0∞`. -/
lemma add_sq_le_two_mul (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow x y (p := 2) (by norm_num)
  simpa [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num] using h

/-- **The radial integrals over all directions.** For `0 < r ≤ R`, the square of the integral
over the directions of the radial integrals of `ρ` is at most `2π log (R / r)` times the area. -/
lemma radial_angle_bound {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    (∫⁻ α in Ioo (-π) π, ∫⁻ t in Ioc r R, ρ (pol (t, α))) ^ 2 ≤
      ENNReal.ofReal (2 * π * Real.log (R / r)) * rhoArea volume ρ := by
  have hF2 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 * ρ (pol q) ^ 2 :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul ((hρ.comp measurable_pol).pow_const 2)
  have hg : Measurable fun α : ℝ => ∫⁻ t in Ioc r R, ρ (pol (t, α)) := by
    have : Measurable fun q : ℝ × ℝ => ρ (pol (q.2, q.1)) :=
      hρ.comp (measurable_pol.comp (measurable_snd.prodMk measurable_fst))
    exact this.lintegral_prod_right' (ν := volume.restrict (Ioc r R))
  have hpt : ∀ α : ℝ, (∫⁻ t in Ioc r R, ρ (pol (t, α))) ^ 2 ≤
      (∫⁻ t in Ioc r R, ENNReal.ofReal t * ρ (pol (t, α)) ^ 2) *
        ENNReal.ofReal (Real.log (R / r)) := fun α =>
    radial_cs hr hrR (hρ.comp (measurable_pol_left α))
  have hpolar : ∫⁻ α in Ioo (-π) π, ∫⁻ t in Ioc r R, ENNReal.ofReal t * ρ (pol (t, α)) ^ 2 ≤
      rhoArea volume ρ := by
    calc ∫⁻ α in Ioo (-π) π, ∫⁻ t in Ioc r R, ENNReal.ofReal t * ρ (pol (t, α)) ^ 2
        ≤ ∫⁻ α in Ioo (-π) π, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * ρ (pol (t, α)) ^ 2 :=
          lintegral_mono fun α =>
            lintegral_mono' (Measure.restrict_mono (fun t (ht : t ∈ Ioc r R) => hr.trans ht.1) le_rfl) le_rfl
      _ = ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal q.1 * ρ (pol q) ^ 2 :=
          (lintegral_polar_rectangle _ hF2).symm
      _ = rhoArea volume ρ := lintegral_polar fun z => ρ z ^ 2
  have hlog : (0 : ℝ) ≤ Real.log (R / r) := Real.log_nonneg ((one_le_div hr).2 hrR)
  calc (∫⁻ α in Ioo (-π) π, ∫⁻ t in Ioc r R, ρ (pol (t, α))) ^ 2
      ≤ ENNReal.ofReal (2 * π) *
          ∫⁻ α in Ioo (-π) π, (∫⁻ t in Ioc r R, ρ (pol (t, α))) ^ 2 := circle_cs hg
    _ ≤ ENNReal.ofReal (2 * π) * ∫⁻ α in Ioo (-π) π,
          (∫⁻ t in Ioc r R, ENNReal.ofReal t * ρ (pol (t, α)) ^ 2) *
            ENNReal.ofReal (Real.log (R / r)) := by
        gcongr with α
        exact hpt α
    _ = ENNReal.ofReal (2 * π) * ((∫⁻ α in Ioo (-π) π,
          ∫⁻ t in Ioc r R, ENNReal.ofReal t * ρ (pol (t, α)) ^ 2) *
            ENNReal.ofReal (Real.log (R / r))) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 * π) * (rhoArea volume ρ * ENNReal.ofReal (Real.log (R / r))) := by
        gcongr
    _ = ENNReal.ofReal (2 * π * Real.log (R / r)) * rhoArea volume ρ := by
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * π by positivity)]
        ring

/-- **The circular integrals over a window of radii.** For `0 < r₁ ≤ r₂`, the square of the
integral over `r₁ < s < r₂` of the circular integrals of `ρ` is at most `2π r₂ (r₂ - r₁)` times the
area. -/
lemma circle_radius_bound {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) {ρ : ℂ → ℝ≥0∞}
    (hρ : Measurable ρ) :
    (∫⁻ s in Ioo r₁ r₂, ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ))) ^ 2 ≤
      ENNReal.ofReal (2 * π * r₂ * (r₂ - r₁)) * rhoArea volume ρ := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr
  have hF2 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 * ρ (pol q) ^ 2 :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul ((hρ.comp measurable_pol).pow_const 2)
  have hI : Measurable fun s : ℝ => ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ)) := by
    have : Measurable fun q : ℝ × ℝ => ρ (pol q) := hρ.comp measurable_pol
    exact this.lintegral_prod_right' (ν := volume.restrict (Ioo (-π) π))
  have hc : Measurable fun s : ℝ => ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ)) :=
    (ENNReal.measurable_ofReal).mul hI
  have hpt : ∀ s ∈ Ioo r₁ r₂, (ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ))) ^ 2 ≤
      ENNReal.ofReal (2 * π * r₂) *
        (ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ)) ^ 2) := by
    intro s hs
    have hs0 : 0 < s := hr₁.trans hs.1
    have hcs := circle_cs (hρ.comp (measurable_pol_right s))
    calc (ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ))) ^ 2
        = ENNReal.ofReal s ^ 2 * (∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ))) ^ 2 := mul_pow _ _ _
      _ ≤ ENNReal.ofReal s ^ 2 * (ENNReal.ofReal (2 * π) *
            ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ)) ^ 2) := by
          gcongr
          exact hcs
      _ = (ENNReal.ofReal s * ENNReal.ofReal s) * (ENNReal.ofReal (2 * π) *
            ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ)) ^ 2) := by rw [sq]
      _ ≤ (ENNReal.ofReal r₂ * ENNReal.ofReal s) * (ENNReal.ofReal (2 * π) *
            ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ)) ^ 2) := by
          gcongr
          exact hs.2.le
      _ = ENNReal.ofReal (2 * π * r₂) *
          (ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ)) ^ 2) := by
          rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * π by positivity)]
          ring
  have hpolar : ∫⁻ s in Ioo r₁ r₂, ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ)) ^ 2 ≤
      rhoArea volume ρ := by
    calc ∫⁻ s in Ioo r₁ r₂, ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ)) ^ 2
        = ∫⁻ s in Ioo r₁ r₂, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal s * ρ (pol (s, θ)) ^ 2 := by
          refine lintegral_congr fun s => ?_
          rw [lintegral_const_mul]
          exact (hρ.comp (measurable_pol_right s)).pow_const 2
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal s * ρ (pol (s, θ)) ^ 2 :=
          lintegral_mono' (Measure.restrict_mono (fun s (hs : s ∈ Ioo r₁ r₂) => hr₁.trans hs.1) le_rfl) le_rfl
      _ = ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal q.1 * ρ (pol q) ^ 2 :=
          (lintegral_polar_rectangle' _ hF2).symm
      _ = rhoArea volume ρ := lintegral_polar fun z => ρ z ^ 2
  have hcs := lintegral_mul_sq_le (volume.restrict (Ioo r₁ r₂))
    (f := fun s : ℝ => ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ)))
    (g := fun _ => 1) hc.aemeasurable aemeasurable_const
  simp only [mul_one, one_pow, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo, one_mul] at hcs
  calc (∫⁻ s in Ioo r₁ r₂, ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ))) ^ 2
      ≤ (∫⁻ s in Ioo r₁ r₂, (ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ))) ^ 2) *
          ENNReal.ofReal (r₂ - r₁) := hcs
    _ ≤ (∫⁻ s in Ioo r₁ r₂, ENNReal.ofReal (2 * π * r₂) *
          (ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ)) ^ 2)) *
          ENNReal.ofReal (r₂ - r₁) := by
        exact mul_le_mul_left (setLIntegral_mono' measurableSet_Ioo hpt) _
    _ = ENNReal.ofReal (2 * π * r₂) * (∫⁻ s in Ioo r₁ r₂,
          ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (pol (s, θ)) ^ 2) *
          ENNReal.ofReal (r₂ - r₁) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 * π * r₂) * rhoArea volume ρ * ENNReal.ofReal (r₂ - r₁) := by
        gcongr
    _ = ENNReal.ofReal (2 * π * r₂ * (r₂ - r₁)) * rhoArea volume ρ := by
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * π * r₂ by positivity)]
        ring

/-! ### Combining the two averages -/

lemma real_combine {ℓ t₁ t₂ a D l : ℝ} (hD : 0 < D) (hℓ : 0 ≤ ℓ) (hL : (π * D) * ℓ ≤ 2 * π * t₁ + (D / 2) * t₂)
    (h1 : t₁ ^ 2 ≤ π * D ^ 2 * a) (h2 : t₂ ^ 2 ≤ 2 * π * l * a) :
    ℓ ^ 2 ≤ (8 * π + l / π) * a := by
  have hπ : 0 < π := Real.pi_pos
  have hpos : 0 < (π * D) ^ 2 := by positivity
  have hsq : ((π * D) * ℓ) ^ 2 ≤ (2 * π * t₁ + (D / 2) * t₂) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hL 2
  have hamgm : (2 * π * t₁ + (D / 2) * t₂) ^ 2 ≤ 2 * ((2 * π * t₁) ^ 2 + ((D / 2) * t₂) ^ 2) := by
    nlinarith [sq_nonneg (2 * π * t₁ - (D / 2) * t₂)]
  have h3 : (2 * π * t₁) ^ 2 ≤ 4 * π ^ 2 * (π * D ^ 2 * a) := by
    have : (2 * π * t₁) ^ 2 = 4 * π ^ 2 * t₁ ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : ((D / 2) * t₂) ^ 2 ≤ (D / 2) ^ 2 * (2 * π * l * a) := by
    have : ((D / 2) * t₂) ^ 2 = (D / 2) ^ 2 * t₂ ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : (π * D) ^ 2 * ℓ ^ 2 ≤ (π * D) ^ 2 * ((8 * π + l / π) * a) := by
    calc (π * D) ^ 2 * ℓ ^ 2 = ((π * D) * ℓ) ^ 2 := by ring
      _ ≤ 2 * ((2 * π * t₁) ^ 2 + ((D / 2) * t₂) ^ 2) := hsq.trans hamgm
      _ ≤ 2 * (4 * π ^ 2 * (π * D ^ 2 * a) + (D / 2) ^ 2 * (2 * π * l * a)) := by gcongr
      _ = (π * D) ^ 2 * ((8 * π + l / π) * a) := by field_simp; ring
  exact le_of_mul_le_mul_left h5 hpos

/-- The combination of the two averages, in `ℝ≥0∞`. -/
lemma combine_bound {L T₁ T₂ A : ℝ≥0∞} {D l : ℝ} (hD : 0 < D) (hl : 0 ≤ l) (hA : A ≠ ⊤)
    (hL : ENNReal.ofReal (D / 2) * (ENNReal.ofReal (2 * π) * L) ≤
      ENNReal.ofReal (2 * π) * T₁ + ENNReal.ofReal (D / 2) * T₂)
    (h1 : T₁ ^ 2 ≤ ENNReal.ofReal (π * D ^ 2) * A)
    (h2 : T₂ ^ 2 ≤ ENNReal.ofReal (2 * π * l) * A) :
    L ^ 2 ≤ ENNReal.ofReal (8 * π + l / π) * A := by
  have hπ : 0 < π := Real.pi_pos
  have hT₁ : T₁ ≠ ⊤ := fun h => by
    rw [h] at h1
    simp only [ne_eq, ENNReal.top_pow, Nat.succ_ne_zero, not_false_eq_true, top_le_iff] at h1
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA h1
  have hT₂ : T₂ ≠ ⊤ := fun h => by
    rw [h] at h2
    simp only [ne_eq, ENNReal.top_pow, Nat.succ_ne_zero, not_false_eq_true, top_le_iff] at h2
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA h2
  have hrhs : ENNReal.ofReal (2 * π) * T₁ + ENNReal.ofReal (D / 2) * T₂ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT₁,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT₂⟩
  have hLt : L ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top (by simp [Real.pi_pos]), ENNReal.mul_top (by simp [hD])] at hL
    exact hrhs (top_le_iff.1 hL)
  have hLr := ENNReal.toReal_mono hrhs hL
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT₁)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT₂), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hLr
  have h1r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) h1
  have h2r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) h2
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1r
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2r
  have hfin : ENNReal.ofReal (8 * π + l / π) * A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA
  have hmain := real_combine (ℓ := L.toReal) (t₁ := T₁.toReal) (t₂ := T₂.toReal)
    (a := A.toReal) (D := D) (l := l) hD ENNReal.toReal_nonneg (by nlinarith [hLr]) h1r h2r
  refine (ENNReal.toReal_le_toReal (ENNReal.pow_ne_top hLt) hfin).1 ?_
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal]
  · exact hmain
  · positivity

/-! ### The Teichmüller-type bound -/

/-- **A Teichmüller-type bound for the joining curves of a ring around a continuum.** Let
`closure Pin ⊆ Pout` be open sets with `closure Pout ⊆ B(p, R)`, and let `Pin` contain a connected
set `E` with `p ∈ E` and a point `q ∈ E` at distance at least `D` from `p`, `0 < D < R`. Then the
extremal length of the curves of the ring `closure Pout ∖ Pin` joining `∂Pin` to `∂Pout` is at most
`8π + log (2R / D) / π`. (The sharp bound is `log (R / D) / 2π + O(1)`; this one is obtained by
averaging a circle and a ray, with no symmetrization and no conformal map.) -/
theorem extLength_join_le_of_continuum {Pin Pout E : Set ℂ} {p q : ℂ} {R D : ℝ}
    (hin : IsOpen Pin) (hout : IsOpen Pout) (hsub : closure Pin ⊆ Pout)
    (hcl : closure Pout ⊆ ball p R) (hE : IsPreconnected E) (hEP : E ⊆ Pin) (hp : p ∈ E)
    (hq : q ∈ E) (hD : 0 < D) (hqD : D ≤ dist q p) (hDR : D < R) :
    extLength volume (joinFamilyMeasures (closure Pout \ Pin) (frontier Pin) (frontier Pout)) ≤
      ENNReal.ofReal (8 * π + Real.log (R / (D / 2)) / π) := by
  have hπ : 0 < π := Real.pi_pos
  have hD2 : 0 < D / 2 := by positivity
  have hlog : 0 ≤ Real.log (R / (D / 2)) :=
    Real.log_nonneg ((one_le_div hD2).2 (by linarith))
  refine extLength_le fun ρ hρ hA => ?_
  set Γ := joinFamilyMeasures (closure Pout \ Pin) (frontier Pin) (frontier Pout) with hΓ
  set L := minLength ρ Γ with hL
  have hρ' : Measurable fun z : ℂ => ρ (p + z) := hρ.comp (measurable_const_add p)
  have hA' : rhoArea volume (fun z : ℂ => ρ (p + z)) = rhoArea volume ρ := by
    unfold rhoArea
    exact lintegral_add_left_eq_self (fun z => ρ z ^ 2) p
  -- one curve for every circle and every direction
  have S1 : ∀ s ∈ Ioo (D / 2) D, ∀ α : ℝ,
      L ≤ ENNReal.ofReal s * (∫⁻ θ in Ioo (-π) π, ρ (p + pol (s, θ))) +
        ∫⁻ t in Ioc (D / 2) R, ρ (p + pol (t, α)) := by
    intro s hs α
    have hs0 : 0 < s := hD2.trans hs.1
    obtain ⟨e, heE, hes⟩ := exists_mem_sphere_of_preconnected hE hp hq hs0 (hs.2.trans_le hqD)
    refine (minLength_le_sphere_add_ray hin hout hsub hcl hs0 (hs.2.trans hDR) (hEP heE) hes hρ
      α).trans (_root_.add_le_add le_rfl ?_)
    exact lintegral_mono_set (Ioc_subset_Ioc_left hs.1.le)
  -- averaging over the directions
  have hc : Measurable fun s : ℝ =>
      ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (p + pol (s, θ)) := by
    have : Measurable fun q : ℝ × ℝ => ρ (p + pol q) :=
      hρ'.comp measurable_pol
    exact (ENNReal.measurable_ofReal).mul
      (this.lintegral_prod_right' (ν := volume.restrict (Ioo (-π) π)))
  set T₂ := ∫⁻ α in Ioo (-π) π, ∫⁻ t in Ioc (D / 2) R, ρ (p + pol (t, α)) with hT₂
  set T₁ := ∫⁻ s in Ioo (D / 2) D,
    ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (p + pol (s, θ)) with hT₁
  have hvol : volume (Ioo (-π) π) = ENNReal.ofReal (2 * π) := by
    rw [Real.volume_Ioo]; congr 1; ring
  have S2 : ∀ s ∈ Ioo (D / 2) D, L * ENNReal.ofReal (2 * π) ≤
      (ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (p + pol (s, θ))) * ENNReal.ofReal (2 * π) + T₂ := by
    intro s hs
    calc L * ENNReal.ofReal (2 * π) = ∫⁻ _ in Ioo (-π) π, L := by
          rw [setLIntegral_const, hvol, mul_comm]
      _ ≤ ∫⁻ α in Ioo (-π) π, ((ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (p + pol (s, θ))) +
            ∫⁻ t in Ioc (D / 2) R, ρ (p + pol (t, α))) :=
          setLIntegral_mono' measurableSet_Ioo fun α _ => S1 s hs α
      _ = (ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (p + pol (s, θ))) * ENNReal.ofReal (2 * π) +
            T₂ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, hvol, mul_comm]
  have S3 : L * ENNReal.ofReal (2 * π) * ENNReal.ofReal (D / 2) ≤
      T₁ * ENNReal.ofReal (2 * π) + T₂ * ENNReal.ofReal (D / 2) := by
    calc L * ENNReal.ofReal (2 * π) * ENNReal.ofReal (D / 2)
        = ∫⁻ _ in Ioo (D / 2) D, L * ENNReal.ofReal (2 * π) := by
          rw [setLIntegral_const, Real.volume_Ioo, show D - D / 2 = D / 2 by ring]
      _ ≤ ∫⁻ s in Ioo (D / 2) D,
            ((ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ρ (p + pol (s, θ))) * ENNReal.ofReal (2 * π) +
              T₂) := setLIntegral_mono' measurableSet_Ioo S2
      _ = T₁ * ENNReal.ofReal (2 * π) + T₂ * ENNReal.ofReal (D / 2) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo,
            show D - D / 2 = D / 2 by ring, lintegral_mul_const _ hc]
  have h1 : T₁ ^ 2 ≤ ENNReal.ofReal (π * D ^ 2) * rhoArea volume ρ := by
    have := circle_radius_bound hD2 (show D / 2 ≤ D by linarith) hρ'
    rw [hA', show 2 * π * D * (D - D / 2) = π * D ^ 2 by ring] at this
    exact this
  have h2 : T₂ ^ 2 ≤ ENNReal.ofReal (2 * π * Real.log (R / (D / 2))) * rhoArea volume ρ := by
    have := radial_angle_bound hD2 (show D / 2 ≤ R by linarith) hρ'
    rw [hA'] at this
    exact this
  have hmain := combine_bound (L := L) (T₁ := T₁) (T₂ := T₂) (A := rhoArea volume ρ) hD hlog
    hA.ne
    (by calc ENNReal.ofReal (D / 2) * (ENNReal.ofReal (2 * π) * L)
            = L * ENNReal.ofReal (2 * π) * ENNReal.ofReal (D / 2) := by ring
          _ ≤ T₁ * ENNReal.ofReal (2 * π) + T₂ * ENNReal.ofReal (D / 2) := S3
          _ = ENNReal.ofReal (2 * π) * T₁ + ENNReal.ofReal (D / 2) * T₂ := by ring) h1 h2
  exact ENNReal.div_le_of_le_mul hmain

/-! ### Divergent moduli leave no continuum -/

/-- **The moduli of the rings around a continuum have a bounded sum.** Let `P₀ ⊇ P₁ ⊇ …` be open
sets with `closure P_{j+1} ⊆ P_j` and `closure P₀ ⊆ B(p, R)`, all containing a connected set `E`
with `p ∈ E` and a point of `E` at distance at least `D` from `p`, `0 < D < R`. Then the sum of
the moduli (extremal lengths of the joining curves) of the first `N` rings is at most
`8π + log (2R / D) / π`, for every `N`. -/
theorem extLength_ring_sum_le_of_continuum {P : ℕ → Set ℂ} (hP : ∀ j, IsOpen (P j))
    (hnest : ∀ j, closure (P (j + 1)) ⊆ P j) {p q : ℂ} {R D : ℝ} (hcl : closure (P 0) ⊆ ball p R)
    {E : Set ℂ} (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ P j) (hp : p ∈ E) (hq : q ∈ E)
    (hD : 0 < D) (hqD : D ≤ dist q p) (hDR : D < R) (N : ℕ) :
    ∑ j ∈ Finset.range N, extLength volume (joinFamilyMeasures (closure (P j) \ P (j + 1))
      (frontier (P (j + 1))) (frontier (P j))) ≤
      ENNReal.ofReal (8 * π + Real.log (R / (D / 2)) / π) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  exact (extLength_ring_sum_le (N := N) (fun j _ => hP j) (fun j _ => hnest j)).trans
    (extLength_join_le_of_continuum (hP N) (hP 0) (nest_closure hnest 0 N hN) hcl hE (hEP N)
      hp hq hD hqD hDR)

/-- **Divergent moduli leave no continuum** (the shrinking half of Yoccoz's argument, for joining
curves). If `P₀ ⊇ P₁ ⊇ …` are open with `closure P_{j+1} ⊆ P_j` and `P₀` bounded, and the sum of
the moduli of the rings `closure P_j ∖ P_{j+1}` diverges, then every connected subset of `⋂ P_j`
has at most one point. -/
theorem subsingleton_of_tsum_ring_eq_top {P : ℕ → Set ℂ} (hP : ∀ j, IsOpen (P j))
    (hnest : ∀ j, closure (P (j + 1)) ⊆ P j) (hbd : Bornology.IsBounded (closure (P 0)))
    (hdiv : ∑' j, extLength volume (joinFamilyMeasures (closure (P j) \ P (j + 1))
      (frontier (P (j + 1))) (frontier (P j))) = ⊤)
    {E : Set ℂ} (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ P j) : E.Subsingleton := by
  intro p hp q hq
  by_contra hne
  have hD : 0 < dist q p := dist_pos.2 (Ne.symm hne)
  obtain ⟨r, hr⟩ := hbd.subset_ball p
  have hcl : closure (P 0) ⊆ ball p (max r (dist q p + 1)) :=
    hr.trans (ball_subset_ball (le_max_left _ _))
  have hDR : dist q p < max r (dist q p + 1) := lt_max_of_lt_right (by linarith)
  have hle : ∑' j, extLength volume (joinFamilyMeasures (closure (P j) \ P (j + 1))
      (frontier (P (j + 1))) (frontier (P j))) ≤
      ENNReal.ofReal (8 * π + Real.log (max r (dist q p + 1) / (dist q p / 2)) / π) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun N => extLength_ring_sum_le_of_continuum hP hnest hcl hE hEP hp hq hD le_rfl
      hDR N
  rw [hdiv] at hle
  exact absurd (top_le_iff.1 hle) ENNReal.ofReal_ne_top

end

end MLC.Foundations.Qc
