import Mlc.Foundations.FDynSnailCross
/-!
# The region to the left of a proper path (topological half of the Snail Lemma, part 1)

Let `P : ℝ → ℂ` be continuous on `[ta, ∞)` with `Im P t → +∞`, and `Γ = P '' [ta, ∞)`.

* `isClosed_image_ray`: `Γ` is closed;
* `no_path_between_rays` (the separation statement): no path in `{Im > Y*} ∖ Γ` joins a point whose
  leftward horizontal ray misses `Γ` to a point whose rightward horizontal ray misses `Γ`.
-/

open Complex Set Topology Filter

noncomputable section

namespace MLC.Quadratic

variable {P : ℝ → ℂ} {ta : ℝ}

theorem isCompact_times_im_le (hP : ContinuousOn P (Ici ta))
    (hIm : Tendsto (fun t => (P t).im) atTop atTop) (y : ℝ) :
    IsCompact {t : ℝ | ta ≤ t ∧ (P t).im ≤ y} := by
  have hc : ContinuousOn (fun t => (P t).im) (Ici ta) := Complex.continuous_im.comp_continuousOn hP
  have hcl : IsClosed {t : ℝ | ta ≤ t ∧ (P t).im ≤ y} := by
    have := hc.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_Iic (a := y))
    convert this using 1
    ext t; simp [mem_Ici]
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (hIm.eventually_gt_atTop y)
  refine Metric.isCompact_of_isClosed_isBounded hcl ((Metric.isBounded_Icc ta T).subset ?_)
  intro t ht
  refine ⟨ht.1, ?_⟩
  by_contra h
  push Not at h
  exact absurd (hT t h.le) (not_lt.2 ht.2)

theorem isClosed_image_ray (hP : ContinuousOn P (Ici ta))
    (hIm : Tendsto (fun t => (P t).im) atTop atTop) : IsClosed (P '' Ici ta) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro ζ hζ
  have hsub : {t : ℝ | ta ≤ t ∧ (P t).im ≤ ζ.im + 1} ⊆ Ici ta := fun t ht => ht.1
  have hK : IsCompact (P '' {t : ℝ | ta ≤ t ∧ (P t).im ≤ ζ.im + 1}) :=
    (isCompact_times_im_le hP hIm (ζ.im + 1)).image_of_continuousOn (hP.mono hsub)
  have hζK : ζ ∉ P '' {t : ℝ | ta ≤ t ∧ (P t).im ≤ ζ.im + 1} := fun h =>
    hζ (image_mono hsub h)
  have h1 : (P '' {t : ℝ | ta ≤ t ∧ (P t).im ≤ ζ.im + 1})ᶜ ∈ 𝓝 ζ := hK.isClosed.isOpen_compl.mem_nhds hζK
  have h2 : {z : ℂ | z.im < ζ.im + 1} ∈ 𝓝 ζ :=
    (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by simp)
  filter_upwards [h1, h2] with z hz1 hz2 hzΓ
  obtain ⟨t, ht, rfl⟩ := hzΓ
  exact hz1 ⟨t, ⟨ht, le_of_lt hz2⟩, rfl⟩

/-- **Separation by a proper path.**  Let `Γ = P '' [ta, ∞)` with `Im P → ∞` and
`Im P ta ≤ Y*`.  There is no path `σ`, staying in `{Im > Y*}` and off `Γ`, whose initial point
sees `Γ` neither on its leftward horizontal ray nor whose terminal point sees `Γ` on its
rightward horizontal ray. -/
theorem no_path_between_rays (hP : ContinuousOn P (Ici ta))
    (hIm : Tendsto (fun t => (P t).im) atTop atTop) {Y : ℝ} (hY : (P ta).im ≤ Y)
    {σ : ℝ → ℂ} (hσ : ContinuousOn σ (Icc 0 1))
    (hσim : ∀ s ∈ Icc (0 : ℝ) 1, Y < (σ s).im) (hσΓ : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ P '' Ici ta)
    (hl : ∀ u : ℝ, 0 ≤ u → σ 0 - (u : ℂ) ∉ P '' Ici ta)
    (hr : ∀ u : ℝ, 0 ≤ u → σ 1 + (u : ℂ) ∉ P '' Ici ta) : False := by
  -- the top level
  obtain ⟨s0, hs0, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) (Complex.continuous_im.comp_continuousOn hσ)
  set Ytop : ℝ := (σ s0).im + 1 with hYtop
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (hIm.eventually_ge_atTop Ytop)
  set τ1 : ℝ := max ta T with hτ1
  have hta1 : ta ≤ τ1 := le_max_left _ _
  have hPτ1 : Ytop ≤ (P τ1).im := hT τ1 (le_max_right _ _)
  -- horizontal extent of `P` on `[ta, τ1]`
  have hKc : IsCompact (P '' Icc ta τ1) :=
    isCompact_Icc.image_of_continuousOn (hP.mono Icc_subset_Ici_self)
  obtain ⟨m, hm⟩ := (hKc.image Complex.continuous_re).bddBelow
  obtain ⟨M, hM⟩ := (hKc.image Complex.continuous_re).bddAbove
  have hmP : ∀ τ ∈ Icc ta τ1, m ≤ (P τ).re := fun τ hτ => hm ⟨P τ, ⟨τ, hτ, rfl⟩, rfl⟩
  have hMP : ∀ τ ∈ Icc ta τ1, (P τ).re ≤ M := fun τ hτ => hM ⟨P τ, ⟨τ, hτ, rfl⟩, rfl⟩
  set ℓ : ℝ := max 0 ((σ 0).re - m) with hℓ
  set r : ℝ := max 0 (M - (σ 1).re) with hr'
  -- the path `A` and the extended path `σ'`
  set A : ℝ → ℂ := fun t => P (ta + t * (τ1 - ta)) with hA
  have hAmem : ∀ t ∈ Icc (0 : ℝ) 1, ta + t * (τ1 - ta) ∈ Icc ta τ1 := fun t ht =>
    ⟨by nlinarith [ht.1, sub_nonneg.2 hta1], by nlinarith [ht.2, sub_nonneg.2 hta1]⟩
  have hAc : ContinuousOn A (Icc 0 1) :=
    (hP.mono Icc_subset_Ici_self).comp (by fun_prop) hAmem
  set σ' : ℝ → ℂ := fun s => σ (clamp01 (3 * s - 1)) - ((max 0 (1 - 3 * s) * ℓ : ℝ) : ℂ) +
    ((max 0 (3 * s - 2) * r : ℝ) : ℂ) with hσ'
  have hσ'c : ContinuousOn σ' (Icc 0 1) := by
    have h1 : Continuous fun s : ℝ => σ (clamp01 (3 * s - 1)) :=
      hσ.comp_continuous (continuous_clamp01.comp (by fun_prop)) (fun x => clamp01_mem _)
    have h2 : Continuous fun s : ℝ => ((max 0 (1 - 3 * s) * ℓ : ℝ) : ℂ) := by fun_prop
    have h3 : Continuous fun s : ℝ => ((max 0 (3 * s - 2) * r : ℝ) : ℂ) := by fun_prop
    exact (h1.sub h2 |>.add h3).continuousOn
  have hσ'0 : σ' 0 = σ 0 - (ℓ : ℂ) := by
    simp [hσ', clamp01]
  have hσ'1 : σ' 1 = σ 1 + (r : ℂ) := by
    have e : (3 : ℝ) * 1 - 1 = 2 := by norm_num
    have c2 : clamp01 2 = 1 := by unfold clamp01; norm_num
    simp only [hσ', e, c2]
    norm_num
  have hσ'im : ∀ s : ℝ, (σ' s).im = (σ (clamp01 (3 * s - 1))).im := fun s => by
    simp [hσ']
  obtain ⟨s, hs, t, ht, hst⟩ := crossing_paths hσ'c hAc
    (fun t ht => by
      rw [hσ'0, hσ'1]
      have := hmP _ (hAmem t ht)
      have h2 := hMP _ (hAmem t ht)
      constructor
      · simp only [Complex.sub_re, Complex.ofReal_re, hA]
        have : (σ 0).re - ℓ ≤ m := by
          have := le_max_right 0 ((σ 0).re - m); linarith
        linarith
      · simp only [Complex.add_re, Complex.ofReal_re, hA]
        have : M ≤ (σ 1).re + r := by
          have := le_max_right 0 (M - (σ 1).re); linarith
        linarith)
    (fun s hs => by
      rw [hσ'im]
      constructor
      · have h1 := hσim (clamp01 (3 * s - 1)) (clamp01_mem _)
        have : (A 0).im ≤ Y := by simpa [hA] using hY
        linarith
      · have h1 : (σ (clamp01 (3 * s - 1))).im ≤ (σ s0).im := hmax (clamp01_mem _)
        have : (A 1).im = (P τ1).im := by simp [hA]
        rw [this]; linarith)
  -- the meeting point lies on `Γ`
  have hΓ : A t ∈ P '' Ici ta := ⟨_, (hAmem t ht).1, rfl⟩
  rw [← hst] at hΓ
  rcases le_or_gt s (1 / 3) with h13 | h13
  · have hc : clamp01 (3 * s - 1) = 0 := by
      unfold clamp01; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    have ha : max 0 (1 - 3 * s) = 1 - 3 * s := max_eq_right (by linarith)
    have hb : max 0 (3 * s - 2) = 0 := max_eq_left (by linarith)
    have : σ' s = σ 0 - (((1 - 3 * s) * ℓ : ℝ) : ℂ) := by
      simp only [hσ', hc, ha, hb]; simp
    rw [this] at hΓ
    exact hl _ (mul_nonneg (by linarith) (le_max_left _ _)) hΓ
  · rcases le_or_gt s (2 / 3) with h23 | h23
    · have hmem : 3 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have ha : max 0 (1 - 3 * s) = 0 := max_eq_left (by linarith)
      have hb : max 0 (3 * s - 2) = 0 := max_eq_left (by linarith)
      have : σ' s = σ (3 * s - 1) := by
        simp only [hσ', clamp01_of_mem hmem, ha, hb]; simp
      rw [this] at hΓ
      exact hσΓ _ hmem hΓ
    · have hc : clamp01 (3 * s - 1) = 1 := by
        unfold clamp01; rw [min_eq_left (by linarith [hs.2]), max_eq_right (by norm_num)]
      have ha : max 0 (1 - 3 * s) = 0 := max_eq_left (by linarith)
      have hb : max 0 (3 * s - 2) = 3 * s - 2 := max_eq_right (by linarith)
      have : σ' s = σ 1 + (((3 * s - 2) * r : ℝ) : ℂ) := by
        simp only [hσ', hc, ha, hb]; simp
      rw [this] at hΓ
      exact hr _ (mul_nonneg (by linarith) (le_max_left _ _)) hΓ

/-- The open region `{Im > Y} ∖ Γ`. -/
def leftRegion (P : ℝ → ℂ) (ta Y : ℝ) : Set ℂ := {ζ | Y < ζ.im} \ P '' Ici ta

theorem isOpen_leftRegion (hP : ContinuousOn P (Ici ta))
    (hIm : Tendsto (fun t => (P t).im) atTop atTop) (Y : ℝ) : IsOpen (leftRegion P ta Y) :=
  (isOpen_lt continuous_const Complex.continuous_im).sdiff (isClosed_image_ray hP hIm)

/-- **Every point of the component of the far-left point sees the path on its right.**  If `c0`
lies in `{Im > Y} ∖ Γ` and its leftward horizontal ray misses `Γ`, then every `ζ` in the connected
component of `c0` in `{Im > Y} ∖ Γ` has a point of `Γ` at the same height to its right. -/
theorem exists_pathPoint_right (hP : ContinuousOn P (Ici ta))
    (hIm : Tendsto (fun t => (P t).im) atTop atTop) {Y : ℝ} (hY : (P ta).im ≤ Y) {c0 : ℂ}
    (hc0 : c0 ∈ leftRegion P ta Y) (hl : ∀ u : ℝ, 0 ≤ u → c0 - (u : ℂ) ∉ P '' Ici ta)
    {ζ : ℂ} (hζ : ζ ∈ connectedComponentIn (leftRegion P ta Y) c0) :
    ∃ t, ta ≤ t ∧ (P t).im = ζ.im ∧ ζ.re ≤ (P t).re := by
  by_contra hno
  push Not at hno
  have hO := isOpen_leftRegion hP hIm Y
  have hconn : IsPathConnected (connectedComponentIn (leftRegion P ta Y) c0) :=
    (hO.connectedComponentIn.isConnected_iff_isPathConnected).1
      (isConnected_connectedComponentIn_iff.2 hc0)
  have hj := hconn.joinedIn c0 (mem_connectedComponentIn hc0) ζ hζ
  set γ := hj.somePath with hγdef
  have hγ : ∀ s, γ s ∈ connectedComponentIn (leftRegion P ta Y) c0 := hj.somePath_mem
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, γ.extend s ∈ leftRegion P ta Y := fun s hs => by
    rw [Path.extend_apply γ hs]
    exact connectedComponentIn_subset _ _ (hγ _)
  refine no_path_between_rays hP hIm hY (σ := γ.extend) γ.continuous_extend.continuousOn
    (fun s hs => (hmem s hs).1) (fun s hs => (hmem s hs).2) ?_ ?_
  · intro u hu
    rw [Path.extend_zero]
    exact hl u hu
  · intro u hu
    rw [Path.extend_one]
    rintro ⟨τ, hτ, hτeq⟩
    have h1 : (P τ).im = ζ.im := by rw [hτeq]; simp
    have h2 := hno τ hτ h1
    rw [hτeq] at h2
    simp at h2
    linarith

end MLC.Quadratic
