import Mlc.Foundations.FDynSideStable
import Mlc.Foundations.FDynSectorJoin

/-!
# The exterior angle of the critical value matches its side

Let `E₁, E₂` be the continuations below the critical level of two rays `θ₁ < θ₂ < θ₁ + 1` of `f_c` that
land together at `w` (`exists_extended_pair`). Every point of `E₁ ∪ E₂ ∪ {w}` is on a ray or of potential
`≤ G_c(0)`, so in the exterior coordinate normalized at the critical level (`isExtCoord_psiN`) the two curves
satisfy the hypotheses of `IsExtCoord.curves_separate`:

* `continued_curves_noPath`: no path off `E₁ ∪ E₂ ∪ {w}` joins a point of the sector `(θ₁, θ₂)` above the
  critical level to a point of the sector `(θ₂, θ₁ + 1)` above it;
* `angle_sector_of_joinedOff`: for `c ∉ M`, the critical value lies on its own ray of angle `ξ` (the angle of the
  parameter ray through `c`, `dynRay_paraRay`) above the critical level; if it is joined off the continued
  rays to a sector point of `(θ₁, θ₂)` (resp. `(θ₂, θ₁ + 1)`), then `ξ` lies in that interval modulo `1`;
* `side_locally_constant`: with `side_stable`, **near a parameter `c₀ ∈ M` at which the rays land together at a
  non-precritical point and the critical value `c₀` is joined to a sector point, every `c ∈ M` has the rays
  landing together and the critical value joined to the same sector point, and every `c ∉ M` has its
  parameter angle in the same interval**.

This is the matching of the exterior of the parameter plane with the sectors of the dynamical plane
(Douady–Hubbard) in the form needed for the clopen argument in a wake. No improvement on the literature.
-/

open Complex Filter Topology Set Metric

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

/-! ## Paths along the continued rays -/

/-- The two continued rays and their landing point. -/
def contGraph (E₁ E₂ : ℝ → ℂ) (w : ℂ) : Set ℂ := {w} ∪ E₁ '' Ioi 1 ∪ E₂ '' Ioi 1

lemma JoinedOff.symm {Γ : Set ℂ} {x y : ℂ} (h : JoinedOff Γ x y) : JoinedOff Γ y x := by
  obtain ⟨q, h0, h1, h⟩ := h
  refine ⟨q.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩, ?_, ?_, fun t => h _⟩
  · simpa using h1
  · simpa using h0

/-- A curve completed by its landing point `w` at the level `1`. -/
def closeAt (E : ℝ → ℂ) (w : ℂ) : ℝ → ℂ := Function.update E 1 w

lemma closeAt_of_ne {E : ℝ → ℂ} {w : ℂ} {s : ℝ} (hs : s ≠ 1) : closeAt E w s = E s :=
  Function.update_of_ne hs _ _

lemma continuousOn_closeAt {E : ℝ → ℂ} {w : ℂ} (hc : ContinuousOn E (Ioi 1))
    (hl : Tendsto E (𝓝[>] 1) (𝓝 w)) : ContinuousOn (closeAt E w) (Ici 1) := by
  intro s hs
  rcases (show (1 : ℝ) ≤ s from hs).eq_or_lt with h | h
  · subst h
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have e : closeAt E w 1 = w := by simp [closeAt]
    show Tendsto (closeAt E w) (𝓝[>] 1) (𝓝 (closeAt E w 1))
    rw [e]
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (closeAt_of_ne (ne_of_gt ht)).symm
  · have : ContinuousAt E s := hc.continuousAt (Ioi_mem_nhds h)
    refine (ContinuousAt.congr this ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds h] with t ht
    exact (closeAt_of_ne (ne_of_gt ht)).symm

lemma eG_one_le (c : ℂ) : 1 ≤ eG c := Real.one_le_exp (green_function_nonneg c 0)

/-- The Green function at the landing point of a continued ray is `0`. -/
lemma green_landing_zero {c : ℂ} {E : ℝ → ℂ} {w : ℂ} (hl : Tendsto E (𝓝[>] 1) (𝓝 w))
    (hg : ∀ s : ℝ, 1 < s → green_function c (E s) = Real.log s) : green_function c w = 0 := by
  have h1 : Tendsto (fun s => green_function c (E s)) (𝓝[>] 1) (𝓝 (green_function c w)) :=
    ((continuous_green_function c).tendsto w).comp hl
  have h2 : Tendsto (fun s => green_function c (E s)) (𝓝[>] 1) (𝓝 0) := by
    have : Tendsto Real.log (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto).mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hg s hs).symm
  exact tendsto_nhds_unique h1 h2

/-- A continued ray, in the exterior coordinate normalized at the critical level, is a path from its
landing point to the ray at potential `1`, every point of which is on the ray or of potential `≤ 0`. -/
lemma exists_curve_path (c : ℂ) {θ : ℝ} {E : ℝ → ℂ} {w : ℂ} (hc : ContinuousOn E (Ioi 1))
    (hl : Tendsto E (𝓝[>] 1) (𝓝 w))
    (hr : ∀ s : ℝ, Real.exp (green_function c 0) < s → E s = dynRay c θ s)
    (hg : ∀ s : ℝ, 1 < s → green_function c (E s) = Real.log s) :
    ∃ γ : Path (w / (eG c : ℂ)) (extRay (psiN c) θ 1),
      (∀ t, OnRayOrLow (greenN c) (psiN c) θ (γ t)) ∧
      ∀ t, (eG c : ℂ) * γ t = w ∨ ∃ s : ℝ, 1 < s ∧ (eG c : ℂ) * γ t = E s := by
  have he : 0 < eG c := eG_pos c
  have he1 := eG_one_le c
  have hGw := green_landing_zero hl hg
  set S : ℝ := eG c * Real.exp 1 with hS
  have hSe : eG c < S := lt_mul_of_one_lt_right he (Real.one_lt_exp_iff.2 one_pos)
  have hS1 : 1 < S := lt_of_le_of_lt he1 hSe
  have hend : E S / (eG c : ℂ) = extRay (psiN c) θ 1 := by
    rw [extRay_psiN, ← hr S hSe]
  have hmem : ∀ t : 𝕀, 1 ≤ 1 + (t : ℝ) * (S - 1) := fun t =>
    le_add_of_nonneg_right (mul_nonneg t.2.1 (by linarith))
  let γ : Path (w / (eG c : ℂ)) (extRay (psiN c) θ 1) :=
    { toFun := fun t => closeAt E w (1 + (t : ℝ) * (S - 1)) / (eG c : ℂ)
      continuous_toFun :=
        ((continuousOn_closeAt hc hl).comp_continuous (by fun_prop) hmem).div_const _
      source' := by simp [closeAt]
      target' := by
        have : (1 : ℝ) + ((1 : 𝕀) : ℝ) * (S - 1) = S := by simp
        show closeAt E w (1 + ((1 : 𝕀) : ℝ) * (S - 1)) / (eG c : ℂ) = _
        rw [this, closeAt_of_ne (ne_of_gt hS1), hend] }
  refine ⟨γ, fun t => ?_, fun t => ?_⟩
  · show OnRayOrLow (greenN c) (psiN c) θ (closeAt E w (1 + (t : ℝ) * (S - 1)) / (eG c : ℂ))
    set σ : ℝ := 1 + (t : ℝ) * (S - 1) with hσ
    by_cases h1 : σ = 1
    · left
      rw [h1]
      simp only [closeAt, Function.update_self]
      unfold greenN
      rw [mul_div_cancel₀ _ (eG_ne c), hGw]
      linarith [green_function_nonneg c 0]
    · have hσ1 : 1 < σ := lt_of_le_of_ne (hmem t) (Ne.symm h1)
      rw [closeAt_of_ne h1]
      by_cases h2 : σ ≤ eG c
      · left
        rw [greenN_div, hg σ hσ1]
        have : Real.log σ ≤ green_function c 0 := (Real.log_le_iff_le_exp (by linarith)).2 h2
        linarith
      · right
        push Not at h2
        have hσe : σ / eG c > 1 := (one_lt_div he).2 h2
        refine ⟨Real.log (σ / eG c), Real.log_pos hσe, ?_⟩
        rw [extRay_psiN, Real.exp_log (by linarith), mul_div_cancel₀ _ he.ne',
          ← hr σ (by exact h2)]
  · show (eG c : ℂ) * (closeAt E w (1 + (t : ℝ) * (S - 1)) / (eG c : ℂ)) = w ∨ _
    rw [mul_div_cancel₀ _ (eG_ne c)]
    by_cases h1 : 1 + (t : ℝ) * (S - 1) = 1
    · left; rw [h1]; simp [closeAt]
    · right
      exact ⟨_, lt_of_le_of_ne (hmem t) (Ne.symm h1), by
        show (eG c : ℂ) * (closeAt E w (1 + (t : ℝ) * (S - 1)) / (eG c : ℂ)) = _
        rw [mul_div_cancel₀ _ (eG_ne c), closeAt_of_ne h1]⟩

/-! ## The continued rays separate the sectors -/

lemma mul_extRay_psiN {c : ℂ} {θ : ℝ} {E : ℝ → ℂ}
    (hr : ∀ s : ℝ, Real.exp (green_function c 0) < s → E s = dynRay c θ s) (s : ℝ) (hs : 0 < s) :
    (eG c : ℂ) * extRay (psiN c) θ s = E (eG c * Real.exp s) := by
  have : Real.exp (green_function c 0) < eG c * Real.exp s := by
    show eG c < eG c * Real.exp s
    exact lt_mul_of_one_lt_right (eG_pos c) (Real.one_lt_exp_iff.2 hs)
  rw [hr _ this, extRay_psiN, mul_div_cancel₀ _ (eG_ne c)]

lemma extRay_psiU_eq_mul {c : ℂ} (φ s : ℝ) :
    extRay (psiU c) φ s = (eG c : ℂ) * extRay (psiN c) φ (s - green_function c 0) := by
  rw [extRay_eq_dynRay, extRay_psiN, mul_div_cancel₀ _ (eG_ne c)]
  congr 2
  unfold eG
  rw [← Real.exp_add]; congr 1; ring

/-- **The continued rays separate the sectors above the critical level.** -/
theorem continued_curves_noPath (c : ℂ) {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1)
    {E₁ E₂ : ℝ → ℂ} {w : ℂ} (hE₁c : ContinuousOn E₁ (Ioi 1)) (hE₂c : ContinuousOn E₂ (Ioi 1))
    (hE₁l : Tendsto E₁ (𝓝[>] 1) (𝓝 w)) (hE₂l : Tendsto E₂ (𝓝[>] 1) (𝓝 w))
    (hE₁r : ∀ s : ℝ, Real.exp (green_function c 0) < s → E₁ s = dynRay c θ₁ s)
    (hE₂r : ∀ s : ℝ, Real.exp (green_function c 0) < s → E₂ s = dynRay c θ₂ s)
    (hE₁g : ∀ s : ℝ, 1 < s → green_function c (E₁ s) = Real.log s)
    (hE₂g : ∀ s : ℝ, 1 < s → green_function c (E₂ s) = Real.log s) {φ₁ φ₂ s₁ s₂ : ℝ}
    (hφ₁ : θ₁ < φ₁ ∧ φ₁ < θ₂) (hφ₂ : θ₂ < φ₂ ∧ φ₂ < θ₁ + 1)
    (hs₁ : green_function c 0 < s₁) (hs₂ : green_function c 0 < s₂) :
    ¬ JoinedOff (contGraph E₁ E₂ w) (extRay (psiU c) φ₁ s₁) (extRay (psiU c) φ₂ s₂) := by
  rintro ⟨p, hp0, hp1, hp⟩
  obtain ⟨γ₁, hγ₁, hγ₁'⟩ := exists_curve_path c hE₁c hE₁l hE₁r hE₁g
  obtain ⟨γ₂, hγ₂, hγ₂'⟩ := exists_curve_path c hE₂c hE₂l hE₂r hE₂g
  have he := eG_ne c
  let p' : C(𝕀, ℂ) := ⟨fun t => p t / (eG c : ℂ), p.continuous.div_const _⟩
  have hpe : ∀ t, p t = (eG c : ℂ) * p' t := fun t => by
    show p t = (eG c : ℂ) * (p t / (eG c : ℂ)); rw [mul_div_cancel₀ _ he]
  refine (isExtCoord_psiN c).curves_separate h12 h21 (ρ₀ := 1) one_pos γ₁ γ₂ hγ₁ hγ₂ hφ₁ hφ₂
    (s₁ := s₁ - green_function c 0) (s₂ := s₂ - green_function c 0) (sub_pos.2 hs₁)
    (sub_pos.2 hs₂) p' ?_ ?_ ?_ ?_ ?_ ?_
  · show p 0 / (eG c : ℂ) = _
    rw [hp0, extRay_psiU_eq_mul, mul_div_cancel_left₀ _ he]
  · show p 1 / (eG c : ℂ) = _
    rw [hp1, extRay_psiU_eq_mul, mul_div_cancel_left₀ _ he]
  · intro t u h
    have h1 := hγ₁' u
    rw [← h, ← hpe] at h1
    rcases h1 with h1 | ⟨s, hs, h1⟩
    · exact hp t (Or.inl (Or.inl h1))
    · exact hp t (Or.inl (Or.inr ⟨s, hs, h1.symm⟩))
  · intro t u h
    have h1 := hγ₂' u
    rw [← h, ← hpe] at h1
    rcases h1 with h1 | ⟨s, hs, h1⟩
    · exact hp t (Or.inl (Or.inl h1))
    · exact hp t (Or.inr ⟨s, hs, h1.symm⟩)
  · intro t s hs h
    have h1 := mul_extRay_psiN hE₁r s hs
    rw [← h, ← hpe] at h1
    have hs1 : 1 < eG c * Real.exp s :=
      lt_of_le_of_lt (eG_one_le c) (lt_mul_of_one_lt_right (eG_pos c) (Real.one_lt_exp_iff.2 hs))
    exact hp t (Or.inl (Or.inr ⟨_, hs1, h1.symm⟩))
  · intro t s hs h
    have h1 := mul_extRay_psiN hE₂r s hs
    rw [← h, ← hpe] at h1
    have hs1 : 1 < eG c * Real.exp s :=
      lt_of_le_of_lt (eG_one_le c) (lt_mul_of_one_lt_right (eG_pos c) (Real.one_lt_exp_iff.2 hs))
    exact hp t (Or.inr ⟨_, hs1, h1.symm⟩)

/-! ## The exterior angle of the critical value -/

/-- `ξ` lies in the open interval `(a, b)` modulo `1`. -/
def AngleIn (a b ξ : ℝ) : Prop := ∃ k : ℤ, a < ξ + k ∧ ξ + k < b

/-- **The exterior angle of the critical value matches its side.** Let `c = R_ξ(r)` be a point of the
parameter ray `ξ`; its critical value lies on the ray `ξ` of `f_c` at the level `r` above the critical level.
If it is joined off the continued rays to a sector point of `(θ₁, θ₂)` (resp. `(θ₂, θ₁ + 1)`), then `ξ` lies in
that interval modulo `1`. -/
theorem angle_sector_of_joinedOff (c : ℂ) {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1)
    {E₁ E₂ : ℝ → ℂ} {w : ℂ} (hE₁c : ContinuousOn E₁ (Ioi 1)) (hE₂c : ContinuousOn E₂ (Ioi 1))
    (hE₁l : Tendsto E₁ (𝓝[>] 1) (𝓝 w)) (hE₂l : Tendsto E₂ (𝓝[>] 1) (𝓝 w))
    (hE₁r : ∀ s : ℝ, Real.exp (green_function c 0) < s → E₁ s = dynRay c θ₁ s)
    (hE₂r : ∀ s : ℝ, Real.exp (green_function c 0) < s → E₂ s = dynRay c θ₂ s)
    (hE₁g : ∀ s : ℝ, 1 < s → green_function c (E₁ s) = Real.log s)
    (hE₂g : ∀ s : ℝ, 1 < s → green_function c (E₂ s) = Real.log s) {ξ r : ℝ} (hr : 1 < r)
    (hcξ : paraRay ξ r = c) {φ s₀ : ℝ} (hs₀ : green_function c 0 < s₀)
    (hJ : JoinedOff (contGraph E₁ E₂ w) c (extRay (psiU c) φ s₀)) :
    (θ₁ < φ ∧ φ < θ₂ → AngleIn θ₁ θ₂ ξ) ∧ (θ₂ < φ ∧ φ < θ₁ + 1 → AngleIn θ₂ (θ₁ + 1) ξ) := by
  have hlev : Real.exp (green_function c 0) < r := by
    rw [← hcξ]; exact exp_green_zero_paraRay_lt (θ := ξ) hr
  have hdyn : dynRay c ξ r = c := by
    have := dynRay_paraRay (θ := ξ) hr
    rwa [hcξ] at this
  have hlog : green_function c 0 < Real.log r := (Real.lt_log_iff_exp_lt (by linarith)).2 hlev
  have hr1 : 1 < r := hr
  -- the angle in `[θ₁, θ₁ + 1)`
  set k : ℤ := -⌊ξ - θ₁⌋ with hk
  have hfl1 := Int.floor_le (ξ - θ₁)
  have hfl2 := Int.lt_floor_add_one (ξ - θ₁)
  have hξk1 : θ₁ ≤ ξ + k := by rw [hk]; push_cast; linarith
  have hξk2 : ξ + k < θ₁ + 1 := by rw [hk]; push_cast; linarith
  have hcpt : c = extRay (psiU c) (ξ + k) (Real.log r) := by
    rw [extRay_eq_dynRay, Real.exp_log (by linarith), dynRay_angle, hdyn]
  have hcΓ : c ∉ contGraph E₁ E₂ w := by
    obtain ⟨q, h0, -, hq⟩ := hJ
    exact h0 ▸ hq 0
  have hmemE₁ : ∀ x : ℝ, x = r → dynRay c θ₁ x ∈ contGraph E₁ E₂ w := fun x hx =>
    Or.inl (Or.inr ⟨x, by rw [hx]; exact hr1, hE₁r x (by rw [hx]; exact hlev)⟩)
  have hmemE₂ : ∀ x : ℝ, x = r → dynRay c θ₂ x ∈ contGraph E₁ E₂ w := fun x hx =>
    Or.inr ⟨x, by rw [hx]; exact hr1, hE₂r x (by rw [hx]; exact hlev)⟩
  have key : (θ₁ < ξ + k ∧ ξ + k < θ₂) ∨ (θ₂ < ξ + k ∧ ξ + k < θ₁ + 1) := by
    rcases hξk1.eq_or_lt with h | h
    · exfalso
      refine hcΓ ?_
      have : c = dynRay c θ₁ r := by rw [h, dynRay_angle, hdyn]
      rw [this]; exact hmemE₁ r rfl
    · rcases lt_trichotomy (ξ + k) θ₂ with h' | h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exfalso
        refine hcΓ ?_
        have : c = dynRay c θ₂ r := by rw [← h', dynRay_angle, hdyn]
        rw [this]; exact hmemE₂ r rfl
      · exact Or.inr ⟨h', hξk2⟩
  have hJ' : JoinedOff (contGraph E₁ E₂ w) (extRay (psiU c) (ξ + k) (Real.log r))
      (extRay (psiU c) φ s₀) := by
    obtain ⟨q, h0, h1, hq⟩ := hJ
    exact ⟨q, h0.trans hcpt, h1, hq⟩
  rcases key with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨fun _ => ⟨k, ha, hb⟩, fun hφ => (continued_curves_noPath c h12 h21 hE₁c hE₂c hE₁l hE₂l hE₁r hE₂r hE₁g hE₂g ⟨ha, hb⟩ hφ hlog
      hs₀ hJ').elim⟩
  · exact ⟨fun hφ => (continued_curves_noPath c h12 h21 hE₁c hE₂c hE₁l hE₂l hE₁r hE₂r hE₁g hE₂g hφ ⟨ha, hb⟩ hs₀
      hlog hJ'.symm).elim, fun _ => ⟨k, ha, hb⟩⟩

/-! ## Local constancy of the side -/

/-- For `c ∈ M` the continued rays are the rays. -/
lemma contGraph_eq_rayGraph {c : ℂ} (hc : c ∈ MandelbrotSet) {θ₁ θ₂ : ℝ} {E₁ E₂ : ℝ → ℂ} {w : ℂ}
    (hE₁r : ∀ s : ℝ, Real.exp (green_function c 0) < s → E₁ s = dynRay c θ₁ s)
    (hE₂r : ∀ s : ℝ, Real.exp (green_function c 0) < s → E₂ s = dynRay c θ₂ s) :
    contGraph E₁ E₂ w = rayGraph (psiU c) θ₁ θ₂ w := by
  have hexp : Real.exp (green_function c 0) = 1 := exp_green_zero_of_mem hc
  ext x
  constructor
  · rintro ((h | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact Or.inl h
    · have hs : (1 : ℝ) < s := hs
      refine Or.inr ⟨Real.log s, Real.log_pos hs, Or.inl ?_⟩
      rw [extRay_eq_dynRay, Real.exp_log (by linarith), hE₁r s (by rw [hexp]; exact hs)]
    · have hs : (1 : ℝ) < s := hs
      refine Or.inr ⟨Real.log s, Real.log_pos hs, Or.inr ?_⟩
      rw [extRay_eq_dynRay, Real.exp_log (by linarith), hE₂r s (by rw [hexp]; exact hs)]
  · rintro (h | ⟨s, hs, h | h⟩)
    · exact Or.inl (Or.inl h)
    · refine Or.inl (Or.inr ⟨Real.exp s, Real.one_lt_exp_iff.2 hs, ?_⟩)
      rw [hE₁r _ (by rw [hexp]; exact Real.one_lt_exp_iff.2 hs), h, extRay_eq_dynRay]
    · refine Or.inr ⟨Real.exp s, Real.one_lt_exp_iff.2 hs, ?_⟩
      rw [hE₂r _ (by rw [hexp]; exact Real.one_lt_exp_iff.2 hs), h, extRay_eq_dynRay]

/-- **The side of the critical value is locally constant, inside and outside `M`.** Let `c₀ ∈ M`, let the
rays `θ₁ < θ₂ < θ₁ + 1` of `f_{c₀}` land together at a non-precritical point `w₀` whose periodic images land at
a repelling point, and let the critical value `c₀` be joined to the sector point `γ(φ, e^{s₀})` by a path off the
two rays and `w₀`. For `c` near `c₀`: if `c ∈ M`, the rays of `f_c` land together at a point `w` and the critical
value `c` is joined to the same sector point off the two rays and `w`; if `c ∉ M`, the angle `ξ` of every
parameter ray through `c` lies in the interval of the sector of `φ` modulo `1`. -/
theorem side_locally_constant {c0 z0 w0 : ℂ} (hc0 : c0 ∈ MandelbrotSet) {θ1 θ2 : ℝ} {k p : ℕ}
    (hp : 1 ≤ p) {m1 m2 : ℤ} (hm1 : (2 : ℝ) ^ p * (2 ^ k * θ1) = 2 ^ k * θ1 + m1)
    (hm2 : (2 : ℝ) ^ p * (2 ^ k * θ2) = 2 ^ k * θ2 + m2)
    (hz1 : Tendsto (fun s : ℝ => dynRay c0 (2 ^ k * θ1) s) (𝓝[>] 1) (𝓝 z0))
    (hz2 : Tendsto (fun s : ℝ => dynRay c0 (2 ^ k * θ2) s) (𝓝[>] 1) (𝓝 z0))
    (hrep : 1 < ‖deriv ((fc c0)^[p]) z0‖)
    (hw1 : Tendsto (fun s : ℝ => dynRay c0 θ1 s) (𝓝[>] 1) (𝓝 w0))
    (hw2 : Tendsto (fun s : ℝ => dynRay c0 θ2 s) (𝓝[>] 1) (𝓝 w0))
    (hd : deriv ((fc c0)^[k]) w0 ≠ 0) (h12 : θ1 < θ2) (h21 : θ2 < θ1 + 1) {φ s₀ : ℝ}
    (hs₀ : 0 < s₀) (hx0 : JoinedOff (rayGraph (psiU c0) θ1 θ2 w0) c0 (extRay (psiU c0) φ s₀)) :
    ∃ δ > 0, ∀ c : ℂ, ‖c - c0‖ < δ →
      (c ∈ MandelbrotSet → ∃ w : ℂ, Tendsto (fun s : ℝ => dynRay c θ1 s) (𝓝[>] 1) (𝓝 w) ∧
        Tendsto (fun s : ℝ => dynRay c θ2 s) (𝓝[>] 1) (𝓝 w) ∧
        JoinedOff (rayGraph (psiU c) θ1 θ2 w) c (extRay (psiU c) φ s₀)) ∧
      (c ∉ MandelbrotSet → ∀ ξ r : ℝ, 1 < r → paraRay ξ r = c →
        (θ1 < φ ∧ φ < θ2 → AngleIn θ1 θ2 ξ) ∧ (θ2 < φ ∧ φ < θ1 + 1 → AngleIn θ2 (θ1 + 1) ξ)) := by
  obtain ⟨δ, hδ, H⟩ := side_stable hc0 hp hm1 hm2 hz1 hz2 hrep hw1 hw2 hd hs₀ hx0
  refine ⟨δ, hδ, fun c hc => ?_⟩
  obtain ⟨hlev, E1, E2, w, hE1c, hE2c, hE1l, hE2l, hE1r, hE2r, hE1g, hE2g, hJ⟩ := H c hc
  have hJc : JoinedOff (contGraph E1 E2 w) c (extRay (psiU c) φ s₀) := hJ c hc
  refine ⟨fun hcM => ?_, fun _ ξ r hr hcξ => ?_⟩
  · have hexp : Real.exp (green_function c 0) = 1 := exp_green_zero_of_mem hcM
    refine ⟨w, hE1l.congr' ?_, hE2l.congr' ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hE1r s (by rw [hexp]; exact hs)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hE2r s (by rw [hexp]; exact hs)
    · rwa [contGraph_eq_rayGraph hcM hE1r hE2r] at hJc
  · exact angle_sector_of_joinedOff c h12 h21 hE1c hE2c hE1l hE2l hE1r hE2r hE1g hE2g hr hcξ
      (Real.exp_lt_exp.1 hlev) hJc

/-- **The side of the critical value is locally constant, when the critical value is not the landing point.**
In `side_locally_constant` the hypothesis that the critical value `c₀` is joined to a sector point off the rays
is automatic when `c₀ ≠ w₀`: every point off the two rays and their landing point is joined to a sector
(`IsInvBottcher.exists_joinedOff_sector`). -/
theorem side_locally_constant_of_ne {c0 z0 w0 : ℂ} (hc0 : c0 ∈ MandelbrotSet) {θ1 θ2 : ℝ} {k p : ℕ}
    (hp : 1 ≤ p) {m1 m2 : ℤ} (hm1 : (2 : ℝ) ^ p * (2 ^ k * θ1) = 2 ^ k * θ1 + m1)
    (hm2 : (2 : ℝ) ^ p * (2 ^ k * θ2) = 2 ^ k * θ2 + m2)
    (hz1 : Tendsto (fun s : ℝ => dynRay c0 (2 ^ k * θ1) s) (𝓝[>] 1) (𝓝 z0))
    (hz2 : Tendsto (fun s : ℝ => dynRay c0 (2 ^ k * θ2) s) (𝓝[>] 1) (𝓝 z0))
    (hrep : 1 < ‖deriv ((fc c0)^[p]) z0‖)
    (hw1 : Tendsto (fun s : ℝ => dynRay c0 θ1 s) (𝓝[>] 1) (𝓝 w0))
    (hw2 : Tendsto (fun s : ℝ => dynRay c0 θ2 s) (𝓝[>] 1) (𝓝 w0))
    (hd : deriv ((fc c0)^[k]) w0 ≠ 0) (h12 : θ1 < θ2) (h21 : θ2 < θ1 + 1) (hne : c0 ≠ w0) :
    ∃ φ s₀ : ℝ, 0 < s₀ ∧ ((θ1 < φ ∧ φ < θ2) ∨ (θ2 < φ ∧ φ < θ1 + 1)) ∧
      ∃ δ > 0, ∀ c : ℂ, ‖c - c0‖ < δ →
        (c ∈ MandelbrotSet → ∃ w : ℂ, Tendsto (fun s : ℝ => dynRay c θ1 s) (𝓝[>] 1) (𝓝 w) ∧
          Tendsto (fun s : ℝ => dynRay c θ2 s) (𝓝[>] 1) (𝓝 w) ∧
          JoinedOff (rayGraph (psiU c) θ1 θ2 w) c (extRay (psiU c) φ s₀)) ∧
        (c ∉ MandelbrotSet → ∀ ξ r : ℝ, 1 < r → paraRay ξ r = c →
          (θ1 < φ ∧ φ < θ2 → AngleIn θ1 θ2 ξ) ∧ (θ2 < φ ∧ φ < θ1 + 1 → AngleIn θ2 (θ1 + 1) ξ)) := by
  have hψ := isInvBottcher_psiU hc0
  have hz1' := tendsto_extRay_of_dynRay hw1
  have hz2' := tendsto_extRay_of_dynRay hw2
  have hcK : c0 ∈ K c0 := by
    have := fc_mem_K_iff.2 (zero_mem_K hc0)
    simpa [fc] using this
  have hx : c0 ∉ rayGraph (psiU c0) θ1 θ2 w0 := by
    rintro (h | ⟨s, hs, h | h⟩)
    · exact hne h
    · exact hψ.extRay_not_mem θ1 hs (h ▸ hcK)
    · exact hψ.extRay_not_mem θ2 hs (h ▸ hcK)
  obtain ⟨φ, s₀, hs₀, hφ, hJ⟩ := hψ.exists_joinedOff_sector h12 h21 hz1' hz2' hx
  exact ⟨φ, s₀, hs₀, hφ, side_locally_constant hc0 hp hm1 hm2 hz1 hz2 hrep hw1 hw2 hd h12 h21 hs₀ hJ⟩

end

end MLC.Quadratic
