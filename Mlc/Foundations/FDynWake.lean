import Mathlib
import Mlc.Foundations.FDynParaSep

/-!
# The wake of a pair of parameter rays

Let the parameter rays of angles `θ₁ < θ₂ < θ₁ + 1` land at one point `c`. `Γ = paraRayGraph θ₁ θ₂ c`
(the two rays and `c`) is closed (`isClosed_paraRayGraph`). The **wake** `wake θ₁ θ₂ c` is the component of
`ℂ ∖ Γ` containing the sector `θ₁ < φ < θ₂` of the exterior of `M`. It is open and connected, and
`para_rays_separate` shows that it misses the opposite sector. Its intersection with the exterior of
`M` is exactly the sector (`wake_inter_compl`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

lemma paraRayPt_eq_iff {θ θ' r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    paraRayPt θ r = paraRayPt θ' r' ↔ r = r' ∧ ∃ k : ℤ, θ = θ' + k := by
  constructor
  · intro h
    have hn := congrArg norm h
    rw [norm_paraRayPt θ hr.le, norm_paraRayPt θ' hr'.le] at hn
    refine ⟨hn, ?_⟩
    subst hn
    unfold paraRayPt at h
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h2 := mul_left_cancel₀ hr0 h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    have hpi : (2 * π) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    linarith
  · rintro ⟨rfl, k, hk⟩
    unfold paraRayPt
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by rw [hk]; push_cast; ring⟩

lemma paraRay_eq_iff' {θ θ' r r' : ℝ} (hr : 1 < r) (hr' : 1 < r') :
    paraRay θ r = paraRay θ' r' ↔ r = r' ∧ ∃ k : ℤ, θ = θ' + k := by
  rw [paraRay_eq_iff hr hr', paraRayPt_eq_iff (by linarith) (by linarith)]

/-- A landing point of a parameter ray lies in `M`. -/
lemma mem_mandelbrot_of_tendsto {θ : ℝ} {c : ℂ} (h : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c)) :
    c ∈ MandelbrotSet := by
  rw [← greenM_eq_zero_iff]
  have h1 : Tendsto (fun r => greenM (paraRay θ r)) (𝓝[>] 1) (𝓝 (greenM c)) :=
    (continuous_greenM.tendsto c).comp h
  have h2 : Tendsto (fun r : ℝ => greenM (paraRay θ r)) (𝓝[>] 1) (𝓝 0) := by
    have : Tendsto Real.log (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have := (Real.continuousAt_log one_ne_zero).tendsto
      rw [Real.log_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (greenM_paraRay (show 1 < r from hr)).symm
  exact tendsto_nhds_unique h1 h2

/-- The closure of a parameter ray adds only its landing point. -/
lemma closure_paraRay_subset {θ : ℝ} {c : ℂ} (h : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c)) :
    closure (paraRay θ '' Ioi 1) ⊆ insert c (paraRay θ '' Ioi 1) := by
  intro w hw
  obtain ⟨x, hxs, hxw⟩ := mem_closure_iff_seq_limit.1 hw
  choose r hr hrx using hxs
  obtain ⟨R0, hR0⟩ := exists_norm_psiM_gt (‖w‖ + 1)
  have hev : ∀ᶠ n in atTop, ‖x n‖ < ‖w‖ + 1 := by
    have := (continuous_norm.tendsto w).comp hxw
    exact this.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  have hrR : ∀ n, r (n + N0) ≤ max R0 1 := by
    intro n
    by_contra hlt
    have hlt' : max R0 1 < r (n + N0) := not_le.1 hlt
    have h1 : R0 < ‖paraRayPt θ (r (n + N0))‖ := by
      rw [norm_paraRayPt θ (by linarith [hr (n + N0), (show (1:ℝ) < r (n + N0) from hr _)])]
      exact lt_of_le_of_lt (le_max_left _ _) hlt'
    have h2 := hR0 _ h1
    have h3 : psiM (paraRayPt θ (r (n + N0))) = x (n + N0) := by
      rw [← hrx (n + N0)]; rfl
    rw [h3] at h2
    have := hN0 (n + N0) (by omega)
    linarith
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := max R0 1)).tendsto_subseq
    (x := fun n => r (n + N0)) (fun n => ⟨(hr _).le, hrR n⟩)
  have hxw' : Tendsto (fun n => x (φ n + N0)) atTop (𝓝 w) :=
    (hxw.comp ((tendsto_add_atTop_iff_nat N0).2 tendsto_id)).comp hφ.tendsto_atTop |>.congr
      (fun n => rfl)
  rcases ha.1.eq_or_lt with h1 | h1
  · left
    have hl : Tendsto (fun n => r (φ n + N0)) atTop (𝓝[>] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hr _⟩
      rw [h1]; exact hlim
    have h3 := h.comp hl
    have h4 : (paraRay θ ∘ fun n => r (φ n + N0)) = fun n => x (φ n + N0) := by
      funext n; simp [hrx]
    rw [h4] at h3
    exact tendsto_nhds_unique hxw' h3
  · right
    refine ⟨a, h1, ?_⟩
    have hc : ContinuousAt (paraRay θ) a :=
      (continuousOn_paraRay θ).continuousAt (Ioi_mem_nhds h1)
    have h3 := hc.tendsto.comp hlim
    have h4 : (paraRay θ ∘ (fun n => r (n + N0)) ∘ φ) = fun n => x (φ n + N0) := by
      funext n; simp [hrx]
    rw [h4] at h3
    exact tendsto_nhds_unique h3 hxw'

lemma paraRayGraph_eq (θ₁ θ₂ : ℝ) (c : ℂ) :
    paraRayGraph θ₁ θ₂ c = insert c (paraRay θ₁ '' Ioi 1 ∪ paraRay θ₂ '' Ioi 1) := by
  ext w
  simp only [paraRayGraph, mem_ofPred_eq, mem_insert_iff, mem_union, mem_image, mem_Ioi]
  constructor
  · rintro (h | ⟨r, hr, h | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨r, hr, h.symm⟩)
    · exact Or.inr (Or.inr ⟨r, hr, h.symm⟩)
  · rintro (h | ⟨r, hr, h⟩ | ⟨r, hr, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r, hr, Or.inl h.symm⟩
    · exact Or.inr ⟨r, hr, Or.inr h.symm⟩

/-- **The two rays and their landing point form a closed set.** -/
theorem isClosed_paraRayGraph {θ₁ θ₂ : ℝ} {c : ℂ} (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 c))
    (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 c)) : IsClosed (paraRayGraph θ₁ θ₂ c) := by
  rw [paraRayGraph_eq, ← closure_subset_iff_isClosed]
  intro w hw
  rw [insert_eq, closure_union, closure_union, closure_singleton] at hw
  rcases hw with hw | hw | hw
  · exact Or.inl hw
  · exact Or.elim (closure_paraRay_subset h₁ hw) Or.inl fun h => Or.inr (Or.inl h)
  · exact Or.elim (closure_paraRay_subset h₂ hw) Or.inl fun h => Or.inr (Or.inr h)

/-! ## Sectors and the wake -/

/-- The part of the exterior of `M` between the rays of angles `θ₁` and `θ₂`. -/
def paraSector (θ₁ θ₂ : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => paraRay p.1 p.2) '' (Ioo θ₁ θ₂ ×ˢ Ioi 1)

lemma continuousOn_paraRay_joint :
    ContinuousOn (fun p : ℝ × ℝ => paraRay p.1 p.2) {p : ℝ × ℝ | 1 < p.2} :=
  continuousOn_psiM.comp continuous_paraRayPt_joint.continuousOn
    (fun _ hp => one_lt_norm_paraRayPt hp)

lemma isPreconnected_paraSector (θ₁ θ₂ : ℝ) : IsPreconnected (paraSector θ₁ θ₂) := by
  refine ((convex_Ioo θ₁ θ₂).prod (convex_Ioi 1)).isPreconnected.image _ ?_
  exact continuousOn_paraRay_joint.mono (fun p hp => hp.2)

lemma paraSector_subset_compl_M (θ₁ θ₂ : ℝ) :
    paraSector θ₁ θ₂ ⊆ (MandelbrotSetᶜ : Set ℂ) := by
  rintro _ ⟨⟨_, r⟩, ⟨-, hr⟩, rfl⟩
  exact paraRay_mem hr

lemma disjoint_paraSector_graph {θ₁ θ₂ : ℝ} (h21 : θ₂ < θ₁ + 1) {c : ℂ}
    (hc : c ∈ MandelbrotSet) : Disjoint (paraSector θ₁ θ₂) (paraRayGraph θ₁ θ₂ c) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨φ, r⟩, ⟨⟨hφ1, hφ2⟩, hr⟩, rfl⟩ hΓ
  have hr' : 1 < r := hr
  rcases hΓ with h | ⟨r', hr'', h | h⟩
  · exact paraRay_mem hr' (h ▸ hc)
  · obtain ⟨-, k, hk⟩ := (paraRay_eq_iff' hr' hr'').1 h
    have h1 : (0 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 1 := by linarith
    have : (0 : ℤ) < k := by exact_mod_cast h1
    have : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  · obtain ⟨-, k, hk⟩ := (paraRay_eq_iff' hr' hr'').1 h
    have h1 : (-1 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 0 := by linarith
    have : (-1 : ℤ) < k := by exact_mod_cast h1
    have : k < (0 : ℤ) := by exact_mod_cast h2
    omega

/-- **The wake**: the component of the complement of the two rays and their landing point that
contains the sector between them. -/
def wake (θ₁ θ₂ : ℝ) (c : ℂ) : Set ℂ :=
  connectedComponentIn (paraRayGraph θ₁ θ₂ c)ᶜ (paraRay ((θ₁ + θ₂) / 2) 2)

variable {θ₁ θ₂ : ℝ} {c : ℂ}

lemma midpoint_mem_paraSector (h12 : θ₁ < θ₂) :
    paraRay ((θ₁ + θ₂) / 2) 2 ∈ paraSector θ₁ θ₂ :=
  ⟨((θ₁ + θ₂) / 2, 2), ⟨⟨by linarith, by linarith⟩, by norm_num⟩, rfl⟩

theorem isOpen_wake (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 c))
    (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 c)) : IsOpen (wake θ₁ θ₂ c) :=
  (isClosed_paraRayGraph h₁ h₂).isOpen_compl.connectedComponentIn

theorem wake_subset_compl : wake θ₁ θ₂ c ⊆ (paraRayGraph θ₁ θ₂ c)ᶜ :=
  connectedComponentIn_subset _ _

theorem isPreconnected_wake : IsPreconnected (wake θ₁ θ₂ c) :=
  isPreconnected_connectedComponentIn

/-- The sector lies in the wake. -/
theorem paraSector_subset_wake (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1)
    (hc : c ∈ MandelbrotSet) : paraSector θ₁ θ₂ ⊆ wake θ₁ θ₂ c :=
  (isPreconnected_paraSector θ₁ θ₂).subset_connectedComponentIn (midpoint_mem_paraSector h12)
    (fun _ hw => Set.disjoint_left.1 (disjoint_paraSector_graph h21 hc) hw)

theorem midpoint_mem_wake (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) (hc : c ∈ MandelbrotSet) :
    paraRay ((θ₁ + θ₂) / 2) 2 ∈ wake θ₁ θ₂ c :=
  paraSector_subset_wake h12 h21 hc (midpoint_mem_paraSector h12)

/-- **The wake misses the opposite sector.** -/
theorem wake_disjoint_opposite (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 c))
    (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 c)) (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1)
    {φ r : ℝ} (hφ : θ₂ < φ ∧ φ < θ₁ + 1) (hr : 1 < r) :
    paraRay φ r ∉ wake θ₁ θ₂ c := by
  intro hmem
  have hc := mem_mandelbrot_of_tendsto h₁
  have hopen := isOpen_wake h₁ h₂
  have hconn : IsConnected (wake θ₁ θ₂ c) :=
    ⟨⟨_, midpoint_mem_wake h12 h21 hc⟩, isPreconnected_wake⟩
  have hpath := hopen.isConnected_iff_isPathConnected.1 hconn
  obtain ⟨γ, hγ⟩ := hpath.joinedIn _ (midpoint_mem_wake h12 h21 hc) _ hmem
  refine para_rays_separate h₁ h₂ (φ₁ := (θ₁ + θ₂) / 2) (φ₂ := φ) (r₁ := 2) (r₂ := r)
    ⟨by linarith, by linarith⟩ hφ (by norm_num) hr ⟨γ.toContinuousMap, γ.source, γ.target, ?_⟩
  intro t
  exact wake_subset_compl (hγ t)

/-- **The wake meets the exterior of `M` exactly in the sector.** -/
theorem wake_diff_M (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 c))
    (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 c)) (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) :
    wake θ₁ θ₂ c \ MandelbrotSet = paraSector θ₁ θ₂ := by
  have hc := mem_mandelbrot_of_tendsto h₁
  apply Subset.antisymm
  · rintro w ⟨hw, hwM⟩
    have hΦ := one_lt_norm_phiMExt hwM
    set u := PhiMExt w with hu
    set r := ‖u‖ with hr
    have hwψ : w = paraRay (Complex.arg u / (2 * π)) r := by
      have : u = paraRayPt (Complex.arg u / (2 * π)) r := by
        unfold paraRayPt
        have h2 : (((2 * π * (Complex.arg u / (2 * π)) : ℝ)) : ℂ) = (Complex.arg u : ℂ) := by
          push_cast; field_simp
        rw [h2, hr]
        exact (Complex.norm_mul_exp_arg_mul_I u).symm
      unfold paraRay
      rw [← this, hu, psiM_phiMExt hwM]
    -- reduce the angle to `[θ₁, θ₁ + 1)`
    set φ0 := Complex.arg u / (2 * π) with hφ0
    set φ := toIcoMod one_pos θ₁ φ0 with hφ
    have hφmem : φ ∈ Ico θ₁ (θ₁ + 1) := toIcoMod_mem_Ico one_pos θ₁ φ0
    have hshift : paraRay φ r = w := by
      rw [hwψ, paraRay_eq_iff' hΦ hΦ]
      have hd := self_sub_toIcoDiv_zsmul one_pos θ₁ φ0
      refine ⟨rfl, -(toIcoDiv one_pos θ₁ φ0), ?_⟩
      rw [hφ, ← hd]
      simp
      ring
    have hΓ := wake_subset_compl hw
    rcases hφmem.1.eq_or_lt with h | h
    · exact absurd (Or.inr ⟨r, hΦ, Or.inl (by rw [← hshift, ← h])⟩) hΓ
    rcases lt_trichotomy φ θ₂ with h' | h' | h'
    · exact ⟨(φ, r), ⟨⟨h, h'⟩, hΦ⟩, hshift⟩
    · exact absurd (Or.inr ⟨r, hΦ, Or.inr (by rw [← hshift, h'])⟩) hΓ
    · exact absurd (hshift ▸ hw) (wake_disjoint_opposite h₁ h₂ h12 h21 ⟨h', hφmem.2⟩ hΦ)
  · intro w hw
    exact ⟨paraSector_subset_wake h12 h21 hc hw, paraSector_subset_compl_M θ₁ θ₂ hw⟩

/-- **The boundary of the wake lies on the two rays and their landing point.** -/
theorem frontier_wake_subset (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 c))
    (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 c)) :
    frontier (wake θ₁ θ₂ c) ⊆ paraRayGraph θ₁ θ₂ c := by
  intro x hx
  by_contra hxΓ
  have hopen : IsOpen (paraRayGraph θ₁ θ₂ c)ᶜ := (isClosed_paraRayGraph h₁ h₂).isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x hxΓ
  obtain ⟨y, hyB, hyW⟩ := mem_closure_iff_nhds.1 hx.1 _ (ball_mem_nhds x hε)
  have h1 : ball x ε ⊆ connectedComponentIn (paraRayGraph θ₁ θ₂ c)ᶜ y :=
    (isPreconnected_ball).subset_connectedComponentIn (by simpa [dist_comm] using hyB) hball
  have h2 : connectedComponentIn (paraRayGraph θ₁ θ₂ c)ᶜ y = wake θ₁ θ₂ c :=
    (connectedComponentIn_eq hyW).symm
  rw [h2] at h1
  exact hx.2 ((isOpen_wake h₁ h₂).interior_eq ▸ (isOpen_ball.subset_interior_iff.2 h1)
    (mem_ball_self hε))

/-- The truncation of the wake by an equipotential is bounded. -/
theorem isBounded_wake_sublevel (t : ℝ) :
    Bornology.IsBounded (wake θ₁ θ₂ c ∩ {z : ℂ | greenM z < t}) :=
  (isCompact_sublevel_greenM t).isBounded.subset (fun _ hz => (le_of_lt hz.2 : greenM _ ≤ t))

end

end MLC.Quadratic
