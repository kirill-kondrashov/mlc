import Mlc.Foundations.FDynRaySep

/-!
# Separation by two curves that are rays above a level

`IsExtCoord.rays_separate` (`FDynRaySep`) says that two rays landing at one point separate the two exterior
sectors. For `c ∉ M` the rays of `f_c` only exist above the critical level; below it they are continued by
inverse branches (`FDynRayExtension`). After normalizing the potential so that the critical level is `0`,
such a continued ray is a path from its landing point `z` to the ray, every point of which is either
on the ray `θᵢ` or has potential `≤ 0`. The proof of `rays_separate` (winding numbers of the two loops
closed by the arcs of a high equipotential) works verbatim for such paths:

* `IsExtCoord.raySeg`: the ray of angle `θ` between two potentials, as a path;
* `IsExtCoord.curves_separate`: if `γ₁, γ₂` are paths from `z` to the points of potential `ρ₀` of the rays
  `θ₁ < θ₂ < θ₁ + 1`, all of whose points are on their ray or of potential `≤ 0`, then no path from a point of
  the sector `(θ₁, θ₂)` to a point of the sector `(θ₂, θ₁ + 1)` avoids `γ₁`, `γ₂` and the two rays.

No improvement on the literature.
-/

open Complex Filter Topology Metric Set
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

open MLC.Foundations.Wind

variable {G : ℂ → ℝ} {ψ : ℂ → ℂ}

/-- The ray of angle `θ` from potential `a` to potential `b`. -/
def IsExtCoord.raySeg (h : IsExtCoord G ψ) (θ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Path (extRay ψ θ a) (extRay ψ θ b) where
  toFun t := extRay ψ θ (a + (t : ℝ) * (b - a))
  continuous_toFun := (h.extRay_continuousOn θ).comp_continuous (by fun_prop)
    (fun t => by
      have : 0 ≤ (t : ℝ) * (b - a) := mul_nonneg t.2.1 (by linarith)
      show 0 < a + (t : ℝ) * (b - a)
      linarith)
  source' := by simp
  target' := by simp

lemma IsExtCoord.raySeg_apply (h : IsExtCoord G ψ) (θ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (t : 𝕀) : h.raySeg θ ha hab t = extRay ψ θ (a + (t : ℝ) * (b - a)) := rfl

lemma raySeg_level_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (t : 𝕀) :
    0 < a + (t : ℝ) * (b - a) := by
  have : 0 ≤ (t : ℝ) * (b - a) := mul_nonneg t.2.1 (by linarith)
  linarith

/-- The points of a curve: on the ray `θ`, or of potential `≤ 0`. -/
def OnRayOrLow (G : ℂ → ℝ) (ψ : ℂ → ℂ) (θ : ℝ) (x : ℂ) : Prop :=
  G x ≤ 0 ∨ ∃ s : ℝ, 0 < s ∧ x = extRay ψ θ s

lemma IsExtCoord.onRayOrLow_ne (h : IsExtCoord G ψ) {θ : ℝ} {x : ℂ} (hx : OnRayOrLow G ψ θ x)
    {φ s : ℝ} (hs : 0 < s) (hang : ∀ k : ℤ, θ ≠ φ + k) : x ≠ extRay ψ φ s := by
  rcases hx with hx | ⟨s', hs', rfl⟩
  · intro heq
    have := h.green_extRay φ hs
    rw [← heq] at this
    linarith
  · exact h.extRay_ne_of_angle hs' hs hang

/-- **Two curves which are rays above potential `0` and meet at `z` separate the exterior sectors.** -/
theorem IsExtCoord.curves_separate (h : IsExtCoord G ψ) {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂)
    (h21 : θ₂ < θ₁ + 1) {z : ℂ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (γ₁ : Path z (extRay ψ θ₁ ρ₀))
    (γ₂ : Path z (extRay ψ θ₂ ρ₀)) (hγ₁ : ∀ t, OnRayOrLow G ψ θ₁ (γ₁ t))
    (hγ₂ : ∀ t, OnRayOrLow G ψ θ₂ (γ₂ t)) {φ₁ φ₂ s₁ s₂ : ℝ}
    (hφ₁ : θ₁ < φ₁ ∧ φ₁ < θ₂) (hφ₂ : θ₂ < φ₂ ∧ φ₂ < θ₁ + 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (p : C(𝕀, ℂ)) (hp0 : p 0 = extRay ψ φ₁ s₁) (hp1 : p 1 = extRay ψ φ₂ s₂)
    (hpγ₁ : ∀ t u, p t ≠ γ₁ u) (hpγ₂ : ∀ t u, p t ≠ γ₂ u)
    (hp₁ : ∀ t, ∀ s : ℝ, 0 < s → p t ≠ extRay ψ θ₁ s)
    (hp₂ : ∀ t, ∀ s : ℝ, 0 < s → p t ≠ extRay ψ θ₂ s) : False := by
  -- a potential above everything on the path and above `ρ₀`
  obtain ⟨M, hM⟩ := (isCompact_univ (X := 𝕀)).exists_bound_of_continuousOn
    (f := fun t => G (p t))
    (h.cont.comp p.continuous).continuousOn
  set ρ : ℝ := max (max (max s₁ s₂) M) ρ₀ + 1 with hρdef
  have hρ1 : s₁ < ρ := by
    have := le_max_left (max (max s₁ s₂) M) ρ₀; have := le_max_left (max s₁ s₂) M
    have := le_max_left s₁ s₂; linarith
  have hρ2 : s₂ < ρ := by
    have := le_max_left (max (max s₁ s₂) M) ρ₀; have := le_max_left (max s₁ s₂) M
    have := le_max_right s₁ s₂; linarith
  have hρρ₀ : ρ₀ ≤ ρ := by have := le_max_right (max (max s₁ s₂) M) ρ₀; linarith
  have hρ : 0 < ρ := lt_trans hs₁ hρ1
  have hρp : ∀ t, G (p t) < ρ := fun t => by
    have := hM t (mem_univ t)
    have := le_max_left (max (max s₁ s₂) M) ρ₀
    have := le_max_right (max s₁ s₂) M
    have := le_abs_self (G (p t))
    rw [Real.norm_eq_abs] at *
    linarith
  -- the angles
  have hA1 : ∀ k : ℤ, θ₁ ≠ φ₁ + k := fun k hk => ne_int_of_mem_Ioo (-1) (by push_cast; linarith)
    (by push_cast; linarith) k (by linarith)
  have hA2 : ∀ k : ℤ, θ₂ ≠ φ₁ + k := fun k hk => ne_int_of_mem_Ioo 0 (by push_cast; linarith)
    (by push_cast; linarith) k (by linarith)
  have hB1 : ∀ k : ℤ, θ₁ ≠ φ₂ + k := fun k hk => ne_int_of_mem_Ioo (-1) (by push_cast; linarith)
    (by push_cast; linarith) k (by linarith)
  have hB2 : ∀ k : ℤ, θ₂ ≠ φ₂ + k := fun k hk => ne_int_of_mem_Ioo (-1) (by push_cast; linarith)
    (by push_cast; linarith) k (by linarith)
  have hAarcB : ∀ x ∈ Icc θ₂ (θ₁ + 1), ∀ k : ℤ, x ≠ φ₁ + k := fun x hx k hk =>
    ne_int_of_mem_Ioo 0 (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]) k
      (by linarith)
  have hBarcA : ∀ x ∈ Icc θ₁ θ₂, ∀ k : ℤ, x ≠ φ₂ + k := fun x hx k hk =>
    ne_int_of_mem_Ioo (-1) (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]) k
      (by linarith)
  -- the paths
  let r₁ : Path z (extRay ψ θ₁ ρ) := γ₁.trans (h.raySeg θ₁ hρ₀ hρρ₀)
  let r₂ : Path z (extRay ψ θ₂ ρ) := γ₂.trans (h.raySeg θ₂ hρ₀ hρρ₀)
  have hr₁c : ∀ t, OnRayOrLow G ψ θ₁ (r₁ t) := by
    intro t
    rcases path_trans_cases γ₁ (h.raySeg θ₁ hρ₀ hρρ₀) t with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hu]; exact hγ₁ u
    · rw [hu, h.raySeg_apply]; exact Or.inr ⟨_, raySeg_level_pos hρ₀ hρρ₀ u, rfl⟩
  have hr₂c : ∀ t, OnRayOrLow G ψ θ₂ (r₂ t) := by
    intro t
    rcases path_trans_cases γ₂ (h.raySeg θ₂ hρ₀ hρρ₀) t with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hu]; exact hγ₂ u
    · rw [hu, h.raySeg_apply]; exact Or.inr ⟨_, raySeg_level_pos hρ₀ hρρ₀ u, rfl⟩
  let aA := arcPath h hρ θ₁ θ₂
  let aB := arcPathB h hρ θ₁ θ₂
  let C₁ : Path z z := (r₁.trans aA).trans r₂.symm
  let C₂ : Path z z := (r₂.trans aB).trans r₁.symm
  have hl₁ : C₁.toContinuousMap 0 = C₁.toContinuousMap 1 := by simp [C₁]
  have hl₂ : C₂.toContinuousMap 0 = C₂.toContinuousMap 1 := by simp [C₂]
  have hr₁s : ∀ {φ s : ℝ}, 0 < s → (∀ k : ℤ, θ₁ ≠ φ + k) → ∀ t, r₁ t ≠ extRay ψ φ s :=
    fun hs hang t => h.onRayOrLow_ne (hr₁c t) hs hang
  have hr₂s : ∀ {φ s : ℝ}, 0 < s → (∀ k : ℤ, θ₂ ≠ φ + k) → ∀ t, r₂ t ≠ extRay ψ φ s :=
    fun hs hang t => h.onRayOrLow_ne (hr₂c t) hs hang
  set a : ℂ := extRay ψ φ₁ s₁ with ha
  set b : ℂ := extRay ψ φ₂ s₂ with hb
  have hC₁ne : ∀ {φ s : ℝ}, 0 < s → (∀ k : ℤ, θ₁ ≠ φ + k) → (∀ k : ℤ, θ₂ ≠ φ + k) →
      (s ≠ ρ ∨ ∀ x ∈ Icc θ₁ θ₂, ∀ k : ℤ, x ≠ φ + k) → ∀ t, C₁ t ≠ extRay ψ φ s := by
    intro φ s hs ha1 ha2 harc
    exact path_trans_ne (r₁.trans aA) r₂.symm
      (path_trans_ne r₁ aA (hr₁s hs ha1) (fun t => h.arcPath_ne hρ h12.le hs harc t))
      (fun t => hr₂s hs ha2 _)
  have hC₂ne : ∀ {φ s : ℝ}, 0 < s → (∀ k : ℤ, θ₁ ≠ φ + k) → (∀ k : ℤ, θ₂ ≠ φ + k) →
      (s ≠ ρ ∨ ∀ x ∈ Icc θ₂ (θ₁ + 1), ∀ k : ℤ, x ≠ φ + k) → ∀ t, C₂ t ≠ extRay ψ φ s := by
    intro φ s hs ha1 ha2 harc
    exact path_trans_ne (r₂.trans aB) r₁.symm
      (path_trans_ne r₂ aB (hr₂s hs ha2)
        (fun t => h.arcPath_ne hρ (by linarith : θ₂ ≤ θ₁ + 1) hs harc t))
      (fun t => hr₁s hs ha1 _)
  have hC₁a : ∀ t, C₁ t ≠ a := hC₁ne hs₁ hA1 hA2 (Or.inl (ne_of_lt hρ1))
  have hr₁a := hr₁s hs₁ hA1
  have hr₂a := hr₂s hs₁ hA2
  have haA : ∀ t, aA t ≠ a := fun t =>
    h.arcPath_ne hρ h12.le hs₁ (Or.inl (ne_of_lt hρ1)) t
  have haB : ∀ t, aB t ≠ a := fun t =>
    h.arcPath_ne hρ (by linarith : θ₂ ≤ θ₁ + 1) hs₁ (Or.inl (ne_of_lt hρ1)) t
  have hC₂a : ∀ t, C₂ t ≠ a := hC₂ne hs₁ hA1 hA2 (Or.inl (ne_of_lt hρ1))
  have hlC₁ : logChange C₁.toContinuousMap a = logChange r₁.toContinuousMap a +
      logChange aA.toContinuousMap a - logChange r₂.toContinuousMap a := by
    have e1 := logChange_trans (r₁.trans aA) r₂.symm (path_trans_ne _ _ hr₁a haA)
      (fun t => hr₂a _)
    have e2 := logChange_trans r₁ aA hr₁a haA
    have e3 := logChange_symm r₂ hr₂a
    show logChange ((r₁.trans aA).trans r₂.symm).toContinuousMap a = _
    rw [e1, e2, e3]; ring
  have hlC₂ : logChange C₂.toContinuousMap a = logChange r₂.toContinuousMap a +
      logChange aB.toContinuousMap a - logChange r₁.toContinuousMap a := by
    have e1 := logChange_trans (r₂.trans aB) r₁.symm (path_trans_ne _ _ hr₂a haB)
      (fun t => hr₁a _)
    have e2 := logChange_trans r₂ aB hr₂a haB
    have e3 := logChange_symm r₁ hr₁a
    show logChange ((r₂.trans aB).trans r₁.symm).toContinuousMap a = _
    rw [e1, e2, e3]; ring
  have hcircq : ∀ x : ℝ, extRay ψ x ρ ≠ a := fun x =>
    h.extRay_ne_of_potential hρ hs₁ (ne_of_gt hρ1)
  have harcs := h.logChange_arcs hρ h12 h21 hcircq
  have hcirc_wind : windingNumber (circ h hρ θ₁) a = 1 :=
    h.windingNumber_circ hρ θ₁ (by rw [ha, h.green_extRay φ₁ hs₁]; exact hρ1)
  have hcirc_log : logChange (circ h hρ θ₁) a = 1 * (2 * π * I) := by
    have := logChange_eq_windingNumber (circ h hρ θ₁) (fun t => hcircq _) (circ_loop h hρ θ₁)
    rw [this, hcirc_wind]; simp
  have hw₁ : logChange C₁.toContinuousMap a =
      (windingNumber C₁.toContinuousMap a : ℂ) * (2 * π * I) :=
    logChange_eq_windingNumber _ hC₁a hl₁
  have hw₂ : logChange C₂.toContinuousMap a =
      (windingNumber C₂.toContinuousMap a : ℂ) * (2 * π * I) :=
    logChange_eq_windingNumber _ hC₂a hl₂
  have hsum : (windingNumber C₁.toContinuousMap a : ℂ) +
      (windingNumber C₂.toContinuousMap a : ℂ) = 1 := by
    have hmain : ((windingNumber C₁.toContinuousMap a : ℂ) +
        (windingNumber C₂.toContinuousMap a : ℂ)) * (2 * π * I) = 1 * (2 * π * I) := by
      rw [add_mul, ← hw₁, ← hw₂, hlC₁, hlC₂, ← hcirc_log, ← harcs]; ring
    exact mul_right_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) hmain
  have hsumZ : windingNumber C₁.toContinuousMap a + windingNumber C₂.toContinuousMap a = 1 := by
    exact_mod_cast hsum
  have hw₂zero : windingNumber C₂.toContinuousMap a = 0 := by
    refine windingNumber_eq_zero_of_not_isBounded C₂.toContinuousMap hl₂
      (S := extRay ψ φ₁ '' Ici s₁) (h.isPreconnected_radial φ₁ hs₁)
      (h.not_isBounded_radial φ₁ hs₁) ?_ ⟨s₁, self_mem_Ici, rfl⟩
    rintro _ ⟨s, hs, rfl⟩ t
    exact hC₂ne (lt_of_lt_of_le hs₁ hs) hA1 hA2 (Or.inr hAarcB) t
  have hw₁b : windingNumber C₁.toContinuousMap b = 0 := by
    refine windingNumber_eq_zero_of_not_isBounded C₁.toContinuousMap hl₁
      (S := extRay ψ φ₂ '' Ici s₂) (h.isPreconnected_radial φ₂ hs₂)
      (h.not_isBounded_radial φ₂ hs₂) ?_ ⟨s₂, self_mem_Ici, rfl⟩
    rintro _ ⟨s, hs, rfl⟩ t
    exact hC₁ne (lt_of_lt_of_le hs₂ hs) hB1 hB2 (Or.inr hBarcA) t
  -- the path from `a` to `b` cannot cross `C₁`
  have hGarc : ∀ x : ℝ, G (extRay ψ x ρ) = ρ := fun x => h.green_extRay x hρ
  have hpr₁ : ∀ s t, r₁ t ≠ p s := by
    intro s t
    rcases path_trans_cases γ₁ (h.raySeg θ₁ hρ₀ hρρ₀) t with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hu]; exact (hpγ₁ s u).symm
    · rw [hu, h.raySeg_apply]; exact (hp₁ s _ (raySeg_level_pos hρ₀ hρρ₀ u)).symm
  have hpr₂ : ∀ s t, r₂ t ≠ p s := by
    intro s t
    rcases path_trans_cases γ₂ (h.raySeg θ₂ hρ₀ hρρ₀) t with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hu]; exact (hpγ₂ s u).symm
    · rw [hu, h.raySeg_apply]; exact (hp₂ s _ (raySeg_level_pos hρ₀ hρρ₀ u)).symm
  have hpC₁ : ∀ s t, C₁ t ≠ p s := by
    intro s t
    have harc : ∀ u : ℂ, (∃ x : ℝ, u = extRay ψ x ρ) → u ≠ p s := by
      rintro u ⟨x, rfl⟩ hup
      have := hρp s
      rw [← hup, hGarc] at this
      exact lt_irrefl _ this
    show ((r₁.trans aA).trans r₂.symm) t ≠ p s
    rcases path_trans_cases (r₁.trans aA) r₂.symm t with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hu]
      rcases path_trans_cases r₁ aA u with ⟨v, hv⟩ | ⟨v, hv⟩
      · rw [hv]; exact hpr₁ s v
      · rw [hv]; exact harc _ ⟨_, arcPath_apply h hρ θ₁ θ₂ v⟩
    · rw [hu]
      show r₂ (unitInterval.symm u) ≠ p s
      exact hpr₂ s _
  have hconst := windingNumber_eq_of_path C₁.toContinuousMap hl₁ p hpC₁
  rw [hp0, hp1] at hconst
  have h1a : windingNumber C₁.toContinuousMap a = 1 := by rw [hw₂zero] at hsumZ; omega
  rw [h1a, hw₁b] at hconst
  exact absurd hconst (by norm_num)

end

end MLC.Quadratic
