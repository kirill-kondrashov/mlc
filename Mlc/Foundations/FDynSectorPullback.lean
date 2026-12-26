import Mlc.Foundations.FDynSqrtLift
import Mlc.Foundations.FDynSectorJoin
import Mlc.Foundations.FDynSideClopen
import Mlc.Foundations.FDynPuzzleSimple
import Mlc.Foundations.FDynWakeClopen
import Mlc.Foundations.FDynRayLanding
import Mlc.Foundations.FDynRotationFixed

/-!
# The pull-back of a pair of landing rays (F8, core)

Let `c ∈ M`, `ψ` an inverse Böttcher coordinate of `f_c`, `3/8 < θ < 1/2`, `θ' = 2θ - 1/2`. Suppose that the rays
`θ'` and `1 - θ'` land together at `w'` and that the critical value `c` is joined off `Γ' = rayGraph θ' (1 - θ') w'`
to a point of the sector `(θ', 1 - θ')`. Then **the rays `θ` and `1 - θ`, if they land, land together**
(`rays_land_together_of_side`).

Proof. `f` maps the rays `θ`, `1 - θ` to the rays `θ' + 1/2`, `3/2 - θ'`, which land at `-w'`; so if the landing points
`u₁ ≠ u₂` differ, `u₂ = -u₁`, and the rays `θ`, `3/2 - θ` land together at `u₁` (`-R_{1-θ} = R_{3/2-θ}`). Let
`Γ_a` be this graph: its sectors separate `p₁ = R_{5/4}(1) = -p₂`, `p₂ = R_{3/4}(1)`. The graph `Γ_a` is mapped by `f` into
`Λ = rayGraph (1 - 2θ) (2θ) (-w')`. The critical value is joined to a sector point off `Γ'`, and in fact off `Λ`
(a point of `Λ` can be joined off `Γ'` to the far part of the side of `Γ'` opposite to the one of `c`); so there is a
path `R` off `Λ` from `f(p₁) = R_{1/2}(2)` to `c`. Lifting `R` by `z ↦ z² + c` (`exists_sqrt_lift`) from `p₁` and from
`p₂ = -p₁` gives two paths to `0` off `Γ_a` (their images avoid `Λ ⊇ f(Γ_a)`): `p₁` is joined to `p₂` off `Γ_a`,
which the separation forbids.

The second half of this proof only uses the pair `1 - 2θ`, `2θ` and `1/4 < θ` (`rays_land_together_of_sector`), and it does
not use the symmetry of the pair `θ`, `1 - θ`: it is **`rays_land_together_of_double`**, for every pair `a < b < a + 1/2`. If
the rays `2a`, `2b` land together and `c` is on the side `(2b, 2a + 1)`, the rays `a`, `b`, if they land, land together.
-/

open Complex Filter Topology Set Metric
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

/-! ## Landing of the images of a ray -/

lemma IsInvBottcher.tendsto_extRay_double (h : IsInvBottcher c ψ) {φ : ℝ} {z : ℂ}
    (hz : Tendsto (extRay ψ φ) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (extRay ψ (2 * φ)) (𝓝[>] 0) (𝓝 (fc c z)) := by
  have hhalf : Tendsto (fun s : ℝ => s / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_id.div_const 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact half_pos (show (0 : ℝ) < s from hs)
  have h1 : Tendsto (fun s : ℝ => fc c (extRay ψ φ (s / 2))) (𝓝[>] 0) (𝓝 (fc c z)) :=
    ((continuous_fc c).tendsto z).comp (hz.comp hhalf)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have := fc_extRay h φ (half_pos (show (0 : ℝ) < s from hs))
  rw [this]; congr 2; ring

lemma IsInvBottcher.tendsto_extRay_add_half (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) {φ : ℝ}
    {z : ℂ} (hz : Tendsto (extRay ψ φ) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (extRay ψ (φ + 1 / 2)) (𝓝[>] 0) (𝓝 (-z)) := by
  refine hz.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (h.extRay_add_half hc φ (show (0 : ℝ) < s from hs)).symm

lemma tendsto_extRay_add_int {φ : ℝ} (k : ℤ) {z : ℂ} {l : Filter ℝ}
    (hz : Tendsto (extRay ψ φ) l (𝓝 z)) : Tendsto (extRay ψ (φ + k)) l (𝓝 z) := by
  have : extRay ψ (φ + k) = extRay ψ φ := funext fun s => extRay_add_int ψ φ k s
  rwa [this]

/-! ## Paths along rays -/

lemma JoinedOff.tail {Γ : Set ℂ} (q : C(𝕀, ℂ)) (hq : ∀ t, q t ∉ Γ) (t₀ : 𝕀) :
    JoinedOff Γ (q t₀) (q 1) := by
  have h1 : ∀ τ : 𝕀, 0 ≤ (t₀ : ℝ) + (τ : ℝ) * (1 - t₀) := fun τ => by
    nlinarith [t₀.2.1, t₀.2.2, τ.2.1, τ.2.2]
  have h2 : ∀ τ : 𝕀, (t₀ : ℝ) + (τ : ℝ) * (1 - t₀) ≤ 1 := fun τ => by
    nlinarith [t₀.2.1, t₀.2.2, τ.2.1, τ.2.2]
  refine ⟨⟨fun τ => q ⟨(t₀ : ℝ) + (τ : ℝ) * (1 - t₀), h1 τ, h2 τ⟩,
    q.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩, ?_, ?_, fun τ => hq _⟩
  · show q ⟨_, _⟩ = q t₀
    exact congrArg q (Subtype.ext (by simp))
  · show q ⟨_, _⟩ = q 1
    exact congrArg q (Subtype.ext (by simp))

/-- A path along a ray, from the point of potential `s` to the point of potential `1`. -/
lemma IsExtCoord.joinedOff_ray_one {G : ℂ → ℝ} (h : IsExtCoord G ψ) {Γ : Set ℂ} {β s : ℝ}
    (hs : 0 < s) (hray : ∀ τ : ℝ, 0 < τ → extRay ψ β τ ∉ Γ) :
    JoinedOff Γ (extRay ψ β s) (extRay ψ β 1) := by
  have hm : 0 < min s 1 := lt_min hs one_pos
  have hpos : ∀ u : 𝕀, 0 < s + (u : ℝ) * (1 - s) := by
    intro u
    nlinarith [u.2.1, u.2.2, min_le_left s 1, min_le_right s 1]
  refine ⟨⟨fun u => extRay ψ β (s + (u : ℝ) * (1 - s)), ?_⟩, ?_, ?_, fun u => hray _ (hpos u)⟩
  · exact (h.extRay_continuousOn β).comp_continuous (by fun_prop) hpos
  · simp
  · simp

/-- A path along a ray, from the landing point to the point of potential `1`. -/
lemma IsExtCoord.joinedOff_landing_ray_one {G : ℂ → ℝ} (h : IsExtCoord G ψ) {Γ : Set ℂ} {β : ℝ}
    {z : ℂ} (hz : Tendsto (extRay ψ β) (𝓝[>] 0) (𝓝 z)) (hzΓ : z ∉ Γ)
    (hray : ∀ τ : ℝ, 0 < τ → extRay ψ β τ ∉ Γ) : JoinedOff Γ z (extRay ψ β 1) := by
  set g : ℝ → ℂ := Function.update (extRay ψ β) 0 z with hg
  have hgc : ContinuousOn g (Icc 0 1) := by
    intro u hu
    rcases hu.1.eq_or_lt with e | e
    · rw [← e, continuousWithinAt_Icc_iff_Ici (by norm_num : (0 : ℝ) < 1),
        ← continuousWithinAt_Ioi_iff_Ici]
      have e0 : g 0 = z := by simp [hg]
      show Tendsto g (𝓝[>] 0) (𝓝 (g 0))
      rw [e0]
      refine hz.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [hg, Function.update_of_ne (ne_of_gt (show (0 : ℝ) < x from hx))]
    · have hca : ContinuousAt (extRay ψ β) u :=
        (h.extRay_continuousOn β).continuousAt (Ioi_mem_nhds e)
      have hev : extRay ψ β =ᶠ[𝓝 u] g := by
        filter_upwards [Ioi_mem_nhds e] with x hx
        simp [hg, Function.update_of_ne (ne_of_gt (show (0 : ℝ) < x from hx))]
      exact (hca.congr hev).continuousWithinAt
  refine ⟨⟨fun u => g u, hgc.comp_continuous continuous_subtype_val (fun u => u.2)⟩, ?_, ?_, ?_⟩
  · simp [hg]
  · simp [hg]
  · intro u
    rcases (u.2.1).eq_or_lt with e | e
    · show g u ∉ Γ
      have : (u : ℝ) = 0 := e.symm
      rw [this]; simpa [hg] using hzΓ
    · show g u ∉ Γ
      rw [hg, Function.update_of_ne (ne_of_gt e)]
      exact hray _ e

/-! ## A path off `Γ'` stays off the graph of the opposite rays -/

section Opposite

variable {G : ℂ → ℝ} {a₁ a₂ : ℝ} {w' : ℂ}

/-- The points of the sector of angles `(a₂, a₁ + 1)` are off `Γ' = rayGraph ψ a₁ a₂ w'` along their rays. -/
lemma IsExtCoord.ray_not_mem_rayGraph (h : IsExtCoord G ψ) (h12 : a₁ < a₂) (hw'G : G w' = 0) {β τ : ℝ}
    (hβ : a₂ < β ∧ β < a₁ + 1) (hτ : 0 < τ) : extRay ψ β τ ∉ rayGraph ψ a₁ a₂ w' := by
  rintro (hz | ⟨s'', hs'', hz | hz⟩)
  · have := h.green_extRay β hτ
    rw [hz, hw'G] at this
    exact hτ.ne this
  · exact h.extRay_ne_of_angle hτ hs'' (fun m => (not_exists_int_add_eq_of_lt' h12 hβ).1 m) hz
  · exact h.extRay_ne_of_angle hτ hs'' (fun m => (not_exists_int_add_eq_of_lt' h12 hβ).2 m) hz

/-- A point of a pair of rays landing at `z`, off `Γ'`, is joined off `Γ'` to a point of the sector
`(a₂, a₁ + 1)` of `Γ'`, namely to the point of potential `1` of the second ray. -/
lemma IsExtCoord.joinedOff_graph_far (h : IsExtCoord G ψ) (h12 : a₁ < a₂) (hw'G : G w' = 0)
    {b₁ b₂ β₁ β₂ : ℝ} {z : ℂ} (e₁ : extRay ψ b₁ = extRay ψ β₁) (e₂ : extRay ψ b₂ = extRay ψ β₂)
    (hβ₁ : a₂ < β₁ ∧ β₁ < a₁ + 1) (hβ₂ : a₂ < β₂ ∧ β₂ < a₁ + 1)
    (hz₂ : Tendsto (extRay ψ b₂) (𝓝[>] 0) (𝓝 z)) {y : ℂ} (hy : y ∈ rayGraph ψ b₁ b₂ z)
    (hyΓ : y ∉ rayGraph ψ a₁ a₂ w') :
    JoinedOff (rayGraph ψ a₁ a₂ w') y (extRay ψ β₂ 1) := by
  have hr₁ : ∀ τ : ℝ, 0 < τ → extRay ψ b₁ τ ∉ rayGraph ψ a₁ a₂ w' := fun τ hτ => by
    rw [e₁]; exact h.ray_not_mem_rayGraph h12 hw'G hβ₁ hτ
  have hr₂ : ∀ τ : ℝ, 0 < τ → extRay ψ b₂ τ ∉ rayGraph ψ a₁ a₂ w' := fun τ hτ => by
    rw [e₂]; exact h.ray_not_mem_rayGraph h12 hw'G hβ₂ hτ
  have hab : ∀ ξ ∈ Ioo a₂ (a₁ + 1), ∀ m : ℤ, ξ ≠ a₁ + m ∧ ξ ≠ a₂ + m :=
    fun ξ hξ m => ⟨(not_exists_int_add_eq_of_lt' h12 hξ).1 m, (not_exists_int_add_eq_of_lt' h12 hξ).2 m⟩
  have hone : extRay ψ b₂ 1 = extRay ψ β₂ 1 := by rw [e₂]
  have hone₁ : extRay ψ b₁ 1 = extRay ψ β₁ 1 := by rw [e₁]
  rcases hy with rfl | ⟨s, hs, rfl | rfl⟩
  · have := h.joinedOff_landing_ray_one hz₂ hyΓ hr₂
    rwa [hone] at this
  · have h1 := h.joinedOff_ray_one hs hr₁
    rw [hone₁] at h1
    have h2 := h.joinedOff_sector (hGz := hw'G) (θ₁ := a₁) (θ₂ := a₂) (z := w') hab
      (show β₁ ∈ Ioo a₂ (a₁ + 1) from hβ₁) (show β₂ ∈ Ioo a₂ (a₁ + 1) from hβ₂)
      (one_pos : (0 : ℝ) < 1) one_pos
    exact h1.trans h2
  · have h1 := h.joinedOff_ray_one hs hr₂
    rwa [hone] at h1

/-- **A path off `Γ'` from the critical value to a point of the sector `(a₁, a₂)` stays off `Λ`.** -/
lemma IsInvBottcher.path_not_mem_opposite (h : IsInvBottcher c ψ) (_hc : c ∈ MandelbrotSet)
    (h12 : a₁ < a₂) (h21 : a₂ < a₁ + 1) (hw₁ : Tendsto (extRay ψ a₁) (𝓝[>] 0) (𝓝 w'))
    (hw₂ : Tendsto (extRay ψ a₂) (𝓝[>] 0) (𝓝 w')) {b₁ b₂ β₁ β₂ : ℝ} {z : ℂ}
    (e₁ : extRay ψ b₁ = extRay ψ β₁) (e₂ : extRay ψ b₂ = extRay ψ β₂)
    (hβ₁ : a₂ < β₁ ∧ β₁ < a₁ + 1) (hβ₂ : a₂ < β₂ ∧ β₂ < a₁ + 1)
    (hz₂ : Tendsto (extRay ψ b₂) (𝓝[>] 0) (𝓝 z)) {φ s₀ : ℝ} (hs₀ : 0 < s₀)
    (hφ : a₁ < φ ∧ φ < a₂) (q : C(𝕀, ℂ)) (hq1 : q 1 = extRay ψ φ s₀)
    (hq : ∀ t, q t ∉ rayGraph ψ a₁ a₂ w') : ∀ t, q t ∉ rayGraph ψ b₁ b₂ z := by
  intro t hy
  have hw'G := h.toExt.landing_green hw₁
  have hJ1 := h.toExt.joinedOff_graph_far h12 hw'G e₁ e₂ hβ₁ hβ₂ hz₂ hy (hq t)
  have hJ2 := JoinedOff.tail q hq t
  rw [hq1] at hJ2
  obtain ⟨p, hp0, hp1, hp⟩ := (hJ2.symm).trans hJ1
  exact h.noPathAvoiding_rayGraph h12 h21 hw₁ hw₂ hφ hβ₂ hs₀ one_pos ⟨p, hp0, hp1, hp⟩

end Opposite

/-! ## The pull-back -/

lemma rayGraph_add_int (ψ : ℂ → ℂ) (a b : ℝ) (w : ℂ) (k : ℤ) :
    rayGraph ψ (a + k) (b + k) w = rayGraph ψ a b w := by
  unfold rayGraph
  simp only [extRay_add_int]

/-- **The pull-back of a pair of landing rays.** Let `a < b`, let the rays `2b`, `2a + 1` land together at `v`, and let the
critical value be joined off their graph to a point of the sector `(2b, 2a + 1)` (so `b < a + 1/2`). Then the rays `a`, `b`, if they
land, land together. -/
theorem rays_land_together_of_double (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) {a b : ℝ}
    (hab : a < b) {v u₁ u₂ : ℂ}
    (hv₁ : Tendsto (extRay ψ (2 * b)) (𝓝[>] 0) (𝓝 v))
    (hv₂ : Tendsto (extRay ψ (2 * a + 1)) (𝓝[>] 0) (𝓝 v)) {φ s₀ : ℝ} (hs₀ : 0 < s₀)
    (hφ : 2 * b < φ ∧ φ < 2 * a + 1)
    (hJ : JoinedOff (rayGraph ψ (2 * b) (2 * a + 1) v) c (extRay ψ φ s₀))
    (hu₁ : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 u₁))
    (hu₂ : Tendsto (extRay ψ b) (𝓝[>] 0) (𝓝 u₂)) : u₁ = u₂ := by
  by_contra hne
  have hba : b < a + 1 / 2 := by linarith [hφ.1.trans hφ.2]
  -- the images of the two rays land at `v`
  have m₁ : Tendsto (extRay ψ (2 * a)) (𝓝[>] 0) (𝓝 v) := by
    have := tendsto_extRay_add_int (-1) hv₂
    rwa [show 2 * a + 1 + ((-1 : ℤ) : ℝ) = 2 * a by push_cast; ring] at this
  have e₁ : fc c u₁ = v := tendsto_nhds_unique (h.tendsto_extRay_double hu₁) m₁
  have e₂ : fc c u₂ = v := tendsto_nhds_unique (h.tendsto_extRay_double hu₂) hv₁
  have hsq : u₁ ^ 2 = u₂ ^ 2 := by
    have := e₁.trans e₂.symm
    rw [fc_eq, fc_eq] at this
    linear_combination this
  have hu : u₁ = -u₂ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact absurd e hne
    · exact e
  have hua : Tendsto (extRay ψ (b + 1 / 2)) (𝓝[>] 0) (𝓝 u₁) := by
    have := h.tendsto_extRay_add_half hc hu₂
    rwa [← hu] at this
  -- the middle `m` of `(b, a + 1/2)`
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (a + b) / 2 + 1 / 4 := ⟨_, rfl⟩
  -- the graph `Γ_a` and its separation
  have hsep := h.noPathAvoiding_rayGraph (θ₁ := a) (θ₂ := b + 1 / 2) (by linarith) (by linarith) hu₁
    hua (φ₁ := m) (φ₂ := m + 1 / 2) (s₁ := 1) (s₂ := 1) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ one_pos one_pos
  -- `Λ`, the image of `Γ_a`
  set Λ : Set ℂ := rayGraph ψ (2 * b) (2 * a + 1) v with hΛ
  have hmap : ∀ z ∈ rayGraph ψ a (b + 1 / 2) u₁, fc c z ∈ Λ := by
    rintro z (rfl | ⟨s, hs, rfl | rfl⟩)
    · exact Or.inl e₁
    · refine Or.inr ⟨2 * s, by linarith, Or.inr ?_⟩
      rw [fc_extRay h _ hs, extRay_add_one]
    · refine Or.inr ⟨2 * s, by linarith, Or.inl ?_⟩
      rw [fc_extRay h _ hs, show 2 * (b + 1 / 2) = 2 * b + 1 by ring, extRay_add_one]
  have hGΛ : green_function c v = 0 := h.toExt.landing_green hv₂
  have hsec : ∀ ξ ∈ Ioo (2 * b) (2 * a + 1), ∀ k : ℤ,
      ξ ≠ 2 * b + k ∧ ξ ≠ 2 * a + 1 + k := fun ξ hξ k =>
    ⟨(not_exists_int_add_eq_of_lt (by linarith) hξ).1 k,
      (not_exists_int_add_eq_of_lt (by linarith) hξ).2 k⟩
  have hJΛ₁ : JoinedOff Λ (extRay ψ (2 * m) 2) (extRay ψ φ s₀) :=
    h.toExt.joinedOff_sector (θ₁ := 2 * b) (θ₂ := 2 * a + 1) hGΛ hsec
      (show 2 * m ∈ Ioo (2 * b) (2 * a + 1) from ⟨by linarith, by linarith⟩)
      (show φ ∈ Ioo (2 * b) (2 * a + 1) from hφ)
      (by norm_num) hs₀
  have hJΛ₂ : JoinedOff Λ (extRay ψ φ s₀) c := hJ.symm
  obtain ⟨r, hr0, hr1, hr⟩ := hJΛ₁.trans hJΛ₂
  -- the first time `r` reaches `c`
  have hcK : c ∈ K c := by
    have := fc_mem_K_iff.2 (zero_mem_K hc)
    simpa [fc] using this
  have hS : IsClosed {t : 𝕀 | r t = c} := isClosed_eq r.continuous continuous_const
  obtain ⟨t₁, ht₁, hmin⟩ := hS.isCompact.exists_isMinOn ⟨1, hr1⟩ continuous_subtype_val.continuousOn
  have ht₁0 : 0 < (t₁ : ℝ) := by
    rcases t₁.2.1.eq_or_lt with e | e
    · exfalso
      have h0 : t₁ = 0 := Subtype.ext e.symm
      have : r 0 = c := h0 ▸ ht₁
      rw [hr0] at this
      exact h.extRay_not_mem (2 * m) (by norm_num : (0 : ℝ) < 2) (this ▸ hcK)
    · exact e
  set R : ℝ → ℂ := fun t => r (Set.projIcc 0 1 zero_le_one t) with hR
  have hRc : Continuous R := r.continuous.comp continuous_projIcc
  have hRt : ∀ t : 𝕀, R t = r t := fun t => by simp [hR]
  have hp₁ : fc c (extRay ψ (m + 1 / 2) 1) = R 0 := by
    have h0 : R 0 = r 0 := hRt 0
    rw [fc_extRay h _ one_pos, h0, hr0, show 2 * (m + 1 / 2) = 2 * m + 1 by ring, extRay_add_one, mul_one]
  obtain ⟨Z, hZc, hZ0, hZT, hZsq⟩ := exists_sqrt_lift (R := R) (c := c) (z₀ := extRay ψ (m + 1 / 2) 1)
    (T := t₁) ht₁0 hRc.continuousOn
    (fun t ht => by
      intro hRt'
      have : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans t₁.2.2⟩
      have hh := hmin (show (⟨t, this⟩ : 𝕀) ∈ {t : 𝕀 | r t = c} from by
        show r ⟨t, this⟩ = c
        exact (hRt ⟨t, this⟩).symm.trans hRt')
      exact absurd ht.2 (not_lt.2 hh))
    (by rw [hRt t₁]; exact ht₁) (by rw [← hp₁, fc_eq])
  -- the two lifts avoid `Γ_a`
  have havoid : ∀ t ∈ Icc (0 : ℝ) t₁, ∀ ε : ℂ, ε ^ 2 = 1 → ε * Z t ∉ rayGraph ψ a (b + 1 / 2) u₁ := by
    intro t ht ε hε hmem
    have hΛm := hmap _ hmem
    have : fc c (ε * Z t) = r ⟨t, ht.1, ht.2.trans t₁.2.2⟩ := by
      rw [fc_eq, mul_pow, hε, one_mul, hZsq t ht]
      exact hRt ⟨t, ht.1, ht.2.trans t₁.2.2⟩
    rw [this] at hΛm
    exact hr _ hΛm
  have hlift : ∀ ε : ℂ, ε ^ 2 = 1 →
      JoinedOff (rayGraph ψ a (b + 1 / 2) u₁) (ε * extRay ψ (m + 1 / 2) 1) 0 := by
    intro ε hε
    have hmem : ∀ u : 𝕀, (t₁ : ℝ) * u ∈ Icc (0 : ℝ) t₁ := fun u =>
      ⟨mul_nonneg ht₁0.le u.2.1, mul_le_of_le_one_right ht₁0.le u.2.2⟩
    refine ⟨⟨fun u => ε * Z (t₁ * u), ?_⟩, ?_, ?_, fun u => havoid _ (hmem u) ε hε⟩
    · exact continuous_const.mul (hZc.comp_continuous (by fun_prop) hmem)
    · simp [hZ0]
    · simp [hZT]
  have hp₂ : -extRay ψ (m + 1 / 2) 1 = extRay ψ m 1 := by
    have : extRay ψ (m + 1 / 2) 1 = -extRay ψ m 1 := by
      exact h.extRay_add_half hc m one_pos
    rw [this, neg_neg]
  have h1 := hlift 1 (by norm_num)
  have h2 := hlift (-1) (by norm_num)
  simp only [neg_mul, one_mul, hp₂] at h1 h2
  exact hsep ((h2.trans h1.symm))

/-- **The inner pull-back**, the pair `θ`, `1 - θ`. Let `1/4 < θ < 1/2`, let the rays `1 - 2θ`, `2θ` land together at `v`,
and let the critical value be joined off their graph to a point of the sector `(1 - 2θ, 2θ)`, which contains `1/2`. Then
the rays `θ`, `1 - θ`, if they land, land together. -/
theorem rays_land_together_of_sector (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) {θ : ℝ}
    (_h14 : 1 / 4 < θ) (h12 : θ < 1 / 2) {v u₁ u₂ : ℂ}
    (hv₁ : Tendsto (extRay ψ (1 - 2 * θ)) (𝓝[>] 0) (𝓝 v))
    (hv₂ : Tendsto (extRay ψ (2 * θ)) (𝓝[>] 0) (𝓝 v)) {φ s₀ : ℝ} (hs₀ : 0 < s₀)
    (hφ : 1 - 2 * θ < φ ∧ φ < 2 * θ)
    (hJ : JoinedOff (rayGraph ψ (1 - 2 * θ) (2 * θ) v) c (extRay ψ φ s₀))
    (hu₁ : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 u₁))
    (hu₂ : Tendsto (extRay ψ (1 - θ)) (𝓝[>] 0) (𝓝 u₂)) : u₁ = u₂ := by
  have e₁ : extRay ψ (2 * (1 - θ)) = extRay ψ (1 - 2 * θ) := by
    funext s
    rw [show 2 * (1 - θ) = 1 - 2 * θ + 1 by ring, extRay_add_one]
  have e₂ : extRay ψ (2 * θ + 1) = extRay ψ (2 * θ) := funext fun s => extRay_add_one ψ (2 * θ) s
  have eΓ : rayGraph ψ (2 * (1 - θ)) (2 * θ + 1) v = rayGraph ψ (1 - 2 * θ) (2 * θ) v := by
    unfold rayGraph; rw [e₁, e₂]
  rw [← e₁] at hv₁
  rw [← e₂] at hv₂
  rw [← eΓ, ← extRay_add_one] at hJ
  exact rays_land_together_of_double h hc (by linarith) hv₁ hv₂ hs₀ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩ hJ hu₁ hu₂

/-- **Rays that are pulled back from a pair of landing rays land together (F8, core).** -/
theorem rays_land_together_of_side (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) {θ : ℝ}
    (h38 : 3 / 8 < θ) (h12 : θ < 1 / 2) {w' u₁ u₂ : ℂ}
    (hw₁ : Tendsto (extRay ψ (2 * θ - 1 / 2)) (𝓝[>] 0) (𝓝 w'))
    (hw₂ : Tendsto (extRay ψ (3 / 2 - 2 * θ)) (𝓝[>] 0) (𝓝 w')) {φ s₀ : ℝ} (hs₀ : 0 < s₀)
    (hφ : 2 * θ - 1 / 2 < φ ∧ φ < 3 / 2 - 2 * θ)
    (hJ : JoinedOff (rayGraph ψ (2 * θ - 1 / 2) (3 / 2 - 2 * θ) w') c (extRay ψ φ s₀))
    (hu₁ : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 u₁))
    (hu₂ : Tendsto (extRay ψ (1 - θ)) (𝓝[>] 0) (𝓝 u₂)) : u₁ = u₂ := by
  -- the images of the two rays land at `-w'`
  have m₁ : Tendsto (extRay ψ (2 * θ)) (𝓝[>] 0) (𝓝 (-w')) := by
    have := h.tendsto_extRay_add_half hc hw₁
    rwa [show 2 * θ - 1 / 2 + 1 / 2 = 2 * θ by ring] at this
  have m₂ : Tendsto (extRay ψ (1 - 2 * θ)) (𝓝[>] 0) (𝓝 (-w')) := by
    have := tendsto_extRay_add_int (-1) (h.tendsto_extRay_add_half hc hw₂)
    rwa [show 3 / 2 - 2 * θ + 1 / 2 + ((-1 : ℤ) : ℝ) = 1 - 2 * θ by push_cast; ring] at this
  -- the path from `c` to the sector point avoids the image graph
  have hb₁ : extRay ψ (1 - 2 * θ) = extRay ψ (2 - 2 * θ) := by
    funext s
    have := extRay_add_int ψ (1 - 2 * θ) 1 s
    rw [← this]; congr 1; push_cast; ring
  obtain ⟨q, hq0, hq1, hq⟩ := hJ
  have hqΛ := h.path_not_mem_opposite hc (a₁ := 2 * θ - 1 / 2) (a₂ := 3 / 2 - 2 * θ) (by linarith)
    (by linarith) hw₁ hw₂ (b₁ := 1 - 2 * θ) (b₂ := 2 * θ) (β₁ := 2 - 2 * θ) (β₂ := 2 * θ) hb₁ rfl
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ m₁ hs₀ hφ q hq1 hq
  exact rays_land_together_of_sector h hc (by linarith) h12 m₂ m₁ hs₀ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    ⟨q, hq0, hq1, hqΛ⟩ hu₁ hu₂

/-- **The pull-back step, for the dynamical rays.** Let `c ∈ M` be on the side `(θ', 1 - θ')`, `θ' = 2θ - 1/2`, of a
landing pair of rays `θ', 1 - θ'`. If the angles `θ`, `1 - θ` are preperiodic (`2^p · 2^k θ ≡ 2^k θ`), their rays
land together. -/
theorem exists_land_together_of_sideIn (hc : c ∈ MandelbrotSet) {θ : ℝ} (h38 : 3 / 8 < θ)
    (h12 : θ < 1 / 2) {k p : ℕ} (hp : 1 ≤ p) {m₁ m₂ : ℤ}
    (hm₁ : (2 : ℝ) ^ p * (2 ^ k * θ) = 2 ^ k * θ + m₁)
    (hm₂ : (2 : ℝ) ^ p * (2 ^ k * (1 - θ)) = 2 ^ k * (1 - θ) + m₂)
    (hS : SideIn (2 * θ - 1 / 2) (3 / 2 - 2 * θ) (2 * θ - 1 / 2) (3 / 2 - 2 * θ) c) :
    ∃ w : ℂ, Tendsto (fun s : ℝ => dynRay c θ s) (𝓝[>] 1) (𝓝 w) ∧
      Tendsto (fun s : ℝ => dynRay c (1 - θ) s) (𝓝[>] 1) (𝓝 w) := by
  have hψ := isInvBottcher_psiU hc
  obtain ⟨w', φ, s₀, hw₁, hw₂, hs₀, hφ₁, hφ₂, hJ⟩ := hS
  obtain ⟨u₁, -, hu₁, -⟩ := hψ.extRay_lands_preperiodic θ k hp
    (show (2 : ℝ) ^ (k + p) * θ = 2 ^ k * θ + m₁ by rw [← hm₁]; ring)
  obtain ⟨u₂, -, hu₂, -⟩ := hψ.extRay_lands_preperiodic (1 - θ) k hp
    (show (2 : ℝ) ^ (k + p) * (1 - θ) = 2 ^ k * (1 - θ) + m₂ by rw [← hm₂]; ring)
  have := rays_land_together_of_side hψ hc h38 h12 (tendsto_extRay_of_dynRay hw₁)
    (tendsto_extRay_of_dynRay hw₂) hs₀ ⟨hφ₁, hφ₂⟩ hJ hu₁ hu₂
  subst this
  exact ⟨u₁, tendsto_dynRay_of_extRay hu₁, tendsto_dynRay_of_extRay hu₂⟩

/-- **The pull-back step for a general pair.** Let `a < b` be preperiodic angles, and let `c ∈ M` be on the side
`(2b, 2a + 1)` (so `b < a + 1/2`) of a landing pair of rays `2b`, `2a + 1`. Then the dynamical rays `a`, `b` land together. -/
theorem exists_land_together_of_double (hc : c ∈ MandelbrotSet) {a b : ℝ} (hab : a < b)
    {k p : ℕ} (hp : 1 ≤ p) {m₁ m₂ : ℤ}
    (hm₁ : (2 : ℝ) ^ p * (2 ^ k * a) = 2 ^ k * a + m₁) (hm₂ : (2 : ℝ) ^ p * (2 ^ k * b) = 2 ^ k * b + m₂)
    (hS : SideIn (2 * b) (2 * a + 1) (2 * b) (2 * a + 1) c) :
    ∃ w : ℂ, Tendsto (fun s : ℝ => dynRay c a s) (𝓝[>] 1) (𝓝 w) ∧
      Tendsto (fun s : ℝ => dynRay c b s) (𝓝[>] 1) (𝓝 w) := by
  have hψ := isInvBottcher_psiU hc
  obtain ⟨v, φ, s₀, hv₁, hv₂, hs₀, hφ₁, hφ₂, hJ⟩ := hS
  obtain ⟨u₁, -, hu₁, -⟩ := hψ.extRay_lands_preperiodic a k hp
    (show (2 : ℝ) ^ (k + p) * a = 2 ^ k * a + m₁ by rw [← hm₁]; ring)
  obtain ⟨u₂, -, hu₂, -⟩ := hψ.extRay_lands_preperiodic b k hp
    (show (2 : ℝ) ^ (k + p) * b = 2 ^ k * b + m₂ by rw [← hm₂]; ring)
  have := rays_land_together_of_double hψ hc hab (tendsto_extRay_of_dynRay hv₁)
    (tendsto_extRay_of_dynRay hv₂) hs₀ ⟨hφ₁, hφ₂⟩ hJ hu₁ hu₂
  subst this
  exact ⟨u₁, tendsto_dynRay_of_extRay hu₁, tendsto_dynRay_of_extRay hu₂⟩

end

end MLC.Quadratic
