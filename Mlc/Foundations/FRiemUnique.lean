import Mlc.Foundations.FRiemMap
/-!
# Uniqueness of the Riemann map

`IsRiemannMap U a F`: `F` is a holomorphic bijection of `U` onto the unit disc with `F a = 0` and
`F' a > 0` (the normalized Riemann map). Proved here:

* `IsRiemannMap.eqOn`: two normalized Riemann maps agree on `U` (Schwarz lemma, with its equality
  case `Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div`, applied to `F₂ ∘ F₁⁻¹` and
  `F₁ ∘ F₂⁻¹`);
* `existsUnique_isRiemannMap`: for a simply connected open `U ⊊ ℂ` and `a ∈ U`, the normalized
  Riemann map exists and is unique on `U`;
* `isRiemannMap_id`: non-vacuity, the identity is the Riemann map of the disc at `0`.
-/

open Set Filter Topology Metric Function

namespace MLC.Foundations.Riem

/-- `F` is the normalized Riemann map of `U` at `a`: a holomorphic bijection of `U` onto the unit
disc with `F a = 0` and `F' a` real and positive. -/
def IsRiemannMap (U : Set ℂ) (a : ℂ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F U ∧ InjOn F U ∧ F '' U = ball 0 1 ∧ F a = 0 ∧
    ∃ r : ℝ, 0 < r ∧ deriv F a = r

theorem isRiemannMap_id : IsRiemannMap (ball (0 : ℂ) 1) 0 id :=
  ⟨differentiableOn_id, injOn_id _, image_id _, rfl, 1, one_pos, by simp⟩

variable {U : Set ℂ} {a : ℂ}

/-- Auxiliary: for two Riemann maps, `F₂ ∘ F₁⁻¹` is a holomorphic self-map of the disc fixing `0`,
with derivative `F₂' a / F₁' a` at `0`. -/
theorem IsRiemannMap.comp_inv_aux (hU : IsOpen U) (ha : a ∈ U) {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsRiemannMap U a F₁) (h₂ : IsRiemannMap U a F₂) :
    DifferentiableOn ℂ (F₂ ∘ invFunOn F₁ U) (ball 0 1) ∧
      MapsTo (F₂ ∘ invFunOn F₁ U) (ball 0 1) (closedBall ((F₂ ∘ invFunOn F₁ U) 0) 1) ∧
      HasDerivAt (F₂ ∘ invFunOn F₁ U) (deriv F₂ a * (deriv F₁ a)⁻¹) 0 ∧
      LeftInvOn (invFunOn F₁ U) F₁ U := by
  obtain ⟨h₁d, h₁i, h₁im, h₁a, -⟩ := h₁
  obtain ⟨h₂d, h₂i, h₂im, h₂a, -⟩ := h₂
  have h0 : (0 : ℂ) ∈ F₁ '' U := ⟨a, ha, h₁a⟩
  have hG0 : invFunOn F₁ U 0 = a := by rw [← h₁a]; exact h₁i.leftInvOn_invFunOn ha
  have hGm : MapsTo (invFunOn F₁ U) (ball 0 1) U := by
    rw [← h₁im]; exact fun _ hw => invFunOn_mem hw
  refine ⟨?_, ?_, ?_, h₁i.leftInvOn_invFunOn⟩
  · rw [← h₁im] at hGm ⊢
    exact h₂d.comp (differentiableOn_invFunOn hU h₁d h₁i) hGm
  · intro w hw
    have : F₂ (invFunOn F₁ U w) ∈ ball (0 : ℂ) 1 := by rw [← h₂im]; exact ⟨_, hGm hw, rfl⟩
    simp only [comp_apply, hG0, h₂a]
    exact ball_subset_closedBall this
  · have hder := hasDerivAt_invFunOn hU h₁d h₁i h0
    rw [hG0] at hder
    have h2 : HasDerivAt F₂ (deriv F₂ a) (invFunOn F₁ U 0) := by
      rw [hG0]; exact (h₂d.differentiableAt (hU.mem_nhds ha)).hasDerivAt
    exact h2.comp 0 hder

/-- **Uniqueness of the Riemann map.** -/
theorem IsRiemannMap.eqOn (hU : IsOpen U) (ha : a ∈ U) {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsRiemannMap U a F₁) (h₂ : IsRiemannMap U a F₂) : EqOn F₁ F₂ U := by
  obtain ⟨hψd, hψm, hψ', hl⟩ := IsRiemannMap.comp_inv_aux hU ha h₁ h₂
  obtain ⟨hχd, hχm, hχ', -⟩ := IsRiemannMap.comp_inv_aux hU ha h₂ h₁
  obtain ⟨r₁, hr₁, hd₁⟩ := h₁.2.2.2.2
  obtain ⟨r₂, hr₂, hd₂⟩ := h₂.2.2.2.2
  have hψle := Complex.norm_deriv_le_one_of_mapsTo_ball hψd hψm one_pos
  have hχle := Complex.norm_deriv_le_one_of_mapsTo_ball hχd hχm one_pos
  rw [hψ'.deriv, hd₁, hd₂] at hψle
  rw [hχ'.deriv, hd₁, hd₂] at hχle
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hψle hχle
  have hr : r₁ = r₂ := by
    rw [mul_inv_le_iff₀ hr₁, one_mul] at hψle
    rw [mul_inv_le_iff₀ hr₂, one_mul] at hχle
    linarith
  subst hr
  have hψ1 : deriv (F₂ ∘ invFunOn F₁ U) 0 = 1 := by
    rw [hψ'.deriv, hd₁, hd₂, mul_inv_cancel₀ (by exact_mod_cast hr₁.ne')]
  have heq := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hψd hψm
    (mem_ball_self one_pos) (by rw [dslope_same, hψ1, norm_one, div_one])
  rw [dslope_same, hψ1] at heq
  intro z hz
  have hF₁z : F₁ z ∈ ball (0 : ℂ) 1 := by rw [← h₁.2.2.1]; exact ⟨z, hz, rfl⟩
  have := heq hF₁z
  simp only [comp_apply, hl hz, smul_eq_mul, mul_one, sub_zero] at this
  have h0 : F₂ (invFunOn F₁ U 0) = 0 := by
    have hG0 : invFunOn F₁ U 0 = a := by have := hl ha; rwa [h₁.2.2.2.1] at this
    rw [hG0]; exact h₂.2.2.2.1
  rw [h0, zero_add] at this
  exact this.symm

/-- **The Riemann mapping theorem, existence and uniqueness.** For a simply connected open set
`U ⊊ ℂ` and `a ∈ U`, there is a normalized Riemann map, unique on `U`. -/
theorem existsUnique_isRiemannMap (hU : IsOpen U) (hsc : IsSimplyConnected U) (hne : U ≠ univ)
    (ha : a ∈ U) : ∃ F, IsRiemannMap U a F ∧ ∀ F', IsRiemannMap U a F' → EqOn F' F U := by
  obtain ⟨F, hFd, hFi, hFim, hFa, hF', -⟩ := riemann_mapping hU hsc hne ha
  have hF : IsRiemannMap U a F := ⟨hFd, hFi, hFim, hFa, hF'⟩
  exact ⟨F, hF, fun F' hF'' => hF''.eqOn hU ha hF⟩

end MLC.Foundations.Riem
