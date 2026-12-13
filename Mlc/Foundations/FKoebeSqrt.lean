import Mlc.Foundations.FKoebeArea
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The odd square-root transform of a function of class `S`

For `f ∈ S` (Pommerenke, *Univalent functions*, §1.1; Duren, §2.1):

* **Theorem `exists_log_of_ne_zero`**: a nonvanishing holomorphic function `G` on the unit disc
  has a holomorphic logarithm `P` (`exp ∘ P = G`), with `P' = G'/G`; the primitive is Mathlib's
  Morera theorem for discs (`DifferentiableOn.isExactOn_ball`).
* **Theorem `exists_sqrt_transform`**: there is a holomorphic `q` on the disc with `q(0) = 1`,
  `q ≠ 0`, `q` even, and `q(z)² = f(z²)/z²` (the function `dslope f 0` at `z²`).
* **Theorem `injOn_sqrtTransform`**: the odd function `s(z) = z q(z) = √(f(z²))` is univalent on
  the disc.
* **Theorem `injOn_extMap_sqrtTransform`**: `g(ζ) = 1/s(1/ζ)` is univalent on `|ζ| > 1` and has the
  form `ζ + φ(1/ζ)` with `φ = dslope (1/q) 0` holomorphic on the disc
  (`extMap_sqrtTransform_eq`), so the area theorem applies to it.
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology

/-- **Holomorphic logarithm on the disc.** -/
theorem exists_log_of_ne_zero {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hG0 : ∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0) :
    ∃ P : ℂ → ℂ, P 0 = Complex.log (G 0) ∧ (∀ z ∈ ball (0 : ℂ) 1, exp (P z) = G z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt P (deriv G z / G z) z := by
  have hh : DifferentiableOn ℂ (fun z => deriv G z / G z) (ball 0 1) :=
    (hG.deriv isOpen_ball).div hG hG0
  obtain ⟨P₀, hP₀⟩ := hh.isExactOn_ball
  set P : ℂ → ℂ := fun z => P₀ z - P₀ 0 + Complex.log (G 0) with hP
  have hPd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt P (deriv G z / G z) z := fun z hz =>
    ((hP₀ z hz).sub_const _).add_const _
  have hGd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt G (deriv G z) z := fun z hz =>
    (hG.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  set E : ℂ → ℂ := fun z => exp (P z) / G z with hE
  have hEd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt E 0 z := by
    intro z hz
    have h := ((hPd z hz).cexp).div (hGd z hz) (hG0 z hz)
    convert h using 1
    have := hG0 z hz
    field_simp
    ring
  have hconst : ∀ z ∈ ball (0 : ℂ) 1, E z = E 0 := fun z hz =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 1).isPreconnected
      (fun w hw => (hEd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hEd w hw).deriv) hz (mem_ball_self one_pos)
  have hE0 : E 0 = 1 := by
    simp only [E, P, sub_self, zero_add]
    rw [exp_log (hG0 0 (mem_ball_self one_pos)), div_self (hG0 0 (mem_ball_self one_pos))]
  refine ⟨P, by simp [P], fun z hz => ?_, hPd⟩
  have := hconst z hz
  rw [hE0] at this
  simp only [E] at this
  exact (div_eq_one_iff_eq (hG0 z hz)).1 this

variable {f : ℂ → ℂ}

lemma ball_mem_nhds_zero : ball (0 : ℂ) 1 ∈ 𝓝 0 := isOpen_ball.mem_nhds (mem_ball_self one_pos)

lemma sq_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : z ^ 2 ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_pow]
  nlinarith [norm_nonneg z]

lemma neg_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : -z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rwa [norm_neg]

/-- `f(w)/w` (extended by `1` at `0`) is holomorphic and nonvanishing on the disc. -/
lemma IsSchlicht.dslope_props (hf : IsSchlicht f) :
    DifferentiableOn ℂ (dslope f 0) (ball 0 1) ∧ dslope f 0 0 = 1 ∧
      ∀ w ∈ ball (0 : ℂ) 1, dslope f 0 w ≠ 0 := by
  refine ⟨(Complex.differentiableOn_dslope ball_mem_nhds_zero).2 hf.differentiableOn,
    by rw [dslope_same, hf.deriv_zero], fun w hw => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [dslope_same, hf.deriv_zero]
    exact one_ne_zero
  · rw [dslope_of_ne _ hw0, slope_def_field, hf.map_zero, sub_zero, sub_zero]
    exact div_ne_zero (hf.ne_zero hw hw0) hw0

/-- **The square-root transform.** -/
theorem exists_sqrt_transform (hf : IsSchlicht f) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 1) ∧ q 0 = 1 ∧ (∀ z, q z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, q z ^ 2 = dslope f 0 (z ^ 2)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, q (-z) = q z) := by
  obtain ⟨hFd, hF0, hFne⟩ := hf.dslope_props
  set G : ℂ → ℂ := fun z => dslope f 0 (z ^ 2) with hG
  have hGd : DifferentiableOn ℂ G (ball 0 1) :=
    hFd.comp (differentiableOn_pow 2) fun z hz => sq_mem_ball hz
  have hGne : ∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0 := fun z hz => hFne _ (sq_mem_ball hz)
  have hG00 : G 0 = 1 := by simpa [G] using hF0
  obtain ⟨P, hP0, hPexp, hPd⟩ := exists_log_of_ne_zero hGd hGne
  rw [hG00, Complex.log_one] at hP0
  -- `G` is even, so `G'(-z) = -G'(z)`
  have hGeven : (fun z => G (-z)) = G := by
    ext z
    simp [G]
  have hGd' : ∀ z, deriv G (-z) = -deriv G z := by
    intro z
    have h := deriv_comp_neg G z
    rw [hGeven] at h
    rw [h, neg_neg]
  -- `P` is even
  have hPeven : ∀ z ∈ ball (0 : ℂ) 1, P (-z) = P z := by
    set Q : ℂ → ℂ := fun z => P (-z) - P z with hQ
    have hQd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt Q 0 z := by
      intro z hz
      have h1 := (hPd (-z) (neg_mem_ball hz)).comp z (hasDerivAt_neg z)
      have h2 := h1.sub (hPd z hz)
      have h3 : HasDerivAt Q (deriv G (-z) / G (-z) * -1 - deriv G z / G z) z := h2
      convert h3 using 1
      simp only [hGd', show G (-z) = G z by simpa using congrFun hGeven z]
      ring
    intro z hz
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun w hw => (hQd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hQd w hw).deriv) hz (mem_ball_self one_pos)
    simp only [Q, neg_zero, sub_self] at this
    exact sub_eq_zero.1 this
  refine ⟨fun z => exp (P z / 2), ?_, ?_, fun z => exp_ne_zero _, ?_, ?_⟩
  · intro z hz
    exact (((hPd z hz).div_const 2).cexp).differentiableAt.differentiableWithinAt
  · simp [hP0]
  · intro z hz
    rw [← exp_nat_mul]
    have := hPexp z hz
    simp only [G] at this
    rw [← this]
    congr 1
    push_cast
    ring
  · intro z hz
    simp only [hPeven z hz]

/-- **The odd square-root transform `√(f(z²)) = z q(z)` is univalent.** -/
theorem injOn_sqrtTransform (hf : IsSchlicht f) {q : ℂ → ℂ} (hq0 : ∀ z, q z ≠ 0)
    (hsq : ∀ z ∈ ball (0 : ℂ) 1, q z ^ 2 = dslope f 0 (z ^ 2))
    (hev : ∀ z ∈ ball (0 : ℂ) 1, q (-z) = q z) :
    InjOn (fun z => z * q z) (ball 0 1) := by
  intro z₁ h₁ z₂ h₂ h
  simp only at h
  have hsq' : ∀ z ∈ ball (0 : ℂ) 1, (z * q z) ^ 2 = f (z ^ 2) := by
    intro z hz
    rw [mul_pow, hsq z hz]
    have := sub_smul_dslope f 0 (z ^ 2)
    rw [sub_zero, hf.map_zero, sub_zero, smul_eq_mul] at this
    exact this
  have hf2 : f (z₁ ^ 2) = f (z₂ ^ 2) := by rw [← hsq' z₁ h₁, ← hsq' z₂ h₂, h]
  have hz2 : z₁ ^ 2 = z₂ ^ 2 := hf.injOn (sq_mem_ball h₁) (sq_mem_ball h₂) hf2
  have hprod : (z₁ - z₂) * (z₁ + z₂) = 0 := by linear_combination hz2
  rcases mul_eq_zero.1 hprod with h' | h'
  · exact sub_eq_zero.1 h'
  · have hz : z₂ = -z₁ := by linear_combination h'
    rw [hz, hev z₁ h₁] at h
    have : z₁ * q z₁ = 0 := by linear_combination h / 2
    rcases mul_eq_zero.1 this with h0 | h0
    · rw [hz, h0, neg_zero]
    · exact absurd h0 (hq0 z₁)

/-- The exterior map of the square-root transform: `1/s(1/ζ) = ζ + φ(1/ζ)` with
`φ = dslope (1/q) 0`. -/
lemma extMap_sqrtTransform_eq {q : ℂ → ℂ} (hq00 : q 0 = 1) {ζ : ℂ} (hζ : ζ ≠ 0) :
    extMap (dslope (fun z => (q z)⁻¹) 0) ζ = (ζ⁻¹ * q ζ⁻¹)⁻¹ := by
  rw [extMap, dslope_of_ne _ (inv_ne_zero hζ), slope_def_field, hq00, inv_one, sub_zero]
  field_simp
  ring

/-- **The exterior map `1/s(1/ζ)` is univalent on `|ζ| > 1`.** -/
theorem injOn_extMap_sqrtTransform (hf : IsSchlicht f) {q : ℂ → ℂ} (hq00 : q 0 = 1)
    (hq0 : ∀ z, q z ≠ 0) (hsq : ∀ z ∈ ball (0 : ℂ) 1, q z ^ 2 = dslope f 0 (z ^ 2))
    (hev : ∀ z ∈ ball (0 : ℂ) 1, q (-z) = q z) :
    InjOn (extMap (dslope (fun z => (q z)⁻¹) 0)) {ζ | 1 < ‖ζ‖} := by
  intro x hx y hy h
  have hx0 := ne_zero_of_one_lt_norm hx
  have hy0 := ne_zero_of_one_lt_norm hy
  rw [extMap_sqrtTransform_eq hq00 hx0, extMap_sqrtTransform_eq hq00 hy0, inv_inj] at h
  have := injOn_sqrtTransform hf hq0 hsq hev (inv_mem_ball_of_one_lt hx)
    (inv_mem_ball_of_one_lt hy) h
  exact inv_injective this

end MLC.Foundations.Koebe
