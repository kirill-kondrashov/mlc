import Mlc.Research.QuasiInvariance

/-!
# Dilatations multiply: the composition of `C¹` conjugacies and the quasi-invariance of the width

The proof of Proposition 2.7 of Dudko–Lyubich (arXiv:2309.02107, §2.5) composes `n` hybrid
conjugacies, each of dilatation at most `Δ`, into one of dilatation at most `Δ^n`, restricts it to
a deeper level (which cannot increase the dilatation), and applies the quasi-invariance of the extremal
width: `W(h(Y ∖ X)) ≤ K W(Y ∖ X)` for a `K`-quasiconformal `h`. `Mlc/Research/QuasiInvariance.lean`
proves the last step for a `C¹` embedding `φ` with `‖Dφ‖² ≤ K |det Dφ|` (`QcEmbedding`). This module
proves the other two for the same class.

* **`qcEmbedding_mono`**: restricting a `C¹` embedding of dilatation at most `K` to a smaller open
  set does not increase the dilatation.
* **`qcEmbedding_comp`**: the composition of embeddings of dilatations at most `K` and `L` has
  dilatation at most `K L`: the operator norm is submultiplicative and the determinant is
  multiplicative, so `‖D(ψ ∘ φ)‖² ≤ ‖Dψ‖² ‖Dφ‖² ≤ K L |det Dψ| |det Dφ|`. (The dilatation of a
  `2 × 2` matrix is `‖A‖² / |det A|`.)
* **`qcEmbedding_compSeq`**: the composite of a sequence of embeddings `φ_k : Ω_k → Ω_{k+1}` of
  dilatations `K_k` has dilatation at most `∏_{k<n} K_k`.
* **`degeneration_le_prod`**: the quasi-invariance of the width under the composite. In the
  language of the survey, `W = 1 / mod` is the reciprocal of the extremal width of the `C¹` loops that
  separate the inner set from the complement of the outer one (`loopFamily`); the inequality is
  `W(φ(annulus)) ≤ (∏ K_k) W(annulus)`.

Not covered: quasiconformal maps that are not `C¹` (a quasiconformal homeomorphism is in general only
absolutely continuous on lines; Mathlib has no analytic definition of quasiconformality, no measurable
Riemann mapping theorem, and no Douady–Hubbard straightening), so the hybrid conjugacies of the
dynamical statement are not instances. What is proved is the arithmetic that the proof uses, in the
class where it is available.
-/

namespace MLC.Research.WTC

open MLC.Research MeasureTheory ENNReal Set

noncomputable section

/-- The determinant of a composite of real-linear maps of the plane is the product. -/
theorem clm_det_comp (A B : ℂ →L[ℝ] ℂ) : (A.comp B).det = A.det * B.det := by
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_comp]
  exact LinearMap.det_comp _ _

/-- **Restriction does not increase the dilatation**: a `C¹` embedding with dilatation at most `K`
on `Ω` has dilatation at most `K` on every open `Ω' ⊆ Ω`. -/
theorem qcEmbedding_mono {Ω Ω' : Set ℂ} {φ : ℂ → ℂ} {K : ℝ} (h : QcEmbedding Ω φ K)
    (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) : QcEmbedding Ω' φ K where
  isOpen := hΩ'
  contDiffOn := h.contDiffOn.mono hsub
  injOn := h.injOn.mono hsub
  det_ne z hz := h.det_ne z (hsub hz)
  dilatation z hz := h.dilatation z (hsub hz)

/-- The identity is an embedding of dilatation `1`. -/
theorem qcEmbedding_id {Ω : Set ℂ} (hΩ : IsOpen Ω) : QcEmbedding Ω id 1 where
  isOpen := hΩ
  contDiffOn := contDiffOn_id
  injOn := Function.injective_id.injOn
  det_ne z _ := by
    rw [fderiv_id]
    simp [ContinuousLinearMap.det]
  dilatation z _ := by
    rw [fderiv_id]
    simp [ContinuousLinearMap.det, ContinuousLinearMap.norm_id_le]

/-- **Dilatations multiply** under composition of `C¹` embeddings. -/
theorem qcEmbedding_comp {Ω Ω' : Set ℂ} {φ ψ : ℂ → ℂ} {K L : ℝ} (hφ : QcEmbedding Ω φ K)
    (hψ : QcEmbedding Ω' ψ L) (hmaps : MapsTo φ Ω Ω') : QcEmbedding Ω (ψ ∘ φ) (K * L) where
  isOpen := hφ.isOpen
  contDiffOn := hψ.contDiffOn.comp hφ.contDiffOn hmaps
  injOn := hψ.injOn.comp hφ.injOn hmaps
  det_ne z hz := by
    rw [fderiv_comp z (hψ.differentiableAt (hmaps hz)) (hφ.differentiableAt hz), clm_det_comp]
    exact mul_ne_zero (hψ.det_ne _ (hmaps hz)) (hφ.det_ne z hz)
  dilatation z hz := by
    rw [fderiv_comp z (hψ.differentiableAt (hmaps hz)) (hφ.differentiableAt hz), clm_det_comp]
    have h1 := hφ.dilatation z hz
    have h2 := hψ.dilatation (φ z) (hmaps hz)
    have hdφ : 0 < |(fderiv ℝ φ z).det| := abs_pos.2 (hφ.det_ne z hz)
    have hdψ : 0 < |(fderiv ℝ ψ (φ z)).det| := abs_pos.2 (hψ.det_ne _ (hmaps hz))
    have hK : 0 ≤ K := by
      by_contra hK
      push_neg at hK
      nlinarith [sq_nonneg ‖fderiv ℝ φ z‖, mul_pos_of_neg_of_neg hK (neg_neg_of_pos hdφ)]
    have hL : 0 ≤ L := by
      by_contra hL
      push_neg at hL
      nlinarith [sq_nonneg ‖fderiv ℝ ψ (φ z)‖, mul_pos_of_neg_of_neg hL (neg_neg_of_pos hdψ)]
    have h3 : ‖(fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)‖ ≤
        ‖fderiv ℝ ψ (φ z)‖ * ‖fderiv ℝ φ z‖ := ContinuousLinearMap.opNorm_comp_le _ _
    calc ‖(fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)‖ ^ 2
        ≤ (‖fderiv ℝ ψ (φ z)‖ * ‖fderiv ℝ φ z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = ‖fderiv ℝ ψ (φ z)‖ ^ 2 * ‖fderiv ℝ φ z‖ ^ 2 := by ring
      _ ≤ (L * |(fderiv ℝ ψ (φ z)).det|) * (K * |(fderiv ℝ φ z).det|) :=
          mul_le_mul h2 h1 (sq_nonneg _) (by positivity)
      _ = K * L * |(fderiv ℝ ψ (φ z)).det * (fderiv ℝ φ z).det| := by
          rw [abs_mul]
          ring

/-- The composite `φ_{n-1} ∘ ⋯ ∘ φ_0` of a sequence of maps. -/
def compSeq (φ : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => id
  | n + 1 => φ n ∘ compSeq φ n

theorem mapsTo_compSeq {Ω : ℕ → Set ℂ} {φ : ℕ → ℂ → ℂ} (hmaps : ∀ k, MapsTo (φ k) (Ω k) (Ω (k + 1)))
    (n : ℕ) : MapsTo (compSeq φ n) (Ω 0) (Ω n) := by
  induction n with
  | zero => exact mapsTo_id _
  | succ n ih => exact (hmaps n).comp ih

theorem measurable_compSeq {φ : ℕ → ℂ → ℂ} (hm : ∀ k, Measurable (φ k)) (n : ℕ) :
    Measurable (compSeq φ n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact (hm n).comp ih

/-- **The composite of `n` conjugacies of dilatation at most `K_k` has dilatation at most
`∏_{k<n} K_k`** (Proposition 2.7: `n` conjugacies of dilatation at most `Δ` compose to one of
dilatation at most `Δ^n`). -/
theorem qcEmbedding_compSeq {Ω : ℕ → Set ℂ} {φ : ℕ → ℂ → ℂ} {K : ℕ → ℝ}
    (h : ∀ k, QcEmbedding (Ω k) (φ k) (K k)) (hmaps : ∀ k, MapsTo (φ k) (Ω k) (Ω (k + 1)))
    (n : ℕ) : QcEmbedding (Ω 0) (compSeq φ n) (∏ k ∈ Finset.range n, K k) := by
  induction n with
  | zero =>
    simpa [compSeq] using qcEmbedding_id (h 0).isOpen
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact qcEmbedding_comp ih (h n) (mapsTo_compSeq hmaps n)

/-- The reverse inequality for `ENNReal`: `a ≤ c b` gives `b⁻¹ ≤ c a⁻¹` for `c ≠ 0, ⊤`. -/
theorem inv_le_mul_inv_of_le_mul {a b c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) (h : a ≤ c * b) :
    b⁻¹ ≤ c * a⁻¹ := by
  have h1 : (c * b)⁻¹ ≤ a⁻¹ := ENNReal.inv_le_inv.2 h
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)] at h1
  calc b⁻¹ = c * (c⁻¹ * b⁻¹) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
    _ ≤ c * a⁻¹ := by gcongr

/-- **The degeneration is quasi-invariant under a composite of conjugacies** (the width step of
Proposition 2.7). If the embeddings `φ_k : Ω_k → Ω_{k+1}` have dilatations `K_k > 0`, the
composite `Φ = φ_{n-1} ∘ ⋯ ∘ φ_0` carries `A ⊆ Ω_0` into `A'`, `K'` lies in `Φ(K)` and `Φ(O)`
lies in `O'`, where `O` has compact closure in `Ω_0`, then the degeneration (the reciprocal of the
extremal width of the loops that separate `K'` from the complement of `O'` in `A'`) is at most
`∏ K_k` times the degeneration of the family `(A, K, O)`. -/
theorem degeneration_le_prod {Ω : ℕ → Set ℂ} {φ : ℕ → ℂ → ℂ} {K : ℕ → ℝ}
    (h : ∀ k, QcEmbedding (Ω k) (φ k) (K k)) (hK : ∀ k, 0 < K k)
    (hmaps : ∀ k, MapsTo (φ k) (Ω k) (Ω (k + 1))) (hm : ∀ k, Measurable (φ k)) (n : ℕ)
    {A K₀ O A' K' O' : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOΩ : closure O ⊆ Ω 0) (hAΩ : A ⊆ Ω 0) (hKO : K₀ ⊆ O ∨ A ⊆ O)
    (hA' : compSeq φ n '' A ⊆ A') (hK' : K' ⊆ compSeq φ n '' K₀)
    (hO' : compSeq φ n '' O ⊆ O') :
    (extWidth volume (loopFamily A' K' O'))⁻¹ ≤
      ENNReal.ofReal (∏ k ∈ Finset.range n, K k) * (extWidth volume (loopFamily A K₀ O))⁻¹ := by
  have hP : 0 < ∏ k ∈ Finset.range n, K k := Finset.prod_pos fun k _ => hK k
  have hqc := qcEmbedding_compSeq h hmaps n
  have key := extWidth_loopFamily_le_map hqc hP (measurable_compSeq hm n) hO hOc hOΩ hAΩ hKO hA'
    hK' hO'
  exact inv_le_mul_inv_of_le_mul (ENNReal.ofReal_pos.2 hP).ne' ENNReal.ofReal_ne_top key

end

end MLC.Research.WTC
