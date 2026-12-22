import Mlc.Research.Wave.WT1Inv
import Mlc.Research.Wave.WT1OpenLC
/-!
# The smooth phase–parameter chart (cluster T: node T.2.2.1, smooth case)

The phase–parameter relation of Douady–Hubbard, Branner–Hubbard, Yoccoz and Lyubich compares a
dynamical annulus with a parameter annulus through the *position of the critical value relative to a
holomorphic motion*. If `h_t(z) = F t z` is a motion of a dynamical domain over a parameter domain
(holomorphic in `t`, quasiconformal in `z`) and `v` is the critical value, the chart is
`t ↦ ξ t`, the solution of `F t (ξ t) = v t`; its quasiconformality and the transversality of the
critical value to the leaves of the motion give `mod (parameter annulus) ≥ mod (dynamical annulus)
/ K` (Lyubich, Astérisque 261, Corollary 2.1 and Lemma 3.1). This module proves that statement in
the `C¹` category, where the chain rule replaces the λ-lemma.

* **Lemma `dilatation_of_comp_mul`** (planar linear algebra): if `A ∘ D` is the multiplication by
  `w` and `‖A‖² ≤ K |det A|`, then `‖D‖² ≤ K |det D|`, and `det D ≠ 0` when `w ≠ 0`. A composition
  with a similarity does not change the dilatation.
* **Theorem `chart_fderiv`** (the chain rule): if `F t z` is holomorphic in `t`, jointly
  differentiable, `v` is holomorphic and `F s (ξ s) = v s` near `t₀`, then
  `D_z F (D ξ z) = (v'(t₀) − ∂_t F) z`. The derivative of the chart is the inverse of the derivative
  of the motion composed with a similarity: *the dilatation of the chart is the dilatation of the
  motion*, and the chart is a local diffeomorphism exactly where the critical value is transverse to
  the leaf, `v' ≠ ∂_t F`.
* **Theorem `qcEmbedding_chart`**: under these hypotheses on an open set `Λ`, an injective `C¹`
  solution `ξ` is a `QcEmbedding Λ ξ K`, where `K` bounds the dilatation of the motion at `ξ t`.
  Injectivity of the chart is the single-intersection property of the critical value graph with
  every leaf, which the literature derives from the winding number `1` (Argument Principle); here it
  is a hypothesis.
* **Theorems `extWidth_loops_map_le`, `divergentModuli_of_map`**: for such a chart `ξ` from a
  parameter nest `D` into the dynamical plane, the modulus of an annulus of the image nest is at most
  `K` times that of the parameter annulus (the converse of `ConnectedNest.extWidth_loops_le_map`),
  so **if the dynamical image nest has divergent moduli, so has the parameter nest**; with
  `openLCAt_of_divergent` this gives open local connectivity of `S` at the centre
  (`openLCAt_of_chart`). This is the direction that Lemma T needs, which the one-sided result of
  `QuasiInvariance.lean` does not give for a chart that runs from the parameter plane.

Not proved: that the motions of Yoccoz puzzle pieces are `C¹` (they are quasiconformal, and the
`C¹` case is the local, asymptotically conformal regime), the existence of the motion, and the
injectivity of the chart.
-/

namespace MLC.Research.WT1

open Complex Set MeasureTheory Metric Topology Filter

noncomputable section

/-! ### The dilatation of a map composed with a similarity -/

lemma mulCLM_apply' (w z : ℂ) : mulCLM w z = z * w := by
  simp [mulCLM]

/-- **A composition with a multiplication does not change the dilatation.** If `A ∘ D` is the
multiplication by `w` and `‖A‖² ≤ K |det A|` with `det A ≠ 0`, then `‖D‖² ≤ K |det D|`; and `D` is
invertible when `w ≠ 0`. -/
lemma dilatation_of_comp_mul (A D : ℂ →L[ℝ] ℂ) (w : ℂ) (hAD : ∀ z, A (D z) = w * z) {K : ℝ}
    (hdet : A.det ≠ 0) (hK : ‖A‖ ^ 2 ≤ K * |A.det|) :
    ‖D‖ ^ 2 ≤ K * |D.det| ∧ (w ≠ 0 → D.det ≠ 0) := by
  let e : ℂ ≃L[ℝ] ℂ := ((A : ℂ →ₗ[ℝ] ℂ).equivOfDetNeZero hdet).toContinuousLinearEquiv
  let B : ℂ →L[ℝ] ℂ := (e.symm : ℂ →L[ℝ] ℂ)
  have hAB : ∀ v, A (B v) = v := fun v => e.apply_symm_apply v
  have hBA : ∀ v, B (A v) = v := fun v => e.symm_apply_apply v
  have hD : D = B.comp (mulCLM w) := by
    ext z
    have h1 : D z = B (A (D z)) := (hBA (D z)).symm
    rw [h1, hAD z]
    simp [mulCLM_apply', mul_comm]
  have hdetD : D.det = B.det * ‖w‖ ^ 2 := by
    rw [hD, ContinuousLinearMap.det,
      show ((B.comp (mulCLM w) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
        = (B : ℂ →ₗ[ℝ] ℂ) ∘ₗ (mulCLM w : ℂ →ₗ[ℝ] ℂ) from rfl, LinearMap.det_comp,
      ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, det_mulCLM]
  have hnorm : ‖D‖ ≤ ‖B‖ * ‖w‖ := by
    calc ‖D‖ = ‖B.comp (mulCLM w)‖ := by rw [← hD]
      _ ≤ ‖B‖ * ‖mulCLM w‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖B‖ * ‖w‖ := by rw [norm_mulCLM]
  have hBdet : B.det ≠ 0 := fun hb => by
    have := det_mul_det_eq_one A B hAB
    rw [hb, mul_zero] at this
    exact zero_ne_one this
  refine ⟨?_, fun hw => ?_⟩
  · have hB2 : ‖B‖ ^ 2 ≤ K * |B.det| := dilatation_inv A B hAB hK
    calc ‖D‖ ^ 2 ≤ (‖B‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = ‖B‖ ^ 2 * ‖w‖ ^ 2 := by ring
      _ ≤ K * |B.det| * ‖w‖ ^ 2 := by gcongr
      _ = K * |D.det| := by
        rw [hdetD, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
        ring
  · rw [hdetD]
    exact mul_ne_zero hBdet (pow_ne_zero 2 (norm_ne_zero_iff.2 hw))

/-! ### The chain rule for the position of the critical value -/

/-- **The derivative of the chart.** Let `F t z` be jointly differentiable, holomorphic in `t`, `v`
holomorphic, `ξ` differentiable and `F s (ξ s) = v s` near `t₀`. Then
`D_z F (t₀, ξ t₀) (D ξ (t₀) z) = (v'(t₀) − ∂_t F(t₀, ξ t₀)) z`. -/
theorem chart_fderiv {F : ℂ → ℂ → ℂ} {v ξ : ℂ → ℂ} {t₀ : ℂ}
    (hF : DifferentiableAt ℝ (fun p : ℂ × ℂ => F p.1 p.2) (t₀, ξ t₀))
    (hhol : DifferentiableAt ℂ (fun s => F s (ξ t₀)) t₀) (hv : DifferentiableAt ℂ v t₀)
    (hξ : DifferentiableAt ℝ ξ t₀) (heq : ∀ᶠ s in 𝓝 t₀, F s (ξ s) = v s) (z : ℂ) :
    fderiv ℝ (F t₀) (ξ t₀) (fderiv ℝ ξ t₀ z) =
      (deriv v t₀ - deriv (fun s => F s (ξ t₀)) t₀) * z := by
  set Fp : ℂ × ℂ → ℂ := fun p => F p.1 p.2 with hFp
  set DF := fderiv ℝ Fp (t₀, ξ t₀) with hDF
  have hFd : HasFDerivAt Fp DF (t₀, ξ t₀) := hF.hasFDerivAt
  -- the derivative in the dynamical variable
  have hz : HasFDerivAt (F t₀) (DF.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) (ξ t₀) :=
    hFd.comp (ξ t₀) (hasFDerivAt_prodMk_right (𝕜 := ℝ) t₀ (ξ t₀))
  -- the derivative in the parameter
  have hs : HasFDerivAt (fun s => F s (ξ t₀)) (DF.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) t₀ :=
    HasFDerivAt.comp t₀ (g := Fp) (f := fun e : ℂ => (e, ξ t₀)) hFd
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t₀ (ξ t₀))
  have hs' : HasFDerivAt (fun s => F s (ξ t₀))
      (mulCLM (deriv (fun s => F s (ξ t₀)) t₀)) t₀ :=
    hhol.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hsu : DF.comp (ContinuousLinearMap.inl ℝ ℂ ℂ) =
      mulCLM (deriv (fun s => F s (ξ t₀)) t₀) := hs.unique hs'
  -- the derivative of the composite along the chart
  have hp : HasFDerivAt (fun s => (s, ξ s))
      ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ ξ t₀)) t₀ :=
    (hasFDerivAt_id t₀).prodMk hξ.hasFDerivAt
  have hg : HasFDerivAt (fun s => F s (ξ s))
      (DF.comp ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ ξ t₀))) t₀ :=
    HasFDerivAt.comp t₀ (g := Fp) (f := fun s => (s, ξ s)) hFd hp
  have hv' : HasFDerivAt v (mulCLM (deriv v t₀)) t₀ :=
    hv.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hg' : HasFDerivAt v (DF.comp ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ ξ t₀))) t₀ :=
    hg.congr_of_eventuallyEq (heq.mono fun s h => h.symm)
  have hgu := hg'.unique hv'
  have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L z) hgu
  have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L z) hsu
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply, mulCLM_apply'] at h1 h2
  have h3 : DF (z, fderiv ℝ ξ t₀ z) = DF (z, 0) + DF (0, fderiv ℝ ξ t₀ z) := by
    rw [← map_add]
    simp
  rw [hz.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [h1, h2] at h3
  linear_combination -h3

/-- **A smooth critical-value chart is a `C¹` embedding with the dilatation of the motion.** `Λ` is
open, `F t z` is holomorphic in `t` and jointly differentiable at `(t, ξ t)`, `v` is holomorphic and
`ξ` is an injective `C¹` solution of `F t (ξ t) = v t`. If the critical value is transverse to the
leaf at every point (`v' ≠ ∂_t F`) and the time-`t` map has dilatation at most `K` at `ξ t`, then
`ξ` is a `QcEmbedding Λ ξ K`. -/
theorem qcEmbedding_chart {Λ : Set ℂ} (hΛ : IsOpen Λ) {F : ℂ → ℂ → ℂ} {v ξ : ℂ → ℂ} {K : ℝ}
    (hξ : ContDiffOn ℝ 1 ξ Λ) (hinj : InjOn ξ Λ) (hv : DifferentiableOn ℂ v Λ)
    (hhol : ∀ z, DifferentiableOn ℂ (fun s => F s z) Λ)
    (hF : ∀ t ∈ Λ, DifferentiableAt ℝ (fun p : ℂ × ℂ => F p.1 p.2) (t, ξ t))
    (hroot : ∀ t ∈ Λ, F t (ξ t) = v t)
    (htrans : ∀ t ∈ Λ, deriv v t ≠ deriv (fun s => F s (ξ t)) t)
    (hmotion : ∀ t ∈ Λ, (fderiv ℝ (F t) (ξ t)).det ≠ 0 ∧
      ‖fderiv ℝ (F t) (ξ t)‖ ^ 2 ≤ K * |(fderiv ℝ (F t) (ξ t)).det|) :
    QcEmbedding Λ ξ K := by
  have hkey : ∀ t ∈ Λ, ‖fderiv ℝ ξ t‖ ^ 2 ≤ K * |(fderiv ℝ ξ t).det| ∧
      (fderiv ℝ ξ t).det ≠ 0 := by
    intro t ht
    have hnhds : Λ ∈ 𝓝 t := hΛ.mem_nhds ht
    have hAD := chart_fderiv (hF t ht) ((hhol (ξ t)).differentiableAt hnhds)
      (hv.differentiableAt hnhds) ((hξ.differentiableOn one_ne_zero).differentiableAt hnhds)
      (Filter.eventually_of_mem hnhds hroot)
    have hw : deriv v t - deriv (fun s => F s (ξ t)) t ≠ 0 := sub_ne_zero.2 (htrans t ht)
    obtain ⟨hdet, hK⟩ := hmotion t ht
    obtain ⟨h1, h2⟩ := dilatation_of_comp_mul _ _ _ hAD hdet hK
    exact ⟨h1, h2 hw⟩
  exact ⟨hΛ, hξ, hinj, fun t ht => (hkey t ht).2, fun t ht => (hkey t ht).1⟩

/-! ### Divergent moduli through the chart -/

section Nest

variable {S S' : Set ℂ} {c : ℂ} (D : ConnectedNest S c) {Ω : Set ℂ} {φ : ℂ → ℂ} {K : ℝ}

/-- **The modulus of an annulus of the image nest is at most `K` times that of the annulus.** The
converse of `ConnectedNest.extWidth_loops_le_map` (`QuasiInvariance.lean`): applied to a chart `φ`
that runs from the parameter nest `D` into the dynamical plane, it bounds the dynamical modulus by
`K` times the parameter modulus, that is, the parameter modulus from below. -/
theorem extWidth_loops_map_le (h : QcEmbedding Ω φ K) (hK : 0 < K) (hΩ : closure (D.piece 0) ⊆ Ω)
    (hS : φ '' D.piece 0 ∩ S' = φ '' (D.piece 0 ∩ S)) (j : ℕ) :
    extWidth volume ((D.map h hΩ hS).loops j) ≤
      ENNReal.ofReal K * extWidth volume (D.loops j) := by
  obtain ⟨ψ, hψm, hψ, hl, -⟩ := qcEmbedding_exists_inv h
  have hPj : D.piece j ⊆ Ω := D.piece_subset hΩ j
  obtain ⟨hcl, hcpt⟩ := closure_image_subset h (D.compact_closure j) (D.closure_piece_subset hΩ j)
  have hcl1' : φ '' closure (D.piece (j + 1)) ⊆ closure (φ '' D.piece (j + 1)) :=
    (h.contDiffOn.continuousOn.mono (D.closure_piece_subset hΩ (j + 1))).image_closure
  refine extWidth_loopFamily_le_map hψ hK hψm (h.isOpen_image (D.open_piece j) hPj) hcpt
    (hcl.trans (image_mono (D.closure_piece_subset hΩ j))) ?_ (Or.inr sdiff_subset) ?_ ?_ ?_
  · exact fun y hy => image_mono hPj hy.1
  · rintro _ ⟨_, ⟨⟨x, hx, rfl⟩, hy2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hl x (hPj hx)]
      exact hx
    · rw [hl x (hPj hx)]
      intro hxcl
      exact hy2 (hcl1' ⟨x, hxcl, rfl⟩)
  · intro x hx
    exact ⟨φ x, hcl1' ⟨x, hx, rfl⟩, hl x (D.closure_piece_subset hΩ (j + 1) hx)⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hl x (hPj hx)]
    exact hx

/-- **Divergent moduli of the image nest give divergent moduli of the nest.** If the annuli of the
dynamical image `ξ(Pⱼ)` of a parameter nest under a `C¹` chart of dilatation `K` have moduli with an
infinite sum, so have the annuli of the parameter nest. -/
theorem divergentModuli_of_map (h : QcEmbedding Ω φ K) (hK : 0 < K) (hΩ : closure (D.piece 0) ⊆ Ω)
    (hS : φ '' D.piece 0 ∩ S' = φ '' (D.piece 0 ∩ S))
    (hD : (D.map h hΩ hS).DivergentModuli) : D.DivergentModuli := by
  intro C hC
  obtain ⟨n, hn⟩ := hD (ENNReal.ofReal K * C) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)
  refine ⟨n, ?_⟩
  have hsum : ∑ j ∈ Finset.range n, extWidth volume ((D.map h hΩ hS).loops j) ≤
      ENNReal.ofReal K * ∑ j ∈ Finset.range n, extWidth volume (D.loops j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => extWidth_loops_map_le D h hK hΩ hS j
  exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top).1
    (hn.trans_le hsum)

/-- **Open local connectivity through a smooth chart.** If a nest around `c ∈ S` is mapped by a `C¹`
chart of dilatation `K` onto a dynamical nest whose annuli have moduli with an infinite sum (for
instance moduli at least `w > 0`, the dynamical form of an a priori bound), then `S` is openly
locally connected at `c`. -/
theorem openLCAt_of_chart (hc : c ∈ S) (h : QcEmbedding Ω φ K) (hK : 0 < K)
    (hΩ : closure (D.piece 0) ⊆ Ω) (hS : φ '' D.piece 0 ∩ S' = φ '' (D.piece 0 ∩ S))
    (hD : (D.map h hΩ hS).DivergentModuli) : OpenLCAt S c :=
  openLCAt_of_divergent D hc (divergentModuli_of_map D h hK hΩ hS hD)

/-- The form with a uniform lower bound `w ≠ 0` for the dynamical moduli. -/
theorem openLCAt_of_chart_uniform (hc : c ∈ S) (h : QcEmbedding Ω φ K) (hK : 0 < K)
    (hΩ : closure (D.piece 0) ⊆ Ω) (hS : φ '' D.piece 0 ∩ S' = φ '' (D.piece 0 ∩ S))
    {w : ENNReal} (hw : w ≠ 0) (hmod : ∀ j, w ≤ extWidth volume ((D.map h hΩ hS).loops j)) :
    OpenLCAt S c :=
  openLCAt_of_chart D hc h hK hΩ hS ((D.map h hΩ hS).divergentModuli_of_uniform hw hmod)

end Nest

end

end MLC.Research.WT1
