import Mlc.Research.Collar
import Mlc.Research.RoundAnnulus

/-!
# Two-sided quasi-invariance of the loop width and the exact modulus of conformal round annuli
(cluster T: node T.2.2.2.1)

`Mlc/Research/QuasiInvariance.lean` proves the *one-sided* quasi-monotonicity of the extremal width
of loops under a `C¹` embedding `φ` with dilatation at most `K`: the width of a family is at most `K`
times the width of a family that contains the images of its curves. The phase–parameter relation
needs the width of a *parameter* annulus to be bounded **below** by that of the *dynamical* annulus,
while a chart is naturally given in the other direction (from the parameter piece to the dynamical
plane). This module closes that gap for `C¹` charts.

* **Theorem `qcEmbedding_exists_inv`**: the inverse of a `C¹` embedding of dilatation `K` on an
  open set is a `C¹` embedding of dilatation `K` on the image (and is measurable). The proof is the
  inverse function theorem of Mathlib (`OpenPartialHomeomorph`), and the dilatation of the inverse
  is the planar inequality `‖A⁻¹‖ |det A| ≤ ‖A‖` (`norm_mul_abs_det_le`): for a real-linear map
  `A` of the plane, `|det A| |u|² = |cross (A u) (A (i u))| ≤ ‖A‖ |A u| |u|`.
* **Theorem `extWidth_loopFamily_image_le`** and **`extWidth_loopFamily_quasi_invariant`**: for a
  `C¹` embedding `φ` of dilatation `K`, the loop width of the annular region
  `(φ '' A, φ '' K₀, φ '' O)` is at most `K` times that of `(A, K₀, O)`, and conversely
  (`QuasiInvariance.lean`), so the two widths are comparable up to the factor `K` in both
  directions.
* **Theorem `extWidth_loopFamily_conformal_round`** (the exact case): if `φ` is holomorphic and
  injective with nonvanishing derivative on a ball around the closed disk `B̄(a, R)`, then the
  `C¹` loops in the annulus `φ(B(a,R) ∖ B̄(a,r))` that separate `φ(B̄(a,r))` from the complement of
  `φ(B(a,R))` have extremal width *exactly* `log (R/r) / 2π`, the classical modulus of the round
  annulus. This is the equality of the loop width with the modulus for the annuli between a conformal
  image of a round disk and a smaller concentric one; the annulus between two arbitrary Jordan
  domains needs the uniformization of doubly connected domains, which Mathlib lacks.

Not proved: quasi-invariance under quasiconformal charts that are not `C¹` (a quasiconformal map is
only absolutely continuous on lines), and the identification of the loop width with the classical
modulus of a general doubly connected domain.
-/

namespace MLC.Research.WT1

open Complex Set MeasureTheory Metric Topology

noncomputable section

/-! ### Planar linear algebra: the inverse of a real-linear map of `ℂ` -/

/-- The determinant of a real-linear map of the plane in the basis `1, i`. -/
lemma det_eq_cross (A : ℂ →L[ℝ] ℂ) : A.det = (A 1).re * (A I).im - (A 1).im * (A I).re := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

/-- The cross product of two complex numbers, read as vectors of the plane. -/
def cross (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

lemma cross_apply (A : ℂ →L[ℝ] ℂ) (u : ℂ) : cross (A u) (A (I * u)) = ‖u‖ ^ 2 * A.det := by
  have hu : u = (u.re : ℝ) • (1 : ℂ) + (u.im : ℝ) • I := by
    apply Complex.ext <;> simp
  have hiu : I * u = (-u.im : ℝ) • (1 : ℂ) + (u.re : ℝ) • I := by
    apply Complex.ext <;> simp
  rw [det_eq_cross, hiu]
  conv_lhs => rw [hu]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [map_add, map_smul, cross, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

lemma abs_cross_le (x y : ℂ) : |cross x y| ≤ ‖x‖ * ‖y‖ := by
  have h : cross x y = ((starRingEnd ℂ) x * y).im := by
    simp [cross]
    ring
  rw [h]
  calc |((starRingEnd ℂ) x * y).im| ≤ ‖(starRingEnd ℂ) x * y‖ := Complex.abs_im_le_norm _
    _ = ‖x‖ * ‖y‖ := by rw [norm_mul, Complex.norm_conj]

/-- A right inverse of a real-linear map of the plane is bounded by `‖A‖ / |det A|`: for `u = B w`,
`|det A| |u|² = |cross (A u) (A (i u))| ≤ ‖A u‖ ‖A‖ |u|`. -/
lemma abs_det_mul_norm_le (A B : ℂ →L[ℝ] ℂ) (hAB : ∀ w, A (B w) = w) (w : ℂ) :
    |A.det| * ‖B w‖ ≤ ‖A‖ * ‖w‖ := by
  set u := B w with hu
  have hAu : A u = w := hAB w
  by_cases h0 : u = 0
  · rw [h0, norm_zero, mul_zero]
    positivity
  have hpos : 0 < ‖u‖ := norm_pos_iff.2 h0
  have h1 : |A.det| * ‖u‖ ^ 2 ≤ ‖w‖ * (‖A‖ * ‖u‖) := by
    calc |A.det| * ‖u‖ ^ 2 = |cross (A u) (A (Complex.I * u))| := by
          rw [cross_apply, abs_mul, abs_of_nonneg (sq_nonneg ‖u‖), mul_comm]
      _ ≤ ‖A u‖ * ‖A (Complex.I * u)‖ := abs_cross_le _ _
      _ ≤ ‖w‖ * (‖A‖ * ‖Complex.I * u‖) := by
          rw [hAu]
          gcongr
          exact A.le_opNorm _
      _ = ‖w‖ * (‖A‖ * ‖u‖) := by simp
  have h2 : |A.det| * ‖u‖ * ‖u‖ ≤ (‖A‖ * ‖w‖) * ‖u‖ := by nlinarith
  exact le_of_mul_le_mul_right h2 hpos

/-- The determinants of a map and of its right inverse multiply to `1`. -/
lemma det_mul_det_eq_one (A B : ℂ →L[ℝ] ℂ) (hAB : ∀ w, A (B w) = w) : A.det * B.det = 1 := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
  have : ((A : ℂ →ₗ[ℝ] ℂ) ∘ₗ (B : ℂ →ₗ[ℝ] ℂ)) = LinearMap.id := by
    ext w
    exact hAB w
  rw [this, LinearMap.det_id]

/-- **The inverse of a planar linear map has norm at most `‖A‖ / |det A|`.** -/
lemma norm_mul_abs_det_le (A B : ℂ →L[ℝ] ℂ) (hAB : ∀ w, A (B w) = w) :
    ‖B‖ * |A.det| ≤ ‖A‖ := by
  have hd : A.det ≠ 0 := fun hd => by
    have := det_mul_det_eq_one A B hAB
    rw [hd, zero_mul] at this
    exact zero_ne_one this
  have hdpos : 0 < |A.det| := abs_pos.2 hd
  have hb : ‖B‖ ≤ ‖A‖ / |A.det| := by
    refine B.opNorm_le_bound (by positivity) fun w => ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hdpos]
    nlinarith [abs_det_mul_norm_le A B hAB w]
  calc ‖B‖ * |A.det| ≤ ‖A‖ / |A.det| * |A.det| := by gcongr
    _ = ‖A‖ := div_mul_cancel₀ _ hdpos.ne'

/-- **The dilatation of the inverse equals the dilatation of the map**: if `‖A‖² ≤ K |det A|` and
`B` is a right inverse of `A`, then `‖B‖² ≤ K |det B|`. -/
lemma dilatation_inv (A B : ℂ →L[ℝ] ℂ) (hAB : ∀ w, A (B w) = w) {K : ℝ}
    (hK : ‖A‖ ^ 2 ≤ K * |A.det|) : ‖B‖ ^ 2 ≤ K * |B.det| := by
  have hd1 := det_mul_det_eq_one A B hAB
  have hdpos : 0 < |A.det| := abs_pos.2 fun hd => by
    rw [hd, zero_mul] at hd1
    exact zero_ne_one hd1
  have hprod : |A.det| * |B.det| = 1 := by rw [← abs_mul, hd1, abs_one]
  have h1 : (‖B‖ * |A.det|) ^ 2 ≤ ‖A‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (norm_mul_abs_det_le A B hAB) 2
  have h2 : ‖B‖ ^ 2 * |A.det| ≤ K := by
    have h3 : |A.det| * (‖B‖ ^ 2 * |A.det|) ≤ |A.det| * K := by nlinarith
    exact le_of_mul_le_mul_left h3 hdpos
  calc ‖B‖ ^ 2 = (‖B‖ ^ 2 * |A.det|) * |B.det| := by
        rw [mul_assoc, hprod, mul_one]
    _ ≤ K * |B.det| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

/-! ### The inverse of a `C¹` embedding -/

/-- **The inverse of a `C¹` embedding of dilatation `K` is a `C¹` embedding of dilatation `K`.**
The inverse is `Function.invFunOn` on the image and `0` outside (so that it is measurable). The
local inverse is `OpenPartialHomeomorph.symm`, its derivative is the inverse of the derivative. -/
theorem qcEmbedding_exists_inv {Ω : Set ℂ} {φ : ℂ → ℂ} {K : ℝ} (h : QcEmbedding Ω φ K) :
    ∃ ψ : ℂ → ℂ, Measurable ψ ∧ QcEmbedding (φ '' Ω) ψ K ∧ (∀ z ∈ Ω, ψ (φ z) = z) ∧
      ∀ w ∈ φ '' Ω, φ (ψ w) = w := by
  classical
  set T := φ '' Ω with hT
  have hTopen : IsOpen T := h.isOpen_image h.isOpen subset_rfl
  let ψ0 : ℂ → ℂ := Function.invFunOn φ Ω
  have hleft : ∀ z ∈ Ω, ψ0 (φ z) = z := fun z hz => h.injOn.leftInvOn_invFunOn hz
  have hmem : ∀ w ∈ T, ψ0 w ∈ Ω := fun w hw => Function.invFunOn_mem hw
  have hright : ∀ w ∈ T, φ (ψ0 w) = w := fun w hw => Function.invFunOn_eq hw
  let ψ : ℂ → ℂ := T.piecewise ψ0 fun _ => 0
  have hψ : ∀ w ∈ T, ψ w = ψ0 w := fun w hw => Set.piecewise_eq_of_mem _ _ _ hw
  have hcont0 : ContinuousOn ψ0 T := by
    rw [continuousOn_open_iff hTopen]
    intro V hV
    have : T ∩ ψ0 ⁻¹' V = φ '' (V ∩ Ω) := by
      ext y
      constructor
      · rintro ⟨hy, hyV⟩
        exact ⟨ψ0 y, ⟨hyV, hmem y hy⟩, hright y hy⟩
      · rintro ⟨x, ⟨hxV, hxΩ⟩, rfl⟩
        exact ⟨⟨x, hxΩ, rfl⟩, by simpa [hleft x hxΩ] using hxV⟩
    rw [this]
    exact h.isOpen_image (hV.inter h.isOpen) inter_subset_right
  have hcont : ContinuousOn ψ T := hcont0.congr hψ
  have hψm : Measurable ψ :=
    ContinuousOn.measurable_piecewise hcont0 continuousOn_const hTopen.measurableSet
  let f : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := φ
      invFun := ψ
      source := Ω
      target := T
      map_source' := fun x hx => ⟨x, hx, rfl⟩
      map_target' := fun y hy => by rw [hψ y hy]; exact hmem y hy
      left_inv' := fun x hx => by rw [hψ _ ⟨x, hx, rfl⟩]; exact hleft x hx
      right_inv' := fun y hy => by rw [hψ y hy]; exact hright y hy
      open_source := h.isOpen
      open_target := hTopen
      continuousOn_toFun := h.contDiffOn.continuousOn
      continuousOn_invFun := hcont }
  have hsymm : ∀ w, f.symm w = ψ w := fun w => rfl
  -- derivative and smoothness of the inverse at every point of the image
  have hloc : ∀ w ∈ T, ∃ B : ℂ →L[ℝ] ℂ, HasFDerivAt ψ B w ∧ ContDiffAt ℝ 1 ψ w ∧
      (∀ v, fderiv ℝ φ (ψ w) (B v) = v) := by
    intro w hw
    have hz : ψ w ∈ Ω := by rw [hψ w hw]; exact hmem w hw
    let e : ℂ ≃L[ℝ] ℂ :=
      ((fderiv ℝ φ (ψ w) : ℂ →ₗ[ℝ] ℂ).equivOfDetNeZero (h.det_ne _ hz)).toContinuousLinearEquiv
    have he : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ φ (ψ w) := rfl
    have hfd : HasFDerivAt f (e : ℂ →L[ℝ] ℂ) (f.symm w) := by
      rw [he, hsymm]
      exact (h.differentiableAt hz).hasFDerivAt
    refine ⟨(e.symm : ℂ →L[ℝ] ℂ), f.hasFDerivAt_symm hw hfd, f.contDiffAt_symm hw hfd ?_, ?_⟩
    · rw [hsymm]
      exact h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hz)
    · intro v
      rw [← he]
      exact e.apply_symm_apply v
  refine ⟨ψ, hψm, ⟨hTopen, fun w hw => ?_, fun w₁ hw₁ w₂ hw₂ heq => ?_, fun w hw => ?_,
    fun w hw => ?_⟩, fun z hz => ?_, fun w hw => ?_⟩
  · obtain ⟨B, -, hcd, -⟩ := hloc w hw
    exact hcd.contDiffWithinAt
  · have h1 : φ (ψ w₁) = w₁ := by rw [hψ w₁ hw₁]; exact hright w₁ hw₁
    have h2 : φ (ψ w₂) = w₂ := by rw [hψ w₂ hw₂]; exact hright w₂ hw₂
    rw [← h1, ← h2, heq]
  · obtain ⟨B, hB, -, hAB⟩ := hloc w hw
    rw [hB.fderiv]
    intro hdet
    have := det_mul_det_eq_one _ B hAB
    rw [hdet, mul_zero] at this
    exact zero_ne_one this
  · obtain ⟨B, hB, -, hAB⟩ := hloc w hw
    rw [hB.fderiv]
    have hz : ψ w ∈ Ω := by rw [hψ w hw]; exact hmem w hw
    exact dilatation_inv _ B hAB (h.dilatation _ hz)
  · rw [hψ _ ⟨z, hz, rfl⟩]
    exact hleft z hz
  · rw [hψ w hw]
    exact hright w hw

/-! ### Two-sided quasi-invariance of the width of an annular region -/

section Width

variable {Ω : Set ℂ} {φ : ℂ → ℂ} {K : ℝ}

/-- The closure of the image of a set with compact closure in `Ω` lies in the image of its
closure. -/
lemma closure_image_subset (h : QcEmbedding Ω φ K) {O : Set ℂ} (hOc : IsCompact (closure O))
    (hOΩ : closure O ⊆ Ω) :
    closure (φ '' O) ⊆ φ '' closure O ∧ IsCompact (closure (φ '' O)) := by
  have hcpt : IsCompact (φ '' closure O) :=
    hOc.image_of_continuousOn (h.contDiffOn.continuousOn.mono hOΩ)
  have hsub : closure (φ '' O) ⊆ φ '' closure O :=
    closure_minimal (image_mono subset_closure) hcpt.isClosed
  exact ⟨hsub, hcpt.of_isClosed_subset isClosed_closure hsub⟩

/-- **The width of the image region is at most `K` times the width of the region.** Let `φ` be a
`C¹` embedding of dilatation `K` of `Ω`, and `O` open with compact closure in `Ω`, `A, K₀ ⊆ O`. The
`C¹` loops in `φ '' A` that separate `φ '' K₀` from the complement of `φ '' O` have extremal width
at most `K` times that of the loops in `A` that separate `K₀` from the complement of `O`. -/
theorem extWidth_loopFamily_image_le (h : QcEmbedding Ω φ K) (hK : 0 < K) {A K₀ O : Set ℂ}
    (hO : IsOpen O) (hOc : IsCompact (closure O)) (hOΩ : closure O ⊆ Ω) (hAO : A ⊆ O)
    (hKO : K₀ ⊆ O) :
    extWidth volume (loopFamily (φ '' A) (φ '' K₀) (φ '' O)) ≤
      ENNReal.ofReal K * extWidth volume (loopFamily A K₀ O) := by
  obtain ⟨ψ, hψm, hψ, hl, -⟩ := qcEmbedding_exists_inv h
  have hOΩ' : O ⊆ Ω := subset_closure.trans hOΩ
  obtain ⟨hcl, hcpt⟩ := closure_image_subset h hOc hOΩ
  refine extWidth_loopFamily_le_map hψ hK hψm (h.isOpen_image hO hOΩ') hcpt
    (hcl.trans (image_mono hOΩ)) (image_mono (hAO.trans hOΩ')) (Or.inl (image_mono hKO))
    ?_ ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hl x (hOΩ' (hAO hx))]
    exact hx
  · intro z hz
    exact ⟨φ z, ⟨z, hz, rfl⟩, hl z (hOΩ' (hKO hz))⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hl x (hOΩ' hx)]
    exact hx

/-- **Two-sided quasi-invariance of the modulus of an annular region.** For a `C¹` embedding of
dilatation `K`, the loop widths of `(A, K₀, O)` and of its image are comparable up to the factor
`K` in both directions (`QuasiInvariance.lean` gives the second inequality). -/
theorem extWidth_loopFamily_quasi_invariant (h : QcEmbedding Ω φ K) (hK : 0 < K)
    (hφm : Measurable φ) {A K₀ O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOΩ : closure O ⊆ Ω) (hAO : A ⊆ O) (hKO : K₀ ⊆ O) :
    ENNReal.ofReal K⁻¹ * extWidth volume (loopFamily (φ '' A) (φ '' K₀) (φ '' O)) ≤
        extWidth volume (loopFamily A K₀ O) ∧
      extWidth volume (loopFamily A K₀ O) ≤
        ENNReal.ofReal K * extWidth volume (loopFamily (φ '' A) (φ '' K₀) (φ '' O)) := by
  refine ⟨?_, extWidth_loopFamily_le_map h hK hφm hO hOc hOΩ (hAO.trans subset_closure |>.trans hOΩ)
    (Or.inl hKO) subset_rfl subset_rfl subset_rfl⟩
  have h1 := extWidth_loopFamily_image_le h hK hO hOc hOΩ hAO hKO
  rw [ENNReal.ofReal_inv_of_pos hK]
  calc (ENNReal.ofReal K)⁻¹ * extWidth volume (loopFamily (φ '' A) (φ '' K₀) (φ '' O))
      ≤ (ENNReal.ofReal K)⁻¹ * (ENNReal.ofReal K * extWidth volume (loopFamily A K₀ O)) := by
        gcongr
    _ = extWidth volume (loopFamily A K₀ O) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top,
          one_mul]

/-! ### The exact modulus of a conformal image of a round annulus -/

/-- **The loop width of a conformal round annulus is its classical modulus.** Let `φ` be holomorphic
and injective with nonvanishing derivative on the ball `B(a, R')`, `0 < r < R < R'`. The `C¹` loops in
`φ(B(a,R) ∖ B̄(a,r))` that separate `φ(B̄(a,r))` from the complement of `φ(B(a,R))` have extremal
width exactly `log (R/r) / 2π`. -/
theorem extWidth_loopFamily_conformal_round {a : ℂ} {r R R' : ℝ} (hr : 0 < r) (hrR : r < R)
    (hRR' : R < R') {φ : ℂ → ℂ} (hφm : Measurable φ) (hd : DifferentiableOn ℂ φ (ball a R'))
    (hinj : InjOn φ (ball a R')) (hne : ∀ z ∈ ball a R', deriv φ z ≠ 0) :
    extWidth volume (loopFamily (φ '' (ball a R \ closedBall a r)) (φ '' closedBall a r)
      (φ '' ball a R)) = ENNReal.ofReal (Real.log (R / r) / (2 * Real.pi)) := by
  have hemb : QcEmbedding (ball a R') φ 1 := QcEmbedding.of_holomorphic isOpen_ball hd hinj hne
  have hOc : IsCompact (closure (ball a R)) := by
    rw [closure_ball _ (hr.trans hrR).ne']
    exact isCompact_closedBall _ _
  have hOΩ : closure (ball a R) ⊆ ball a R' := by
    rw [closure_ball _ (hr.trans hrR).ne']
    exact closedBall_subset_ball hRR'
  have hAO : ball a R \ closedBall a r ⊆ ball a R := sdiff_subset
  have hKO : closedBall a r ⊆ ball a R := closedBall_subset_ball hrR
  have hround := extWidth_loopFamily_round_open (c := a) hr hrR
  refine le_antisymm ?_ ?_
  · have h := extWidth_loopFamily_image_le hemb one_pos isOpen_ball hOc hOΩ hAO hKO
    rw [ENNReal.ofReal_one, one_mul, hround] at h
    exact h
  · have h := (extWidth_loopFamily_quasi_invariant hemb one_pos hφm isOpen_ball hOc hOΩ hAO hKO).2
    rw [ENNReal.ofReal_one, one_mul, hround] at h
    exact h

end Width

end

end MLC.Research.WT1
