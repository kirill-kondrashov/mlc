import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The energy of a holomorphic map over a box is controlled by one small disc

Let `F` be holomorphic on an open set `V`, and let the part of `V` where `F` is in the disc `|z - z₁| ≤ R` be closed over the disc `|x - c₀| ≤ ε`
(the graph of `F` leaves the box only through its sides `|x - c₀| = ε`). Then the integral of `‖F'‖²` over the part of the smaller box is at most
`C (1 + the same integral over the part where F is in the disc |z - z₁| < δ)`, with a constant `C` that does not depend on `V` and `F`
(`energy_box`).

* `WAt f A B x`: `f` has at `x` the real derivative `v ↦ A v + B v̄`.
* `integral_indicator_eq_zero`: the integrals of the two Wirtinger derivatives of a `C¹` function with compact support are `0`.
* `energy_identity`: the identity behind the estimate, two integrations by parts with `s = (R² - |F - z₁|²)₊` and `e = (ε² - |x - c₀|²)₊`.

By hand: this is the inequality of Chern, Levine and Nirenberg for the graph of `F`, with explicit functions. The function
`(R² - |z - z₁|²)₊^(m+3)` is subharmonic off the disc of the radius `R / √(m+3)`, and its composition with `F` has the Laplacian
`4 (∂∂̄ h)(F) ‖F'‖²`. It is the tool for the transfer of moduli to the parameter plane (`docs/plans/yoccoz_theorem.md`): the number of the preimages
of a value under `F` is needed only near one point `z₁` of a puzzle piece.
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped ComplexConjugate ENNReal

namespace MLC.Quadratic

noncomputable section

/-- `f` has at `x` the real derivative `v ↦ A v + B v̄`. -/
def WAt (f : ℂ → ℂ) (A B x : ℂ) : Prop :=
  HasFDerivAt f (A • (ContinuousLinearMap.id ℝ ℂ) + B • (conjCLE : ℂ →L[ℝ] ℂ)) x

namespace WAt

variable {f g F : ℂ → ℂ} {A B C D x : ℂ}

lemma congr (h : WAt f A B x) (hA : A = C) (hB : B = D) : WAt f C D x := hA ▸ hB ▸ h

lemma mul (hf : WAt f A B x) (hg : WAt g C D x) : WAt (fun y => f y * g y) (A * g x + f x * C) (B * g x + f x * D) x := by
  refine (HasFDerivAt.mul hf hg).congr_fderiv ?_
  ext v; simp; ring

lemma of_hasDerivAt (h : HasDerivAt F A x) : WAt F A 0 x := by
  refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext v; simp [mul_comm]

lemma comp (hf : WAt f A B (F x)) (hF : HasDerivAt F D x) : WAt (fun y => f (F y)) (A * D) (B * conj D) x := by
  refine (HasFDerivAt.comp x hf (hF.hasFDerivAt.restrictScalars ℝ)).congr_fderiv ?_
  ext v; simp; ring

lemma conj_id (x : ℂ) : WAt (fun y => conj y) 0 1 x := by
  refine (conjCLE.hasFDerivAt (x := x)).congr_fderiv ?_
  ext v; simp

lemma const_mul (a : ℂ) (hf : WAt f A B x) : WAt (fun y => a * f y) (a * A) (a * B) x :=
  ((of_hasDerivAt (hasDerivAt_const x a)).mul hf).congr (by ring) (by ring)

end WAt

/-- The function `(R² - |w|²)₊`. -/
def cap (R : ℝ) (w : ℂ) : ℝ := max 0 (R ^ 2 - ‖w‖ ^ 2)

lemma cap_nonneg (R : ℝ) (w : ℂ) : 0 ≤ cap R w := le_max_left _ _

lemma continuous_cap (R : ℝ) : Continuous (cap R) := by unfold cap; fun_prop

lemma cap_le (R : ℝ) (w : ℂ) : cap R w ≤ R ^ 2 := max_le (sq_nonneg R) (by linarith [sq_nonneg ‖w‖])

lemma cap_eq_zero {R : ℝ} {w : ℂ} (hR : 0 ≤ R) (h : R ≤ ‖w‖) : cap R w = 0 :=
  max_eq_left (by nlinarith)

lemma hasDerivAt_max_pow (n : ℕ) (t : ℝ) : HasDerivAt (fun t : ℝ => max 0 t ^ (n + 2)) ((n + 2) * max 0 t ^ (n + 1)) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [eventually_lt_nhds h] with s hs
      rw [max_eq_left hs.le, zero_pow (by omega)]
    · rw [max_eq_left h.le, zero_pow (by omega), mul_zero]
  · rw [max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_isLittleO]
    simp only [max_self, sub_zero, smul_zero, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, not_false_eq_true, zero_pow]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ (n + 2)) (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)) ?_
    · rw [one_mul, norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (le_abs_self _)
    · simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := n + 2) (by omega)
  · refine ((hasDerivAt_pow (n + 2) t).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [eventually_gt_nhds h] with s hs
      rw [max_eq_right hs.le]
    · rw [max_eq_right h.le]; push_cast; rfl

/-- The derivative of `(R² - |w|²)₊^(n+2)`. -/
lemma wAt_cap_pow (R : ℝ) (n : ℕ) (w : ℂ) :
    WAt (fun w => ((cap R w : ℝ) : ℂ) ^ (n + 2)) (-((n + 2) * (cap R w : ℂ) ^ (n + 1)) * conj w) (-((n + 2) * (cap R w : ℂ) ^ (n + 1)) * w) w := by
  obtain ⟨L, hL, h1⟩ : ∃ L : ℂ →L[ℝ] ℝ, (∀ v, L v = -(2 * inner ℝ w v)) ∧ HasFDerivAt (fun w : ℂ => R ^ 2 - ‖w‖ ^ 2) L w :=
    ⟨_, fun v => by simp; ring, ((hasFDerivAt_id (𝕜 := ℝ) w).norm_sq).const_sub (R ^ 2)⟩
  have h2 : HasFDerivAt (fun w => cap R w ^ (n + 2)) ((((n : ℝ) + 2) * cap R w ^ (n + 1)) • L) w :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ => max 0 t ^ (n + 2)) w (hasDerivAt_max_pow n (R ^ 2 - ‖w‖ ^ 2)) h1
  have h3 : HasFDerivAt (fun w => ((cap R w ^ (n + 2) : ℝ) : ℂ)) _ w := ofRealCLM.hasFDerivAt.comp w h2
  simp only [ofReal_pow] at h3
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have e : ((inner ℝ w v : ℝ) : ℂ) = (conj w * v + w * conj v) / 2 := by
    rw [Complex.inner]
    apply Complex.ext <;> simp <;> ring
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply, ofRealCLM_apply, smul_eq_mul, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, conjCLE_apply, hL]
  push_cast
  rw [e]
  ring

/-! ## The integrals of the Wirtinger derivatives -/

/-- **The integrals of the Wirtinger derivatives of a `C¹` function with compact support are `0`.** -/
theorem integral_wirtinger_eq_zero {P A B : ℂ → ℂ} (h : ∀ x, WAt P (A x) (B x) x) (hA : Continuous A) (hB : Continuous B)
    (hP : HasCompactSupport P) : Integrable A ∧ Integrable B ∧ ∫ x, A x = 0 ∧ ∫ x, B x = 0 := by
  have hf : ∀ x v, fderiv ℝ P x v = A x * v + B x * conj v := fun x v => by rw [(h x).fderiv]; simp
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun x => (h x).continuousAt
  have hs : HasCompactSupport (fderiv ℝ P) := hP.fderiv ℝ
  have hc : ∀ v, Continuous fun x => fderiv ℝ P x v := fun v => by simp only [hf]; fun_prop
  have hi : ∀ v, Integrable fun x => fderiv ℝ P x v := fun v =>
    (hc v).integrable_of_hasCompactSupport (hs.comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl)
  have h0 : ∀ v, ∫ x, fderiv ℝ P x v = 0 := fun v => by
    have := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure ℂ)) (f := fun _ : ℂ => (1 : ℂ)) (f' := fun _ => 0)
      (g := P) (g' := fderiv ℝ P) (v := v) (B := ContinuousLinearMap.mul ℝ ℂ) (by simp) (by simpa using hi v)
      (by simpa using hPc.integrable_of_hasCompactSupport hP) (fun x _ => hasFDerivAt_const _ _) (fun x _ => (h x).differentiableAt.hasFDerivAt)
    simpa using this
  have eA : A = fun x => (1 / 2 : ℂ) * (fderiv ℝ P x 1 - I * fderiv ℝ P x I) := by
    funext x; rw [hf, hf]; simp; linear_combination ((A x) / 2 - B x / 2) * I_sq
  have eB : B = fun x => (1 / 2 : ℂ) * (fderiv ℝ P x 1 + I * fderiv ℝ P x I) := by
    funext x; rw [hf, hf]; simp; linear_combination (-(A x) / 2 + B x / 2) * I_sq
  have i1 := hi 1
  have i2 := (hi I).const_mul I
  refine ⟨eA ▸ (i1.sub i2).const_mul _, eB ▸ (i1.add i2).const_mul _, ?_, ?_⟩
  · rw [eA, integral_const_mul, integral_sub i1 i2, integral_const_mul, h0, h0]; simp
  · rw [eB, integral_const_mul, integral_add i1 i2, integral_const_mul, h0, h0]; simp

/-- The same for a function on an open set `V` that is `0` near the other points. -/
theorem integral_indicator_eq_zero {V : Set ℂ} (hV : IsOpen V) {p A B : ℂ → ℂ} (h : ∀ x ∈ V, WAt p (A x) (B x) x) (hA : ContinuousOn A V)
    (hB : ContinuousOn B V) (h0 : ∀ x ∉ V, ∀ᶠ y in 𝓝 x, y ∈ V → p y = 0 ∧ A y = 0 ∧ B y = 0) {S : Set ℂ} (hS : IsCompact S)
    (hpS : ∀ x ∈ V, x ∉ S → p x = 0) :
    Integrable (V.indicator A) ∧ Integrable (V.indicator B) ∧ ∫ x in V, A x = 0 ∧ ∫ x in V, B x = 0 := by
  classical
  have hz : ∀ x ∉ V, V.indicator p =ᶠ[𝓝 x] 0 ∧ V.indicator A =ᶠ[𝓝 x] 0 ∧ V.indicator B =ᶠ[𝓝 x] 0 := fun x hx => by
    refine ⟨?_, ?_, ?_⟩ <;>
    · filter_upwards [h0 x hx] with y hy
      by_cases hyV : y ∈ V
      · simp [indicator_of_mem hyV, hy hyV]
      · simp [indicator_of_notMem hyV]
  have hcont : ∀ {g : ℂ → ℂ}, ContinuousOn g V → (∀ x ∉ V, V.indicator g =ᶠ[𝓝 x] 0) → Continuous (V.indicator g) := fun {g} hg hg0 => by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ V
    · exact (hg.continuousAt (hV.mem_nhds hx)).congr ((eqOn_indicator (s := V) (f := g)).symm.eventuallyEq_of_mem (hV.mem_nhds hx))
    · exact continuousAt_const.congr (hg0 x hx).symm
  have key := integral_wirtinger_eq_zero (P := V.indicator p) (A := V.indicator A) (B := V.indicator B) (fun x => ?_)
    (hcont hA fun x hx => (hz x hx).2.1) (hcont hB fun x hx => (hz x hx).2.2) (HasCompactSupport.intro hS fun x hx => ?_)
  · rwa [integral_indicator hV.measurableSet, integral_indicator hV.measurableSet] at key
  · by_cases hx : x ∈ V
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact HasFDerivAt.congr_of_eventuallyEq (h x hx) (eqOn_indicator.eventuallyEq_of_mem (hV.mem_nhds hx))
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      refine ((hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq (hz x hx).1).congr_fderiv ?_
      ext v; simp
  · by_cases hxV : x ∈ V
    · rw [indicator_of_mem hxV, hpS x hxV hx]
    · exact indicator_of_notMem hxV _

/-- **Two integrations by parts.** If `∂̄χ = χ₂`, `∂χ₂ = χ₃`, `∂h = a` and `∂̄a = l`, then `∫ χ l = ∫ χ₃ h`, when near the points off `V` one of the
two groups of functions is `0`, and `χ`, `χ₂` are `0` off a compact set. -/
theorem integral_by_parts_twice {V : Set ℂ} (hV : IsOpen V) {χ χ₁ χ₂ χ₃ χ₄ h a b a₁ l : ℂ → ℂ} (hχ : ∀ x, WAt χ (χ₁ x) (χ₂ x) x)
    (hχ₂ : ∀ x, WAt χ₂ (χ₃ x) (χ₄ x) x) (hh : ∀ x ∈ V, WAt h (a x) (b x) x) (ha : ∀ x ∈ V, WAt a (a₁ x) (l x) x) (c₁ : Continuous χ₁)
    (c₃ : Continuous χ₃) (c₄ : Continuous χ₄) (cb : ContinuousOn b V) (ca₁ : ContinuousOn a₁ V) (cl : ContinuousOn l V)
    (h0 : ∀ x ∉ V, ∀ᶠ y in 𝓝 x, y ∈ V → (χ y = 0 ∧ χ₁ y = 0 ∧ χ₂ y = 0 ∧ χ₃ y = 0 ∧ χ₄ y = 0) ∨ (h y = 0 ∧ a y = 0 ∧ b y = 0 ∧ a₁ y = 0 ∧ l y = 0))
    {S : Set ℂ} (hS : IsCompact S) (hS0 : ∀ x ∉ S, χ x = 0 ∧ χ₂ x = 0 ∧ χ₃ x = 0) :
    IntegrableOn (fun x => χ x * l x) V ∧ IntegrableOn (fun x => χ₃ x * h x) V ∧ ∫ x in V, χ x * l x = ∫ x in V, χ₃ x * h x := by
  have cχ : Continuous χ := continuous_iff_continuousAt.2 fun x => (hχ x).continuousAt
  have cχ₂ : Continuous χ₂ := continuous_iff_continuousAt.2 fun x => (hχ₂ x).continuousAt
  have ch : ContinuousOn h V := fun x hx => (hh x hx).continuousAt.continuousWithinAt
  have ca : ContinuousOn a V := fun x hx => (ha x hx).continuousAt.continuousWithinAt
  obtain ⟨-, i1, -, e1⟩ := integral_indicator_eq_zero hV (fun x hx => (hχ x).mul (ha x hx)) (by fun_prop) (by fun_prop)
    (fun x hx => (h0 x hx).mono fun y hy hyV => by rcases hy hyV with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> simp [h1, h2, h3, h4, h5]) hS
    (fun x _ hx => by simp [hS0 x hx])
  obtain ⟨i2, -, e2, -⟩ := integral_indicator_eq_zero hV (fun x hx => (hχ₂ x).mul (hh x hx)) (by fun_prop) (by fun_prop)
    (fun x hx => (h0 x hx).mono fun y hy hyV => by rcases hy hyV with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> simp [h1, h2, h3, h4, h5]) hS
    (fun x _ hx => by simp [hS0 x hx])
  -- `χ₃ h` alone is integrable
  have i3 : IntegrableOn (fun x => χ₃ x * h x) V := by
    rw [← integrable_indicator_iff hV.measurableSet]
    refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun x => ?_) (HasCompactSupport.intro hS fun x hx => ?_)
    · by_cases hx : x ∈ V
      · exact ((c₃.continuousOn.mul ch).continuousAt (hV.mem_nhds hx)).congr (eqOn_indicator.symm.eventuallyEq_of_mem (hV.mem_nhds hx))
      · refine continuousAt_const (y := (0 : ℂ)) |>.congr ?_
        filter_upwards [h0 x hx] with y hy
        by_cases hyV : y ∈ V
        · rw [indicator_of_mem hyV]
          rcases hy hyV with h | h <;> simp [h]
        · rw [indicator_of_notMem hyV]
    · by_cases hxV : x ∈ V
      · simp [indicator_of_mem hxV, hS0 x hx]
      · exact indicator_of_notMem hxV _
  rw [integrable_indicator_iff hV.measurableSet] at i1 i2
  have i4 : IntegrableOn (fun x => χ₂ x * a x) V := (i2.sub i3).congr (Eventually.of_forall fun x => by simp)
  have i5 : IntegrableOn (fun x => χ x * l x) V := (i1.sub i4).congr (Eventually.of_forall fun x => by simp)
  rw [integral_add i4 i5] at e1
  rw [integral_add i3 i4] at e2
  exact ⟨i5, i3, by linear_combination e1 - e2⟩

/-! ## The identity -/

section Box

variable {V : Set ℂ} {F : ℂ → ℂ} {c₀ z₁ : ℂ} {ε R : ℝ}

/-- The part of `V` where `F` is in the disc `|z - z₁| ≤ R` is closed over the disc `|x - c₀| ≤ ε`. -/
def BoxProper (V : Set ℂ) (F : ℂ → ℂ) (c₀ z₁ : ℂ) (ε R : ℝ) : Prop :=
  ∀ x ∈ closedBall c₀ ε, x ∈ closure (V ∩ F ⁻¹' closedBall z₁ R) → x ∈ V

lemma BoxProper.near (h : BoxProper V F c₀ z₁ ε R) (hε : 0 ≤ ε) (hR : 0 ≤ R) {x : ℂ} (hx : x ∉ V) :
    ∀ᶠ y in 𝓝 x, y ∈ V → cap R (F y - z₁) = 0 ∨ cap ε (y - c₀) = 0 := by
  by_cases hxb : x ∈ closedBall c₀ ε
  · have : x ∉ closure (V ∩ F ⁻¹' closedBall z₁ R) := fun h' => hx (h x hxb h')
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds this] with y hy hyV
    refine Or.inl (cap_eq_zero hR ?_)
    by_contra hlt
    push Not at hlt
    exact hy (subset_closure ⟨hyV, by rw [mem_preimage, mem_closedBall, dist_eq_norm]; exact hlt.le⟩)
  · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hxb] with y hy _
    refine Or.inr (cap_eq_zero hε ?_)
    by_contra hlt
    push Not at hlt
    exact hy (by rw [mem_closedBall, dist_eq_norm]; exact hlt.le)

/-- **The identity of the energy.** With `s = (R² - |F - z₁|²)₊` and `e = (ε² - |x - c₀|²)₊`, two integrations by parts give
`∫ e³ (m+3) s^(m+1) ((m+2) |F - z₁|² - s) ‖F'‖² = ∫ (6 e |x - c₀|² - 3 e²) s^(m+3)`. -/
theorem energy_identity (hV : IsOpen V) (hF : DifferentiableOn ℂ F V) (hε : 0 ≤ ε) (hR : 0 ≤ R) (hbox : BoxProper V F c₀ z₁ ε R) (m : ℕ) :
    let L := fun x => cap ε (x - c₀) ^ 3 * ((m + 3) * cap R (F x - z₁) ^ (m + 1) * ((m + 2) * ‖F x - z₁‖ ^ 2 - cap R (F x - z₁))) * ‖deriv F x‖ ^ 2
    let H := fun x => (6 * cap ε (x - c₀) * ‖x - c₀‖ ^ 2 - 3 * cap ε (x - c₀) ^ 2) * cap R (F x - z₁) ^ (m + 3)
    IntegrableOn L V ∧ IntegrableOn H V ∧ ∫ x in V, L x = ∫ x in V, H x := by
  intro L H
  have hd : ∀ x ∈ V, HasDerivAt F (deriv F x) x := fun x hx => (hF.differentiableAt (hV.mem_nhds hx)).hasDerivAt
  have hF1 : DifferentiableOn ℂ (deriv F) V := hF.deriv hV
  have hd1 : ∀ x ∈ V, HasDerivAt (deriv F) (deriv (deriv F) x) x := fun x hx => (hF1.differentiableAt (hV.mem_nhds hx)).hasDerivAt
  have c0 := hF.continuousOn
  have c1 := hF1.continuousOn
  have c2 := (hF1.deriv hV).continuousOn
  have cc := continuous_cap R
  have ce := continuous_cap ε
  have cs : ContinuousOn (fun x => (cap R (F x - z₁) : ℂ)) V := continuous_ofReal.comp_continuousOn (cc.comp_continuousOn (c0.sub continuousOn_const))
  have ct : Continuous (fun x => (cap ε (x - c₀) : ℂ)) := continuous_ofReal.comp (ce.comp (by fun_prop))
  have cw : ContinuousOn (fun x => conj (F x - z₁)) V := continuous_conj.comp_continuousOn (c0.sub continuousOn_const)
  have cj : Continuous (fun x : ℂ => conj (x - c₀)) := continuous_conj.comp (by fun_prop)
  have cj1 : ContinuousOn (fun x => conj (deriv F x)) V := continuous_conj.comp_continuousOn c1
  -- the cut-off `e³`, its derivative, and `s^(m+3)`
  have hχ : ∀ x, WAt (fun x => (cap ε (x - c₀) : ℂ) ^ 3) (-(3 * (cap ε (x - c₀) : ℂ) ^ 2) * conj (x - c₀)) (-(3 * (cap ε (x - c₀) : ℂ) ^ 2) * (x - c₀)) x := fun x =>
    ((wAt_cap_pow ε 1 (x - c₀)).comp (F := fun x => x - c₀) ((hasDerivAt_id x).sub_const c₀)).congr (by push_cast; ring) (by rw [map_one]; push_cast; ring)
  have hχ2 : ∀ x, WAt (fun x => -(3 * (cap ε (x - c₀) : ℂ) ^ 2) * (x - c₀))
      (6 * (cap ε (x - c₀) : ℂ) * (conj (x - c₀) * (x - c₀)) - 3 * (cap ε (x - c₀) : ℂ) ^ 2) (6 * (cap ε (x - c₀) : ℂ) * (x - c₀) ^ 2) x := fun x => by
    have h1 : HasDerivAt (fun x => x - c₀) 1 x := (hasDerivAt_id' x).sub_const c₀
    have h2 := (((wAt_cap_pow ε 0 (x - c₀)).comp (F := fun x => x - c₀) h1).const_mul (-3)).mul (WAt.of_hasDerivAt h1)
    simp only [neg_mul] at h2 ⊢
    exact h2.congr (by push_cast; ring) (by rw [map_one]; push_cast; ring)
  have hh : ∀ x ∈ V, WAt (fun x => (cap R (F x - z₁) : ℂ) ^ (m + 3)) (-((m + 3) * (cap R (F x - z₁) : ℂ) ^ (m + 2)) * conj (F x - z₁) * deriv F x)
      (-((m + 3) * (cap R (F x - z₁) : ℂ) ^ (m + 2)) * (F x - z₁) * conj (deriv F x)) x := fun x hx =>
    ((wAt_cap_pow R (m + 1) (F x - z₁)).comp (F := fun x => F x - z₁) ((hd x hx).sub_const z₁)).congr (by push_cast; ring) (by push_cast; ring)
  have ha : ∀ x ∈ V, WAt (fun x => -((m + 3) * (cap R (F x - z₁) : ℂ) ^ (m + 2)) * conj (F x - z₁) * deriv F x)
      ((m + 3) * (m + 2) * (cap R (F x - z₁) : ℂ) ^ (m + 1) * conj (F x - z₁) ^ 2 * deriv F x ^ 2 -
        (m + 3) * (cap R (F x - z₁) : ℂ) ^ (m + 2) * conj (F x - z₁) * deriv (deriv F) x)
      ((m + 3) * (cap R (F x - z₁) : ℂ) ^ (m + 1) * ((m + 2) * (conj (F x - z₁) * (F x - z₁)) - cap R (F x - z₁)) * (conj (deriv F x) * deriv F x)) x :=
    fun x hx => by
    have h1 := (((wAt_cap_pow R m (F x - z₁)).const_mul (-(m + 3))).mul (WAt.conj_id (F x - z₁))).comp (F := fun x => F x - z₁) ((hd x hx).sub_const z₁)
    have h2 := h1.mul (WAt.of_hasDerivAt (hd1 x hx))
    simp only [neg_mul, ← mul_assoc] at h2 ⊢
    exact h2.congr (by ring) (by ring)
  have e0 : ∀ x ∉ V, ∀ᶠ y in 𝓝 x, y ∈ V → (cap R (F y - z₁) : ℂ) = 0 ∨ (cap ε (y - c₀) : ℂ) = 0 := fun x hx =>
    (hbox.near hε hR hx).mono fun y hy hyV => (hy hyV).imp (fun h => by rw [h, ofReal_zero]) fun h => by rw [h, ofReal_zero]
  have eS : ∀ x ∉ closedBall c₀ ε, (cap ε (x - c₀) : ℂ) = 0 := fun x hx => by
    rw [cap_eq_zero hε, ofReal_zero]
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    exact hx.le
  have cx : Continuous fun x : ℂ => x - c₀ := continuous_id.sub continuous_const
  have cF : ContinuousOn (fun x => F x - z₁) V := c0.sub continuousOn_const
  have k (a : ℂ) : ContinuousOn (fun _ : ℂ => a) V := continuousOn_const
  obtain ⟨i1, i2, e⟩ := integral_by_parts_twice hV hχ hχ2 hh ha ((continuous_const.mul (ct.pow 2)).neg.mul cj)
    (((continuous_const.mul ct).mul (cj.mul cx)).sub (continuous_const.mul (ct.pow 2))) ((continuous_const.mul ct).mul (cx.pow 2))
    ((((k _).mul (cs.pow _)).neg.mul cF).mul cj1)
    (((((k _).mul (cs.pow _)).mul (cw.pow 2)).mul (c1.pow 2)).sub ((((k _).mul (cs.pow _)).mul cw).mul c2))
    ((((k _).mul (cs.pow _)).mul (((k _).mul (cw.mul cF)).sub cs)).mul (cj1.mul c1))
    (fun x hx => (e0 x hx).mono fun y hy hyV => (hy hyV).symm.imp (fun h => by simp [h]) fun h => by simp [h]) (isCompact_closedBall c₀ ε)
    (fun x hx => by simp [eS x hx])
  have eL : ∀ x, (cap ε (x - c₀) : ℂ) ^ 3 * ((m + 3) * (cap R (F x - z₁) : ℂ) ^ (m + 1) *
      ((m + 2) * (conj (F x - z₁) * (F x - z₁)) - cap R (F x - z₁)) * (conj (deriv F x) * deriv F x)) = ((L x : ℝ) : ℂ) := fun x => by
    simp only [L]
    push_cast
    rw [← conj_mul' (F x - z₁), ← conj_mul' (deriv F x)]
    ring
  have eH : ∀ x, (6 * (cap ε (x - c₀) : ℂ) * (conj (x - c₀) * (x - c₀)) - 3 * (cap ε (x - c₀) : ℂ) ^ 2) *
      (cap R (F x - z₁) : ℂ) ^ (m + 3) = ((H x : ℝ) : ℂ) := fun x => by
    simp only [H]
    push_cast
    rw [← conj_mul' (x - c₀)]
  simp only [eL, eH] at i1 i2 e
  refine ⟨by simpa using i1.re, by simpa using i2.re, ?_⟩
  rw [integral_complex_ofReal, integral_complex_ofReal] at e
  exact_mod_cast e

/-- The pointwise estimate, in real numbers: `e`, `s` are the two cut-offs, `u = |F - z₁|²`, `φ = ‖F'‖²`. -/
lemma energy_pointwise {m : ℕ} {e s u φ E S d : ℝ} (he : 0 ≤ e) (heE : e ≤ E) (hs : 0 ≤ s) (hsS : s ≤ S) (hu : 0 ≤ u) (hφ : 0 ≤ φ)
    (es : s ≠ 0 → s = S - u) (hd : 2 * S ≤ (m + 3) * d) (P : Prop) [Decidable P] (hP : e ≠ 0 → u < d → P) :
    (m + 3) * S * (e ^ 3 * s ^ (m + 1) * φ) ≤
      e ^ 3 * ((m + 3) * s ^ (m + 1) * ((m + 2) * u - s)) * φ + 2 * (m + 3) * (E ^ 3 * S ^ (m + 1)) * S * (if P then φ else 0) := by
  have hS : 0 ≤ S := hs.trans hsS
  have hE : 0 ≤ E := he.trans heE
  have h0 : 0 ≤ 2 * (m + 3) * (E ^ 3 * S ^ (m + 1)) * S * (if P then φ else 0) := by split_ifs <;> positivity
  rcases eq_or_ne e 0 with rfl | he1
  · simpa using h0
  rcases eq_or_ne s 0 with rfl | hs1
  · simpa using h0
  set q := e ^ 3 * s ^ (m + 1) * φ with hq
  have hq0 : 0 ≤ q := by positivity
  have e1 : e ^ 3 * ((m + 3) * s ^ (m + 1) * ((m + 2) * u - s)) * φ = (m + 3) * q * ((m + 3) * u - S) := by
    have : (m + 2) * u - s = (m + 3) * u - S := by rw [es hs1]; ring
    rw [this, hq]; ring
  rw [e1]
  by_cases h : u < d
  · rw [ite_eq_left (hP he1 h)]
    have h2 : q ≤ E ^ 3 * S ^ (m + 1) * φ := by rw [hq]; gcongr
    have h3 : 2 * (m + 3) * S * q ≤ 2 * (m + 3) * (E ^ 3 * S ^ (m + 1)) * S * φ := by
      calc 2 * (m + 3) * S * q ≤ 2 * (m + 3) * S * (E ^ 3 * S ^ (m + 1) * φ) := by gcongr
        _ = _ := by ring
    have h4 : 0 ≤ (m + 3) * q * ((m + 3) * u) := by positivity
    nlinarith
  · push Not at h
    have h3 : S ≤ (m + 3) * u - S := by
      have : (m + 3) * d ≤ (m + 3) * u := by gcongr
      linarith
    have h5 : (m + 3) * q * S ≤ (m + 3) * q * ((m + 3) * u - S) := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith

/-- From a pointwise estimate `a 1_G f ≤ L + T 1_B f` to the integrals. -/
lemma lintegral_le_of_indicator_le {V G B : Set ℂ} (hV : MeasurableSet V) (mG : MeasurableSet G) (mB : MeasurableSet B) (hGV : G ⊆ V) (hBV : B ⊆ V)
    {L f : ℂ → ℝ} (hf : ∀ x, 0 ≤ f x) (cf : ContinuousOn f V) (iL : IntegrableOn L V) {a T A : ℝ} (ha0 : 0 < a) (hT0 : 0 < T) (hA0 : 0 ≤ A)
    (hL : ∫ x in V, L x ≤ A) (hpt : ∀ x ∈ V, G.indicator (fun x => a * f x) x ≤ L x + T * B.indicator f x) :
    ∫⁻ x in G, ENNReal.ofReal (f x) ≤ ENNReal.ofReal ((A + T) / a) * (1 + ∫⁻ x in B, ENNReal.ofReal (f x)) := by
  by_cases htop : ∫⁻ x in B, ENNReal.ofReal (f x) = ⊤
  · rw [htop, add_top, ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact div_pos (by linarith) ha0)]
    exact le_top
  have iB : IntegrableOn f B := by
    refine ⟨(cf.mono hBV).aestronglyMeasurable mB, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf)]
    exact lt_top_iff_ne_top.2 htop
  have iB' : IntegrableOn (B.indicator f) V := ((integrable_indicator_iff mB).2 iB).integrableOn
  have key : ENNReal.ofReal a * ∫⁻ x in G, ENNReal.ofReal (f x) ≤ ENNReal.ofReal A + ENNReal.ofReal T * ∫⁻ x in B, ENNReal.ofReal (f x) := by
    calc ENNReal.ofReal a * ∫⁻ x in G, ENNReal.ofReal (f x) = ∫⁻ x in G, ENNReal.ofReal (a * f x) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun x => (ENNReal.ofReal_mul ha0.le).symm
      _ = ∫⁻ x in V, G.indicator (fun x => ENNReal.ofReal (a * f x)) x := by
          rw [lintegral_indicator mG, Measure.restrict_restrict mG, inter_eq_left.2 hGV]
      _ ≤ ∫⁻ x in V, ENNReal.ofReal (L x + T * B.indicator f x) := by
          refine setLIntegral_mono' hV fun x hx => ?_
          refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hpt x hx))
          by_cases hG : x ∈ G <;> simp [hG]
      _ = ENNReal.ofReal (∫ x in V, (L x + T * B.indicator f x)) := by
          refine (ofReal_integral_eq_lintegral_ofReal (iL.add (iB'.const_mul T)) ?_).symm
          filter_upwards [ae_restrict_mem hV] with x hx
          exact (indicator_nonneg (fun y _ => mul_nonneg ha0.le (hf y)) x).trans (hpt x hx)
      _ = ENNReal.ofReal ((∫ x in V, L x) + T * ∫ x in B, f x) := by
          rw [integral_add iL (iB'.const_mul T), integral_const_mul, setIntegral_indicator mB, inter_eq_right.2 hBV]
      _ ≤ ENNReal.ofReal (A + T * ∫ x in B, f x) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal A + ENNReal.ofReal T * ∫⁻ x in B, ENNReal.ofReal (f x) := by
          have h0 : 0 ≤ ∫ x in B, f x := integral_nonneg hf
          rw [ENNReal.ofReal_add hA0 (by positivity), ENNReal.ofReal_mul hT0.le,
            ofReal_integral_eq_lintegral_ofReal iB (Eventually.of_forall hf)]
  set Y := ∫⁻ x in B, ENNReal.ofReal (f x)
  have ha1 : ENNReal.ofReal a ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact ha0
  rw [ENNReal.ofReal_div_of_pos ha0, ENNReal.div_eq_inv_mul, mul_assoc]
  refine (ENNReal.mul_le_iff_le_inv ha1 ENNReal.ofReal_ne_top).1 (key.trans ?_)
  rw [ENNReal.ofReal_add hA0 hT0.le, mul_add, mul_one, add_mul]
  exact add_le_add le_self_add le_add_self

/-- **The energy over a box is controlled by one small disc.** The constant does not depend on `V` and `F`. -/
theorem energy_box (c₀ z₁ : ℂ) {ε ε' R R' δ : ℝ} (hε' : 0 ≤ ε') (hε : ε' < ε) (hR' : 0 ≤ R') (hR : R' < R) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V → DifferentiableOn ℂ F V → BoxProper V F c₀ z₁ ε R →
      ∫⁻ x in V ∩ (ball c₀ ε' ∩ F ⁻¹' ball z₁ R'), ENNReal.ofReal (‖deriv F x‖ ^ 2) ≤
        ENNReal.ofReal C * (1 + ∫⁻ x in V ∩ (ball c₀ ε ∩ F ⁻¹' ball z₁ δ), ENNReal.ofReal (‖deriv F x‖ ^ 2)) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * R ^ 2 / δ ^ 2)
  rw [div_le_iff₀ (by positivity)] at hm
  have hε0 : 0 < ε := hε'.trans_lt hε
  have hR0 : 0 < R := hR'.trans_lt hR
  set κ : ℝ := (ε ^ 2 - ε' ^ 2) ^ 3 * (R ^ 2 - R' ^ 2) ^ (m + 1) with hκ
  have hκ0 : 0 < κ := mul_pos (pow_pos (by nlinarith) _) (pow_pos (by nlinarith) _)
  set T : ℝ := 2 * (m + 3) * ((ε ^ 2) ^ 3 * (R ^ 2) ^ (m + 1)) * R ^ 2 with hT
  have hT0 : 0 < T := by positivity
  set N : ℝ := 6 * ε ^ 2 * ε ^ 2 * (R ^ 2) ^ (m + 3) with hN
  have hN0 : 0 < N := by positivity
  set a : ℝ := (m + 3) * κ * R ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set A : ℝ := N * volume.real (closedBall c₀ ε) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(A + T) / a, by positivity, fun V F hV hF hbox => ?_⟩
  obtain ⟨iL, iH, e⟩ := energy_identity hV hF hε0.le hR0.le hbox m
  set L := fun x => cap ε (x - c₀) ^ 3 * ((m + 3) * cap R (F x - z₁) ^ (m + 1) * ((m + 2) * ‖F x - z₁‖ ^ 2 - cap R (F x - z₁))) * ‖deriv F x‖ ^ 2
  set H := fun x => (6 * cap ε (x - c₀) * ‖x - c₀‖ ^ 2 - 3 * cap ε (x - c₀) ^ 2) * cap R (F x - z₁) ^ (m + 3)
  set f := fun x => ‖deriv F x‖ ^ 2 with hf
  set G := V ∩ (ball c₀ ε' ∩ F ⁻¹' ball z₁ R')
  set B := V ∩ (ball c₀ ε ∩ F ⁻¹' ball z₁ δ)
  have mG : MeasurableSet G := by
    have : IsOpen G := by
      have := (hF.continuousOn.mono (inter_subset_left (t := ball c₀ ε'))).isOpen_inter_preimage (hV.inter isOpen_ball) (isOpen_ball (x := z₁) (ε := R'))
      rwa [inter_assoc] at this
    exact this.measurableSet
  have mB : MeasurableSet B := by
    have : IsOpen B := by
      have := (hF.continuousOn.mono (inter_subset_left (t := ball c₀ ε))).isOpen_inter_preimage (hV.inter isOpen_ball) (isOpen_ball (x := z₁) (ε := δ))
      rwa [inter_assoc] at this
    exact this.measurableSet
  -- the right-hand side of the identity
  have hHle : ∫ x in V, H x ≤ A := by
    have h1 : ∀ x, H x ≤ (closedBall c₀ ε).indicator (fun _ => N) x := fun x => by
      have hs := cap_nonneg R (F x - z₁)
      have he := cap_nonneg ε (x - c₀)
      by_cases hx : x ∈ closedBall c₀ ε
      · rw [indicator_of_mem hx]
        rw [mem_closedBall, dist_eq_norm] at hx
        have h2 : ‖x - c₀‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx _
        refine mul_le_mul ?_ (pow_le_pow_left₀ hs (cap_le _ _) _) (by positivity) (by positivity)
        have h3 : 6 * cap ε (x - c₀) * ‖x - c₀‖ ^ 2 ≤ 6 * ε ^ 2 * ε ^ 2 := by gcongr; exact cap_le _ _
        nlinarith [sq_nonneg (cap ε (x - c₀))]
      · rw [indicator_of_notMem hx]
        rw [mem_closedBall, dist_eq_norm, not_le] at hx
        simp [H, cap_eq_zero hε0.le hx.le]
    have hi : Integrable ((closedBall c₀ ε).indicator fun _ => N) :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).2 (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    calc ∫ x in V, H x ≤ ∫ x in V, (closedBall c₀ ε).indicator (fun _ => N) x := integral_mono iH hi.integrableOn h1
      _ ≤ ∫ x, (closedBall c₀ ε).indicator (fun _ => N) x :=
          setIntegral_le_integral hi (Eventually.of_forall fun x => indicator_nonneg (fun _ _ => hN0.le) x)
      _ = A := by rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
  -- the pointwise estimate
  have hpt : ∀ x ∈ V, G.indicator (fun x => a * f x) x ≤ L x + T * B.indicator f x := fun x hxV => by
    classical
    have hs := cap_nonneg R (F x - z₁)
    have he := cap_nonneg ε (x - c₀)
    have hf0 : 0 ≤ f x := sq_nonneg _
    have h1 : G.indicator (fun x => a * f x) x ≤ (m + 3) * R ^ 2 * (cap ε (x - c₀) ^ 3 * cap R (F x - z₁) ^ (m + 1) * f x) := by
      by_cases hx : x ∈ G
      · rw [indicator_of_mem hx]
        obtain ⟨-, h2, h3⟩ := hx
        rw [mem_ball, dist_eq_norm] at h2
        rw [mem_preimage, mem_ball, dist_eq_norm] at h3
        have h4 : ε ^ 2 - ε' ^ 2 ≤ cap ε (x - c₀) := (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) h2.le 2) _).trans (le_max_right _ _)
        have h5 : R ^ 2 - R' ^ 2 ≤ cap R (F x - z₁) := (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) h3.le 2) _).trans (le_max_right _ _)
        have h6 : κ ≤ cap ε (x - c₀) ^ 3 * cap R (F x - z₁) ^ (m + 1) := mul_le_mul (pow_le_pow_left₀ (by nlinarith) h4 _)
          (pow_le_pow_left₀ (by nlinarith) h5 _) (pow_nonneg (by nlinarith) _) (by positivity)
        calc a * f x = (m + 3) * R ^ 2 * (κ * f x) := by rw [ha]; ring
          _ ≤ _ := by gcongr
      · rw [indicator_of_notMem hx]; positivity
    refine h1.trans ((energy_pointwise he (cap_le _ _) hs (cap_le _ _) (sq_nonneg ‖F x - z₁‖) hf0 (d := δ ^ 2)
      (fun h => max_eq_right (by by_contra h'; exact h (max_eq_left (not_le.1 h').le))) (by nlinarith [sq_nonneg δ]) (x ∈ B)
      fun h h' => ⟨hxV, ?_, by rw [mem_preimage, mem_ball, dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hδ.le h'⟩).trans (le_of_eq ?_))
    · by_contra h2
      rw [mem_ball, dist_eq_norm, not_lt] at h2
      exact h (cap_eq_zero hε0.le h2)
    · rw [indicator_apply]
  exact lintegral_le_of_indicator_le hV.measurableSet mG mB inter_subset_left inter_subset_left (fun x => sq_nonneg _)
    ((hF.deriv hV).continuousOn.norm.pow 2) iL ha0 hT0 hA0 (e.trans_le hHle) hpt

end Box

end

end MLC.Quadratic
