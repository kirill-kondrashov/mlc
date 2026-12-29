import MlcUnconditional.JoinTools

/-!
# The inner part of the joining

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the proposition on the joining. No code of Kurik, no result of Jaswal.

* `vert a₀ a₁ t₁`: the vertical stretch that is the identity below `{Im = a₀}` and takes the line `{Im = a₁}` to `{Im = t₁}`; `vert_qc` bounds its dilatation.
* `normInf_of_diffeo`: a diffeomorphism with a bounded dilatation as a quasiconformal map with this bound.
* `lift_eq_translation`: where a map is linear, its lift is a translation.
-/

open Set Filter Topology MeasureTheory NoWanderingDomains
open scoped ComplexConjugate ENNReal Real

namespace MLC.Qc

noncomputable section

/-- The height function of the stretch. -/
def stretch (a₀ a₁ t₁ y : ℝ) : ℝ := if y ≤ a₀ then y else a₀ + (t₁ - a₀) / (a₁ - a₀) * (y - a₀)

/-- The vertical stretch. -/
def vert (a₀ a₁ t₁ : ℝ) (v : ℂ) : ℂ := (v.re : ℂ) + (stretch a₀ a₁ t₁ v.im : ℂ) * Complex.I

section Vert

variable {a₀ a₁ t₁ : ℝ}

lemma stretch_low {y : ℝ} (h : y ≤ a₀) : stretch a₀ a₁ t₁ y = y := ite_eq_left h

lemma stretch_high {y : ℝ} (h : a₀ ≤ y) : stretch a₀ a₁ t₁ y = a₀ + (t₁ - a₀) / (a₁ - a₀) * (y - a₀) := by
  rcases h.lt_or_eq with h1 | h1
  · exact ite_eq_right (not_le.2 h1)
  · rw [← h1, stretch_low le_rfl]; ring

lemma stretch_top (h : a₀ < a₁) : stretch a₀ a₁ t₁ a₁ = t₁ := by
  rw [stretch_high h.le, div_mul_cancel₀ _ (by linarith : a₁ - a₀ ≠ 0)]; ring

lemma strictMono_stretch (h : a₀ < a₁) (ht : a₀ < t₁) : StrictMono (stretch a₀ a₁ t₁) := by
  have hs : 0 < (t₁ - a₀) / (a₁ - a₀) := div_pos (by linarith) (by linarith)
  intro x y hxy
  rcases le_or_gt y a₀ with h1 | h1
  · rw [stretch_low h1, stretch_low (hxy.le.trans h1)]; exact hxy
  · rcases le_or_gt x a₀ with h2 | h2
    · rw [stretch_low h2, stretch_high h1.le]
      have := mul_pos hs (sub_pos.2 h1); linarith
    · rw [stretch_high h2.le, stretch_high h1.le]
      have := mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a₀) hs; linarith

lemma continuous_stretch : Continuous (stretch a₀ a₁ t₁) := by
  refine Continuous.if_le continuous_id (by fun_prop) continuous_id continuous_const fun y hy => ?_
  rw [show y = a₀ from hy]; ring

lemma vert_re_im (v : ℂ) : (vert a₀ a₁ t₁ v).re = v.re ∧ (vert a₀ a₁ t₁ v).im = stretch a₀ a₁ t₁ v.im := by simp [vert]

lemma vert_add (v : ℂ) : vert a₀ a₁ t₁ (v + 2 * π) = vert a₀ a₁ t₁ v + 2 * π := by
  have h1 : (v + 2 * π).im = v.im := by simp
  have h2 : (v + 2 * π).re = v.re + 2 * π := by simp
  unfold vert; rw [h1, h2]; push_cast; ring

/-- **The stretch is quasiconformal.** -/
theorem vert_qc (a₀ a₁ τ₁ τ₂ : ℝ) (h : a₀ < a₁) (hτ : 0 < τ₁) : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ t₁ : ℝ, a₀ < t₁ → τ₁ ≤ (t₁ - a₀) / (a₁ - a₀) → (t₁ - a₀) / (a₁ - a₀) ≤ τ₂ → ∃ β : BeltramiCoeff, IsQCAnalytic (vert a₀ a₁ t₁) β ∧ β.normInf ≤ k := by
  set D : ℝ := max 1 ((1 + τ₂ ^ 2) / (2 * τ₁)) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD2 : 1 + τ₂ ^ 2 ≤ 2 * D * τ₁ := by
    have := le_max_right 1 ((1 + τ₂ ^ 2) / (2 * τ₁))
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hk1 : √((D - 1) / (D + 1)) < 1 := by rw [Real.sqrt_lt' one_pos, div_lt_iff₀ (by linarith)]; linarith
  refine ⟨√((D - 1) / (D + 1)), Real.sqrt_nonneg _, hk1, fun t₁ ht h1 h2 => ?_⟩
  set τ := (t₁ - a₀) / (a₁ - a₀) with hτdef
  have hm := strictMono_stretch h ht
  have hc : Continuous (vert a₀ a₁ t₁) := by
    have := continuous_stretch (a₀ := a₀) (a₁ := a₁) (t₁ := t₁)
    unfold vert; fun_prop
  have hi : Function.Injective (vert a₀ a₁ t₁) := fun v w e => by
    obtain ⟨r1, i1⟩ := vert_re_im (a₀ := a₀) (a₁ := a₁) (t₁ := t₁) v
    obtain ⟨r2, i2⟩ := vert_re_im (a₀ := a₀) (a₁ := a₁) (t₁ := t₁) w
    rw [e, r2] at r1; rw [e, i2] at i1
    exact Complex.ext r1.symm (hm.injective i1.symm)
  have hp : ∀ R : ℝ, ∃ C : ℝ, ∀ v, ‖vert a₀ a₁ t₁ v‖ ≤ R → ‖v‖ ≤ C := fun R => by
    refine ⟨|R| + (|a₀| + |R| + (|R| + |a₀|) / τ), fun v hv => ?_⟩
    obtain ⟨r1, i1⟩ := vert_re_im (a₀ := a₀) (a₁ := a₁) (t₁ := t₁) v
    have q1 := (Complex.abs_re_le_norm _).trans (hv.trans (le_abs_self R))
    have q2 := (Complex.abs_im_le_norm _).trans (hv.trans (le_abs_self R))
    rw [r1] at q1; rw [i1] at q2
    have hτ0 : 0 < τ := hτ.trans_le h1
    have p0 : 0 ≤ (|R| + |a₀|) / τ := by positivity
    have n2 : |v.im| ≤ |a₀| + |R| + (|R| + |a₀|) / τ := by
      rcases le_or_gt v.im a₀ with h3 | h3
      · rw [stretch_low h3] at q2; linarith [abs_nonneg a₀]
      · rw [stretch_high h3.le, ← hτdef] at q2
        have h4 : v.im - a₀ ≤ (|R| + |a₀|) / τ := by
          rw [le_div_iff₀ hτ0]; linarith [(abs_le.1 q2).2, neg_abs_le a₀]
        rw [abs_le]; constructor <;> linarith [neg_abs_le a₀, le_abs_self a₀, abs_nonneg R]
    exact (Complex.norm_le_abs_re_add_abs_im v).trans (add_le_add q1 n2)
  refine isQCAnalytic_of_off_lines (isHomeomorph_of_proper hc hi hp) (finite_singleton a₀) (Real.sqrt_nonneg _) hk1 fun v hv => ?_
  have hv0 : v.im ≠ a₀ := hv
  have key : ∀ s : ℝ, HasDerivAt (stretch a₀ a₁ t₁) s v.im → 0 < s → 1 + s ^ 2 ≤ 2 * D * s → DifferentiableAt ℝ (vert a₀ a₁ t₁) v ∧ dz (vert a₀ a₁ t₁) v ≠ 0 ∧ ‖dzbar (vert a₀ a₁ t₁) v‖ ≤ √((D - 1) / (D + 1)) * ‖dz (vert a₀ a₁ t₁) v‖ := fun s hs s0 hsD => by
    have d1 : HasFDerivAt (fun w : ℂ => w.re) ((1 : ℝ) • Complex.reCLM + (0 : ℝ) • Complex.imCLM) v := hasFDerivAt_comp_re (f := fun x => x) (hasDerivAt_id _)
    have d2 : HasFDerivAt (vert a₀ a₁ t₁) (linC 1 0 0 s) v := hasFDerivAt_linC d1 (hasFDerivAt_comp_im hs)
    obtain ⟨b1, b2⟩ := dilatation_le d2 (by linarith) hD1 (by linarith)
    exact ⟨d2.differentiableAt, b1, b2⟩
  rcases lt_or_gt_of_ne hv0 with h3 | h3
  · refine key 1 ((hasDerivAt_id _).congr_of_eventuallyEq ?_) one_pos (by linarith)
    filter_upwards [Iio_mem_nhds h3] with y hy using stretch_low (le_of_lt hy)
  · refine key τ ?_ (hτ.trans_le h1) ?_
    · have d : HasDerivAt (fun y => a₀ + τ * (y - a₀)) τ v.im := ((((hasDerivAt_id v.im).sub_const a₀).const_mul τ).const_add a₀).congr_deriv (mul_one τ)
      refine d.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h3] with y hy using stretch_high (le_of_lt hy)
    · have e1 : τ ^ 2 ≤ τ₂ ^ 2 := pow_le_pow_left₀ (hτ.trans_le h1).le h2 2
      have e2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * D)
      linarith

end Vert

/-- **A diffeomorphism with a bounded dilatation.** -/
lemma normInf_of_diffeo {H : ℂ → ℂ} {k : ℝ} (h : IsDiffeo H k) (hk0 : 0 ≤ k) : ∃ b : BeltramiCoeff, IsQCAnalytic H b ∧ b.normInf ≤ k := by
  obtain ⟨b, hb⟩ := h.exists_isQCAnalytic
  refine ⟨b, hb, ENNReal.toReal_le_of_le_ofReal hk0 (eLpNormEssSup_le_of_ae_bound ?_)⟩
  filter_upwards [hb.2.2] with z hz
  have h1 := h.le z
  rw [hz, norm_mul] at h1
  exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 (h.ne z))

/-- **Where a map is linear, its lift is a translation.** -/
lemma lift_eq_translation {f F : ℂ → ℂ} (hF : Continuous F) (hf : ∀ v, ex (F v) = f (ex v)) {A : ℂ} (hA : A ≠ 0) {t : ℝ} (hlin : ∀ z, Real.exp t ≤ ‖z‖ → f z = A * z) : ∃ c : ℂ, c.im = Real.log ‖A‖ ∧ ∀ v : ℂ, t ≤ v.im → F v = v + c := by
  set κ := Complex.I * Complex.log A with hκ
  have hκA : ex κ = A := ex_surj hA
  set S : Set ℂ := {v | t ≤ v.im} with hS
  have hSc : Convex ℝ S := convex_halfSpace_im_ge t
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hSc.isPreconnected
  obtain ⟨n, hn⟩ := MLC.Foundations.Wind.continuous_log_unique (X := S) (L₁ := fun v : S => -Complex.I * F v) (L₂ := fun v : S => -Complex.I * ((v : ℂ) + κ)) (by fun_prop) (by fun_prop) fun v => by
    show ex (F v) = ex ((v : ℂ) + κ)
    rw [hf, ex_add, hκA, hlin _ (by rw [norm_ex]; exact Real.exp_le_exp.2 v.2), mul_comm]
  refine ⟨κ - n * (2 * π), ?_, fun v hv => ?_⟩
  · have h1 : (κ - n * (2 * π)).im = κ.im := by
      have : ((n : ℂ) * (2 * π)) = ((n * (2 * π) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rw [h1, hκ]; simp [Complex.log_re]
  · have h1 : -Complex.I * F v = -Complex.I * (v + κ) + n * (2 * π * Complex.I) := hn ⟨v, hv⟩
    refine mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) ?_
    rw [h1]; ring

lemma QuasiSym.mono_const {u : ℝ → ℝ} {M M' : ℝ} (h : QuasiSym u M) (hM : M ≤ M') : QuasiSym u M' where
  cont := h.cont
  mono := h.mono
  le := fun x t ht => (h.le x t ht).trans (mul_le_mul_of_nonneg_right hM (sub_nonneg.2 (h.mono.monotone (by linarith))))
  ge := fun x t ht => (h.ge x t ht).trans (mul_le_mul_of_nonneg_right hM (sub_nonneg.2 (h.mono.monotone (by linarith))))

lemma quasiSym_translation (c : ℝ) : QuasiSym (fun x => x + c) 1 where
  cont := by fun_prop
  mono := fun x y h => by show x + c < y + c; linarith
  le := fun x t _ => by show x + t + c - (x + c) ≤ 1 * (x + c - (x - t + c)); linarith
  ge := fun x t _ => by show x + c - (x - t + c) ≤ 1 * (x + t + c - (x + c)); linarith

end

end MLC.Qc
