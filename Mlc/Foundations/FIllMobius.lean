import Mlc.Research.QuasiInvariance
import Mlc.Research.RoundAnnulus

/-!
# The modulus of the unit disc minus an off-centre disc

The disc automorphism `φ_s(z) = (z − s)/(1 − s z)` (`s` real, `|s| < 1`) carries the closed disc
`E(s, r) = B̄(c, ρ)` with

  `c = s (1 − r²) / (1 − r² s²)`,   `ρ = r (1 − s²) / (1 − r² s²)`

onto the closed disc `B̄(0, r)` (the Apollonius identity
`|z − s|² − r² |1 − s z|² = (1 − r² s²)(|z − c|² − ρ²)`, `apollonius_identity`), and the unit disc
onto itself. The conformal invariance of the extremal width of separating loops
(`extWidth_loopFamily_le_map` of `QuasiInvariance.lean` for an embedding of dilatation `1`, applied
to `φ_s` and to its inverse `φ_{−s}`) and the modulus of the round annulus
(`extWidth_loopFamily_round_open`) give:

* **Theorem `extWidth_disc_diff_apollo`**: the modulus of `𝔻 ∖ E(s, r)` (the extremal width of the
  `C¹` loops of `𝔻 ∖ E(s,r)` that separate `E(s,r)` from `∂𝔻`) is exactly `log (1/r) / 2π`.

This is the classical computation of the modulus of a non-concentric annulus bounded by two circles
(Ahlfors, *Conformal invariants*, §4-1 and §1-2: a Möbius map makes the circles concentric).
-/

namespace MLC.Foundations.Ill

open MeasureTheory ENNReal Set Metric Real MLC.Research

noncomputable section

/-- The disc automorphism `φ_s(z) = (z − s)/(1 − s z)` for a real `s`. -/
def mobius (s : ℝ) (z : ℂ) : ℂ := (z - s) / (1 - s * z)

/-- The centre of the disc `φ_s⁻¹(B̄(0, r))`. -/
def apolloCenter (s r : ℝ) : ℝ := s * (1 - r ^ 2) / (1 - r ^ 2 * s ^ 2)

/-- The radius of the disc `φ_s⁻¹(B̄(0, r))`. -/
def apolloRadius (s r : ℝ) : ℝ := r * (1 - s ^ 2) / (1 - r ^ 2 * s ^ 2)

/-- The disc `E(s, r) = φ_s⁻¹(B̄(0, r))`. -/
def apolloDisc (s r : ℝ) : Set ℂ := closedBall (apolloCenter s r : ℂ) (apolloRadius s r)

section Algebra

variable {s r : ℝ}

lemma one_sub_sq_mul_pos (hs : |s| < 1) (hr : r < 1) (hr0 : 0 ≤ r) : 0 < 1 - r ^ 2 * s ^ 2 := by
  have h1 : s ^ 2 < 1 := by
    have := sq_abs s
    nlinarith [abs_nonneg s]
  have h2 : r ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg r, sq_nonneg s]

lemma sq_lt_one_of_abs (hs : |s| < 1) : s ^ 2 < 1 := by
  have := sq_abs s
  nlinarith [abs_nonneg s]

lemma apolloCenter_mul (hd : 1 - r ^ 2 * s ^ 2 ≠ 0) :
    apolloCenter s r * (1 - r ^ 2 * s ^ 2) = s * (1 - r ^ 2) := div_mul_cancel₀ _ hd

lemma apolloRadius_mul (hd : 1 - r ^ 2 * s ^ 2 ≠ 0) :
    apolloRadius s r * (1 - r ^ 2 * s ^ 2) = r * (1 - s ^ 2) := div_mul_cancel₀ _ hd

lemma apollo_aux (hd : 1 - r ^ 2 * s ^ 2 ≠ 0) :
    apolloCenter s r * (s * (1 - r ^ 2)) - apolloRadius s r * (r * (1 - s ^ 2)) = s ^ 2 - r ^ 2 := by
  have hc := apolloCenter_mul hd
  have hρ := apolloRadius_mul hd
  have h : (1 - r ^ 2 * s ^ 2) * (apolloCenter s r * (s * (1 - r ^ 2)) -
      apolloRadius s r * (r * (1 - s ^ 2)) - (s ^ 2 - r ^ 2)) = 0 := by
    linear_combination (s * (1 - r ^ 2)) * hc - (r * (1 - s ^ 2)) * hρ
  have := (mul_eq_zero.1 h).resolve_left hd
  linarith

/-- **The Apollonius identity.** -/
lemma apollonius_identity (hd : 1 - r ^ 2 * s ^ 2 ≠ 0) (z : ℂ) :
    ‖z - s‖ ^ 2 - r ^ 2 * ‖1 - s * z‖ ^ 2 =
      (1 - r ^ 2 * s ^ 2) * (‖z - (apolloCenter s r : ℂ)‖ ^ 2 - apolloRadius s r ^ 2) := by
  have hc := apolloCenter_mul hd
  have hρ := apolloRadius_mul hd
  have h3 := apollo_aux hd
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im]
  linear_combination (2 * z.re - apolloCenter s r) * hc + apolloRadius s r * hρ - h3

/-- The identity with `r = 1`: `|z − s|² − |1 − s z|² = (1 − s²)(|z|² − 1)`. -/
lemma unit_identity (z : ℂ) :
    ‖z - s‖ ^ 2 - ‖1 - s * z‖ ^ 2 = (1 - s ^ 2) * (‖z‖ ^ 2 - 1) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im]
  ring

lemma apolloRadius_nonneg (hs : |s| < 1) (hr0 : 0 ≤ r) (hr : r < 1) : 0 ≤ apolloRadius s r := by
  unfold apolloRadius
  have h1 := one_sub_sq_mul_pos hs hr hr0
  have h2 := sq_lt_one_of_abs hs
  exact div_nonneg (mul_nonneg hr0 (by linarith)) h1.le

/-- **`φ_s` carries `E(s, r)` onto `B̄(0, r)`**: `|φ_s z| ≤ r ↔ z ∈ E(s, r)` when `1 − s z ≠ 0`. -/
lemma norm_mobius_le_iff (hs : |s| < 1) (hr0 : 0 ≤ r) (hr : r < 1) {z : ℂ}
    (hz : 1 - (s : ℂ) * z ≠ 0) : ‖mobius s z‖ ≤ r ↔ z ∈ apolloDisc s r := by
  have hpos := one_sub_sq_mul_pos hs hr hr0
  have hid := apollonius_identity hpos.ne' z
  have hn : 0 < ‖1 - (s : ℂ) * z‖ := norm_pos_iff.2 hz
  have hρ := apolloRadius_nonneg hs hr0 hr
  unfold mobius apolloDisc
  rw [norm_div, div_le_iff₀ hn, mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr0 hn.le),
    ← sq_le_sq₀ (norm_nonneg _) hρ]
  constructor
  · intro h
    have : (1 - r ^ 2 * s ^ 2) * (‖z - (apolloCenter s r : ℂ)‖ ^ 2 - apolloRadius s r ^ 2) ≤ 0 := by
      rw [← hid]; nlinarith
    nlinarith
  · intro h
    have : ‖z - s‖ ^ 2 - r ^ 2 * ‖1 - s * z‖ ^ 2 ≤ 0 := by
      rw [hid]; exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
    nlinarith

/-- `φ_s` preserves the unit disc: `|φ_s z| < 1 ↔ |z| < 1` when `1 − s z ≠ 0`. -/
lemma norm_mobius_lt_one_iff (hs : |s| < 1) {z : ℂ} (hz : 1 - (s : ℂ) * z ≠ 0) :
    ‖mobius s z‖ < 1 ↔ ‖z‖ < 1 := by
  have hid := unit_identity (s := s) z
  have hn : 0 < ‖1 - (s : ℂ) * z‖ := norm_pos_iff.2 hz
  have hs2 := sq_lt_one_of_abs hs
  unfold mobius
  rw [norm_div, div_lt_iff₀ hn, one_mul,
    ← sq_lt_sq₀ (norm_nonneg _) hn.le, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  constructor
  · intro h
    by_contra h'
    nlinarith
  · intro h
    nlinarith

/-- The disc `E(s, r)` lies in the unit disc. -/
lemma apolloDisc_subset_ball (hs : |s| < 1) (hr0 : 0 ≤ r) (hr : r < 1) :
    apolloDisc s r ⊆ ball (0 : ℂ) 1 := by
  intro z hz
  have hpos := one_sub_sq_mul_pos hs hr hr0
  have hid := apollonius_identity hpos.ne' z
  have hid1 := unit_identity (s := s) z
  have hs2 := sq_lt_one_of_abs hs
  have hρ := apolloRadius_nonneg hs hr0 hr
  have hz' : ‖z - (apolloCenter s r : ℂ)‖ ^ 2 ≤ apolloRadius s r ^ 2 := by
    have : ‖z - (apolloCenter s r : ℂ)‖ ≤ apolloRadius s r := by
      rw [apolloDisc, mem_closedBall, dist_eq_norm] at hz; exact hz
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hle : ‖z - s‖ ^ 2 ≤ r ^ 2 * ‖1 - s * z‖ ^ 2 := by
    have : (1 - r ^ 2 * s ^ 2) * (‖z - (apolloCenter s r : ℂ)‖ ^ 2 - apolloRadius s r ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
    linarith
  rw [mem_ball_zero_iff]
  by_contra h
  push Not at h
  have h1 : 1 ≤ ‖z‖ ^ 2 := by nlinarith
  have hr2 : r ^ 2 < 1 := by nlinarith
  have h3 : ‖1 - (s : ℂ) * z‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖1 - (s : ℂ) * z‖]
  have h4 : ‖z - s‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖1 - (s : ℂ) * z‖]
  have h5 : z = s := by
    have : ‖z - s‖ = 0 := by nlinarith [norm_nonneg (z - s)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  rw [h5, Complex.norm_real, Real.norm_eq_abs] at h
  linarith

/-- `φ_{−s} ∘ φ_s = id` where `1 − s z ≠ 0`. -/
lemma mobius_neg_mobius (hs : |s| < 1) {z : ℂ} (hz : 1 - (s : ℂ) * z ≠ 0) :
    mobius (-s) (mobius s z) = z := by
  have hs2 : (1 : ℂ) - (s : ℂ) ^ 2 ≠ 0 := by
    have : (1 : ℝ) - s ^ 2 ≠ 0 := (sub_pos.2 (sq_lt_one_of_abs hs)).ne'
    exact_mod_cast this
  unfold mobius
  push_cast
  rw [sub_neg_eq_add, neg_mul, sub_neg_eq_add]
  have e1 : (z - s) / (1 - s * z) + (s : ℂ) = z * (1 - s ^ 2) / (1 - s * z) := by
    rw [div_add' _ _ _ hz]; congr 1; ring
  have e2 : 1 + (s : ℂ) * ((z - s) / (1 - s * z)) = (1 - s ^ 2) / (1 - s * z) := by
    rw [mul_div_assoc', add_div' _ _ _ hz]; congr 1; ring
  rw [e1, e2, div_div_div_cancel_right₀ hz, mul_div_cancel_right₀ z hs2]

/-- `φ_s ∘ φ_{−s} = id` where `1 + s w ≠ 0`. -/
lemma mobius_mobius_neg (hs : |s| < 1) {w : ℂ} (hw : 1 + (s : ℂ) * w ≠ 0) :
    mobius s (mobius (-s) w) = w := by
  have h := mobius_neg_mobius (s := -s) (by rwa [abs_neg]) (z := w) (by push_cast; simpa using hw)
  rwa [neg_neg] at h

/-- The radius of the disc of holomorphy of `φ_s` used below. -/
def holRadius (s : ℝ) : ℝ := 2 / (1 + |s|)

lemma one_lt_holRadius (hs : |s| < 1) : 1 < holRadius s := by
  unfold holRadius
  rw [lt_div_iff₀ (by positivity)]
  linarith

lemma one_sub_mul_ne_zero (hs : |s| < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (holRadius s)) :
    1 - (s : ℂ) * z ≠ 0 := by
  rw [mem_ball_zero_iff, holRadius, lt_div_iff₀ (by positivity)] at hz
  intro h
  have h1 : (s : ℂ) * z = 1 := by linear_combination -h
  have h2 : ‖(s : ℂ) * z‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
  nlinarith [abs_nonneg s, norm_nonneg z]

lemma holRadius_neg (s : ℝ) : holRadius (-s) = holRadius s := by simp [holRadius]

end Algebra

section Analysis

variable {s : ℝ}

lemma hasDerivAt_mobius {z : ℂ} (hz : 1 - (s : ℂ) * z ≠ 0) :
    HasDerivAt (mobius s) ((1 - (s : ℂ) ^ 2) / (1 - s * z) ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ => w - s) 1 z := (hasDerivAt_id z).sub_const _
  have h2 : HasDerivAt (fun w : ℂ => 1 - (s : ℂ) * w) (-(s : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (s : ℂ)).const_sub 1
  have h := h1.div h2 hz
  refine h.congr_deriv ?_
  ring

lemma measurable_mobius (s : ℝ) : Measurable (mobius s) := by
  unfold mobius
  fun_prop

/-- **`φ_s` is a conformal embedding of the disc `B(0, 2/(1+|s|))`**, a neighbourhood of the
closed unit disc. -/
lemma qcEmbedding_mobius (hs : |s| < 1) :
    QcEmbedding (ball (0 : ℂ) (holRadius s)) (mobius s) 1 := by
  refine QcEmbedding.of_holomorphic isOpen_ball (fun z hz => ?_) (fun z hz w hw hzw => ?_)
    (fun z hz => ?_)
  · exact (hasDerivAt_mobius (one_sub_mul_ne_zero hs hz)).differentiableAt.differentiableWithinAt
  · rw [← mobius_neg_mobius hs (one_sub_mul_ne_zero hs hz),
      ← mobius_neg_mobius hs (one_sub_mul_ne_zero hs hw), hzw]
  · rw [(hasDerivAt_mobius (one_sub_mul_ne_zero hs hz)).deriv]
    have hs2 : (1 : ℂ) - (s : ℂ) ^ 2 ≠ 0 := by
      have : (1 : ℝ) - s ^ 2 ≠ 0 := (sub_pos.2 (sq_lt_one_of_abs hs)).ne'
      exact_mod_cast this
    exact div_ne_zero hs2 (pow_ne_zero 2 (one_sub_mul_ne_zero hs hz))

end Analysis

/-- The family of the `C¹` loops of `𝔻 ∖ K` that separate `K` from `∂𝔻`: its extremal width is
the modulus of the annulus `𝔻 ∖ K` (`RoundAnnulus.lean`). -/
def discLoops (K : Set ℂ) : Set (Measure ℂ) := loopFamily (ball (0 : ℂ) 1 \ K) K (ball (0 : ℂ) 1)

/-- The modulus of `𝔻 ∖ K`. -/
def discModulus (K : Set ℂ) : ℝ≥0∞ := extWidth volume (discLoops K)

/-- A larger compact set has a smaller modulus. -/
lemma discModulus_anti {K K' : Set ℂ} (h : K ⊆ K') : discModulus K' ≤ discModulus K :=
  extWidth_mono (loopFamily_mono (sdiff_subset_sdiff_right h) h subset_rfl)

/-- **The modulus of the unit disc minus the off-centre disc `E(s, r)` is `log (1/r) / 2π`.** -/
theorem discModulus_apolloDisc {s r : ℝ} (hs : |s| < 1) (hr0 : 0 < r) (hr : r < 1) :
    discModulus (apolloDisc s r) = ENNReal.ofReal (Real.log (1 / r) / (2 * π)) := by
  have hround := extWidth_loopFamily_round_open (c := (0 : ℂ)) hr0 hr
  have hR := one_lt_holRadius hs
  have hRn := one_lt_holRadius (s := -s) (by rwa [abs_neg])
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hEsub := apolloDisc_subset_ball hs hr0.le hr
  have hball : ∀ {t : ℝ}, 1 < holRadius t → ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      z ∈ ball (0 : ℂ) (holRadius t) := fun h z hz => ball_subset_ball h.le hz
  unfold discModulus discLoops
  refine le_antisymm ?_ ?_
  · -- `φ_s` carries the loops of `𝔻 ∖ E` to loops of the round annulus
    rw [← hround]
    have h := extWidth_loopFamily_le_map (qcEmbedding_mobius hs) one_pos (measurable_mobius s)
      (A := ball (0 : ℂ) 1 \ apolloDisc s r) (K := apolloDisc s r) (O := ball (0 : ℂ) 1)
      (A' := ball (0 : ℂ) 1 \ closedBall 0 r) (K' := closedBall 0 r) (O' := ball (0 : ℂ) 1)
      isOpen_ball (by rw [hcl]; exact isCompact_closedBall 0 1)
      (by rw [hcl]; exact closedBall_subset_ball hR)
      (fun z hz => hball hR hz.1) (Or.inl hEsub) ?_ ?_ ?_
    · simpa using h
    · rintro _ ⟨z, ⟨hz1, hzE⟩, rfl⟩
      have hd := one_sub_mul_ne_zero hs (hball hR hz1)
      refine ⟨mem_ball_zero_iff.2 ((norm_mobius_lt_one_iff hs hd).2 (mem_ball_zero_iff.1 hz1)),
        fun hw => hzE ?_⟩
      exact (norm_mobius_le_iff hs hr0.le hr hd).1 (mem_closedBall_zero_iff.1 hw)
    · intro w hw
      have hw' := mem_closedBall_zero_iff.1 hw
      have hw1 : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (lt_of_le_of_lt hw' hr)
      have hdw : 1 - ((-s : ℝ) : ℂ) * w ≠ 0 :=
        one_sub_mul_ne_zero (by rwa [abs_neg]) (hball hRn hw1)
      have hdw' : 1 + (s : ℂ) * w ≠ 0 := by push_cast at hdw; simpa using hdw
      have hz1 : mobius (-s) w ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.2 ((norm_mobius_lt_one_iff (by rwa [abs_neg]) hdw).2
          (mem_ball_zero_iff.1 hw1))
      have hd := one_sub_mul_ne_zero hs (hball hR hz1)
      refine ⟨mobius (-s) w, (norm_mobius_le_iff hs hr0.le hr hd).1 ?_, mobius_mobius_neg hs hdw'⟩
      rw [mobius_mobius_neg hs hdw']
      exact hw'
    · rintro _ ⟨z, hz1, rfl⟩
      exact mem_ball_zero_iff.2 ((norm_mobius_lt_one_iff hs
        (one_sub_mul_ne_zero hs (hball hR hz1))).2 (mem_ball_zero_iff.1 hz1))
  · -- `φ_{−s}` carries the loops of the round annulus to loops of `𝔻 ∖ E`
    rw [← hround]
    have hs' : |-s| < 1 := by rwa [abs_neg]
    have h := extWidth_loopFamily_le_map (qcEmbedding_mobius hs') one_pos (measurable_mobius (-s))
      (A := ball (0 : ℂ) 1 \ closedBall 0 r) (K := closedBall 0 r) (O := ball (0 : ℂ) 1)
      (A' := ball (0 : ℂ) 1 \ apolloDisc s r) (K' := apolloDisc s r) (O' := ball (0 : ℂ) 1)
      isOpen_ball (by rw [hcl]; exact isCompact_closedBall 0 1)
      (by rw [hcl]; exact closedBall_subset_ball hRn)
      (fun z hz => hball hRn hz.1) (Or.inl (closedBall_subset_ball hr)) ?_ ?_ ?_
    · simpa using h
    · rintro _ ⟨w, ⟨hw1, hwr⟩, rfl⟩
      have hdw : 1 - ((-s : ℝ) : ℂ) * w ≠ 0 := one_sub_mul_ne_zero hs' (hball hRn hw1)
      have hdw' : 1 + (s : ℂ) * w ≠ 0 := by push_cast at hdw; simpa using hdw
      have hz1 : mobius (-s) w ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.2 ((norm_mobius_lt_one_iff hs' hdw).2 (mem_ball_zero_iff.1 hw1))
      refine ⟨hz1, fun hE => hwr ?_⟩
      have hd := one_sub_mul_ne_zero hs (hball hR hz1)
      have := (norm_mobius_le_iff hs hr0.le hr hd).2 hE
      rw [mobius_mobius_neg hs hdw'] at this
      exact mem_closedBall_zero_iff.2 this
    · intro z hz
      have hz1 := hEsub hz
      have hd := one_sub_mul_ne_zero hs (hball hR hz1)
      exact ⟨mobius s z, mem_closedBall_zero_iff.2 ((norm_mobius_le_iff hs hr0.le hr hd).2 hz),
        mobius_neg_mobius hs hd⟩
    · rintro _ ⟨w, hw1, rfl⟩
      exact mem_ball_zero_iff.2 ((norm_mobius_lt_one_iff hs'
        (one_sub_mul_ne_zero hs' (hball hRn hw1))).2 (mem_ball_zero_iff.1 hw1))

end

end MLC.Foundations.Ill
