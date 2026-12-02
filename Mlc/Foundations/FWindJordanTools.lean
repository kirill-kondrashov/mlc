import Mlc.Foundations.FWindJordanSeg
/-!
# Tools for the separation half of the Jordan curve theorem

Notation and elementary facts for `FWindJordanCore`:

* the lens `lens = {z : |z - 1| ≤ 2, |z + 1| ≤ 2}`, containing every Jordan curve normalized so
  that `±1` realize its diameter; its points satisfy `|Re z| ≤ 1`, `|Im z| ≤ 7/4`, `|z| ≤ 2`,
  and the only points with `|Re z| = 1` are `±1`;
* `OffExt w`: `w` is off the two real segments `[-4, -1]` and `[1, 4]`;
* `not_avoid` (the interleaved chords lemma in the form used by Maehara): a path from `-4i` to
  `4i` in the closed disc of radius `4`, off the two segments, meets every path in the lens from
  `-1` to `1`;
* sub-paths `subpath γ t₁ t₂` and the segment lemmas `forall_segPath`, `norm_segPath_le`.
-/

open Complex Set Topology Metric
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

/-- The lens `{z : |z - 1| ≤ 2, |z + 1| ≤ 2}`. -/
def lens : Set ℂ := {z | ‖z - 1‖ ≤ 2 ∧ ‖z + 1‖ ≤ 2}

theorem sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]; ring

theorem lens_facts {z : ℂ} (hz : z ∈ lens) :
    |z.re| ≤ 1 ∧ |z.im| ≤ 7 / 4 ∧ ‖z‖ ≤ 2 ∧ (|z.re| = 1 → z = 1 ∨ z = -1) := by
  obtain ⟨h1, h2⟩ := hz
  have e1 : (z.re - 1) ^ 2 + z.im ^ 2 ≤ 4 := by
    have := sq_norm_eq (z - 1); simp only [sub_re, one_re, sub_im, one_im, sub_zero] at this
    nlinarith [norm_nonneg (z - 1)]
  have e2 : (z.re + 1) ^ 2 + z.im ^ 2 ≤ 4 := by
    have := sq_norm_eq (z + 1); simp only [add_re, one_re, add_im, one_im, add_zero] at this
    nlinarith [norm_nonneg (z + 1)]
  have hre : |z.re| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg z.im]
  refine ⟨hre, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg z.re]
  · have : ‖z‖ ^ 2 ≤ 4 := by rw [sq_norm_eq]; nlinarith
    nlinarith [norm_nonneg z]
  · intro h
    have him : z.im = 0 := by
      rcases abs_eq (zero_le_one) |>.mp h with h' | h' <;> rw [h'] at e1 e2 <;> nlinarith
    rcases abs_eq (zero_le_one) |>.mp h with h' | h'
    · left; exact Complex.ext (by simp [h']) (by simp [him])
    · right; exact Complex.ext (by simp [h']) (by simp [him])

/-- `w` lies off the real segments `[-4, -1]` and `[1, 4]`. -/
def OffExt (w : ℂ) : Prop := w.im ≠ 0 ∨ |w.re| < 1

theorem offExt_of {w : ℂ} (hre : |w.re| ≤ 1) (h1 : w ≠ 1) (h2 : w ≠ -1) : OffExt w := by
  by_contra h
  simp only [OffExt, not_or, not_not, not_lt] at h
  have hr : |w.re| = 1 := le_antisymm hre h.2
  rcases abs_eq (zero_le_one) |>.mp hr with h' | h'
  · exact h1 (Complex.ext (by simp [h']) (by simp [h.1]))
  · exact h2 (Complex.ext (by simp [h']) (by simp [h.1]))

theorem segPath_eq (a b : ℂ) (t : 𝕀) :
    segPath a b t = (1 - (t : ℝ)) * a + (t : ℝ) * b := by
  rw [segPath_apply]; ring

theorem norm_segPath_le {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (t : 𝕀) :
    ‖segPath a b t‖ ≤ r := by
  rw [segPath_eq]
  have h0 := t.2.1; have h1 := t.2.2
  rw [show (1 - ((t : ℝ) : ℂ)) = ((1 - (t : ℝ) : ℝ) : ℂ) by push_cast; ring]
  calc ‖((1 - (t : ℝ) : ℝ) : ℂ) * a + ((t : ℝ) : ℂ) * b‖
      ≤ ‖((1 - (t : ℝ) : ℝ) : ℂ) * a‖ + ‖((t : ℝ) : ℂ) * b‖ := norm_add_le _ _
    _ = (1 - t) * ‖a‖ + t * ‖b‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg h0]
    _ ≤ (1 - t) * r + t * r := by gcongr ; linarith
    _ = r := by ring

/-- Points of a segment between two points of the imaginary axis. -/
theorem segPath_imag (y₁ y₂ : ℝ) (t : 𝕀) :
    (segPath ((y₁ : ℂ) * I) ((y₂ : ℂ) * I) t).re = 0 ∧
      min y₁ y₂ ≤ (segPath ((y₁ : ℂ) * I) ((y₂ : ℂ) * I) t).im ∧
      (segPath ((y₁ : ℂ) * I) ((y₂ : ℂ) * I) t).im ≤ max y₁ y₂ := by
  have hre : (segPath ((y₁ : ℂ) * I) ((y₂ : ℂ) * I) t).re = 0 := by
    rw [segPath_apply]
    simp only [add_re, mul_re, ofReal_re, I_re, ofReal_im, I_im, sub_re, sub_im]; ring
  have him : (segPath ((y₁ : ℂ) * I) ((y₂ : ℂ) * I) t).im = y₁ + t * (y₂ - y₁) := by
    rw [segPath_apply]
    simp only [add_im, mul_im, ofReal_re, I_re, ofReal_im, I_im, sub_re, sub_im, mul_re]; ring
  rw [him]
  have h0 := t.2.1; have h1 := t.2.2
  refine ⟨hre, ?_, ?_⟩
  · rcases le_total y₁ y₂ with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · rcases le_total y₁ y₂ with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith

/-- A point of the imaginary axis is `(Im z) i`. -/
theorem eq_im_mul_I {z : ℂ} (hz : z.re = 0) : z = (z.im : ℂ) * I :=
  Complex.ext (by simp [hz]) (by simp)

/-- The sub-path of `γ` from `γ t₁` to `γ t₂`. -/
def subpath {x y : ℂ} (γ : Path x y) (t₁ t₂ : 𝕀) : Path (γ t₁) (γ t₂) where
  toFun u := γ ⟨(t₁ : ℝ) + u * ((t₂ : ℝ) - t₁), by
    obtain ⟨a1, a2⟩ := t₁.2; obtain ⟨b1, b2⟩ := t₂.2; obtain ⟨c1, c2⟩ := u.2
    constructor <;> nlinarith [mul_nonneg c1 b1, mul_nonneg (sub_nonneg.mpr c2) a1,
      mul_nonneg c1 (sub_nonneg.mpr b2), mul_nonneg (sub_nonneg.mpr c2) (sub_nonneg.mpr a2)]⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem subpath_mem {x y : ℂ} (γ : Path x y) (t₁ t₂ : 𝕀) (u : 𝕀) :
    ∃ v : 𝕀, min (t₁ : ℝ) t₂ ≤ v ∧ (v : ℝ) ≤ max (t₁ : ℝ) t₂ ∧ subpath γ t₁ t₂ u = γ v := by
  refine ⟨_, ?_, ?_, rfl⟩ <;> simp only <;> have := u.2.1 <;> have := u.2.2
  · rcases le_total (t₁ : ℝ) t₂ with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · rcases le_total (t₁ : ℝ) t₂ with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith

theorem ePt_three_pi_div_two : ePt (3 * π / 2) = -I := by
  have : ePt (3 * π / 2) = exp ((3 * π / 2 : ℝ) * I) := rfl
  rw [this, exp_mul_I]
  have hc : Real.cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hs : Real.sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [← ofReal_cos, ← ofReal_sin, hc, hs]; simp

theorem ePt_five_pi_div_two : ePt (5 * π / 2) = I := by
  have : ePt (5 * π / 2) = exp ((5 * π / 2 : ℝ) * I) := rfl
  rw [this, exp_mul_I]
  have hc : Real.cos (5 * π / 2) = 0 := by
    rw [show 5 * π / 2 = π / 2 + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi_div_two]
  have hs : Real.sin (5 * π / 2) = 1 := by
    rw [show 5 * π / 2 = π / 2 + 2 * π by ring, Real.sin_add_two_pi, Real.sin_pi_div_two]
  rw [← ofReal_cos, ← ofReal_sin, hc, hs]; simp

theorem ePt_two_pi : ePt (2 * π) = 1 := by
  rw [show 2 * π = 0 + 2 * π by ring, ePt_add_two_pi, ePt_zero]

/-- **The interleaved chords lemma in Maehara's form**: a path from `-4i` to `4i` in the closed
disc of radius `4` that stays off the real segments `[-4,-1]`, `[1,4]` meets every path in the
lens from `-1` to `1`. -/
theorem not_avoid (J : Path (-1 : ℂ) 1) (hJ : ∀ t, J t ∈ lens)
    (P : Path (-((4 : ℝ) : ℂ) * I) (((4 : ℝ) : ℂ) * I)) (hP4 : ∀ t, ‖P t‖ ≤ 4)
    (hPext : ∀ t, OffExt (P t)) (hPJ : ∀ t s, P t ≠ J s) : False := by
  let E : Path (-((4 : ℝ) : ℂ)) ((4 : ℝ) : ℂ) :=
    (segPath (-((4 : ℝ) : ℂ)) (-1)).trans (J.trans (segPath 1 ((4 : ℝ) : ℂ)))
  have e1 : (-((4 : ℝ) : ℂ)) = 0 + ((4 : ℝ) : ℂ) * ePt π := by rw [ePt_pi]; ring
  have e2 : ((4 : ℝ) : ℂ) = 0 + ((4 : ℝ) : ℂ) * ePt (2 * π) := by rw [ePt_two_pi]; ring
  have e3 : -((4 : ℝ) : ℂ) * I = 0 + ((4 : ℝ) : ℂ) * ePt (3 * π / 2) := by
    rw [ePt_three_pi_div_two]; ring
  have e4 : ((4 : ℝ) : ℂ) * I = 0 + ((4 : ℝ) : ℂ) * ePt (5 * π / 2) := by
    rw [ePt_five_pi_div_two]; ring
  have hE4 : ∀ t, E t ∈ closedBall (0 : ℂ) 4 := by
    intro t
    rw [mem_closedBall, dist_zero_right]
    refine forall_trans (P := fun w => ‖w‖ ≤ 4)
      (norm_segPath_le (by simp) (by norm_num))
      (forall_trans (P := fun w => ‖w‖ ≤ 4) (fun s => ((lens_facts (hJ s)).2.2.1).trans
        (by norm_num)) (norm_segPath_le (by norm_num) (by simp))) t
  obtain ⟨s, t, hst⟩ := interleaved_paths_meet_closedBall (z₀ := 0) (r := 4) (by norm_num)
    (α := π) (θc := 3 * π / 2) (β := 2 * π) (θd := 5 * π / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (E.cast e1.symm e2.symm) (P.cast e3.symm e4.symm)
    (fun t => by simpa using hE4 t)
    (fun t => by
      have := hP4 t
      rw [mem_closedBall, dist_zero_right]
      simpa using this)
  have hst' : E s = P t := hst
  -- `E s` is on a segment or on `J`
  have hoff := hPext t
  refine forall_trans (P := fun w => w ≠ P t) ?_ (forall_trans (P := fun w => w ≠ P t)
    (fun s' => (hPJ t s').symm) ?_) s hst'
  · intro u hu
    rw [segPath_apply] at hu
    have hre : (P t).re = -4 + (u : ℝ) * 3 := by
      rw [← hu]; simp only [add_re, neg_re, ofReal_re, mul_re, ofReal_im, sub_re, one_re,
        sub_im, neg_im, one_im]; ring
    have him : (P t).im = 0 := by
      rw [← hu]; simp only [add_im, neg_im, ofReal_im, mul_im, ofReal_re, sub_im, one_im,
        sub_re, neg_re, one_re]; ring
    rcases hoff with h | h
    · exact h him
    · rw [hre, abs_lt] at h; linarith [u.2.2]
  · intro u hu
    rw [segPath_apply] at hu
    have hre : (P t).re = 1 + (u : ℝ) * 3 := by
      rw [← hu]; simp only [add_re, ofReal_re, mul_re, ofReal_im, sub_re, one_re,
        sub_im, one_im]; ring
    have him : (P t).im = 0 := by
      rw [← hu]; simp only [add_im, ofReal_im, mul_im, ofReal_re, sub_im, one_im,
        sub_re, one_re]; ring
    rcases hoff with h | h
    · exact h him
    · rw [hre, abs_lt] at h; linarith [u.2.1]

end MLC.Foundations.Wind
