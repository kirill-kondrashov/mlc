import MlcUnconditional.JoinCover

/-!
# A conjugacy on a fundamental ring extends by scaling

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the lemma on markings near a parameter. No code of Kurik, no result of Jaswal.

In the logarithmic coordinate the polynomials `z² + η` are `v ↦ 2 v`. So a map `ν` of the strip `b / 2 ≤ Im v ≤ c`, `b < c < 2 b`, with `ν (2 v) = 2 ν v` extends to the half plane by `Φ v = ν (2 ^ n v) / 2 ^ n`.

* `scaleIdx b r`: the first `n` with `b / 2 ≤ 2 ^ n r`.
* **`exists_scale_cover`**: the extension is a `RingCover` that commutes with the doubling below `c`.
-/

open Set Filter Topology Complex
open scoped Real

namespace MLC.Qc

open MLC.Quadratic

noncomputable section

/-- The first `n` with `b / 2 ≤ 2 ^ n * r`. -/
lemma exists_scale {b r : ℝ} (hr : 0 < r) : ∃ n : ℕ, b / 2 ≤ 2 ^ n * r := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b / 2 / r) one_lt_two
  exact ⟨n, by rw [div_lt_iff₀ hr] at hn; exact hn.le⟩

open Classical in
/-- The first `n` with `b / 2 ≤ 2 ^ n * r`, and `0` for `r ≤ 0`. -/
def scaleIdx (b r : ℝ) : ℕ := if h : ∃ n : ℕ, b / 2 ≤ 2 ^ n * r then Nat.find h else 0

lemma scaleIdx_spec {b r : ℝ} (hr : 0 < r) : b / 2 ≤ 2 ^ scaleIdx b r * r ∧ ∀ m < scaleIdx b r, 2 ^ m * r < b / 2 := by
  classical
  have h := exists_scale (b := b) hr
  have e : scaleIdx b r = Nat.find h := by rw [scaleIdx, dite_eq_left h]
  rw [e]
  exact ⟨Nat.find_spec h, fun m hm => not_le.1 (Nat.find_min h hm)⟩

/-- **The extension by scaling.** -/
theorem exists_scale_cover {ν : ℂ → ℂ} {b c : ℝ} (hb : 0 < b) (hbc : b < c) (hc : c < 2 * b) (hν : ContinuousOn ν {v | b / 2 ≤ v.im ∧ v.im ≤ c}) (hper : ∀ v : ℂ, b / 2 ≤ v.im → v.im ≤ c → ν (v + 2 * π) = ν v + 2 * π)
    (h2 : ∀ v : ℂ, b / 2 ≤ v.im → 2 * v.im ≤ c → ν (2 * v) = 2 * ν v) (hpos : ∀ v : ℂ, b / 2 ≤ v.im → v.im ≤ c → 0 < (ν v).im) :
    ∃ Φ : ℂ → ℂ, RingCover Φ ∧ (∀ v : ℂ, 0 < v.im → 2 * v.im ≤ c → Φ (2 * v) = 2 * Φ v) ∧ (∀ v : ℂ, b / 2 ≤ v.im → v.im ≤ c → Φ v = ν v) ∧
      ∀ v : ℂ, 0 < v.im → v.im < c → ∃ n : ℕ, b / 2 < 2 ^ n * v.im ∧ 2 ^ n * v.im < c ∧ ∀ᶠ w in 𝓝 v, Φ w = ν (2 ^ n * w) / 2 ^ n := by
  -- the map above, continued by translations
  let cl : ℂ → ℂ := fun v => (v.re : ℂ) + ((max (b / 2) (min v.im c) : ℝ) : ℂ) * I
  have cli : ∀ v, (cl v).im = max (b / 2) (min v.im c) := fun v => by simp [cl]
  have clm : ∀ v, b / 2 ≤ (cl v).im ∧ (cl v).im ≤ c := fun v => by rw [cli]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have cle : ∀ v : ℂ, b / 2 ≤ v.im → v.im ≤ c → cl v = v := fun v h h' => Complex.ext (by simp [cl]) (by rw [cli, min_eq_left h', max_eq_right h])
  have clc : Continuous cl := by fun_prop
  let N : ℂ → ℂ := fun v => ν (cl v) + ((max (v.im - c) 0 : ℝ) : ℂ) * I
  have Nc : Continuous N := (hν.comp_continuous clc clm).add (by fun_prop)
  have Ne : ∀ v : ℂ, b / 2 ≤ v.im → v.im ≤ c → N v = ν v := fun v h h' => by
    show ν (cl v) + _ = _
    rw [cle v h h', max_eq_right (by linarith)]; simp
  have Np : ∀ v, 0 < (N v).im := fun v => by
    have h1 := hpos _ (clm v).1 (clm v).2
    show 0 < (ν (cl v) + ((max (v.im - c) 0 : ℝ) : ℂ) * I).im
    rw [Complex.add_im]
    have : (((max (v.im - c) 0 : ℝ) : ℂ) * I).im = max (v.im - c) 0 := by simp
    rw [this]; linarith [le_max_right (v.im - c) 0]
  have p1 : ∀ v : ℂ, (v + 2 * π).re = v.re + 2 * π ∧ (v + 2 * π).im = v.im := fun v => by
    rw [show v + 2 * (π : ℂ) = v + ((2 * π : ℝ) : ℂ) by push_cast; ring]
    exact ⟨by rw [Complex.add_re, Complex.ofReal_re], by rw [Complex.add_im, Complex.ofReal_im, add_zero]⟩
  have Nper : ∀ v, N (v + 2 * π) = N v + 2 * π := fun v => by
    have h1 : cl (v + 2 * π) = cl v + 2 * π := by
      show (((v + 2 * π).re : ℝ) : ℂ) + ((max (b / 2) (min (v + 2 * π).im c) : ℝ) : ℂ) * I = _
      rw [(p1 v).1, (p1 v).2]; simp only [cl]; push_cast; ring
    show ν (cl (v + 2 * π)) + ((max ((v + 2 * π).im - c) 0 : ℝ) : ℂ) * I = ν (cl v) + ((max (v.im - c) 0 : ℝ) : ℂ) * I + 2 * π
    rw [h1, hper _ (clm v).1 (clm v).2, (p1 v).2]; ring
  have im2 : ∀ (n : ℕ) (v : ℂ), (2 ^ n * v).im = 2 ^ n * v.im := fun n v => by
    rw [show (2 ^ n * v : ℂ) = ((2 ^ n : ℝ) : ℂ) * v by push_cast; ring, Complex.im_ofReal_mul]
  let Φ : ℂ → ℂ := fun v => N (2 ^ scaleIdx b v.im * v) / 2 ^ scaleIdx b v.im
  -- every number that brings the point into the strip can be used
  have key : ∀ v : ℂ, 0 < v.im → ∀ m : ℕ, b / 2 ≤ 2 ^ m * v.im → 2 ^ m * v.im ≤ c → Φ v = ν (2 ^ m * v) / 2 ^ m := fun v hv m h h' => by
    obtain ⟨s1, s2⟩ := scaleIdx_spec (b := b) hv
    have s3 : scaleIdx b v.im ≤ m := by
      by_contra hno; linarith [s2 m (not_le.1 hno)]
    have s4 : m ≤ scaleIdx b v.im + 1 := by
      by_contra hno
      have h3 : (2 : ℝ) ^ (scaleIdx b v.im + 2) ≤ 2 ^ m := pow_le_pow_right₀ one_le_two (by omega)
      have h4 : (2 : ℝ) ^ (scaleIdx b v.im + 2) * v.im = 4 * (2 ^ scaleIdx b v.im * v.im) := by rw [pow_add]; ring
      nlinarith
    show N (2 ^ scaleIdx b v.im * v) / 2 ^ scaleIdx b v.im = _
    rcases s3.eq_or_lt with e | e
    · rw [e, Ne _ (by rw [im2]; exact h) (by rw [im2]; exact h')]
    · have e' : m = scaleIdx b v.im + 1 := by omega
      rw [e', pow_succ] at h'
      have h5 : 2 * (2 ^ scaleIdx b v.im * v.im) ≤ c := by linarith
      have h6 : 0 < 2 ^ scaleIdx b v.im * v.im := by positivity
      rw [e', Ne _ (by rw [im2]; exact s1) (by rw [im2]; linarith), show (2 : ℂ) ^ (scaleIdx b v.im + 1) * v = 2 * (2 ^ scaleIdx b v.im * v) by ring, h2 _ (by rw [im2]; exact s1) (by rw [im2]; exact h5), pow_succ]
      field_simp
  have low : ∀ v : ℂ, b / 2 ≤ v.im → Φ v = N v := fun v h => by
    have hv : 0 < v.im := by linarith
    have h1 : scaleIdx b v.im = 0 := by
      by_contra hne
      have := (scaleIdx_spec (b := b) hv).2 0 (Nat.pos_of_ne_zero hne)
      rw [pow_zero, one_mul] at this; linarith
    show N (2 ^ scaleIdx b v.im * v) / 2 ^ scaleIdx b v.im = _
    rw [h1, pow_zero, one_mul, div_one]
  -- a number for which the point is inside the strip
  have loc : ∀ v : ℂ, 0 < v.im → v.im < c → ∃ n : ℕ, b / 2 < 2 ^ n * v.im ∧ 2 ^ n * v.im < c ∧ ∀ᶠ w in 𝓝 v, Φ w = ν (2 ^ n * w) / 2 ^ n := fun v hv hvc => by
    obtain ⟨n, h1, h3⟩ : ∃ n : ℕ, b / 2 < 2 ^ n * v.im ∧ 2 ^ n * v.im < c := by
      obtain ⟨s1, s2⟩ := scaleIdx_spec (b := b) hv
      rcases s1.eq_or_lt with e | e
      · refine ⟨scaleIdx b v.im + 1, ?_, ?_⟩ <;> rw [pow_succ] <;> linarith
      · refine ⟨scaleIdx b v.im, e, ?_⟩
        rcases Nat.eq_zero_or_pos (scaleIdx b v.im) with h | h
        · rw [h, pow_zero, one_mul]; exact hvc
        · have h4 := s2 (scaleIdx b v.im - 1) (by omega)
          have h5 : (2 : ℝ) ^ scaleIdx b v.im = 2 * 2 ^ (scaleIdx b v.im - 1) := by rw [← pow_succ']; congr 1; omega
          rw [h5]; linarith
    refine ⟨n, h1, h3, ?_⟩
    have c1 : Continuous fun w : ℂ => 2 ^ n * w.im := by fun_prop
    have o3 : {w : ℂ | 0 < w.im} ∈ 𝓝 v := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hv
    filter_upwards [(isOpen_lt continuous_const c1).mem_nhds h1, (isOpen_lt c1 continuous_const).mem_nhds h3, o3] with w g1 g2 g3
    exact key w g3 n (le_of_lt g1) (le_of_lt g2)
  have Φper : ∀ v, Φ (v + 2 * π) = Φ v + 2 * π := fun v => by
    show N (2 ^ scaleIdx b (v + 2 * π).im * (v + 2 * π)) / 2 ^ scaleIdx b (v + 2 * π).im = N (2 ^ scaleIdx b v.im * v) / 2 ^ scaleIdx b v.im + 2 * π
    rw [(p1 v).2]
    set n := scaleIdx b v.im
    have h1 := add_int_two_pi Nper (2 ^ n : ℤ) (2 ^ n * v)
    have h3 : (2 : ℂ) ^ n * (v + 2 * π) = 2 ^ n * v + ((2 ^ n : ℤ) : ℂ) * (2 * π) := by push_cast; ring
    rw [h3, h1]; push_cast; field_simp
  refine ⟨Φ, ⟨Φper, fun v hv => ?_, fun v hv => ?_⟩, fun v hv h => ?_, fun v h h' => by rw [low v h, Ne v h h'], loc⟩
  · have hv' : 0 < v.im := hv
    by_cases hvc : v.im < c
    · obtain ⟨n, h1, h3, h4⟩ := loc v hv' hvc
      have o : {v : ℂ | b / 2 ≤ v.im ∧ v.im ≤ c} ∈ 𝓝 (2 ^ n * v) := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show b / 2 < (2 ^ n * v).im by rw [im2]; exact h1), (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (show (2 ^ n * v).im < c by rw [im2]; exact h3)] with w g1 g2 using ⟨le_of_lt g1, le_of_lt g2⟩
      have c1 : ContinuousAt (fun w => ν (2 ^ n * w) / 2 ^ n) v := (ContinuousAt.comp (g := ν) (f := fun w => 2 ^ n * w) (hν.continuousAt o) (by fun_prop)).div_const _
      exact (c1.congr_of_eventuallyEq h4).continuousWithinAt
    · refine (Nc.continuousAt.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show b / 2 < v.im by linarith [not_lt.1 hvc])] with w hw using low w (le_of_lt hw)
  · have h1 := Np (2 ^ scaleIdx b v.im * v)
    show 0 < (N (2 ^ scaleIdx b v.im * v) / 2 ^ scaleIdx b v.im).im
    set u := N (2 ^ scaleIdx b v.im * v)
    rw [show ((2 : ℂ) ^ scaleIdx b v.im) = ((2 ^ scaleIdx b v.im : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im]; exact div_pos h1 (by positivity)
  · obtain ⟨n, h1, h3, h4⟩ := loc v hv (by linarith)
    have h5 : (2 * v).im = 2 * v.im := im_two_mul v
    -- a number that can be used for both points
    obtain ⟨m, g1, g2⟩ : ∃ m : ℕ, b / 2 ≤ 2 ^ m * v.im ∧ 2 ^ m * v.im ≤ c ∧ (m = 0 → b / 2 ≤ v.im) := ⟨n, h1.le, h3.le, fun h => by rw [h, pow_zero, one_mul] at h1; exact h1.le⟩
    rcases m with - | m
    · have g3 := g2.2 rfl
      rw [low v g3, low (2 * v) (by rw [h5]; linarith), Ne v g3 (by linarith), Ne (2 * v) (by rw [h5]; linarith) (by rw [h5]; exact h), h2 v g3 h]
    · rw [key v hv (m + 1) g1 g2.1, key (2 * v) (by rw [h5]; positivity) m (by rw [h5]; rw [pow_succ] at g1; linarith) (by rw [h5]; have := g2.1; rw [pow_succ] at this; linarith), show (2 : ℂ) ^ (m + 1) * v = 2 ^ m * (2 * v) by ring, pow_succ]
      field_simp

end

end MLC.Qc
