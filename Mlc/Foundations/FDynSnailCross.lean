import Mlc.Foundations.FWindBrouwer
/-!
# A crossing lemma for paths in the plane (2D Poincaré–Miranda)

If `σ` runs from the left to the right of the box spanned by a path `A`, and `A` runs from below
`σ` to above `σ`, then they meet.  Precisely, if `Re σ 0 ≤ Re A t ≤ Re σ 1` for all `t` and
`Im A 0 ≤ Im σ s ≤ Im A 1` for all `s`, then `σ s = A t` for some `s, t ∈ [0,1]`.

Proof: Brouwer's fixed point theorem (`brouwer_closedBall`, proved in `FWindBrouwer`) for the map
`(s,t) ↦ (clamp (s - u), clamp (t + v))`, `u = Re σ s - Re A t`, `v = Im σ s - Im A t`, composed
with the retraction of the plane onto the unit square.

This is the topological input of the Snail Lemma (`FDynSnailRegion`).
-/

open Complex Set Topology Metric

noncomputable section

namespace MLC.Quadratic

/-- The clamp of a real number to `[0,1]`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01; fun_prop

theorem clamp01_mem (x : ℝ) : clamp01 x ∈ Icc (0 : ℝ) 1 := by
  unfold clamp01
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp01_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- A fixed point of the clamped step `s ↦ clamp (s - u)` has `u = 0` as soon as the sign
conditions at the two ends hold. -/
theorem eq_zero_of_fix_clamp01 {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : clamp01 (s - u) = s)
    (h0 : s = 0 → u ≤ 0) (h1 : s = 1 → 0 ≤ u) : u = 0 := by
  obtain ⟨hs0, hs1⟩ := hs
  unfold clamp01 at h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hu | hu
  · have : s = 1 := by
      simp only [max_def, min_def] at h
      split_ifs at h <;> linarith
    have := h1 this
    linarith
  · have : s = 0 := by
      simp only [max_def, min_def] at h
      split_ifs at h <;> linarith
    have := h0 this
    linarith

/-- **Crossing lemma** (two-dimensional Poincaré–Miranda).  If `σ` starts to the left of, and
ends to the right of, the whole path `A`, while `A` starts below and ends above the whole path
`σ`, then the two paths meet. -/
theorem crossing_paths {σ A : ℝ → ℂ} (hσ : ContinuousOn σ (Icc 0 1))
    (hA : ContinuousOn A (Icc 0 1))
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, (σ 0).re ≤ (A t).re ∧ (A t).re ≤ (σ 1).re)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, (A 0).im ≤ (σ s).im ∧ (σ s).im ≤ (A 1).im) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, σ s = A t := by
  -- globally continuous extensions
  set σ' : ℝ → ℂ := fun x => σ (clamp01 x) with hσ'
  set A' : ℝ → ℂ := fun x => A (clamp01 x) with hA'
  have hσ'c : Continuous σ' := by
    refine hσ.comp_continuous continuous_clamp01 (fun x => clamp01_mem x)
  have hA'c : Continuous A' := by
    refine hA.comp_continuous continuous_clamp01 (fun x => clamp01_mem x)
  -- the step map on the plane
  let Φ : ℂ → ℂ := fun z =>
    let s := clamp01 z.re
    let t := clamp01 z.im
    ⟨clamp01 (s - ((σ' s).re - (A' t).re)), clamp01 (t + ((σ' s).im - (A' t).im))⟩
  have hΦ : Continuous Φ := by
    have hs : Continuous fun z : ℂ => clamp01 z.re := continuous_clamp01.comp Complex.continuous_re
    have ht : Continuous fun z : ℂ => clamp01 z.im := continuous_clamp01.comp Complex.continuous_im
    have hσs : Continuous fun z : ℂ => σ' (clamp01 z.re) := hσ'c.comp hs
    have hAt : Continuous fun z : ℂ => A' (clamp01 z.im) := hA'c.comp ht
    have hre : Continuous fun z : ℂ =>
        clamp01 (clamp01 z.re - ((σ' (clamp01 z.re)).re - (A' (clamp01 z.im)).re)) :=
      continuous_clamp01.comp (hs.sub ((Complex.continuous_re.comp hσs).sub
        (Complex.continuous_re.comp hAt)))
    have him : Continuous fun z : ℂ =>
        clamp01 (clamp01 z.im + ((σ' (clamp01 z.re)).im - (A' (clamp01 z.im)).im)) :=
      continuous_clamp01.comp (ht.add ((Complex.continuous_im.comp hσs).sub
        (Complex.continuous_im.comp hAt)))
    exact Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk him)
  -- the image lies in the unit square, which lies in the ball `closedBall ((1+i)/2) 1`
  have hmaps : MapsTo Φ (closedBall (⟨1 / 2, 1 / 2⟩ : ℂ) 1) (closedBall (⟨1 / 2, 1 / 2⟩ : ℂ) 1) := by
    intro z _
    have h0 := clamp01_mem (z.re - ((σ' (clamp01 z.re)).re - (A' (clamp01 z.im)).re) +
      0)
    rw [mem_closedBall, dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
    have hr := clamp01_mem (clamp01 z.re - ((σ' (clamp01 z.re)).re - (A' (clamp01 z.im)).re))
    have hi := clamp01_mem (clamp01 z.im + ((σ' (clamp01 z.re)).im - (A' (clamp01 z.im)).im))
    have hr' : (Φ z).re ∈ Icc (0 : ℝ) 1 := hr
    have hi' : (Φ z).im ∈ Icc (0 : ℝ) 1 := hi
    simp only [Complex.sub_re, Complex.sub_im]
    rw [Real.sqrt_le_one]
    nlinarith [hr'.1, hr'.2, hi'.1, hi'.2]
  obtain ⟨z, -, hz⟩ := MLC.Foundations.Wind.brouwer_closedBall (c := (⟨1 / 2, 1 / 2⟩ : ℂ)) (r := 1) zero_le_one
    hΦ.continuousOn hmaps
  -- unpack the fixed point
  have hre : z.re = clamp01 (clamp01 z.re - ((σ' (clamp01 z.re)).re - (A' (clamp01 z.im)).re)) := by
    have := congrArg Complex.re hz
    simpa [Φ] using this.symm
  have him : z.im = clamp01 (clamp01 z.im + ((σ' (clamp01 z.re)).im - (A' (clamp01 z.im)).im)) := by
    have := congrArg Complex.im hz
    simpa [Φ] using this.symm
  have hsz : z.re ∈ Icc (0 : ℝ) 1 := by rw [hre]; exact clamp01_mem _
  have htz : z.im ∈ Icc (0 : ℝ) 1 := by rw [him]; exact clamp01_mem _
  have hs : clamp01 z.re = z.re := clamp01_of_mem hsz
  have ht : clamp01 z.im = z.im := clamp01_of_mem htz
  rw [hs, ht] at hre him
  have hσz : σ' z.re = σ z.re := by simp [hσ', hs]
  have hAz : A' z.im = A z.im := by simp [hA', ht]
  rw [hσz, hAz] at hre him
  -- `u = 0`
  have hu : (σ z.re).re - (A z.im).re = 0 := by
    refine eq_zero_of_fix_clamp01 hsz hre.symm ?_ ?_
    · intro h0
      have := (h1 z.im htz).1
      rw [h0]; simpa using this
    · intro h1'
      have := (h1 z.im htz).2
      rw [h1']; linarith
  have hv : -((σ z.re).im - (A z.im).im) = 0 := by
    have hh : clamp01 (z.im - (-((σ z.re).im - (A z.im).im))) = z.im := by
      have : z.im - (-((σ z.re).im - (A z.im).im)) = z.im + ((σ z.re).im - (A z.im).im) := by ring
      rw [this]; exact him.symm
    refine eq_zero_of_fix_clamp01 (s := z.im) (u := -((σ z.re).im - (A z.im).im)) htz hh ?_ ?_
    · intro h0
      have := (h2 z.re hsz).1
      rw [h0]; linarith
    · intro h1'
      have := (h2 z.re hsz).2
      rw [h1']; linarith
  refine ⟨z.re, hsz, z.im, htz, ?_⟩
  apply Complex.ext <;> linarith

end MLC.Quadratic
