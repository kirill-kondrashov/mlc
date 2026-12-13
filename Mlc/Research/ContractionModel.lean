import Mathlib

/-!
# The contraction of the renormalization orbit: an abstract model

The published form of the Teichmüller contraction (Dudko–Lyubich, arXiv:2309.02107, §2.5 and
Proposition 2.7: the degeneration of the level `n` of a tower of bounded type is `O(Δ^n)`) rests
on two facts about the renormalization operator `R` on a space of hybrid classes. First, `R` does
not expand the Teichmüller (Kobayashi) metric, a form of the Schwarz lemma, so that the orbit of a
renormalization escapes from the orbit of a model at most linearly. Second, the extremal width of a
family of curves is quasi-invariant under the Teichmüller distance (Kerckhoff's formula for
extremal length): `W x ≤ e^{2 d(x, y)} W y`. This module proves the arithmetic of the argument and
nothing about dynamics:

* `ContractionModel.schwarz_pick`: a holomorphic self-map of the unit disc does not increase the
  pseudo-hyperbolic distance `|z - w| / |1 - conj w z|` (from Mathlib's Schwarz lemma): the model
  of a contraction of the Kobayashi metric of a disc.
* `ContractionModel.dist_iterate_le_sum`: if `R` is `1`-Lipschitz and a model orbit `a k` is moved
  by `R` at most `δ k` per level, then the actual orbit `R^[n] (a 0)` stays within `∑ δ k` of
  `a n`: the orbit escapes at most linearly.
* `ContractionModel.width_iterate_le`: with a quasi-invariant width and a model orbit of bounded
  width, the widths along the actual orbit grow at most like `Δ^n` with `Δ = e^{2δ}`: the shape
  of Proposition 2.7, and the exponential bound `WidthTower.ExpGrowth` of
  `Mlc/Research/RecordArgument.lean` that the recursion consumes.

That the renormalization operator is `1`-Lipschitz for a Teichmüller-type metric on the hybrid
classes, that the widths are quasi-invariant for it, and that the model orbit of bounded type has
bounded displacement (a compactness statement) are the dynamical content, and are not formalized.
-/

namespace MLC.Research.ContractionModel

open Metric Set Complex Finset

/-- The disc automorphism `u ↦ (u - a) / (1 - conj a * u)` that sends `a` to `0`. -/
noncomputable def mob (a u : ℂ) : ℂ := (u - a) / (1 - (starRingEnd ℂ) a * u)

theorem one_sub_conj_mul_ne_zero {a u : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ < 1) :
    1 - (starRingEnd ℂ) a * u ≠ 0 := by
  intro h
  have h1 : (starRingEnd ℂ) a * u = 1 := by linear_combination -h
  have h2 : ‖(starRingEnd ℂ) a * u‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖a‖ * ‖u‖ ≤ ‖a‖ * 1 := by gcongr
      _ < 1 := by simpa using ha
  rw [h1] at h2
  simp at h2

theorem norm_mob_lt_one {a u : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ < 1) : ‖mob a u‖ < 1 := by
  have hne := one_sub_conj_mul_ne_zero ha hu
  unfold mob
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  have key : Complex.normSq (1 - (starRingEnd ℂ) a * u) - Complex.normSq (u - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq u) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have ha2 : Complex.normSq a < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg a]
  have hu2 : Complex.normSq u < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg u]
  have hpos : 0 < (1 - Complex.normSq a) * (1 - Complex.normSq u) :=
    mul_pos (by linarith) (by linarith)
  have h3 : ‖u - a‖ ^ 2 < ‖1 - (starRingEnd ℂ) a * u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h3

theorem mob_neg_mob {a u : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ < 1) : mob (-a) (mob a u) = u := by
  have h1 := one_sub_conj_mul_ne_zero ha hu
  have h2 : 1 - (starRingEnd ℂ) (-a) * mob a u ≠ 0 :=
    one_sub_conj_mul_ne_zero (by simpa using ha) (norm_mob_lt_one ha hu)
  unfold mob at h2 ⊢
  rw [div_eq_iff h2]
  simp only [map_neg] at h2 ⊢
  generalize (starRingEnd ℂ) a = b at h1 h2 ⊢
  have h1' : 1 - u * b ≠ 0 := by rw [mul_comm]; exact h1
  field_simp
  ring

theorem differentiableOn_mob {a : ℂ} (ha : ‖a‖ < 1) : DifferentiableOn ℂ (mob a) (ball 0 1) := by
  unfold mob
  have h1 : DifferentiableOn ℂ (fun u : ℂ => u - a) (ball 0 1) := differentiableOn_id.sub_const a
  have h2 : DifferentiableOn ℂ (fun u : ℂ => 1 - (starRingEnd ℂ) a * u) (ball 0 1) :=
    (differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)
  exact h1.div h2 (fun u hu => one_sub_conj_mul_ne_zero ha (mem_ball_zero_iff.mp hu))

/-- **The Schwarz–Pick lemma** for self-maps of the unit disc, from Mathlib's Schwarz lemma: the
pseudo-hyperbolic distance `‖mob w z‖ = |z - w| / |1 - conj w z|` does not increase. -/
theorem schwarz_pick {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖mob (f w) (f z)‖ ≤ ‖mob w z‖ := by
  have hfw : ‖f w‖ < 1 := by simpa using hf (mem_ball_zero_iff.mpr hw)
  have hnw : ‖-w‖ < 1 := by simpa using hw
  have hm1 : MapsTo (mob (-w)) (ball 0 1) (ball 0 1) := fun u hu =>
    mem_ball_zero_iff.mpr (norm_mob_lt_one hnw (mem_ball_zero_iff.mp hu))
  have hm2 : MapsTo (mob (f w)) (ball 0 1) (ball 0 1) := fun u hu =>
    mem_ball_zero_iff.mpr (norm_mob_lt_one hfw (mem_ball_zero_iff.mp hu))
  have hd1 := differentiableOn_mob hnw
  have hd2 := differentiableOn_mob hfw
  have hdf : DifferentiableOn ℂ (f ∘ mob (-w)) (ball 0 1) := hd.comp hd1 hm1
  have hmf : MapsTo (f ∘ mob (-w)) (ball 0 1) (ball 0 1) := hf.comp hm1
  have hg : DifferentiableOn ℂ (mob (f w) ∘ f ∘ mob (-w)) (ball 0 1) := hd2.comp hdf hmf
  have hgm : MapsTo (mob (f w) ∘ f ∘ mob (-w)) (ball 0 1) (closedBall 0 1) :=
    fun u hu => ball_subset_closedBall ((hm2.comp hmf) hu)
  have h0 : (mob (f w) ∘ f ∘ mob (-w)) 0 = 0 := by
    simp [mob]
  have hz' : ‖mob w z‖ < 1 := norm_mob_lt_one hw hz
  have := Complex.norm_le_norm_of_mapsTo_ball hg hgm h0 hz'
  have e : (mob (f w) ∘ f ∘ mob (-w)) (mob w z) = mob (f w) (f z) := by
    simp only [Function.comp]
    rw [mob_neg_mob hw hz]
  rw [e] at this
  exact this

/-- **Linear escape.** A one-Lipschitz step `R` (the weak Schwarz lemma for the Carathéodory or
Kobayashi metric of a leaf of hybrid classes) and a model orbit `a k` that `R` moves by at most
`δ k` per level (the compactness of the types of bounded period) keep the actual orbit
`R^[n] (a 0)` within the sum of the displacements of the model: the renormalization orbits escape
at most linearly. -/
theorem dist_iterate_le_sum {X : Type*} [PseudoMetricSpace X] {R : X → X}
    (hR : LipschitzWith 1 R) (a : ℕ → X) (δ : ℕ → ℝ)
    (hδ : ∀ k, dist (R (a k)) (a (k + 1)) ≤ δ k) (n : ℕ) :
    dist (R^[n] (a 0)) (a n) ≤ ∑ k ∈ range n, δ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    have h1 : dist (R (R^[n] (a 0))) (R (a n)) ≤ dist (R^[n] (a 0)) (a n) := by
      simpa using hR.dist_le_mul (R^[n] (a 0)) (a n)
    have h2 := dist_triangle (R (R^[n] (a 0))) (R (a n)) (a (n + 1))
    linarith [hδ n]

/-- **Exponential growth of the width.** If the width is quasi-invariant, `W x ≤ e^{2 d(x,y)} W y`
(Kerckhoff's formula for extremal length: the Teichmüller distance bounds the ratio of the
extremal lengths of every curve family), and the model orbit has bounded width, the widths of the
renormalization orbit grow at most like `Δ^n` with `Δ = e^{2δ}`: the shape of Proposition 2.7
of Dudko–Lyubich. -/
theorem width_iterate_le {X : Type*} [PseudoMetricSpace X] {R : X → X}
    (hR : LipschitzWith 1 R) (a : ℕ → X) {δ : ℝ}
    (hδ : ∀ k, dist (R (a k)) (a (k + 1)) ≤ δ) (W : X → ℝ) (hW0 : ∀ x, 0 ≤ W x)
    (hW : ∀ x y, W x ≤ Real.exp (2 * dist x y) * W y) {w₀ : ℝ} (hw : ∀ k, W (a k) ≤ w₀)
    (n : ℕ) : W (R^[n] (a 0)) ≤ Real.exp (2 * δ) ^ n * w₀ := by
  have hd : dist (R^[n] (a 0)) (a n) ≤ n * δ := by
    have := dist_iterate_le_sum hR a (fun _ => δ) hδ n
    simpa using this
  have hw0 : 0 ≤ w₀ := (hW0 (a 0)).trans (hw 0)
  calc W (R^[n] (a 0)) ≤ Real.exp (2 * dist (R^[n] (a 0)) (a n)) * W (a n) := hW _ _
    _ ≤ Real.exp (2 * (n * δ)) * w₀ := by
      gcongr
      · exact hW0 _
      · exact hw n
    _ = Real.exp (2 * δ) ^ n * w₀ := by
      rw [← Real.exp_nat_mul]
      ring_nf

end MLC.Research.ContractionModel
