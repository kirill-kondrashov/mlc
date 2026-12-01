import Mlc.Research.Wave.WT1OpenLC
/-!
# Bounded shape and the area argument (cluster T: node T.2.2.4, alternative shrinking criterion)

Lyubich (Astérisque 261, §6.1, Proposition 6.4) shows that the little Mandelbrot copies `M_n` of a
nest shrink when they have *bounded shape*, without any modulus estimate: the main hyperbolic
component `H_n` of `M_n` contains a disk of radius `r_n ≍ diam M_n` (bounded shape: the
straightening `M_n → M` extends quasiconformally to the `ε diam M_n`-neighborhood of `M_n`), the
components `H_n` are pairwise disjoint, so `r_n → 0` by area, hence `diam M_n → 0`. The first half
of the argument is pure measure theory, and is proved here.

* **`tendsto_radius_zero_of_disjoint_balls`**: pairwise disjoint disks in a bounded part of the
  plane have radii tending to `0` (the sum of their areas is finite).
* **`tendsto_diam_zero_of_inscribed`**: if `diam (M n) ≤ C r_n` for such disks, then `diam (M n) → 0`.
* **`subsingleton_iInter_of_tendsto_diam`**: sets of diameter tending to `0` have an intersection
  with at most one point.
* **`openLCAt_of_shape`**: let `K` be compact and `Wₙ` a nested sequence of open sets with
  connected traces on `K` containing `c`, with `K ∩ cl Wₙ ⊆ Mₙ` and `diam Mₙ ≤ C rₙ` for pairwise
  disjoint disks of radii `rₙ`. Then `K` is openly locally connected at `c`. This is the abstract
  form of "bounded shape of the copies, hence MLC at the points of the nest".

What is not proved: the quasisymmetric distortion that turns a `K`-quasiconformal extension of the
straightening to an `ε diam M_n`-neighborhood into the comparison `r_n ≍ diam M_n` (it is the
hypothesis `diam (M n) ≤ C r_n`), and that the cuts `Wₙ` can be taken from the wakes of the copies.
-/

namespace MLC.Research.WT1

open MeasureTheory Set Metric Filter Topology

noncomputable section

/-- **The radii of pairwise disjoint disks in a bounded set tend to `0`.** -/
theorem tendsto_radius_zero_of_disjoint_balls {a : ℕ → ℂ} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hdisj : Pairwise (Function.onFun Disjoint fun n => ball (a n) (r n))) {R : ℝ}
    (hsub : ∀ n, ball (a n) (r n) ⊆ ball (0 : ℂ) R) : Tendsto r atTop (𝓝 0) := by
  have hsum : ∑' n, volume (ball (a n) (r n)) ≤ volume (ball (0 : ℂ) R) := by
    rw [← measure_iUnion hdisj fun n => measurableSet_ball]
    exact measure_mono (iUnion_subset hsub)
  have hvol : volume (ball (0 : ℂ) R) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hfin : ∑' n, volume (ball (a n) (r n)) ≠ ⊤ := ne_top_of_le_ne_top hvol hsum
  have hlim := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin
  have hvolr : ∀ n, volume (ball (a n) (r n)) = ENNReal.ofReal (Real.pi * r n ^ 2) := fun n => by
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow (hr n).le,
      ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos : (0 : ENNReal) < ENNReal.ofReal (Real.pi * ε ^ 2) :=
    ENNReal.ofReal_pos.2 (mul_pos Real.pi_pos (pow_pos hε 2))
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [hvolr n, ENNReal.ofReal_lt_ofReal_iff (mul_pos Real.pi_pos (pow_pos hε 2))] at h1
  have h2 : r n ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left h1 Real.pi_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_pos (hr n)]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h2

/-- **Bounded shape gives shrinking diameters.** If `diam (M n) ≤ C r_n` and the disks of radii
`r_n` are pairwise disjoint in a bounded set, then `diam (M n) → 0`. -/
theorem tendsto_diam_zero_of_inscribed {M : ℕ → Set ℂ} {a : ℕ → ℂ} {r : ℕ → ℝ} {C R : ℝ}
    (hr : ∀ n, 0 < r n) (hdisj : Pairwise (Function.onFun Disjoint fun n => ball (a n) (r n)))
    (hsub : ∀ n, ball (a n) (r n) ⊆ ball (0 : ℂ) R) (hshape : ∀ n, diam (M n) ≤ C * r n) :
    Tendsto (fun n => diam (M n)) atTop (𝓝 0) := by
  have h0 := (tendsto_radius_zero_of_disjoint_balls hr hdisj hsub).const_mul C
  rw [mul_zero] at h0
  exact squeeze_zero (fun n => Metric.diam_nonneg) hshape h0

/-- **Sets of diameter tending to `0` have an intersection with at most one point.** -/
theorem subsingleton_iInter_of_tendsto_diam {M : ℕ → Set ℂ}
    (hbdd : ∀ n, Bornology.IsBounded (M n)) (hdiam : Tendsto (fun n => diam (M n)) atTop (𝓝 0)) :
    (⋂ n, M n).Subsingleton := by
  intro x hx y hy
  have : dist x y ≤ 0 :=
    ge_of_tendsto' hdiam fun n => Metric.dist_le_diam_of_mem (hbdd n) (mem_iInter.1 hx n)
      (mem_iInter.1 hy n)
  exact dist_le_zero.1 this

/-- **Bounded shape and open local connectivity (the area argument of Lyubich, Prop. 6.4).** `K` is
compact, `Wₙ` open, nested, containing `c`, with connected traces on `K`, and `K ∩ cl Wₙ ⊆ Mₙ`
with `Mₙ` bounded of diameter at most `C rₙ`, where the disks of radii `rₙ` are pairwise disjoint
in a bounded set. Then `K` is openly locally connected at `c`. -/
theorem openLCAt_of_shape {K : Set ℂ} (hK : IsCompact K) {c : ℂ} (hcK : c ∈ K) {W : ℕ → Set ℂ}
    (hopen : ∀ n, IsOpen (W n)) (hc : ∀ n, c ∈ W n) (hconn : ∀ n, IsPreconnected (W n ∩ K))
    (hnest : ∀ n, W (n + 1) ⊆ W n) {M : ℕ → Set ℂ} (hWM : ∀ n, K ∩ closure (W n) ⊆ M n)
    (hbdd : ∀ n, Bornology.IsBounded (M n)) {a : ℕ → ℂ} {r : ℕ → ℝ} {C R : ℝ}
    (hr : ∀ n, 0 < r n) (hdisj : Pairwise (Function.onFun Disjoint fun n => ball (a n) (r n)))
    (hsub : ∀ n, ball (a n) (r n) ⊆ ball (0 : ℂ) R) (hshape : ∀ n, diam (M n) ≤ C * r n) :
    OpenLCAt K c := by
  have hsing := subsingleton_iInter_of_tendsto_diam hbdd
    (tendsto_diam_zero_of_inscribed hr hdisj hsub hshape)
  refine openLCAt_of_nested_fibre hK hcK hopen hc hconn hnest fun z hz => ?_
  have hzM : z ∈ ⋂ n, M n := mem_iInter.2 fun n => hWM n ⟨hz.1, mem_iInter.1 hz.2 n⟩
  have hcM : c ∈ ⋂ n, M n :=
    mem_iInter.2 fun n => hWM n ⟨hcK, subset_closure (hc n)⟩
  exact hsing hzM hcM

end

end MLC.Research.WT1
