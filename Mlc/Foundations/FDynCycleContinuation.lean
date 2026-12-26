import Mlc.Foundations.FDynExteriorLanding
import Mlc.Foundations.FDynParabolicFinite

/-!
# Continuation of a cycle in the parameter; an attracting cycle forces `c ∈ M`

Let `f_{c₀}^n(z₀) = z₀` with the multiplier `λ₀ ≠ 1`.

* `exists_cycle_continuation`: near `c₀` there is a holomorphic `ζ` with `ζ(c₀) = z₀` and `f_c^n(ζ(c)) = ζ(c)` (the implicit function theorem).
* `analyticAt_multiplier`: the multiplier `(f_c^n)'(ζ(c))` is holomorphic.
* `isOpen_image_multiplier`: it is an open map on a ball if it takes a value of modulus `1` there, since `finite_multiplier` excludes a constant.
* **`mem_mandelbrot_of_attracting`: if `f_c^n(z) = z` and `|(f_c^n)'(z)| < 1`, then `c ∈ M`.** The critical orbit is not followed: if `c ∉ M`, the
  ray through `c` is connected, unbounded and off the domain `D = {G < G(c)}`, so `x - c` has a holomorphic square root there. One of its signs is an
  inverse branch of `f_c` through a given point of the cycle, and maps the bounded domain `D` into itself. The composition of `n` branches fixes `z`
  with the derivative `1/λ`; by Cauchy's inequality `|1/λ| ≤ 1`.
-/

open Complex Filter Topology Set Metric
open scoped Real ContDiff

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-! ## The continuation -/

lemma contDiff_iterate_joint (n : ℕ) : ContDiff ℂ ω (fun q : ℂ × ℂ => (fc q.1)^[n] q.2) := by
  induction n with
  | zero => exact contDiff_snd
  | succ n ih =>
    have : (fun q : ℂ × ℂ => (fc q.1)^[n + 1] q.2) = fun q => ((fc q.1)^[n] q.2) ^ 2 + q.1 := by
      funext q; rw [Function.iterate_succ_apply', fc_eq]
    rw [this]; exact (ih.pow 2).add contDiff_fst

/-- **A periodic point with a multiplier `≠ 1` has a holomorphic continuation.** -/
theorem exists_cycle_continuation {c₀ z₀ : ℂ} {n : ℕ} (hz : (fc c₀)^[n] z₀ = z₀) (h1 : deriv ((fc c₀)^[n]) z₀ ≠ 1) :
    ∃ ζ : ℂ → ℂ, ζ c₀ = z₀ ∧ AnalyticAt ℂ ζ c₀ ∧ ∀ᶠ c in 𝓝 c₀, (fc c)^[n] (ζ c) = ζ c := by
  set G : ℂ × ℂ → ℂ := fun q => (fc q.1)^[n] q.2 - q.2 with hG
  have hGc : ContDiffAt ℂ ω G (c₀, z₀) := ((contDiff_iterate_joint n).sub contDiff_snd).contDiffAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  set A := fderiv ℂ G (c₀, z₀) ∘L .inr ℂ ℂ ℂ with hA
  have hA1 : A 1 = deriv ((fc c₀)^[n]) z₀ - 1 := by
    have h2 : HasFDerivAt (fun x : ℂ => G (c₀, x)) A z₀ :=
      (hGc.differentiableAt hω).hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right c₀ z₀)
    exact h2.hasDerivAt.unique (((differentiable_iterate_fc c₀ n) z₀).hasDerivAt.sub (hasDerivAt_id z₀))
  have hinv : A.IsInvertible := by
    have h0 : A 1 ≠ 0 := by rw [hA1]; exact sub_ne_zero.2 h1
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h0), ?_⟩
    ext; simp
  refine ⟨hGc.implicitFunction hω hinv, hGc.implicitFunction_apply_self hω hinv,
    (hGc.contDiffAt_implicitFunction hω hinv).analyticAt, ?_⟩
  filter_upwards [hGc.eventually_apply_implicitFunction hω hinv] with c hc
  have h3 : G (c₀, z₀) = 0 := sub_eq_zero.2 hz
  rw [h3] at hc
  exact sub_eq_zero.1 hc

lemma analyticAt_multiplier {ζ : ℂ → ℂ} (n : ℕ) (hζ : AnalyticAt ℂ ζ c) : AnalyticAt ℂ (fun c => deriv ((fc c)^[n]) (ζ c)) c := by
  have e : (fun c => deriv ((fc c)^[n]) (ζ c)) = fun c => ∏ j ∈ Finset.range n, 2 * (fc c)^[j] (ζ c) :=
    funext fun c => MLC.Foundations.Form.deriv_iterate_fc _ _ _
  rw [e]
  refine Finset.analyticAt_fun_prod _ fun j _ => analyticAt_const.mul ?_
  exact ((contDiff_iterate_joint j).contDiffAt (x := (c, ζ c))).analyticAt.comp₂ analyticAt_id hζ

/-- The multiplier of a continuation is an open map on a ball in which it takes a value of modulus `1`. -/
theorem isOpen_image_multiplier {ζ : ℂ → ℂ} {n : ℕ} (hn : 1 ≤ n) {r : ℝ} {c₀ : ℂ} (hr : 0 < r) (hζ : ∀ c ∈ ball c₀ r, AnalyticAt ℂ ζ c)
    (hz : ∀ c ∈ ball c₀ r, (fc c)^[n] (ζ c) = ζ c) (h1 : ‖deriv ((fc c₀)^[n]) (ζ c₀)‖ = 1) {s : Set ℂ} (hs : s ⊆ ball c₀ r) (hso : IsOpen s) :
    IsOpen ((fun c => deriv ((fc c)^[n]) (ζ c)) '' s) := by
  refine (AnalyticOnNhd.is_constant_or_isOpen (fun c hc => analyticAt_multiplier n (hζ c hc)) (convex_ball c₀ r).isPreconnected).resolve_left
    (fun ⟨w, hw⟩ => ?_) s hs hso
  have hw0 : ‖w‖ = 1 := by rw [← hw c₀ (mem_ball_self hr)]; exact h1
  have hf := finite_multiplier hn (w := w) (norm_pos_iff.1 (by rw [hw0]; exact one_pos))
    (by rw [hw0]; exact (one_lt_pow₀ (by norm_num) (by omega)).ne)
  exact (infinite_of_mem_nhds c₀ (ball_mem_nhds c₀ hr)) (hf.subset fun c hc => ⟨ζ c, hz c hc, hw c hc⟩)

/-! ## Attracting cycles -/

/-- An inverse branch of `f_c` on `{G < G(c)}` through a given point, for `c ∉ M`. -/
lemma exists_branch_of_not_mem (hM : c ∉ MandelbrotSet) {w : ℂ} (hw : green_function c (fc c w) < green_function c c) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {x | green_function c x < green_function c c} ∧
      MapsTo g {x | green_function c x < green_function c c} {x | green_function c x < green_function c c} ∧
      g (fc c w) = w ∧ ∀ x, green_function c x < green_function c c → fc c (g x) = x := by
  have hG0 : 0 < green_function c 0 := green_zero_pos hM
  have hGc : green_function c c = 2 * green_function c 0 := by
    have := PuzzleBase.green_iterate (c := c) 1 0
    rwa [Function.iterate_one, pow_one, show fc c 0 = c by simp [fc_eq]] at this
  -- the ray through `c`
  obtain ⟨θ, hθ⟩ := exists_dynRay_eq (c := c) (z := c) (by linarith)
  have hE : eG c < Real.exp (green_function c c) := Real.exp_lt_exp.2 (by linarith)
  set P : Set ℂ := dynRay c θ '' Ici (Real.exp (green_function c c)) with hP
  have hPc : IsPreconnected P := isPreconnected_Ici.image _ ((continuousOn_dynRay_level c θ).mono fun s hs => hE.trans_le hs)
  have hPG : ∀ s, Real.exp (green_function c c) ≤ s → green_function c (dynRay c θ s) = Real.log s := fun s hs => green_dynRay (hE.trans_le hs)
  have hPb : ¬ Bornology.IsBounded P := fun hb => by
    obtain ⟨C, hC⟩ := ((hb.isCompact_closure.image (continuous_green_function c)).isBounded).exists_norm_le
    set s := max (Real.exp (green_function c c)) (Real.exp (C + 1)) with hs
    have h1 := hC _ (mem_image_of_mem _ (subset_closure (mem_image_of_mem _ (le_max_left _ _ : _ ≤ s))))
    rw [hPG s (le_max_left _ _)] at h1
    have h2 : C + 1 ≤ Real.log s := by rw [← Real.log_exp (C + 1)]; exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    linarith [Real.le_norm_self (Real.log s)]
  -- the root on the domain
  set D : Set ℂ := {x | green_function c x < green_function c c} with hD
  have hDo : IsOpen D := isOpen_lt (continuous_green_function c) continuous_const
  have hDc : IsConnected D := ⟨⟨_, hw⟩, isPreconnected_sublevel_green (by linarith)⟩
  obtain ⟨Q, hQd, hQ⟩ := exists_sqrt_sub hPc hPb ⟨_, self_mem_Ici, hθ⟩ hDo hDc fun z hz hzP => by
    obtain ⟨s, hs, rfl⟩ := hzP
    have h1 : green_function c (dynRay c θ s) < green_function c c := hz
    rw [hPG s hs, Real.log_lt_iff_lt_exp ((Real.exp_pos _).trans_le hs)] at h1
    exact absurd h1 (not_lt.2 hs)
  obtain ⟨g, hgd, hg, hgw⟩ : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ (∀ z ∈ D, g z ^ 2 = z - c) ∧ g (fc c w) = w := by
    have h1 : Q (fc c w) ^ 2 = w ^ 2 := by rw [hQ _ hw, fc_eq]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · exact ⟨Q, hQd, hQ, h⟩
    · exact ⟨fun z => -Q z, hQd.neg, fun z hz => by rw [neg_sq, hQ z hz], by show -Q _ = w; rw [h, neg_neg]⟩
  refine ⟨g, hgd, fun z hz => ?_, hgw, fun x hx => by rw [fc_eq, hg x hx, sub_add_cancel]⟩
  have h1 := PuzzleBase.green_iterate (c := c) 1 (g z)
  rw [Function.iterate_one, fc_eq, hg z hz, sub_add_cancel] at h1
  have h2 : green_function c z < green_function c c := hz
  have h3 := green_function_nonneg c z
  show green_function c (g z) < green_function c c
  linarith

/-- **A cycle with a multiplier of modulus `< 1` forces `c ∈ M`.** -/
theorem mem_mandelbrot_of_attracting {z : ℂ} {n : ℕ} (hn : 1 ≤ n) (hz : (fc c)^[n] z = z) (h : ‖deriv ((fc c)^[n]) z‖ < 1) :
    c ∈ MandelbrotSet := by
  by_contra hM
  have hG0 : 0 < green_function c 0 := green_zero_pos hM
  have hGc : green_function c c = 2 * green_function c 0 := by
    have := PuzzleBase.green_iterate (c := c) 1 0
    rwa [Function.iterate_one, pow_one, show fc c 0 = c by simp [fc_eq]] at this
  have hGz : green_function c z = 0 := by
    have h1 := PuzzleBase.green_iterate (c := c) n z
    rw [hz] at h1
    have h2 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
    nlinarith [green_function_nonneg c z]
  have hGi : ∀ k, green_function c ((fc c)^[k] z) = 0 := fun k => by rw [PuzzleBase.green_iterate, hGz, mul_zero]
  set D : Set ℂ := {x | green_function c x < green_function c c} with hD
  have hDo : IsOpen D := isOpen_lt (continuous_green_function c) continuous_const
  have hiD : ∀ k, (fc c)^[k] z ∈ D := fun k => by show green_function c _ < green_function c c; rw [hGi, hGc]; linarith
  -- the composition of the branches along the cycle
  have key : ∀ k, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ MapsTo g D D ∧ g ((fc c)^[k] z) = z ∧ ∀ x ∈ D, (fc c)^[k] (g x) = x := by
    intro k
    induction k with
    | zero => exact ⟨id, differentiableOn_id, mapsTo_id D, rfl, fun x _ => rfl⟩
    | succ k ih =>
      obtain ⟨g, hgd, hgD, hgz, hg⟩ := ih
      obtain ⟨g₁, h1d, h1D, h1z, h1⟩ := exists_branch_of_not_mem hM (w := (fc c)^[k] z) (by
        rw [← Function.iterate_succ_apply' (fc c)]; exact hiD (k + 1))
      refine ⟨g ∘ g₁, hgd.comp h1d h1D, hgD.comp h1D, ?_, fun x hx => ?_⟩
      · rw [Function.iterate_succ_apply', Function.comp_apply, h1z, hgz]
      · rw [Function.iterate_succ_apply', Function.comp_apply, hg _ (h1D hx), h1 x hx]
  obtain ⟨g, hgd, hgD, hgz, hg⟩ := key n
  rw [hz] at hgz
  have hzD : z ∈ D := hiD 0
  -- the derivative at `z` is `1 / λ`
  have hga := (hgd.differentiableAt (hDo.mem_nhds hzD)).hasDerivAt
  have hlg : deriv ((fc c)^[n]) z * deriv g z = 1 := by
    have h1 : HasDerivAt ((fc c)^[n]) (deriv ((fc c)^[n]) z) (g z) := by rw [hgz]; exact (differentiable_iterate_fc c n z).hasDerivAt
    exact (h1.comp z hga).unique ((hasDerivAt_id z).congr_of_eventuallyEq (by filter_upwards [hDo.mem_nhds hzD] with x hx using hg x hx))
  have hnorm : 1 < ‖deriv g z‖ := by
    have h1 : ‖deriv ((fc c)^[n]) z‖ * ‖deriv g z‖ = 1 := by rw [← norm_mul, hlg, norm_one]
    by_contra h3; push Not at h3; nlinarith [norm_nonneg (deriv g z), norm_nonneg (deriv ((fc c)^[n]) z)]
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hDo.mem_nhds hzD)
  have hit : ∀ n, DifferentiableOn ℂ g^[n] D := fun n => by
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih => rw [Function.iterate_succ']; exact hgd.comp ih (hgD.iterate n)
  have hbd : ∀ n : ℕ, ‖deriv g z‖ ^ n ≤ max (48 * (1 + ‖c‖)) (Real.exp (green_function c c) + 1) / r := fun n => by
    have h1 : HasDerivAt g^[n] (deriv g z ^ n) z := HasDerivAt.iterate z hga hgz n
    have h2 := norm_deriv_le_of_forall_mem_sphere_norm_le hr ((hit n).diffContOnCl_ball hrD) fun x hx =>
      norm_le_of_green_le c (le_of_lt (hgD.iterate n (hrD (sphere_subset_closedBall hx))) : green_function c (g^[n] x) ≤ green_function c c)
    rwa [h1.deriv, norm_pow] at h2
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hnorm).eventually_gt_atTop _).exists
  exact absurd (hbd n) (not_le.2 hn)

end

end MLC.Quadratic
