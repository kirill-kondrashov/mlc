import Mathlib
import Mlc.Foundations.FDynParabolicFinite
import Mlc.Foundations.FFormIterate

/-!
# Periodic parameter rays land at parabolic parameters

A parameter `c₀` for which `0` is periodic (`f_{c₀}^p 0 = 0`, a *centre*) lies in the interior of the
Mandelbrot set: `f_c^p` maps a small disc about `0` into itself for `c` near `c₀`, because
`(f_{c₀}^p)'(0) = 0`, so the critical orbit stays bounded (`periodic_critical_mem_interior`). An
accumulation point of a parameter ray is a limit of points outside `M`, hence not interior
(`rayAccum_not_mem_interior`). In the dichotomy `iterate_eq_or_parabolic` at `k = 0` the first
alternative `f_{c₀}^p c₀ = c₀` says that `c₀` is a centre; it is therefore excluded, and the periodic
dynamical ray lands at a point with multiplier exactly `1`: **an accumulation point of a periodic
parameter ray is a parabolic parameter** (`rayAccum_periodic_parabolic`).
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

lemma continuous_iterate_joint (n : ℕ) : Continuous (fun q : ℂ × ℂ => (fc q.1)^[n] q.2) := by
  have h := continuous_orbit_joint n
  have h2 : (fun q : ℂ × ℂ => (fc q.1)^[n] q.2) = fun q => orbit q.1 q.2 n := by
    funext q; rw [orbit_eq_iterate_fc_aux]
  rw [h2]; exact h

/-- Uniform bound of the first `k` iterates on a ball. -/
lemma exists_bound_iterates (c : ℂ) (ε : ℝ) (k : ℕ) :
    ∃ B : ℝ, ∀ i ≤ k, ∀ w ∈ closedBall (0 : ℂ) ε, ‖(fc c)^[i] w‖ ≤ B := by
  induction k with
  | zero => exact ⟨ε, fun i hi w hw => by
      have : i = 0 := by omega
      subst this; simpa using hw⟩
  | succ k ih =>
    obtain ⟨B, hB⟩ := ih
    have hc : Continuous ((fc c)^[k + 1]) := by
      have := (continuous_iterate_joint (k + 1)).comp (continuous_const.prodMk continuous_id :
        Continuous fun w : ℂ => (c, w))
      exact this
    obtain ⟨B', hB'⟩ := (isCompact_closedBall (0 : ℂ) ε).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max B B', fun i hi w hw => ?_⟩
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact le_trans (hB i (by omega) w hw) (le_max_left _ _)
    · have : i = k + 1 := by omega
      subst this
      exact le_trans (hB' w hw) (le_max_right _ _)

/-- **A centre lies in the interior of the Mandelbrot set.** -/
theorem periodic_critical_mem_interior {c₀ : ℂ} {p : ℕ} (hp : 1 ≤ p)
    (h0 : (fc c₀)^[p] 0 = 0) : c₀ ∈ interior MandelbrotSet := by
  have hder : iterDeriv p (c₀, 0) = 0 := by
    unfold iterDeriv
    refine Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 (by omega)) ?_
    simp
  -- the derivative of `f_c^p` is small near `(c₀, 0)`
  have hev : ∀ᶠ q in 𝓝 (c₀, (0 : ℂ)), dist (iterDeriv p q) 0 < 1 / 4 := by
    have := (continuous_iterDeriv p).continuousAt (x := (c₀, (0 : ℂ)))
    have h2 := this.eventually (Metric.ball_mem_nhds (iterDeriv p (c₀, (0 : ℂ))) (by norm_num : (0:ℝ) < 1 / 4))
    rw [hder] at h2
    exact h2
  obtain ⟨ε', hε', hP⟩ := Metric.eventually_nhds_iff.1 hev
  set ε : ℝ := ε' / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  -- `f_c^p 0` is small
  have hev0 : ∀ᶠ c in 𝓝 c₀, ‖(fc c)^[p] 0‖ < ε / 2 := by
    have := (continuous_iterate_joint p).comp (continuous_id.prodMk continuous_const :
      Continuous fun c : ℂ => (c, (0 : ℂ)))
    have h1 := this.continuousAt (x := c₀)
    simp only [Function.comp_def, id] at h1
    have h2 := h1.eventually (Metric.ball_mem_nhds ((fc c₀)^[p] 0) (by linarith : (0:ℝ) < ε / 2))
    rw [h0] at h2
    exact h2.mono fun c hc => by simpa using hc
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.eventually_nhds_iff.1 hev0
  set δ : ℝ := min δ1 ε with hδdef
  have hδ : 0 < δ := lt_min hδ1 hε
  have hmem : ball c₀ δ ⊆ MandelbrotSet := by
    intro c hc
    have hcc : dist c c₀ < δ := hc
    have hcδ1 : dist c c₀ < δ1 := lt_of_lt_of_le hcc (min_le_left _ _)
    have hcε : dist c c₀ < ε := lt_of_lt_of_le hcc (min_le_right _ _)
    have h00 : ‖(fc c)^[p] 0‖ < ε / 2 := hδ1' hcδ1
    -- invariance of the disc
    have hinv : ∀ w ∈ closedBall (0 : ℂ) ε, (fc c)^[p] w ∈ closedBall (0 : ℂ) ε := by
      intro w hw
      have hw' : ‖w‖ ≤ ε := by simpa using hw
      have hG : ∀ x ∈ closedBall (0 : ℂ) ε,
          HasDerivWithinAt ((fc c)^[p]) (iterDeriv p (c, x)) (closedBall (0 : ℂ) ε) x :=
        fun x _ => (MLC.Foundations.Form.hasDerivAt_iterate_fc c x p).hasDerivWithinAt
      have hbd : ∀ x ∈ closedBall (0 : ℂ) ε, ‖iterDeriv p (c, x)‖ ≤ 1 / 4 := by
        intro x hx
        have hx' : ‖x‖ ≤ ε := by simpa using hx
        have : dist (c, x) (c₀, (0 : ℂ)) < ε' := by
          rw [Prod.dist_eq]
          exact max_lt (by rw [hεdef] at hcε; linarith) (by rw [dist_zero_right, hεdef] at *; linarith)
        have := hP this
        simpa using this.le
      have key := (convex_closedBall (0 : ℂ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le hG hbd
        (mem_closedBall_self hε.le) hw
      rw [mem_closedBall_zero_iff]
      have h1 : ‖(fc c)^[p] w‖ ≤ ‖(fc c)^[p] w - (fc c)^[p] 0‖ + ‖(fc c)^[p] 0‖ := by
        have := norm_sub_norm_le ((fc c)^[p] w) ((fc c)^[p] 0)
        linarith [norm_nonneg ((fc c)^[p] 0)]
      have h2 : ‖w - 0‖ = ‖w‖ := by simp
      rw [h2] at key
      linarith
    -- the orbit of `0` stays bounded
    obtain ⟨B, hB⟩ := exists_bound_iterates c ε p
    have hq : ∀ q : ℕ, ((fc c)^[p])^[q] 0 ∈ closedBall (0 : ℂ) ε := by
      intro q
      induction q with
      | zero => simpa using hε.le
      | succ q ih =>
        rw [Function.iterate_succ_apply']
        exact hinv _ ih
    refine ⟨max B 0, fun n => ?_⟩
    rw [orbit_eq_iterate_fc_aux]
    have hn2 : (fc c)^[n] 0 = (fc c)^[n % p] (((fc c)^[p])^[n / p] 0) := by
      rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mod_add_div]
    rw [hn2]
    exact le_trans (hB (n % p) (by have := Nat.mod_lt n (show 0 < p by omega); omega) _ (hq _))
      (le_max_left _ _)
  exact interior_maximal hmem isOpen_ball (mem_ball_self hδ)

/-- An accumulation point of a parameter ray is not an interior point of `M`. -/
theorem rayAccum_not_mem_interior {θ : ℝ} {c₀ : ℂ} (hc₀ : c₀ ∈ rayAccum θ) :
    c₀ ∉ interior MandelbrotSet := by
  intro hint
  have hcl : c₀ ∈ rayTail θ 0 := mem_iInter.1 hc₀ 0
  rw [rayTail, mem_closure_iff_nhds] at hcl
  obtain ⟨z, hzU, r, ⟨hr1, -⟩, rfl⟩ := hcl _ (isOpen_interior.mem_nhds hint)
  exact paraRay_mem hr1 (interior_subset hzU)

/-- **An accumulation point of a periodic parameter ray is a parabolic parameter.** If
`2^p θ ≡ θ` and `c₀` is an accumulation point of `R_θ`, the dynamical ray of angle `θ` of `f_{c₀}`
lands at a fixed point `z` of `f_{c₀}^p` with multiplier exactly `1`. -/
theorem rayAccum_periodic_parabolic {θ : ℝ} {p : ℕ} (hp : 1 ≤ p) {m : ℤ}
    (hm : (2 : ℝ) ^ p * θ = θ + m) {c₀ : ℂ} (hc₀ : c₀ ∈ rayAccum θ) :
    ∃ z, Tendsto (fun s : ℝ => dynRay c₀ θ s) (𝓝[>] 1) (𝓝 z) ∧
      (fc c₀)^[p] z = z ∧ deriv ((fc c₀)^[p]) z = 1 := by
  have hm' : (2 : ℝ) ^ (0 + p) * θ = 2 ^ 0 * θ + m := by simpa using hm
  rcases iterate_eq_or_parabolic hp hm' hc₀ with h | ⟨z, hz, hfix, hd⟩
  · exfalso
    simp only [zero_add, Function.iterate_zero, id] at h
    have hf0 : c₀ = fc c₀ 0 := by simp [fc]
    have h1 : (fc c₀)^[p] (fc c₀ 0) = fc c₀ 0 := by rw [← hf0]; exact h
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at h1
    have h3 : (fc c₀)^[p] 0 = 0 := by
      have : fc c₀ ((fc c₀)^[p] 0) = fc c₀ 0 := h1
      simpa [fc] using this
    exact rayAccum_not_mem_interior hc₀ (periodic_critical_mem_interior hp h3)
  · simp only [pow_zero, one_mul] at hz
    exact ⟨z, hz, hfix, hd⟩

end

end MLC.Quadratic
