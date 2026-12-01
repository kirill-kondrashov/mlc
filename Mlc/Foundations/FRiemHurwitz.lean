import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Hurwitz's theorem

Let `f n → g` locally uniformly on a connected open set `U ⊆ ℂ`, with every `f n` holomorphic.

* `hurwitz_zero_free`: if every `f n` has no zero in `U`, then `g` has no zero in `U` or `g` is
  identically zero on `U` (Ahlfors, *Complex Analysis*, §5.5.1, Cor. 2; Conway, VII.2.5).
* `hurwitz_injOn`: if every `f n` is injective on `U`, then `g` is injective on `U` or `g` is
  constant on `U` (Conway, VII.2.6; Ahlfors §6.1).

The proofs avoid the argument principle: the local lemma `false_of_tendstoUniformlyOn_closedBall`
applies the maximum modulus principle to `1 / f n` on a small disc around a zero of the limit.
-/

open Set Filter Topology Metric

namespace MLC.Foundations.Riem

/-- Local form of Hurwitz's theorem: zero-free holomorphic functions on a closed disc cannot
converge uniformly to a function that vanishes at the centre and has no zero on the boundary
circle. -/
theorem false_of_tendstoUniformlyOn_closedBall {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hr : 0 < r) (hg : ∀ n, DifferentiableOn ℂ (g n) (closedBall a r))
    (hg0 : ∀ n, ∀ z ∈ closedBall a r, g n z ≠ 0)
    (hlim : TendstoUniformlyOn g f atTop (closedBall a r))
    (hfc : ContinuousOn f (sphere a r)) (hfa : f a = 0) (hfs : ∀ z ∈ sphere a r, f z ≠ 0) :
    False := by
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere a r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hfc.norm
  set m := ‖f z₀‖ with hm_def
  have hm : 0 < m := norm_pos_iff.mpr (hfs z₀ hz₀)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hlim (m / 2) (by positivity)).exists
  have hsph : ∀ z ∈ sphere a r, ‖(g n z)⁻¹‖ ≤ 2 / m := by
    intro z hz
    have h1 : m ≤ ‖f z‖ := hmin hz
    have h2 := hn z (sphere_subset_closedBall hz)
    rw [dist_eq_norm] at h2
    have h3 : m / 2 ≤ ‖g n z‖ := by
      have := norm_sub_norm_le (f z) (f z - g n z)
      simp only [sub_sub_cancel] at this
      linarith
    rw [norm_inv]
    calc ‖g n z‖⁻¹ ≤ (m / 2)⁻¹ := inv_anti₀ (by positivity) h3
      _ = 2 / m := by rw [inv_div]
  have hdc : DiffContOnCl ℂ (fun z => (g n z)⁻¹) (ball a r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball a hr.ne']
    exact (hg n).inv (hg0 n)
  have hca := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc
    (by rw [frontier_ball a hr.ne']; exact hsph) (subset_closure (mem_ball_self hr))
  have hna := hn a (mem_closedBall_self hr.le)
  rw [hfa, dist_eq_norm, zero_sub, norm_neg] at hna
  have hga : 0 < ‖g n a‖ := norm_pos_iff.mpr (hg0 n a (mem_closedBall_self hr.le))
  rw [norm_inv] at hca
  have : m / 2 ≤ ‖g n a‖ := by
    have := (inv_le_comm₀ hga (by positivity)).mp hca
    rwa [inv_div] at this
  linarith

/-- An isolated zero of a function holomorphic on an open set is the centre of a small closed disc
inside the set whose boundary circle carries no zero. -/
theorem exists_closedBall_of_eventually_ne {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} {a : ℂ}
    (ha : a ∈ U) (hf : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ r, 0 < r ∧ r < ρ ∧ closedBall a r ⊆ U ∧ ∀ z ∈ sphere a r, f z ≠ 0 := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hf
  obtain ⟨ε, hε, hfε⟩ := hf
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU a ha
  refine ⟨min (min ε δ) ρ / 2, by positivity, ?_, ?_, ?_⟩
  · have := min_le_right (min ε δ) ρ; linarith
  · refine (closedBall_subset_ball ?_).trans hball
    have := min_le_right ε δ; have := min_le_left (min ε δ) ρ; have : 0 < min (min ε δ) ρ := by positivity
    linarith
  · intro z hz
    have hz' : dist z a = min (min ε δ) ρ / 2 := hz
    have hpos : 0 < min (min ε δ) ρ := by positivity
    refine hfε ?_ ?_
    · have := min_le_left ε δ; have := min_le_left (min ε δ) ρ; linarith
    · intro h
      rw [mem_singleton_iff] at h
      rw [h, dist_self] at hz'
      linarith

/-- **Hurwitz's theorem.** A locally uniform limit of zero-free holomorphic functions on a connected
open set is either zero-free or identically zero. -/
theorem hurwitz_zero_free {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hf0 : ∀ n, ∀ z ∈ U, f n z ≠ 0) (hlim : TendstoLocallyUniformlyOn f g atTop U) :
    (∀ z ∈ U, g z ≠ 0) ∨ EqOn g 0 U := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨a, ha, hga⟩, hne⟩ := hcon
  have hgd : DifferentiableOn ℂ g U := hlim.differentiableOn (Eventually.of_forall hf) hU
  have han := hgd.analyticOnNhd hU
  rcases (han a ha).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact hne (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc ha h)
  · obtain ⟨r, hr, -, hsub, hsph⟩ := exists_closedBall_of_eventually_ne hU ha h 1 one_pos
    exact false_of_tendstoUniformlyOn_closedBall hr (fun n => (hf n).mono hsub)
      (fun n z hz => hf0 n z (hsub hz))
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim _ hsub
        (isCompact_closedBall a r))
      (hgd.continuousOn.mono (sphere_subset_closedBall.trans hsub)) hga hsph

/-- **Hurwitz's theorem**, injective version. A locally uniform limit of injective holomorphic
functions on a connected open set is either injective or constant. -/
theorem hurwitz_injOn {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hinj : ∀ n, InjOn (f n) U) (hlim : TendstoLocallyUniformlyOn f g atTop U) :
    InjOn g U ∨ ∃ c, ∀ z ∈ U, g z = c := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hni, hnc⟩ := hcon
  simp only [InjOn, not_forall] at hni
  obtain ⟨b, hb, c, hc, hbc, hne⟩ := hni
  have hgd : DifferentiableOn ℂ g U := hlim.differentiableOn (Eventually.of_forall hf) hU
  have han : AnalyticOnNhd ℂ (fun z => g z - g b) U := (hgd.sub_const (g b)).analyticOnNhd hU
  have hhc : g c - g b = 0 := by rw [hbc, sub_self]
  rcases (han c hc).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨z, hz, hgz⟩ := hnc (g b)
    exact hgz (sub_eq_zero.mp (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hc h hz))
  · have hdbc : 0 < dist b c := dist_pos.mpr hne
    obtain ⟨r, hr, hrb, hsub, hsph⟩ := exists_closedBall_of_eventually_ne hU hc h _ hdbc
    have hbnot : ∀ z ∈ closedBall c r, z ≠ b := by
      rintro z hz rfl
      rw [mem_closedBall] at hz
      linarith
    have hunif : TendstoUniformlyOn (fun n z => f n z - f n b) (fun z => g z - g b) atTop
        (closedBall c r) :=
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim _ hsub
        (isCompact_closedBall c r)).sub ((hlim.tendsto_at hb).tendstoUniformlyOn_const _)
    exact false_of_tendstoUniformlyOn_closedBall hr
      (fun n => ((hf n).mono hsub).sub_const _)
      (fun n z hz => sub_ne_zero.mpr fun he => hbnot z hz (hinj n (hsub hz) hb he))
      hunif ((hgd.continuousOn.mono (sphere_subset_closedBall.trans hsub)).sub continuousOn_const)
      hhc hsph

end MLC.Foundations.Riem
