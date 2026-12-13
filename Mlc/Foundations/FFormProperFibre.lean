import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Fibres of a proper holomorphic map are finite; critical points are isolated

A map `f : U → V` between open subsets of `ℂ` is *proper* if the preimage `U ∩ f⁻¹(K)` of every
compact `K ⊆ V` is compact (Bourbaki; Milnor, *Dynamics in one complex variable*, Appendix; Douady
and Hubbard's polynomial-like maps are proper holomorphic maps `f : U → V` between bounded open
sets). This file proves, for a proper holomorphic `f : U → V` with `U` bounded:

* `ProperHolomorphic.not_eventuallyEq_const`: `f` is constant near no point of `U` (a constant
  component of `U` would equal its own fibre, a compact open nonempty subset of `ℂ`);
* `ProperHolomorphic.finite_fibre`: every fibre `U ∩ f⁻¹{w}` is finite (discrete by the identity
  theorem, compact by properness);
* `ProperHolomorphic.critical_isolated`: the zeros of `f'` are isolated: near every point of `U`
  there is no other critical point;
* `ProperHolomorphic.finite_critical_of_compact`: the preimage `U ∩ f⁻¹(K)` of a compact `K ⊆ V`
  contains finitely many critical points.

Non-vacuity: `properHolomorphic_sq` (the map `z ↦ z²` of the disc of radius `2` onto the disc of
radius `4`).
-/

namespace MLC.Foundations.Form

open Set Filter Topology Metric

/-- A proper holomorphic map between open subsets of the plane. -/
structure ProperHolomorphic (f : ℂ → ℂ) (U V : Set ℂ) : Prop where
  isOpen_dom : IsOpen U
  isOpen_cod : IsOpen V
  mapsTo : MapsTo f U V
  holo : DifferentiableOn ℂ f U
  proper : ∀ K ⊆ V, IsCompact K → IsCompact (U ∩ f ⁻¹' K)

/-- A compact set all of whose points are isolated from a set `S ⊆ C` (in the punctured sense)
contains finitely many points of `S`. -/
theorem finite_of_isCompact_of_isolated {C S : Set ℂ} (hC : IsCompact C) (hS : S ⊆ C)
    (hiso : ∀ x ∈ C, ∀ᶠ y in 𝓝[≠] x, y ∉ S) : S.Finite := by
  have hU : ∀ x ∈ C, {y | y ≠ x → y ∉ S} ∈ 𝓝 x := by
    intro x hx
    have := hiso x hx
    rw [eventually_nhdsWithin_iff] at this
    exact this
  obtain ⟨t, -, hcover⟩ := hC.elim_nhds_subcover (fun x => {y | y ≠ x → y ∉ S}) hU
  refine (t.finite_toSet).subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcover (hS hy))
  by_contra hne
  have : y ≠ x := fun e => hne (e ▸ hx)
  exact hyx this hy

namespace ProperHolomorphic

variable {f : ℂ → ℂ} {U V : Set ℂ} (h : ProperHolomorphic f U V)
include h

theorem analyticOnNhd : AnalyticOnNhd ℂ f U := h.holo.analyticOnNhd h.isOpen_dom

theorem isCompact_fibre (w : ℂ) : IsCompact (U ∩ f ⁻¹' {w}) := by
  by_cases hw : w ∈ V
  · exact h.proper {w} (singleton_subset_iff.2 hw) isCompact_singleton
  · have : U ∩ f ⁻¹' {w} = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hz hfz
      exact hw (hfz ▸ h.mapsTo hz)
    rw [this]
    exact isCompact_empty

/-- **A proper holomorphic map on a bounded domain is constant near no point.** -/
theorem not_eventuallyEq_const (hU : Bornology.IsBounded U) {z : ℂ} (hz : z ∈ U) :
    ¬ (f =ᶠ[𝓝 z] fun _ => f z) := by
  intro hconst
  set C := connectedComponentIn U z
  have hCU : C ⊆ U := connectedComponentIn_subset U z
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hCopen : IsOpen C := h.isOpen_dom.connectedComponentIn
  have hCconn : IsPreconnected C := isPreconnected_connectedComponentIn
  -- `f = f z` on the component, by the identity theorem
  have hEq : EqOn f (fun _ => f z) C :=
    (h.analyticOnNhd.mono hCU).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hCconn
      hzC hconst
  have hCF : C ⊆ U ∩ f ⁻¹' {f z} := fun y hy => ⟨hCU hy, hEq hy⟩
  have hFclosed : IsClosed (U ∩ f ⁻¹' {f z}) := (h.isCompact_fibre (f z)).isClosed
  have hclU : closure C ⊆ U := (closure_minimal hCF hFclosed).trans inter_subset_left
  have hclC : closure C ⊆ C :=
    hCconn.closure.subset_connectedComponentIn (subset_closure hzC) hclU
  have hCclosed : IsClosed C := closure_subset_iff_isClosed.1 hclC
  have huniv : C = univ := IsClopen.eq_univ ⟨hCclosed, hCopen⟩ ⟨z, hzC⟩
  apply NormedSpace.unbounded_univ ℝ ℂ
  rw [← huniv]
  exact hU.subset hCU

/-- On a bounded domain a proper holomorphic map is locally non-constant everywhere. -/
theorem nonconst_of_bounded (hU : Bornology.IsBounded U) :
    ∀ z ∈ U, ¬ (f =ᶠ[𝓝 z] fun _ => f z) := fun _ hz => h.not_eventuallyEq_const hU hz

/-- **Fibres of a proper holomorphic map on a bounded domain are finite.** -/
theorem finite_fibre (hU : ∀ z ∈ U, ¬ (f =ᶠ[𝓝 z] fun _ => f z)) (w : ℂ) : (U ∩ f ⁻¹' {w}).Finite := by
  refine finite_of_isCompact_of_isolated (h.isCompact_fibre w) subset_rfl fun z hz => ?_
  have hfz : f z = w := hz.2
  rcases (h.analyticOnNhd z hz.1).eventually_eq_or_eventually_ne
    (analyticAt_const (v := w)) with h1 | h1
  · exact absurd (h1.mono fun y hy => hy.trans hfz.symm) (hU z hz.1)
  · exact h1.mono fun y hy hyF => hy hyF.2

/-- **The critical points of a proper holomorphic map on a bounded domain are isolated**: every
point of `U` has a punctured neighbourhood without zeros of `f'`. -/
theorem critical_isolated (hU : ∀ z ∈ U, ¬ (f =ᶠ[𝓝 z] fun _ => f z)) {z : ℂ} (hz : z ∈ U) :
    ∀ᶠ y in 𝓝[≠] z, deriv f y ≠ 0 := by
  rcases (h.analyticOnNhd.deriv z hz).eventually_eq_or_eventually_ne
    (analyticAt_const (v := (0 : ℂ))) with h1 | h1
  · exfalso
    obtain ⟨r, hr, hball⟩ : ∃ r > 0, ball z r ⊆ U ∩ {y | deriv f y = 0} :=
      Metric.mem_nhds_iff.1 (inter_mem (h.isOpen_dom.mem_nhds hz) h1)
    have hdiff : DifferentiableOn ℂ f (ball z r) :=
      h.holo.mono fun y hy => (hball hy).1
    have hfd : EqOn (fderiv ℂ f) 0 (ball z r) := by
      intro y hy
      have hy0 : deriv f y = 0 := (hball hy).2
      exact ContinuousLinearMap.ext_ring (by simpa using hy0)
    apply hU z hz
    filter_upwards [ball_mem_nhds z hr] with y hy
    exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z r).isPreconnected hdiff hfd hy
      (mem_ball_self hr)
  · exact h1

/-- **The preimage of a compact set contains finitely many critical points.** -/
theorem finite_critical_of_compact (hU : ∀ z ∈ U, ¬ (f =ᶠ[𝓝 z] fun _ => f z)) {K : Set ℂ} (hKV : K ⊆ V)
    (hK : IsCompact K) : {z | z ∈ U ∩ f ⁻¹' K ∧ deriv f z = 0}.Finite := by
  refine finite_of_isCompact_of_isolated (h.proper K hKV hK) (fun z hz => hz.1) fun z hz => ?_
  exact (h.critical_isolated hU hz.1).mono fun y hy hyS => hy hyS.2

end ProperHolomorphic

/-- Non-vacuity: `z ↦ z²` is a proper holomorphic map of the disc of radius `2` onto the disc of
radius `4`. -/
theorem properHolomorphic_sq :
    ProperHolomorphic (fun z => z ^ 2) (ball 0 2) (ball 0 4) := by
  refine ⟨isOpen_ball, isOpen_ball, ?_, ?_, ?_⟩
  · intro z hz
    simp only [mem_ball, dist_zero_right] at hz ⊢
    rw [norm_pow]
    nlinarith [norm_nonneg z]
  · exact (differentiable_id.pow 2).differentiableOn
  · intro K hKV hK
    have hsub : ball (0 : ℂ) 2 ∩ (fun z => z ^ 2) ⁻¹' K = (fun z : ℂ => z ^ 2) ⁻¹' K := by
      refine inter_eq_right.2 fun z hz => ?_
      have h4 := hKV hz
      simp only [mem_ball, dist_zero_right] at h4 ⊢
      rw [norm_pow] at h4
      nlinarith [norm_nonneg z]
    rw [hsub]
    refine Metric.isCompact_of_isClosed_isBounded
      (hK.isClosed.preimage (continuous_id.pow 2)) ?_
    refine (isBounded_ball (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
    have h4 := hKV hz
    simp only [mem_ball, dist_zero_right] at h4 ⊢
    rw [norm_pow] at h4
    nlinarith [norm_nonneg z]

end MLC.Foundations.Form
