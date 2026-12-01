import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mlc.Research.Wave.WDYPolyLike

/-!
# Proper holomorphic maps: finite fibres and isolated critical points

Let `U, V ⊆ ℂ` be open and `f` holomorphic on `U` with `f(U) ⊆ V`, proper in the sense that
`U ∩ f⁻¹(K)` is compact for every compact `K ⊆ V` (Milnor, *Dynamics in one complex variable*,
Lemma 7.1 context; Douady–Hubbard, polynomial-like maps). Then:

* `not_eventually_const_of_proper`: `f` is constant near no point of `U` (otherwise the set where `f`
  is locally equal to the value would be a nonempty clopen subset of `ℂ` contained in a compact
  fibre);
* `finite_fiber_of_proper`: every fibre `U ∩ f⁻¹{w}` is finite (compact and discrete);
* `eventually_deriv_ne_zero_of_proper`: the critical points of `f` in `U` are isolated.

The last section applies this to the repository's `MLC.Research.WDY.PolynomialLike`; in particular
the `finsum` defining `fiberMult` runs over a finite set.
No boundedness of `U` or `V` is needed.
-/

open Set Filter Topology Metric

namespace MLC.Foundations.Riem

variable {U V : Set ℂ} {f : ℂ → ℂ}

/-- A proper holomorphic map is constant near no point of its domain. -/
theorem not_eventually_const_of_proper (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hmaps : MapsTo f U V) (hprop : ∀ K ⊆ V, IsCompact K → IsCompact (U ∩ f ⁻¹' K)) {z : ℂ}
    (hz : z ∈ U) : ¬ ∀ᶠ y in 𝓝 z, f y = f z := by
  intro hev
  set w := f z
  have hfib : IsCompact (U ∩ f ⁻¹' {w}) :=
    hprop {w} (singleton_subset_iff.mpr (hmaps hz)) isCompact_singleton
  set S : Set ℂ := {y | y ∈ U ∧ ∀ᶠ x in 𝓝 y, f x = w} with hS
  have hSfib : S ⊆ U ∩ f ⁻¹' {w} := fun y hy => ⟨hy.1, hy.2.self_of_nhds⟩
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [hU.mem_nhds hy.1, hy.2.eventually_nhds] with x hxU hx using ⟨hxU, hx⟩
  have hSclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun y hy => ?_
    have hyF : y ∈ U ∩ f ⁻¹' {w} := hfib.isClosed.closure_subset (closure_mono hSfib hy)
    by_contra hyS
    have han : AnalyticAt ℂ (fun x => f x - w) y :=
      (hf.analyticOnNhd hU y hyF.1).sub analyticAt_const
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact hyS ⟨hyF.1, h.mono fun x hx => sub_eq_zero.mp hx⟩
    · rw [eventually_nhdsWithin_iff] at h
      obtain ⟨x, hxN, hxS⟩ := mem_closure_iff_nhds.mp hy _ h
      have hxy : x ≠ y := fun hxy => hyS (hxy ▸ hxS)
      exact hxN hxy (sub_eq_zero.mpr (hxS.2.self_of_nhds))
  have hSuniv : S = univ :=
    (isClopen_iff.mp ⟨hSclosed, hSopen⟩).resolve_left (Nonempty.ne_empty ⟨z, hz, hev⟩)
  have : IsCompact (univ : Set ℂ) := hSuniv ▸ hfib.of_isClosed_subset hSclosed hSfib
  exact noncompact_univ ℂ this

/-- The zeros of `f - w` in `U` are isolated. -/
theorem eventually_ne_of_proper (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hmaps : MapsTo f U V) (hprop : ∀ K ⊆ V, IsCompact K → IsCompact (U ∩ f ⁻¹' K)) {z : ℂ}
    (hz : z ∈ U) : ∀ᶠ y in 𝓝[≠] z, f y ≠ f z := by
  have han : AnalyticAt ℂ (fun x => f x - f z) z :=
    (hf.analyticOnNhd hU z hz).sub analyticAt_const
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (h.mono fun x hx => sub_eq_zero.mp hx)
      (not_eventually_const_of_proper hU hf hmaps hprop hz)
  · exact h.mono fun x hx => sub_ne_zero.mp hx

/-- **The fibres of a proper holomorphic map are finite.** -/
theorem finite_fiber_of_proper (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hmaps : MapsTo f U V) (hprop : ∀ K ⊆ V, IsCompact K → IsCompact (U ∩ f ⁻¹' K)) (w : ℂ) :
    (U ∩ f ⁻¹' {w}).Finite := by
  by_cases hw : w ∈ V
  · have hfib : IsCompact (U ∩ f ⁻¹' {w}) :=
      hprop {w} (singleton_subset_iff.mpr hw) isCompact_singleton
    obtain ⟨t, -, ht⟩ := hfib.elim_nhds_subcover (fun x => {y | y = x ∨ f y ≠ w}) (by
      intro x hx
      have h := eventually_ne_of_proper hU hf hmaps hprop hx.1
      rw [eventually_nhdsWithin_iff] at h
      filter_upwards [h] with y hy
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr (by have := hy hyx; rwa [show f x = w from hx.2] at this))
    refine t.finite_toSet.subset fun y hy => ?_
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht hy)
    rcases hyx with h | h
    · rw [h]; exact hxt
    · exact absurd hy.2 h
  · convert finite_empty
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_and]
    intro hy hfy
    exact hw (hfy ▸ hmaps hy)

/-- **The critical points of a proper holomorphic map are isolated.** -/
theorem eventually_deriv_ne_zero_of_proper (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hmaps : MapsTo f U V) (hprop : ∀ K ⊆ V, IsCompact K → IsCompact (U ∩ f ⁻¹' K)) {z : ℂ}
    (hz : z ∈ U) : ∀ᶠ y in 𝓝[≠] z, deriv f y ≠ 0 := by
  have han : AnalyticAt ℂ (deriv f) z := (hf.analyticOnNhd hU).deriv z hz
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h.and (hU.mem_nhds hz))
    apply not_eventually_const_of_proper hU hf hmaps hprop hz
    filter_upwards [ball_mem_nhds z hr] with y hy
    have := (convex_ball z r).norm_image_sub_le_of_norm_deriv_le (f := f) (C := 0)
      (fun x hx => hf.differentiableAt (hU.mem_nhds (hball x hx).2))
      (fun x hx => by rw [(hball x hx).1]; simp) (mem_ball_self hr) hy
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  · exact h

/-! ### Polynomial-like maps of the repository -/

open MLC.Research.WDY in
/-- The fibres of a polynomial-like map are finite. -/
theorem PolynomialLike.finite_fiber {d : ℕ} (P : PolynomialLike d) (w : ℂ) :
    (P.dom ∩ P.toFun ⁻¹' {w}).Finite :=
  finite_fiber_of_proper P.isOpen_dom P.differentiableOn P.mapsTo P.proper w

open MLC.Research.WDY in
/-- The set over which `fiberMult` sums is finite. -/
theorem PolynomialLike.finite_fiberMult_support {d : ℕ} (P : PolynomialLike d) (w : ℂ) :
    {z | z ∈ P.dom ∧ P.toFun z = w}.Finite :=
  finite_fiber_of_proper P.isOpen_dom P.differentiableOn P.mapsTo P.proper w

open MLC.Research.WDY in
/-- The critical points of a polynomial-like map are isolated. -/
theorem PolynomialLike.eventually_deriv_ne_zero {d : ℕ} (P : PolynomialLike d) {z : ℂ}
    (hz : z ∈ P.dom) : ∀ᶠ y in 𝓝[≠] z, deriv P.toFun y ≠ 0 :=
  eventually_deriv_ne_zero_of_proper P.isOpen_dom P.differentiableOn P.mapsTo P.proper hz

open MLC.Research.WDY in
/-- A polynomial-like map is constant near no point of its domain. -/
theorem PolynomialLike.not_eventually_const {d : ℕ} (P : PolynomialLike d) {z : ℂ}
    (hz : z ∈ P.dom) : ¬ ∀ᶠ y in 𝓝 z, P.toFun y = P.toFun z :=
  not_eventually_const_of_proper P.isOpen_dom P.differentiableOn P.mapsTo P.proper hz

end MLC.Foundations.Riem
