import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# A self-map of a bounded domain with a fixed point that does not attract

**`exists_iterates_tendsto_id`**: let `g` map a bounded connected open set `D` into itself, holomorphically, and let `g z = z`, `|g'(z)| ≥ 1`. Then some
iterates `g^{m_k}`, `m_k ≥ 1`, converge to the identity on `D`.

This replaces the case of equality in the lemma of Schwarz; `D` need not be simply connected, and no Riemann map is used. The proof is the classical one
(H. Cartan) with the theorem of Montel of Tau Ceti: a subsequence `g^{φ k}` has a limit `h` with `|h'(z)| ≥ 1`, and a limit `h₂` of a subsequence of
`g^{φ (k+1) - φ k}` satisfies `h₂ ∘ h = h` near `z`. So `h₂` is the identity near `z`, hence on `D`.
-/

open Filter Topology Set Metric

namespace MLC.Foundations

/-- **Iterates that converge to the identity.** -/
theorem exists_iterates_tendsto_id {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D) (hDb : Bornology.IsBounded D) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g D) (hm : MapsTo g D D) {z : ℂ} (hz : z ∈ D) (hgz : g z = z) (h1 : 1 ≤ ‖deriv g z‖) :
    ∃ m : ℕ → ℕ, (∀ k, 1 ≤ m k) ∧ ∀ w ∈ D, Tendsto (fun k => g^[m k] w) atTop (𝓝 w) := by
  have hmn : ∀ n, MapsTo g^[n] D D := fun n => hm.iterate n
  have hd : ∀ n, DifferentiableOn ℂ g^[n] D := fun n => by
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih => rw [Function.iterate_succ]; exact ih.comp hg hm
  obtain ⟨C, hC⟩ := hDb.exists_norm_le
  have hb : ∀ s : ℕ → ℕ, TauCeti.IsLocallyBoundedOn (fun k => g^[s k]) D := fun s K hK _ => ⟨C, fun k w hw => hC _ (hmn _ (hK hw))⟩
  -- the first limit
  obtain ⟨φ, h, hφ, hh, hlim⟩ := TauCeti.montel hD (F := fun n => g^[n]) hd (hb id)
  have hhz : h z = z := tendsto_nhds_unique (hlim.tendsto_at hz) (by simp only [Function.iterate_fixed hgz]; exact tendsto_const_nhds)
  have hder : ∀ n, deriv g^[n] z = deriv g z ^ n := fun n =>
    (HasDerivAt.iterate _ (hg.differentiableAt (hD.mem_nhds hz)).hasDerivAt hgz n).deriv
  have hh0 : deriv h z ≠ 0 := fun e => by
    have h2 := ((hlim.deriv (Eventually.of_forall fun n => hd _) hD).tendsto_at hz).norm
    have h3 : (1 : ℝ) ≤ ‖deriv h z‖ := ge_of_tendsto' h2 fun n => by
      simp only [Function.comp_apply, hder, norm_pow]; exact one_le_pow₀ h1
    rw [e, norm_zero] at h3; linarith
  -- the second limit
  obtain ⟨χ, h₂, hχ, hh₂, hlim₂⟩ := TauCeti.montel hD (F := fun k => g^[φ (k + 1) - φ k]) (fun k => hd _) (hb _)
  have hcomp : ∀ w ∈ D, h w ∈ D → h₂ (h w) = h w := fun w hw hhw => by
    have h3 : Tendsto (fun k => g^[φ (χ k)] w) atTop (𝓝[D] h w) :=
      tendsto_nhdsWithin_iff.2 ⟨(hlim.tendsto_at hw).comp hχ.tendsto_atTop, Eventually.of_forall fun k => hmn _ hw⟩
    have h4 := hlim₂.tendsto_comp (hh₂.continuousOn _ hhw) hhw h3
    refine tendsto_nhds_unique h4 (((hlim.tendsto_at hw).comp ((tendsto_add_atTop_nat 1).comp hχ.tendsto_atTop)).congr fun k => ?_)
    show g^[φ (χ k + 1)] w = g^[φ (χ k + 1) - φ (χ k)] (g^[φ (χ k)] w)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (hφ (Nat.lt_succ_self _)).le]
  have hha : AnalyticAt ℂ h z := hh.analyticAt (hD.mem_nhds hz)
  have hnear : h₂ =ᶠ[𝓝 z] id := by
    have h3 : map h (𝓝 z) = 𝓝 z := by
      have := (hha.hasStrictDerivAt).map_nhds_eq hh0
      rwa [hhz] at this
    rw [← h3]
    refine eventually_map.2 ?_
    have h4 : ∀ᶠ w in 𝓝 z, h w ∈ D := hha.continuousAt.eventually_mem (by rw [hhz]; exact hD.mem_nhds hz)
    filter_upwards [hD.mem_nhds hz, h4] with w hw hw' using hcomp w hw hw'
  have hid : EqOn h₂ id D := (hh₂.analyticOnNhd hD).eqOn_of_preconnected_of_eventuallyEq (differentiableOn_id.analyticOnNhd hD) hDc hz hnear
  refine ⟨fun k => φ (χ k + 1) - φ (χ k), fun k => Nat.sub_pos_of_lt (hφ (Nat.lt_succ_self _)), fun w hw => ?_⟩
  have := hlim₂.tendsto_at hw
  rwa [hid hw] at this

end MLC.Foundations
