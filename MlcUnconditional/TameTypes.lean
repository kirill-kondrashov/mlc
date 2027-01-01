import MlcUnconditional.BoundedChains
import MlcUnconditional.RayRings

/-!
# Tame parameters, and another division of what is left

No code of Kurik, no result of Jaswal; the measurable Riemann mapping theorem is that of `NoWanderingDomains` (Li and Luo).

* `Tame b ρ c`: `c` is in a set of parameters that is closed under straightening of the first level, and in this set all first levels have a period of at most `b` and one bound `ρ` for the modulus.
* **`exists_growth_of_tame`**: the energies at the level `n` are at most `Δⁿ E₀`, with constants that depend on `ρ` only. No compactness of a set of parameters is used.
* `TameLink`, `WildLink`: rings in the parameter plane at the tame parameters of the core, and at the others. **`locallyConnectedSpace_iff_tame_wild`**: together they are equivalent to the local connectivity of `M`.

The division into two links holds for every property of parameters, so this theorem has no content of its own; it moves the difficulty. That the parameters of bounded type are tame is `UniformFirstLevels` together with the passage from rays to chains, and it is open here. It is also not proved here that there are tame parameters.
-/

open Set Filter Topology
open MLC.Quadratic
open scoped ENNReal

namespace MLC.Qc

/-- **Tame parameters**: all successive straightenings have a first level with a period of at most `b` and with one bound `ρ`. -/
def Tame (b : ℕ) (ρ : ℝ) (c : ℂ) : Prop :=
  ∃ S : Set ℂ, c ∈ S ∧ ∀ c ∈ S, ∃ q V₁ u, q ≤ b ∧ FirstLevel ρ c q V₁ u ∧ ∀ c', IsStraightening c c' q V₁ → c' ∈ S

/-- A tame parameter has a first level whose straightenings are tame. -/
theorem Tame.exists_firstLevel {b : ℕ} {ρ : ℝ} {c : ℂ} (h : Tame b ρ c) : ∃ q V₁ u, q ≤ b ∧ FirstLevel ρ c q V₁ u ∧ ∀ c', IsStraightening c c' q V₁ → Tame b ρ c' := by
  obtain ⟨S, hc, hS⟩ := h
  obtain ⟨q, V₁, u, h1, h2, h3⟩ := hS c hc
  exact ⟨q, V₁, u, h1, h2, fun c' hc' => ⟨S, h3 c' hc', hS⟩⟩

/-- **Exponential growth at the tame parameters.** -/
theorem exists_growth_of_tame {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : ∃ Δ E₀ : ℝ≥0∞, Δ ≠ ⊤ ∧ E₀ ≠ ⊤ ∧ ∀ (b : ℕ) (c : ℂ), Tame b ρ c → ∀ n : ℕ, ∃ (p : ℕ) (V : Set ℂ), 2 ^ (n + 1) ≤ p ∧ Thick c p V 1 (Δ ^ n * E₀) := by
  obtain ⟨Δ, E₀, hΔ, hE, H⟩ := exists_growth hρ0 hρ1
  refine ⟨Δ, E₀, hΔ, hE, fun b c hc n => H {c | Tame b ρ c} (fun c hc => ?_) n c hc⟩
  obtain ⟨q, V₁, u, -, h2, h3⟩ := hc.exists_firstLevel
  exact ⟨q, V₁, u, h2, h3⟩

/-- Chains of bounded type with uniform first levels are tame. -/
theorem Chain.tame {b : ℕ} (hb : UniformFirstLevels b) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (c : ℂ) (p : ℕ → ℕ) (V : ℕ → Set ℂ), Chain b c p V → Tame b ρ c := by
  obtain ⟨ρ, h0, h1, hρ⟩ := hb
  refine ⟨ρ, h0, h1, fun c p V hc => ⟨{c | ∃ p V, Chain b c p V}, ⟨p, V, hc⟩, ?_⟩⟩
  rintro c ⟨p, V, hc⟩
  obtain ⟨V₁, u, hF, hsub⟩ := hρ c p V hc
  obtain ⟨E, hT⟩ := hF.thick
  exact ⟨p 0, V₁, u, hc.le, hF, fun c' hs => ⟨_, hc.straighten hT hsub hs⟩⟩

end MLC.Qc

namespace MLC.Necklace

/-- Rings at the tame parameters of the core. -/
def TameLink : Prop := ∀ c ∈ MandelbrotSet, RayCore c → (∃ b ρ, 0 < ρ ∧ ρ < 1 ∧ Qc.Tame b ρ c) → RayRings c

/-- Rings at the other parameters of the core. -/
def WildLink : Prop := ∀ c ∈ MandelbrotSet, RayCore c → (¬ ∃ b ρ, 0 < ρ ∧ ρ < 1 ∧ Qc.Tame b ρ c) → RayRings c

/-- **What is left, divided by tameness.** -/
theorem locallyConnectedSpace_iff_tame_wild : LocallyConnectedSpace MandelbrotSet ↔ TameLink ∧ WildLink := by
  refine ⟨fun h => ⟨fun c hc hcore _ => rayRings_of_locallyConnectedSpace h hc hcore.1, fun c hc hcore _ => rayRings_of_locallyConnectedSpace h hc hcore.1⟩, fun ⟨h1, h2⟩ => ?_⟩
  rw [Research.locallyConnectedSpace_iff_pointwise]
  rintro ⟨c, hc⟩
  by_cases hcore : RayCore c
  · refine locallyConnectedAt_of_rings hc ?_
    by_cases ht : ∃ b ρ, 0 < ρ ∧ ρ < 1 ∧ Qc.Tame b ρ c
    · exact h1 c hc hcore ht
    · exact h2 c hc hcore ht
  · exact locallyConnectedAt_of_not_core hc hcore

end MLC.Necklace
