import Mlc.Foundations.FDynCriticalSector

/-!
# The action of `f` on a gap of the rays at `α`

A *gap* is an open interval `I = (a, b)` of angles with no point of `Θ + ℤ` inside. Doubling sends it
to `J = (2a, 2b)`.

* `gap_maps_to_piece`: if `J` has no point of `Θ + ℤ` (a non-critical gap), the depth-`1` pieces over
  every point of the sector over `I` (potential `< ρ/2`) have the *same* image, one piece `V` of depth
  `0`: the whole gap goes onto one piece.
* `ray_not_mem_domain_one`: if `2φ₀ ∈ Θ + ℤ`, the ray of angle `φ₀` is not in the domain of depth `1`
  (`f` maps it into `Γ`): it is a preimage of a ray at `α`.
* `gap_cut_of_critical`: if `J` meets `Θ + ℤ`, the gap `I` contains such a preimage ray, which cuts it.

By hand: the dichotomy for a gap is "doubling maps it to a piece, or a preimage ray cuts it". Which gaps
are of the second kind (one, for a cycle of rays, the critical one) is the cyclic-order property of the
cycle, not proved here.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

/-- **A non-critical gap goes onto one piece.** Let `I = (a, b)` and `J = (2a, 2b)` be off `Θ + ℤ`. Then
there is one piece `V` of depth `0` such that, for every `φ ∈ I` and `0 < s < ρ/2`, the point `ray φ s`
is in the domain of depth `1` and `f` maps `P_1(ray φ s)` onto `V`. -/
theorem gap_maps_to_piece (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    {a b : ℝ} (hJ : ∀ φ ∈ Ioo (2 * a) (2 * b), ∀ θ ∈ d.Θ, ∀ n : ℤ, φ ≠ (θ : ℝ) + n)
    (hab : a < b) :
    ∃ V : Set ℂ, ∀ φ ∈ Ioo a b, ∀ s ∈ Ioo 0 (ρ / 2),
      extRay ψ φ s ∈ (d.toBase h hρ).domain 1 ∧
        fc c '' (d.toBase h hρ).piece 1 (extRay ψ φ s) = V := by
  have hmid : (a + b) ∈ Ioo (2 * a) (2 * b) := ⟨by linarith, by linarith⟩
  refine ⟨(d.toBase h hρ).piece 0 (extRay ψ (a + b) (ρ / 2)), fun φ hφ s hs => ?_⟩
  exact sector_action h d hρ (ordConnected_Ioo) hJ (φ := φ) (φ' := a + b) (s' := ρ / 2)
    ⟨0, by simpa using ⟨by linarith [hφ.1], by linarith [hφ.2]⟩⟩ hs.1 hs.2 hmid
    ⟨by linarith, by linarith⟩

/-- **A preimage of a ray at `α` is not in the domain of depth `1`.** If `2φ₀ = θ + n` with `θ ∈ Θ`,
then `ray φ₀ s` is not in the domain of depth `1`, for every `s > 0`. -/
theorem ray_not_mem_domain_one (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    {φ₀ : ℝ} {θ : ℚ} (hθ : θ ∈ d.Θ) {n : ℤ} (hφ₀ : 2 * φ₀ = (θ : ℝ) + n) {s : ℝ} (hs : 0 < s) :
    extRay ψ φ₀ s ∉ (d.toBase h hρ).domain 1 := by
  set B := d.toBase h hρ with hB
  intro hmem
  rw [B.domain_succ] at hmem
  have h0 : fc c (extRay ψ φ₀ s) ∈ B.domain 0 := hmem
  rw [B.domain_zero] at h0
  apply h0.2
  rw [fc_extRay h φ₀ hs, hφ₀]
  exact (show d.OnΘ ((θ : ℝ) + n) from ⟨θ, hθ, n, rfl⟩).ray_mem_Γ (by linarith)

/-- **A critical gap is cut by a preimage ray.** If `J = (2a, 2b)` contains a point `θ + n` of `Θ + ℤ`,
then `I = (a, b)` contains an angle `φ₀` whose ray is not in the domain of depth `1`. -/
theorem gap_cut_of_critical (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    {a b : ℝ} (hJ : ∃ θ ∈ d.Θ, ∃ n : ℤ, (θ : ℝ) + n ∈ Ioo (2 * a) (2 * b)) :
    ∃ φ₀ ∈ Ioo a b, ∀ s : ℝ, 0 < s → extRay ψ φ₀ s ∉ (d.toBase h hρ).domain 1 := by
  obtain ⟨θ, hθ, n, hmem⟩ := hJ
  refine ⟨((θ : ℝ) + n) / 2, ⟨by linarith [hmem.1], by linarith [hmem.2]⟩, fun s hs => ?_⟩
  exact ray_not_mem_domain_one h d hρ hθ (n := n) (by ring) hs

end

end MLC.Quadratic
