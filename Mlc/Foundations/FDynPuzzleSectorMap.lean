import Mlc.Foundations.FDynPuzzleSectors
import Mlc.Foundations.FDynPuzzleTableau

/-!
# The action of `f` on the sectors

The map `f` doubles the angle and the potential of an exterior point: `f (ray φ s) = ray (2φ) (2s)`.
So `f` acts on the sectors cut by the rays at `α` by doubling the angle.

* `piece_zero_eq_of_sector`: all points of one sector (angles in an order-connected set off `Θ + ℤ`,
  potentials in `(0, ρ)`) lie in one piece of depth `0`.
* `extRay_mem_domain_one`, `sector_action`: if `2φ` lies in a sector `I'` (off `Θ + ℤ`) and
  `0 < s < ρ/2`, then `ray φ s` is in the domain of depth `1` and `f` maps the piece `P_1(ray φ s)` onto
  the piece of depth `0` of the sector `I'`: the sector over `φ` is carried onto the sector over `2φ`.
* `sector_piece_surjective`: every piece of depth `0` through a point of a sector over `I'` is the image of
  a depth-`1` piece over the sector of angle `φ'/2` and also over `φ'/2 + 1/2`: two preimage sectors.

By hand: this is the first half of the combinatorics of the cycle of sectors at `α` (the map induced by
doubling on the gaps of `Θ`). The second half is the rotation number of this cycle and the position of the
critical sector (the one whose image sector is covered twice), neither of which is proved here.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

/-- `f` doubles the angle and the potential of an exterior point. -/
lemma fc_extRay (h : IsInvBottcher c ψ) (φ : ℝ) {s : ℝ} (hs : 0 < s) :
    fc c (extRay ψ φ s) = extRay ψ (2 * φ) (2 * s) := by
  have := h.iterate_extRay φ hs 1 (2 * φ) 0 (by simp)
  simpa using this

/-- **A sector lies in one piece of depth `0`.** -/
theorem piece_zero_eq_of_sector (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    {I : Set ℝ} (hI : I.OrdConnected) (hoff : ∀ φ ∈ I, ∀ θ ∈ d.Θ, ∀ n : ℤ, φ ≠ (θ : ℝ) + n)
    {φ φ' s s' : ℝ} (hφ : φ ∈ I) (hφ' : φ' ∈ I) (hs : s ∈ Ioo 0 ρ) (hs' : s' ∈ Ioo 0 ρ) :
    (d.toBase h hρ).piece 0 (extRay ψ φ s) = (d.toBase h hρ).piece 0 (extRay ψ φ' s') := by
  set B := d.toBase h hρ with hB
  have hconn := isPreconnected_sectorSet h (ρ := ρ) hI
  have hsub : sectorSet ψ ρ I ⊆ B.domain 0 := by
    rw [B.domain_zero]; exact sectorSet_subset h d hoff
  have hx : extRay ψ φ s ∈ sectorSet ψ ρ I := ⟨(s, φ), ⟨hs, hφ⟩, rfl⟩
  have hy : extRay ψ φ' s' ∈ sectorSet ψ ρ I := ⟨(s', φ'), ⟨hs', hφ'⟩, rfl⟩
  have hss : sectorSet ψ ρ I ⊆ B.piece 0 (extRay ψ φ s) :=
    hconn.subset_connectedComponentIn hx hsub
  exact (B.piece_eq_of_mem (hss hy)).symm

/-- A point over an angle whose double is off `Θ + ℤ`, with potential `< ρ/2`, is in the domain of
depth `1`. -/
lemma extRay_mem_domain_one (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    {φ s : ℝ} (hs : 0 < s) (hsρ : s < ρ / 2)
    (hoff : ∀ θ ∈ d.Θ, ∀ n : ℤ, 2 * φ ≠ (θ : ℝ) + n) :
    extRay ψ φ s ∈ (d.toBase h hρ).domain 1 := by
  set B := d.toBase h hρ with hB
  have h0 : extRay ψ (2 * φ) (2 * s) ∈ B.domain 0 := by
    rw [B.domain_zero]
    exact sectorSet_subset h d (ρ := ρ) (I := {2 * φ})
      (fun φ' hφ' θ hθ n => by rw [mem_singleton_iff.1 hφ']; exact hoff θ hθ n)
      ⟨(2 * s, 2 * φ), ⟨⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
  rw [B.domain_succ]
  show fc c (extRay ψ φ s) ∈ B.domain 0
  rw [fc_extRay h φ hs]
  exact h0

/-- **`f` carries the sector over `φ` onto the sector over `2φ`.** If `2φ` is congruent modulo `1` to a
point of an order-connected set `I'` of angles off `Θ + ℤ` and `0 < s < ρ/2`, then the piece of depth `1`
through `ray φ s` is mapped by `f` onto the piece of depth `0` through any point of the sector over `I'`. -/
theorem sector_action (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    {I' : Set ℝ} (hI' : I'.OrdConnected) (hoff : ∀ φ ∈ I', ∀ θ ∈ d.Θ, ∀ n : ℤ, φ ≠ (θ : ℝ) + n)
    {φ s φ' s' : ℝ} (hφ : ∃ k : ℤ, 2 * φ + k ∈ I') (hs : 0 < s) (hsρ : s < ρ / 2) (hφ' : φ' ∈ I')
    (hs' : s' ∈ Ioo 0 ρ) :
    extRay ψ φ s ∈ (d.toBase h hρ).domain 1 ∧
      fc c '' (d.toBase h hρ).piece 1 (extRay ψ φ s) =
        (d.toBase h hρ).piece 0 (extRay ψ φ' s') := by
  set B := d.toBase h hρ with hB
  obtain ⟨k, hk⟩ := hφ
  have hdom : extRay ψ φ s ∈ B.domain 1 :=
    extRay_mem_domain_one h d hρ hs hsρ (fun θ hθ n hn =>
      hoff _ hk θ hθ (n + k) (by rw [hn]; push_cast; ring))
  refine ⟨hdom, ?_⟩
  have hs2 : 0 < 2 * s := by linarith
  have hperiod : extRay ψ (2 * φ) (2 * s) = extRay ψ (2 * φ + k) (2 * s) :=
    (h.extRay_eq_iff hs2 hs2).2 ⟨rfl, -k, by push_cast; ring⟩
  rw [B.image_piece_succ (n := 0) hdom, fc_extRay h φ hs, hperiod]
  exact piece_zero_eq_of_sector h d hρ hI' hoff hk hφ' ⟨by linarith, by linarith⟩ hs'

/-- **Every piece of depth `0` through a sector over `I'` is the image of depth-`1` pieces over the
two preimage sectors.** For `φ' ∈ I'` and `s' < ρ`, the points `ray (φ'/2) (s'/2)` and
`ray (φ'/2 + 1/2) (s'/2)` are distinct, lie in the domain of depth `1`, and `f` maps their depth-`1`
pieces onto the piece of depth `0` through `ray φ' s'`. -/
theorem sector_piece_surjective (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    {I' : Set ℝ} (hI' : I'.OrdConnected) (hoff : ∀ φ ∈ I', ∀ θ ∈ d.Θ, ∀ n : ℤ, φ ≠ (θ : ℝ) + n)
    {φ' s' : ℝ} (hφ' : φ' ∈ I') (hs' : s' ∈ Ioo 0 ρ) :
    extRay ψ (φ' / 2) (s' / 2) ≠ extRay ψ (φ' / 2 + 1 / 2) (s' / 2) ∧
      ∀ x ∈ ({extRay ψ (φ' / 2) (s' / 2), extRay ψ (φ' / 2 + 1 / 2) (s' / 2)} : Set ℂ),
        x ∈ (d.toBase h hρ).domain 1 ∧
          fc c '' (d.toBase h hρ).piece 1 x = (d.toBase h hρ).piece 0 (extRay ψ φ' s') := by
  have hs2 : 0 < s' / 2 := by linarith [hs'.1]
  have hs3 : s' / 2 < ρ / 2 := by linarith [hs'.2]
  refine ⟨h.extRay_ne_of_angle hs2 hs2 (fun k hk => ?_), ?_⟩
  · have h1 : (k : ℝ) < 0 := by linarith
    have h2 : (-1 : ℝ) < k := by linarith
    have h1' : k < 0 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  · intro x hx
    rcases hx with rfl | hx
    · exact sector_action h d hρ hI' hoff ⟨0, by rw [show 2 * (φ' / 2) + ((0 : ℤ) : ℝ) = φ' by push_cast; ring]; exact hφ'⟩ hs2 hs3 hφ' hs'
    · rw [mem_singleton_iff] at hx
      subst hx
      exact sector_action h d hρ hI' hoff ⟨-1, by
        have : 2 * (φ' / 2 + 1 / 2) + ((-1 : ℤ) : ℝ) = φ' := by push_cast; ring
        rw [this]; exact hφ'⟩ hs2 hs3 hφ' hs'

end

end MLC.Quadratic
