import Mlc.Foundations.FDynGapWindow

/-!
# The itinerary of a sector: iterates of the action of `f`

`f^n (ray φ s) = ray (2^n φ) (2^n s)`. So the piece of depth `n` through `ray φ s` is determined by the gap that
contains `2^n φ`, as long as `2^n φ` stays off `Θ + ℤ`:

* `extRay_mem_domain_iter`: if `2^n φ ∉ Θ + ℤ` and `2^n s < ρ`, then `ray φ s` is in the domain of depth `n`.
* `sector_action_iter`: if `2^n φ` is congruent modulo `1` to a point of a gap `I'`, then `f^n` maps
  the piece of depth `n` through `ray φ s` onto the piece of depth `0` of the sector over `I'`.
* `piece_eq_of_sector_iter`: if `I` is order-connected and `2^n φ ∉ Θ + ℤ` for all `φ ∈ I`, then all the points
  `ray φ s`, `φ ∈ I`, `0 < s < ρ/2^n`, lie in one piece of depth `n`: the pieces of depth `n` contain whole
  angular cells (the preimages under `φ ↦ 2^n φ` of the gaps).

By hand: this is the exterior picture of the puzzle: a piece of depth `n` over an angular cell of length `|gap|/2^n`.
It does not say that a piece of depth `n` consists of nothing but such cells. No improvement on the literature.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

/-- `f^n (ray φ s) = ray (2^n φ) (2^n s)`. -/
lemma iterate_extRay_double (h : IsInvBottcher c ψ) (n : ℕ) (φ : ℝ) {s : ℝ} (hs : 0 < s) :
    (fc c)^[n] (extRay ψ φ s) = extRay ψ (2 ^ n * φ) (2 ^ n * s) :=
  h.iterate_extRay φ hs n (2 ^ n * φ) 0 (by simp)

/-- A point over an angle whose `2^n`-multiple is off `Θ + ℤ`, with `2^n s < ρ`, is in the domain of
depth `n`. -/
lemma extRay_mem_domain_iter (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ)
    {φ s : ℝ} (hs : 0 < s) (hsρ : 2 ^ n * s < ρ)
    (hoff : ∀ θ ∈ d.Θ, ∀ k : ℤ, 2 ^ n * φ ≠ (θ : ℝ) + k) :
    extRay ψ φ s ∈ (d.toBase h hρ).domain n := by
  set B := d.toBase h hρ with hB
  show (fc c)^[n] (extRay ψ φ s) ∈ B.base0
  rw [iterate_extRay_double h n φ hs]
  have hpos : 0 < (2 : ℝ) ^ n * s := by positivity
  have := sectorSet_subset h d (ρ := ρ) (I := {2 ^ n * φ})
    (fun φ' hφ' θ hθ k => by rw [mem_singleton_iff.1 hφ']; exact hoff θ hθ k)
    (show extRay ψ (2 ^ n * φ) (2 ^ n * s) ∈ sectorSet ψ ρ {2 ^ n * φ} from
      ⟨(2 ^ n * s, 2 ^ n * φ), ⟨⟨hpos, hsρ⟩, rfl⟩, rfl⟩)
  exact this

/-- **`f^n` carries a depth-`n` piece over an angle onto the depth-`0` piece over its `2^n`-multiple.** -/
theorem sector_action_iter (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ)
    {I' : Set ℝ} (hI' : I'.OrdConnected) (hoff : ∀ φ ∈ I', ∀ θ ∈ d.Θ, ∀ k : ℤ, φ ≠ (θ : ℝ) + k)
    {φ s φ' s' : ℝ} (hφ : ∃ k : ℤ, 2 ^ n * φ + k ∈ I') (hs : 0 < s) (hsρ : 2 ^ n * s < ρ)
    (hφ' : φ' ∈ I') (hs' : s' ∈ Ioo 0 ρ) :
    extRay ψ φ s ∈ (d.toBase h hρ).domain n ∧
      (fc c)^[n] '' (d.toBase h hρ).piece n (extRay ψ φ s) =
        (d.toBase h hρ).piece 0 (extRay ψ φ' s') := by
  set B := d.toBase h hρ with hB
  obtain ⟨k, hk⟩ := hφ
  have hdom : extRay ψ φ s ∈ B.domain n :=
    extRay_mem_domain_iter h d hρ n hs hsρ (fun θ hθ m hm =>
      hoff _ hk θ hθ (m + k) (by push_cast; linarith))
  refine ⟨hdom, ?_⟩
  have hpos : 0 < (2 : ℝ) ^ n * s := by positivity
  have hperiod : extRay ψ (2 ^ n * φ) (2 ^ n * s) = extRay ψ (2 ^ n * φ + k) (2 ^ n * s) :=
    (h.extRay_eq_iff hpos hpos).2 ⟨rfl, -k, by push_cast; ring⟩
  rw [B.image_piece_iterate hdom, iterate_extRay_double h n φ hs, hperiod]
  exact piece_zero_eq_of_sector h d hρ hI' hoff hk hφ' ⟨hpos, hsρ⟩ hs'

/-- **A depth-`n` piece contains a whole angular cell.** If `I` is order-connected and `2^n φ ∉ Θ + ℤ` for all
`φ ∈ I`, the points `ray φ s`, `φ ∈ I`, `0 < s < ρ/2^n`, lie in one piece of depth `n`. -/
theorem piece_eq_of_sector_iter (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ)
    {I : Set ℝ} (hI : I.OrdConnected)
    (hoff : ∀ φ ∈ I, ∀ θ ∈ d.Θ, ∀ k : ℤ, 2 ^ n * φ ≠ (θ : ℝ) + k) {φ φ' s s' : ℝ} (hφ : φ ∈ I)
    (hφ' : φ' ∈ I) (hs : s ∈ Ioo 0 (ρ / 2 ^ n)) (hs' : s' ∈ Ioo 0 (ρ / 2 ^ n)) :
    (d.toBase h hρ).piece n (extRay ψ φ s) = (d.toBase h hρ).piece n (extRay ψ φ' s') := by
  set B := d.toBase h hρ with hB
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hρn : 0 < ρ / 2 ^ n := by positivity
  have hlt : ∀ t ∈ Ioo 0 (ρ / 2 ^ n), 2 ^ n * t < ρ := fun t ht => by
    have := ht.2; rw [lt_div_iff₀ h2n] at this; linarith
  have hconn := isPreconnected_sectorSet h (ρ := ρ / 2 ^ n) hI
  have hsub : sectorSet ψ (ρ / 2 ^ n) I ⊆ B.domain n := by
    rintro _ ⟨⟨t, φ''⟩, ⟨ht, hφ''⟩, rfl⟩
    exact extRay_mem_domain_iter h d hρ n ht.1 (hlt t ht) (fun θ hθ k => hoff φ'' hφ'' θ hθ k)
  have hx : extRay ψ φ s ∈ sectorSet ψ (ρ / 2 ^ n) I := ⟨(s, φ), ⟨hs, hφ⟩, rfl⟩
  have hy : extRay ψ φ' s' ∈ sectorSet ψ (ρ / 2 ^ n) I := ⟨(s', φ'), ⟨hs', hφ'⟩, rfl⟩
  have hss : sectorSet ψ (ρ / 2 ^ n) I ⊆ B.piece n (extRay ψ φ s) :=
    hconn.subset_connectedComponentIn hx hsub
  exact (B.piece_eq_of_mem (hss hy)).symm

end

end MLC.Quadratic
