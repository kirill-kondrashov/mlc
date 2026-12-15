import Mlc.Foundations.FDynSheets

/-!
# Every gap inside the half circle is a non-critical gap

Assume the rays at `α` contain no antipodal pair (`hna`). Doubling on the classes of angles modulo `1` is
then an injective self-map of the finite set `Θ mod 1`, hence a bijection:

* `exists_doubling_preimage`: every angle of `Θ` is the double, modulo `1`, of an angle of `Θ`.

With the half circle `[w, w + 1/2]` that contains lifts of all the angles (`Θ_in_closed_half_circle`):

* `gap_double_off_Θ`: if `a < b` lie in the window and `(a, b)` contains no point of `Θ + ℤ`, then
  `(2a, 2b)` contains none either. A point `θ' + n` of `(2a, 2b)` would be the double of a lift `r` of `Θ`
  in the window; `2r` and `θ' + n` lie in `[2w, 2w + 1]`, so they are equal and `r ∈ (a, b)`.
* `window_gap_maps_to_piece`: every gap inside the window goes onto one piece of depth `0`
  (`gap_maps_to_piece`). The only gap that can be cut by a preimage ray is the one that contains the
  free half circle.

By hand: this is the unicity of the critical gap, here from the finiteness of `Θ` and the half circle, with
the assumption of no antipodal pair (which excludes only the degenerate cycles). The rotation number is the
next step. No improvement on the literature.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

/-- **Doubling is onto the angles of `Θ`, modulo `1`**, when there is no antipodal pair. -/
theorem exists_doubling_preimage (d : RayData c ψ)
    (hna : ∀ θ ∈ d.Θ, ∀ θ' ∈ d.Θ, ∀ k : ℤ, (θ' : ℝ) ≠ θ + 1 / 2 + k) :
    ∀ θ' ∈ d.Θ, ∃ θ ∈ d.Θ, ∃ k : ℤ, 2 * (θ : ℝ) = θ' + k := by
  classical
  set T : Finset ℝ := d.Θ.image (fun θ : ℚ => Int.fract (θ : ℝ)) with hT
  set σ : ℝ → ℝ := fun x => Int.fract (2 * x) with hσ
  have hσfract : ∀ θ : ℝ, σ (Int.fract θ) = Int.fract (2 * θ) := fun θ => by
    simp only [hσ]
    rw [Int.fract_eq_fract]
    exact ⟨-2 * ⌊θ⌋, by rw [Int.fract]; push_cast; ring⟩
  have hmap : ∀ x ∈ T, σ x ∈ T := by
    intro x hx
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨θ'', hθ'', m, hm⟩ := d.doubling θ hθ
    refine Finset.mem_image.2 ⟨θ'', hθ'', ?_⟩
    rw [hσfract, Int.fract_eq_fract]
    exact ⟨m, by rw [hm]; ring⟩
  have hinj : Set.InjOn σ (T : Set ℝ) := by
    intro x hx y hy hxy
    obtain ⟨θ₁, hθ₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨θ₂, hθ₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rw [hσfract, hσfract, Int.fract_eq_fract] at hxy
    obtain ⟨z, hz⟩ := hxy
    rcases Int.even_or_odd' z with ⟨j, rfl | rfl⟩
    · rw [Int.fract_eq_fract]
      exact ⟨j, by push_cast at hz; linarith⟩
    · exact absurd (by push_cast at hz; linarith) (hna θ₂ hθ₂ θ₁ hθ₁ j)
  have himg : T.image σ = T :=
    Finset.eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact hmap x hx) (by rw [Finset.card_image_of_injOn hinj])
  intro θ' hθ'
  have hmem : Int.fract (θ' : ℝ) ∈ T := Finset.mem_image.2 ⟨θ', hθ', rfl⟩
  rw [← himg] at hmem
  obtain ⟨x, hx, hσx⟩ := Finset.mem_image.1 hmem
  obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hx
  rw [hσfract, Int.fract_eq_fract] at hσx
  obtain ⟨z, hz⟩ := hσx
  exact ⟨θ, hθ, z, by linarith⟩

/-- **The double of a gap inside the half circle is a gap.** -/
theorem gap_double_off_Θ (d : RayData c ψ)
    (hna : ∀ θ ∈ d.Θ, ∀ θ' ∈ d.Θ, ∀ k : ℤ, (θ' : ℝ) ≠ θ + 1 / 2 + k) {w a b : ℝ}
    (hwin : ∀ θ ∈ d.Θ, ∃ k : ℤ, (θ : ℝ) + k ∈ Icc w (w + 1 / 2))
    (ha : a ∈ Icc w (w + 1 / 2)) (hb : b ∈ Icc w (w + 1 / 2))
    (hgap : ∀ θ ∈ d.Θ, ∀ n : ℤ, (θ : ℝ) + n ∉ Ioo a b) :
    ∀ φ ∈ Ioo (2 * a) (2 * b), ∀ θ ∈ d.Θ, ∀ n : ℤ, φ ≠ (θ : ℝ) + n := by
  intro φ hφ θ' hθ' n heq
  obtain ⟨θ, hθ, k, hk⟩ := exists_doubling_preimage d hna θ' hθ'
  obtain ⟨j, hj⟩ := hwin θ hθ
  set m : ℤ := k + 2 * j - n with hm
  have h2r : 2 * ((θ : ℝ) + j) = φ + m := by
    rw [hm]; push_cast; rw [heq]; linarith
  have hlo : (-1 : ℝ) < m := by linarith [hj.1, hj.2, ha.1, hb.2, hφ.1, hφ.2]
  have hhi : (m : ℝ) < 1 := by linarith [hj.1, hj.2, ha.1, hb.2, hφ.1, hφ.2]
  have hlo' : -1 < m := by exact_mod_cast hlo
  have hhi' : m < 1 := by exact_mod_cast hhi
  have hm0 : m = 0 := by omega
  rw [hm0] at h2r
  apply hgap θ hθ j
  constructor <;> push_cast at h2r <;> linarith [hφ.1, hφ.2]

/-- **Every gap inside the half circle goes onto one piece of depth `0`.** Over a ray datum with no
antipodal pair and `0` in the domain of depth `1`, there is a window `[w, w + 1/2]` containing lifts of all
the angles of `Θ`, and every gap `(a, b)` with `a, b` in the window goes onto a single piece. -/
theorem window_gap_maps_to_piece (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : (0 : ℂ) ∈ (d.toBase h hρ).domain 1)
    (hna : ∀ θ ∈ d.Θ, ∀ θ' ∈ d.Θ, ∀ k : ℤ, (θ' : ℝ) ≠ θ + 1 / 2 + k) :
    ∃ w : ℝ, (∀ θ ∈ d.Θ, ∃ k : ℤ, (θ : ℝ) + k ∈ Icc w (w + 1 / 2)) ∧
      ∀ a b : ℝ, a < b → a ∈ Icc w (w + 1 / 2) → b ∈ Icc w (w + 1 / 2) →
        (∀ θ ∈ d.Θ, ∀ n : ℤ, (θ : ℝ) + n ∉ Ioo a b) →
        ∃ V : Set ℂ, ∀ φ ∈ Ioo a b, ∀ s ∈ Ioo 0 (ρ / 2),
          extRay ψ φ s ∈ (d.toBase h hρ).domain 1 ∧
            fc c '' (d.toBase h hρ).piece 1 (extRay ψ φ s) = V := by
  obtain ⟨w, hw⟩ := Θ_in_closed_half_circle h d hρ h0
  exact ⟨w, hw, fun a b hab ha hb hgap =>
    gap_maps_to_piece h d hρ (gap_double_off_Θ d hna hw ha hb hgap) hab⟩

end

end MLC.Quadratic
