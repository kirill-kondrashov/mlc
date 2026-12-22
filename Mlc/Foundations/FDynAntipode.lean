import Mlc.Foundations.FDynHalfCircle

/-!
# The antipode of a ray at `α` is a preimage ray

`f` identifies the antipodal points `z` and `-z`, hence the rays of angles `φ` and `φ + 1/2`, because
doubling `2(φ + 1/2) ≡ 2φ`. So the ray of angle `r + 1/2` is mapped by `f` into `Γ` as soon as `r` is an
angle of `Θ` up to `ℤ`.

* `antipode_not_mem_domain_one`: for `r ∈ Θ + ℤ`, the ray of angle `r + 1/2` is not in the domain of
  depth `1`.
* `long_gap_cut`: a gap `(r, b)` with `r ∈ Θ + ℤ` longer than `1/2` contains the antipode `r + 1/2` of its
  left endpoint, so it is cut by a preimage ray.
* `free_arc_gap_cut`: an open half circle `(a, a + 1/2)` free of `Θ + ℤ` lies in the gap to the right of
  some `r ∈ Θ + ℤ`, `r ≤ a`, whose left endpoint has its antipode ray outside the domain of depth `1`.

By hand: this is the critical gap of the cycle: the gap that doubling does not map onto a gap. That it
is the only one is the surjectivity of doubling on the cycle (not part of the datum), not proved here.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

/-- **The antipode of a ray at `α` is not in the domain of depth `1`.** -/
theorem antipode_not_mem_domain_one (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    {r : ℝ} (hr : d.OnΘ r) {s : ℝ} (hs : 0 < s) :
    extRay ψ (r + 1 / 2) s ∉ (d.toBase h hρ).domain 1 := by
  obtain ⟨θ, hθ, k, rfl⟩ := hr
  obtain ⟨θ', hθ', m, hm⟩ := d.doubling θ hθ
  exact ray_not_mem_domain_one h d hρ hθ' (n := 2 * k + 1 - m)
    (by push_cast; linarith) hs

/-- **A gap longer than `1/2` is cut by the antipode of its left endpoint.** -/
theorem long_gap_cut (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {r b : ℝ}
    (hr : d.OnΘ r) (hb : r + 1 / 2 < b) :
    r + 1 / 2 ∈ Ioo r b ∧ ∀ s : ℝ, 0 < s → extRay ψ (r + 1 / 2) s ∉ (d.toBase h hρ).domain 1 :=
  ⟨⟨by linarith, hb⟩, fun _ hs => antipode_not_mem_domain_one h d hρ hr hs⟩

/-- **The gap of the free half circle is cut by the antipode of its left endpoint.** If `(a, a + 1/2)`
contains no point of `Θ + ℤ`, there is `r ∈ Θ + ℤ`, `r ≤ a`, with no point of `Θ + ℤ` in `(r, a + 1/2)`
(so the gap to the right of `r` contains the free half circle), and the ray of angle `r + 1/2`, the
antipode of the ray `r`, is not in the domain of depth `1`. -/
theorem free_arc_gap_cut (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {a : ℝ}
    (ha : ∀ θ ∈ d.Θ, ∀ n : ℤ, (θ : ℝ) + n ∉ Ioo a (a + 1 / 2)) :
    ∃ r : ℝ, d.OnΘ r ∧ r ≤ a ∧ (∀ θ ∈ d.Θ, ∀ n : ℤ, (θ : ℝ) + n ∉ Ioo r (a + 1 / 2)) ∧
      ∀ s : ℝ, 0 < s → extRay ψ (r + 1 / 2) s ∉ (d.toBase h hρ).domain 1 := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := d.nonempty
  -- for each `θ`, the largest lift `≤ a`
  let lift : ℚ → ℝ := fun θ => (θ : ℝ) + ⌊a - (θ : ℝ)⌋
  have hlift_le : ∀ θ, lift θ ≤ a := fun θ => by
    have := Int.floor_le (a - (θ : ℝ)); simp only [lift]; linarith
  have hlift_gt : ∀ θ, a - 1 < lift θ := fun θ => by
    have := Int.lt_floor_add_one (a - (θ : ℝ)); simp only [lift]; linarith
  obtain ⟨θm, hθm, hmax⟩ := Finset.exists_max_image d.Θ lift ⟨θ₀, hθ₀⟩
  refine ⟨lift θm, ⟨θm, hθm, ⌊a - (θm : ℝ)⌋, rfl⟩, hlift_le θm, ?_, fun s hs =>
    antipode_not_mem_domain_one h d hρ ⟨θm, hθm, ⌊a - (θm : ℝ)⌋, rfl⟩ hs⟩
  intro θ hθ n hmem
  by_cases hle : (θ : ℝ) + n ≤ a
  · -- then `θ + n ≤ lift θ ≤ lift θm`, against `θ + n > lift θm`
    have h1 : n ≤ ⌊a - (θ : ℝ)⌋ := Int.le_floor.2 (by linarith)
    have h2 : (θ : ℝ) + n ≤ lift θ := by
      simp only [lift]; have : (n : ℝ) ≤ ⌊a - (θ : ℝ)⌋ := by exact_mod_cast h1
      linarith
    linarith [hmax θ hθ, hmem.1]
  · push Not at hle
    exact ha θ hθ n ⟨hle, hmem.2⟩

end

end MLC.Quadratic
