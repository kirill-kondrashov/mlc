import Mlc.Foundations.FDynAntipode
import Mlc.Foundations.FDynPuzzleUniv

/-!
# The two sheets over a piece lie in one piece exactly over the critical value

For an exterior point `ray φ s` the two preimages of `f (ray φ s)` are `x₀ = ray φ s` and
`x₁ = ray (φ + 1/2) s`: `f` identifies antipodal angles (`fc_extRay_antipode`), and the two points are
different. We prove, for `x₀` in the domain of depth `1`:

* `sheets_same_piece_of_critical`: if the critical value is in `P_0(f x₀)`, then `x₁ ∈ P_1(x₀)`: the
  critical piece `P_1(x₀)` is the whole preimage, so it contains both sheets.
* `critical_of_sheets_same_piece`: conversely, if `x₁ ∈ P_1(x₀)` then `c ∈ P_0(f x₀)`: off the critical
  value `f` is injective on `P_1(x₀)` (`puzzle_piece_injOn`), and `x₀ ≠ x₁` have the same image.

So the sheets over a piece of depth `0` are in one piece of depth `1` iff the piece contains the critical
value: the critical sector is the only one whose two preimage sectors are glued.

By hand: this is the sector-level meaning of the double cover `P_1(0) → P_0(c)`. It does not locate that
sector among the gaps of `Θ`. No improvement on the literature.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

/-- **`f` identifies the rays of angles `φ` and `φ + 1/2`.** -/
lemma fc_extRay_antipode (h : IsInvBottcher c ψ) (φ : ℝ) {s : ℝ} (hs : 0 < s) :
    fc c (extRay ψ (φ + 1 / 2) s) = fc c (extRay ψ φ s) := by
  rw [fc_extRay h _ hs, fc_extRay h _ hs]
  have : 2 * (φ + 1 / 2) = 2 * φ + ((1 : ℤ) : ℝ) := by push_cast; ring
  rw [this, extRay_add_int]

/-- The two sheets are different points. -/
lemma extRay_antipode_ne (h : IsInvBottcher c ψ) (φ : ℝ) {s : ℝ} (hs : 0 < s) :
    extRay ψ φ s ≠ extRay ψ (φ + 1 / 2) s := by
  refine h.extRay_ne_of_angle hs hs (fun k hk => ?_)
  have h1 : (k : ℝ) < 0 := by linarith
  have h2 : (-1 : ℝ) < k := by linarith
  have h1' : k < 0 := by exact_mod_cast h1
  have h2' : -1 < k := by exact_mod_cast h2
  omega

/-- **Over the critical value the two sheets are in one piece of depth `1`.** -/
theorem sheets_same_piece_of_critical (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ}
    (hρ : 0 < ρ) {φ s : ℝ} (hs : 0 < s) (hx : extRay ψ φ s ∈ (d.toBase h hρ).domain 1)
    (hcrit : c ∈ (d.toBase h hρ).piece 0 (fc c (extRay ψ φ s))) :
    extRay ψ (φ + 1 / 2) s ∈ (d.toBase h hρ).piece 1 (extRay ψ φ s) := by
  set B := d.toBase h hρ with hB
  have hpre := B.piece_succ_eq_preimage (n := 0) hx hcrit
  rw [hpre]
  show fc c (extRay ψ (φ + 1 / 2) s) ∈ B.piece 0 (fc c (extRay ψ φ s))
  rw [fc_extRay_antipode h φ hs]
  have hd : fc c (extRay ψ φ s) ∈ B.domain 0 := by
    rw [B.domain_succ] at hx; exact hx
  exact B.mem_piece_self hd

/-- **Sheets in one piece of depth `1` force the critical value.** -/
theorem critical_of_sheets_same_piece (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {φ s : ℝ} (hs : 0 < s)
    (hx : extRay ψ φ s ∈ (d.toBase h hρ).domain 1)
    (hsame : extRay ψ (φ + 1 / 2) s ∈ (d.toBase h hρ).piece 1 (extRay ψ φ s)) :
    c ∈ (d.toBase h hρ).piece 0 (fc c (extRay ψ φ s)) := by
  by_contra hnc
  have hinj := puzzle_piece_injOn h hc d hρ 0 hx hnc
  have hmem0 : extRay ψ φ s ∈ (d.toBase h hρ).piece 1 (extRay ψ φ s) :=
    (d.toBase h hρ).mem_piece_self hx
  exact extRay_antipode_ne h φ hs
    (hinj hmem0 hsame (fc_extRay_antipode h φ hs).symm)

end

end MLC.Quadratic
