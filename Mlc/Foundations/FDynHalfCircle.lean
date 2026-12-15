import Mlc.Foundations.FDynGapAction

/-!
# The rays at `α` sit in a closed half circle, and doubling is monotone there

By `critical_sector_half_circle` the angles of `Θ` miss an open half circle `(a, a + 1/2)`. So every angle
of `Θ` has a lift in the closed half circle `[b, b + 1/2]`, `b = a + 1/2`
(`Θ_in_closed_half_circle`). Doubling is an increasing map of the lifts, `r ↦ 2r`, which sends the window
`[b, b + 1/2]` into a window of length `1`: it preserves the order of the lifts and keeps them in `Θ + ℤ`
(`doubling_on_half_circle`). So, modulo `1`, doubling preserves the cyclic order of `Θ` (injectively, except
for the two endpoints of the window if both are angles of `Θ`).

By hand: this is the cyclic-order property of the cycle of rays (Goldberg), here derived from the half
circle that the critical piece forces, not from a combinatorial argument on a cycle. It is not yet turned
into the rotation number or into the unicity of the critical gap.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

/-- **The angles of `Θ` have lifts in a closed half circle.** If `0` is in the domain of depth `1`, there
is `b` such that every `θ ∈ Θ` has a lift `θ + k ∈ [b, b + 1/2]`. -/
theorem Θ_in_closed_half_circle (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : (0 : ℂ) ∈ (d.toBase h hρ).domain 1) :
    ∃ b : ℝ, ∀ θ ∈ d.Θ, ∃ k : ℤ, (θ : ℝ) + k ∈ Icc b (b + 1 / 2) := by
  obtain ⟨a, ha⟩ := critical_sector_half_circle h d hρ h0
  refine ⟨a + 1 / 2, fun θ hθ => ?_⟩
  set k : ℤ := ⌈a + 1 / 2 - (θ : ℝ)⌉ with hk
  have h1 : a + 1 / 2 ≤ (θ : ℝ) + k := by
    have := Int.le_ceil (a + 1 / 2 - (θ : ℝ)); linarith
  have h2 : (θ : ℝ) + k < a + 1 / 2 + 1 := by
    have := Int.ceil_lt_add_one (a + 1 / 2 - (θ : ℝ)); linarith
  refine ⟨k, h1, ?_⟩
  by_contra hgt
  push_neg at hgt
  apply ha θ hθ (k - 1)
  push_cast
  constructor <;> linarith

/-- **Doubling on the half circle.** If `a + 1/2 = b` and `r < r'` are lifts of angles of `Θ` in
`[b, b + 1/2]`, then `2r < 2r' ≤ 2r + 1`, and `2r`, `2r'` are again lifts of angles of `Θ`. -/
theorem doubling_on_half_circle (d : RayData c ψ) {b r r' : ℝ} (hr : d.OnΘ r) (hr' : d.OnΘ r')
    (hrb : r ∈ Icc b (b + 1 / 2)) (hrb' : r' ∈ Icc b (b + 1 / 2)) (hlt : r < r') :
    2 * r < 2 * r' ∧ 2 * r' ≤ 2 * r + 1 ∧ d.OnΘ (2 * r) ∧ d.OnΘ (2 * r') := by
  have hd : ∀ x, d.OnΘ x → d.OnΘ (2 * x) := by
    rintro x ⟨θ, hθ, k, rfl⟩
    obtain ⟨θ', hθ', m, hm⟩ := d.doubling θ hθ
    exact ⟨θ', hθ', 2 * k - m, by push_cast; linarith⟩
  refine ⟨by linarith, by linarith [hrb.1, hrb.2, hrb'.1, hrb'.2], hd r hr, hd r' hr'⟩

/-- **Doubling is injective modulo `1` on the half circle**, except at the two endpoints: if `r < r'` lie in
`[b, b + 1/2]` and `2r' ≡ 2r (mod 1)`, then `r = b` and `r' = b + 1/2`. -/
theorem doubling_injective_on_half_circle {b r r' : ℝ} (hrb : r ∈ Icc b (b + 1 / 2))
    (hrb' : r' ∈ Icc b (b + 1 / 2)) (hlt : r < r') (m : ℤ) (hm : 2 * r' = 2 * r + m) :
    r = b ∧ r' = b + 1 / 2 := by
  have h1 : (0 : ℝ) < m := by linarith
  have h2 : (m : ℝ) ≤ 1 := by linarith [hrb.1, hrb.2, hrb'.1, hrb'.2]
  have h1' : 0 < m := by exact_mod_cast h1
  have h2' : m ≤ 1 := by exact_mod_cast h2
  have hm1 : m = 1 := by omega
  subst hm1
  push_cast at hm
  constructor <;> linarith [hrb.1, hrb.2, hrb'.1, hrb'.2]

/-- **At most one antipodal pair of rays at `α`.** If `0` is in the domain of depth `1`, there is `b`
such that every angle of `Θ` has a lift in `[b, b + 1/2]`, and the only antipodal pair of lifts in the window
is `{b, b + 1/2}`: `Θ` contains at most one pair of antipodal angles. -/
theorem antipodal_pair_unique (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : (0 : ℂ) ∈ (d.toBase h hρ).domain 1) :
    ∃ b : ℝ, (∀ θ ∈ d.Θ, ∃ k : ℤ, (θ : ℝ) + k ∈ Icc b (b + 1 / 2)) ∧
      ∀ r r' : ℝ, r ∈ Icc b (b + 1 / 2) → r' ∈ Icc b (b + 1 / 2) → r' = r + 1 / 2 →
        r = b ∧ r' = b + 1 / 2 := by
  obtain ⟨b, hb⟩ := Θ_in_closed_half_circle h d hρ h0
  refine ⟨b, hb, fun r r' hr hr' hrr => ?_⟩
  exact doubling_injective_on_half_circle hr hr' (by linarith) 1 (by rw [hrr]; push_cast; ring)

end

end MLC.Quadratic
