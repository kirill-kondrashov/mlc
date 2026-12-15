import Mlc.Foundations.FDynPuzzleSectorMap

/-!
# The critical sector contains a half circle of angles

The critical piece `P_1(0)` is the whole preimage `f⁻¹(P_0(c))` (`piece_succ_eq_preimage`). Take an
exterior point `y = ray φ' s'` of `P_0(c)`. Its two preimages `ray (φ'/2) (s'/2)` and
`ray (φ'/2 + 1/2) (s'/2)` are both in `P_1(0) ⊆ P_0(0)`.

* `exists_extRay_of_not_mem_K`: a point outside `K_c` is a point `ray φ s` of an external ray.
* `critical_piece_both_sheets`: if `0` is in the domain of depth `1`, there are antipodal angles `φ`,
  `φ + 1/2` with `ray φ s` and `ray (φ + 1/2) s` both in `P_1(0)`: the critical piece covers both
  sheets over the sector of the critical value.
* `critical_sector_half_circle`: consequently the angles of `Θ` (up to `ℤ`) miss an open half circle
  `(a, a + 1/2)`. Proof: if both open half circles between `φ` and `φ + 1/2` contained a ray of `Θ`, those
  two rays would separate `ray φ s` from `ray (φ + 1/2) s` (`piece_zero_not_mem_of_separated`), which lie
  in the same piece of depth `0`.

By hand: this says the critical sector is wide, at least `1/2`, as in the classical picture of the
rays at `α` for a limb; it does not identify which gap it is or show it is unique. No improvement on the
literature.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

/-- **A point outside `K_c` is a point of an external ray.** -/
lemma exists_extRay_of_not_mem_K (h : IsInvBottcher c ψ) {z : ℂ} (hz : z ∉ K c) :
    ∃ φ s : ℝ, 0 < s ∧ extRay ψ φ s = z := by
  obtain ⟨w, hw, rfl⟩ := h.surj z hz
  have hspos : 0 < Real.log ‖w‖ := Real.log_pos hw
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0] at hw; simp at hw; linarith
  refine ⟨Complex.arg w / (2 * π), Real.log ‖w‖, hspos, ?_⟩
  show ψ (rayPt (Complex.arg w / (2 * π)) (Real.log ‖w‖)) = ψ w
  congr 1
  rw [rayPt_eq_exp]
  have e1 : (((2 * π * (Complex.arg w / (2 * π)) : ℝ) : ℂ) * I + ((Real.log ‖w‖ : ℝ) : ℂ)) =
      Complex.log w := by
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    rw [Complex.log]
    push_cast
    field_simp
    ring
  rw [e1, Complex.exp_log hw0]

/-- **The critical piece covers both sheets over the sector of the critical value.** If `0` is in the
domain of depth `1`, there are an angle `φ` and a potential `s > 0` with `ray φ s` and
`ray (φ + 1/2) s` both in `P_1(0)`. -/
theorem critical_piece_both_sheets (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ}
    (hρ : 0 < ρ) (h0 : (0 : ℂ) ∈ (d.toBase h hρ).domain 1) :
    ∃ φ s : ℝ, 0 < s ∧ extRay ψ φ s ∈ (d.toBase h hρ).piece 1 0 ∧
      extRay ψ (φ + 1 / 2) s ∈ (d.toBase h hρ).piece 1 0 := by
  set B := d.toBase h hρ with hB
  have hf0 : fc c 0 = c := by simp [fc]
  have hc0 : c ∈ B.domain 0 := by
    rw [B.domain_succ] at h0
    simpa [hf0] using h0
  have hcrit : c ∈ B.piece 0 (fc c 0) := by rw [hf0]; exact B.mem_piece_self hc0
  have hpre : B.piece 1 0 = fc c ⁻¹' B.piece 0 (fc c 0) := B.piece_succ_eq_preimage h0 hcrit
  obtain ⟨y, hy, hypos⟩ := exists_pos_green_of_piece_zero h d hρ hc0
  have hyK : y ∉ K c := (green_function_pos_iff_not_mem_K c y).1 hypos
  obtain ⟨φ', s', hs', rfl⟩ := exists_extRay_of_not_mem_K h hyK
  have hs2 : 0 < s' / 2 := by linarith
  refine ⟨φ' / 2, s' / 2, hs2, ?_, ?_⟩
  · rw [hpre, hf0]
    show fc c (extRay ψ (φ' / 2) (s' / 2)) ∈ B.piece 0 c
    rw [fc_extRay h _ hs2]
    have e1 : 2 * (φ' / 2) = φ' := by ring
    have e2 : 2 * (s' / 2) = s' := by ring
    rw [e1, e2]; exact hy
  · rw [hpre, hf0]
    show fc c (extRay ψ (φ' / 2 + 1 / 2) (s' / 2)) ∈ B.piece 0 c
    rw [fc_extRay h _ hs2]
    have e1 : 2 * (φ' / 2 + 1 / 2) = φ' + 1 := by ring
    have e2 : 2 * (s' / 2) = s' := by ring
    rw [e1, e2, extRay_add_one]; exact hy

/-- **The angles of `Θ` miss an open half circle.** If `0` is in the domain of depth `1`, there is
`a` with no point `θ + n`, `θ ∈ Θ`, `n ∈ ℤ`, in `(a, a + 1/2)`: the critical sector contains a half circle
of angles. -/
theorem critical_sector_half_circle (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ}
    (hρ : 0 < ρ) (h0 : (0 : ℂ) ∈ (d.toBase h hρ).domain 1) :
    ∃ a : ℝ, ∀ θ ∈ d.Θ, ∀ n : ℤ, (θ : ℝ) + n ∉ Ioo a (a + 1 / 2) := by
  set B := d.toBase h hρ with hB
  obtain ⟨φ, s, hs, hx0, hx1⟩ := critical_piece_both_sheets h d hρ h0
  by_contra hno
  push_neg at hno
  obtain ⟨θA, hθA, nA, hA⟩ := hno φ
  obtain ⟨θB, hθB, nB, hB'⟩ := hno (φ + 1 / 2)
  have hdom0 : (0 : ℂ) ∈ B.domain 0 := B.domain_succ_subset 0 h0
  have hP0 : ∀ y ∈ B.piece 1 0, y ∈ B.piece 0 0 := fun y hy => B.piece_succ_subset h0 hy
  have hpe : B.piece 0 (extRay ψ (φ + 1 / 2) s) = B.piece 0 0 := B.piece_eq_of_mem (hP0 _ hx1)
  have hsep := piece_zero_not_mem_of_separated h d hρ (θ₁ := (θA : ℝ) + nA) (θ₂ := (θB : ℝ) + nB)
    ⟨θA, hθA, nA, rfl⟩ ⟨θB, hθB, nB, rfl⟩ (by linarith [hA.1, hA.2, hB'.1, hB'.2])
    (by linarith [hA.1, hA.2, hB'.1, hB'.2])
    (φ₁ := φ + 1 / 2) (φ₂ := φ + 1) (s₁ := s) (s₂ := s)
    ⟨by linarith [hA.2], by linarith [hB'.1]⟩ ⟨by linarith [hB'.2], by linarith [hA.1]⟩ hs hs
  apply hsep
  rw [hpe, show φ + 1 = φ + ((1 : ℤ) : ℝ) by push_cast; ring, extRay_add_int]
  exact hP0 _ hx0

end

end MLC.Quadratic
