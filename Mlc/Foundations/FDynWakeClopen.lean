import Mlc.Foundations.FDynSideClopen
import Mlc.Foundations.FDynWakeRays
import Mlc.Foundations.FDynConj

/-!
# Two parameter rays whose parameters carry the data of a landing pair land together

Let `θ₁ < θ₂ < θ₁ + 1` be angles whose parameter rays land at `x₁, x₂`, and let `Ω` be a connected open
set (the wake of the previous pair) containing the two rays and their landing points. If `x₁ ≠ x₂`, the set
`V = Ω ∖ (R₁ ∪ R₂ ∪ S)` is connected for every finite `S` (`isPreconnected_diff_two_paraRays`); if moreover
every `c ∈ V ∩ M` carries the data of `side_locally_constant_of_ne` (`SideData`), then `V` lies on one side of the
pair of rays (`side_clopen`). Exterior points of `V` on both sides give a contradiction. Hence **`x₁ = x₂`: the
parameter rays land together** (`paraRays_land_together`).

The dynamical hypothesis `SideData` at the points of `V ∩ M` (the two rays of `f_c` land together at a point other
than `c`, the images of the rays land at a repelling point) is the input of the inductive step.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

lemma not_exists_int_add_eq_of_lt {a b x : ℝ} (hba : b < a + 1) (hx : a < x ∧ x < b) :
    (∀ k : ℤ, x ≠ a + k) ∧ ∀ k : ℤ, x ≠ b + k := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rcases lt_trichotomy k 0 with h | h | h
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      linarith
    · subst h; simp at hk; linarith [hx.1]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      linarith
  · rcases lt_trichotomy k 0 with h | h | h
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      linarith
    · subst h; simp at hk; linarith [hx.2]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      linarith

lemma not_exists_int_add_eq_of_lt' {a b x : ℝ} (hab : a < b) (hx : b < x ∧ x < a + 1) :
    (∀ k : ℤ, x ≠ a + k) ∧ ∀ k : ℤ, x ≠ b + k := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rcases lt_trichotomy k 1 with h | h | h
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt h
      linarith
    · subst h; simp at hk; linarith [hx.2]
    · have : (2 : ℝ) ≤ k := by exact_mod_cast h
      linarith
  · rcases lt_trichotomy k 0 with h | h | h
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      linarith
    · subst h; simp at hk; linarith [hx.1]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      linarith

/-- **F7c.** In a connected open set `Ω` containing two parameter rays `θ₁ < θ₂ < θ₁ + 1` and their landing
points, off a finite set `S`, suppose that every parameter of `M` off the two rays carries `SideData`, and that
there are exterior parameters on both sides of the pair, in `Ω` and off `S`. Then the two parameter rays land at
the same point. -/
theorem paraRays_land_together {Ω : Set ℂ} (hO : IsOpen Ω) (hc : IsPreconnected Ω) {θ₁ θ₂ : ℝ}
    (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) {x₁ x₂ : ℂ}
    (hl₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 x₁)) (hl₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 x₂))
    (hΩ₁ : ∀ r, 1 < r → paraRay θ₁ r ∈ Ω) (hΩ₂ : ∀ r, 1 < r → paraRay θ₂ r ∈ Ω)
    (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) {S : Set ℂ} (hS : S.Finite)
    (hA : ∃ φ r : ℝ, 1 < r ∧ θ₁ < φ ∧ φ < θ₂ ∧ paraRay φ r ∈ Ω ∧ paraRay φ r ∉ S)
    (hB : ∃ φ r : ℝ, 1 < r ∧ θ₂ < φ ∧ φ < θ₁ + 1 ∧ paraRay φ r ∈ Ω ∧ paraRay φ r ∉ S)
    (hD : ∀ c ∈ Ω \ (rayWithLanding (paraRay θ₁) x₁ ∪ rayWithLanding (paraRay θ₂) x₂ ∪ S),
      c ∈ MandelbrotSet → SideData θ₁ θ₂ c) :
    x₁ = x₂ := by
  by_contra hx
  have hθ : ∀ k : ℤ, θ₁ ≠ θ₂ + k := by
    intro k hk
    rcases lt_trichotomy k 0 with h | h | h
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      linarith
    · subst h; simp at hk; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      linarith
  obtain ⟨φA, rA, hrA, hA1, hA2, hAΩ, hAS⟩ := hA
  obtain ⟨φB, rB, hrB, hB1, hB2, hBΩ, hBS⟩ := hB
  have hV := isPreconnected_diff_two_paraRays hO hc hl₁ hl₂ hθ hx hΩ₁ hΩ₂ hx₁ hx₂
    ⟨φA, rA, hrA, hAΩ, (not_exists_int_add_eq_of_lt h21 ⟨hA1, hA2⟩).1,
      (not_exists_int_add_eq_of_lt h21 ⟨hA1, hA2⟩).2⟩ hS
  have hmemV : ∀ {φ r : ℝ}, 1 < r → (∀ k : ℤ, φ ≠ θ₁ + k) → (∀ k : ℤ, φ ≠ θ₂ + k) → paraRay φ r ∈ Ω →
      paraRay φ r ∉ S → paraRay φ r ∈ Ω \ (rayWithLanding (paraRay θ₁) x₁ ∪
        rayWithLanding (paraRay θ₂) x₂ ∪ S) := by
    intro φ r hr h1 h2 hΩ hnS
    refine ⟨hΩ, ?_⟩
    rintro (((⟨r', hr', hrr⟩ | hz) | (⟨r', hr', hrr⟩ | hz)) | hz)
    · exact paraRay_ne_of_angle hr hr' h1 hrr.symm
    · exact paraRay_mem hr (hz ▸ mem_mandelbrot_of_paraRay_tendsto hl₁)
    · exact paraRay_ne_of_angle hr hr' h2 hrr.symm
    · exact paraRay_mem hr (hz ▸ mem_mandelbrot_of_paraRay_tendsto hl₂)
    · exact hnS hz
  have hoff : ∀ c ∈ Ω \ (rayWithLanding (paraRay θ₁) x₁ ∪ rayWithLanding (paraRay θ₂) x₂ ∪ S),
      c ∉ MandelbrotSet → ∀ ξ r : ℝ, 1 < r → paraRay ξ r = c → ∀ m : ℤ, ξ ≠ θ₁ + m ∧ ξ ≠ θ₂ + m := by
    intro c hcV _ ξ r hr hcr m
    constructor
    · intro hξ
      refine hcV.2 (Or.inl (Or.inl (Or.inl ⟨r, hr, ?_⟩)))
      rw [← hcr, hξ, paraRay_add_int _ _ hr]
    · intro hξ
      refine hcV.2 (Or.inl (Or.inr (Or.inl ⟨r, hr, ?_⟩)))
      rw [← hcr, hξ, paraRay_add_int _ _ hr]
  have hAV := hmemV hrA (not_exists_int_add_eq_of_lt h21 ⟨hA1, hA2⟩).1
    (not_exists_int_add_eq_of_lt h21 ⟨hA1, hA2⟩).2 hAΩ hAS
  have hBV := hmemV hrB (not_exists_int_add_eq_of_lt' h12 ⟨hB1, hB2⟩).1
    (not_exists_int_add_eq_of_lt' h12 ⟨hB1, hB2⟩).2 hBΩ hBS
  have hAside : SideOn θ₁ θ₂ θ₁ θ₂ (paraRay φA rA) :=
    Or.inr ⟨paraRay_mem hrA, φA, rA, hrA, rfl, 0, by simpa using hA1, by simpa using hA2⟩
  have hBside : SideOn θ₁ θ₂ θ₂ (θ₁ + 1) (paraRay φB rB) :=
    Or.inr ⟨paraRay_mem hrB, φB, rB, hrB, rfl, 0, by simpa using hB1, by simpa using hB2⟩
  rcases side_clopen h12 h21 hV hD hoff with h | h
  · exact sideOn_disjoint h12 h21 (h _ hBV) hBside
  · exact sideOn_disjoint h12 h21 hAside (h _ hAV)

end

end MLC.Quadratic
