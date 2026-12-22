import Mlc.Foundations.FDynPuzzleSum

/-!
# Transport of the modulus along an orbit

The two inequalities of `FDynPuzzleMod.lean` move the modulus of a ring one step up the orbit:
`mod_m(f x) ≤ 2 · mod_{m+1}(x)` when the critical value lies in the inner piece, and
`mod_{m+1}(f x) ≤ mod_{m+2}(x)` along a univalent branch. Iterating along `y, f y, …, f^N y` gives
`mod_{n+1}(f^N y) ≤ 2^{#critical steps} · mod_{n+1+N}(y)`: a definite modulus at the end of the
orbit becomes a definite modulus at its beginning, with a loss of a factor `2` at each critical
step. How many steps are critical is the combinatorics of the principal nest.
-/

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleBase

variable {c : ℂ} {B : PuzzleBase c}

/-- Membership in a deep domain is transported along the orbit. -/
lemma iterate_mem_domain {a i : ℕ} {y : ℂ} (hy : y ∈ B.domain (a + i)) :
    (fc c)^[i] y ∈ B.domain a := by
  simp only [domain, Set.mem_preimage] at hy ⊢
  rwa [← Function.iterate_add_apply]

end PuzzleBase

/-- The pure bookkeeping of a chain of inequalities: if `a (j+1) ≤ w j * a j` for `j < N`, then
`a N ≤ (∏_{j<N} w j) * a 0`. -/
lemma chain_le {a w : ℕ → ℝ≥0∞} {N : ℕ} (h : ∀ j < N, a (j + 1) ≤ w j * a j) :
    a N ≤ (∏ j ∈ Finset.range N, w j) * a 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ]
    calc a (N + 1) ≤ w N * a N := h N (Nat.lt_succ_self N)
      _ ≤ w N * ((∏ j ∈ Finset.range N, w j) * a 0) :=
          mul_le_mul_right (ih fun j hj => h j (hj.trans (Nat.lt_succ_self N))) _
      _ = (∏ j ∈ Finset.range N, w j) * w N * a 0 := by ring
      _ = _ := by rw [mul_comm (∏ j ∈ Finset.range N, w j) (w N)]

/-- **The steps of an orbit.** Along `y, f y, …, f^N y`, the step from `f^[i] y` to `f^[i+1] y`
(with `k = N - 1 - i` steps still to come) is *critical* when `i ∈ C`: the critical value lies in
the piece `P_{n+k+2}(f^[i+1] y)`; otherwise it is *univalent*: the critical value avoids
`P_{n+k}(f^[i+1] y)`. In both cases the closures of the depth-`1` pieces around the orbit points
involved miss the rays `Γ`. -/
def OrbitGood {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (n N : ℕ) (y : ℂ) (C : Finset ℕ) : Prop :=
  (∀ i k, i + k + 1 = N → i ∈ C →
    c ∈ (d.toBase h hρ).piece (n + k + 1 + 1) (fc c ((fc c)^[i] y)) ∧
    closure ((d.toBase h hρ).piece 1 ((fc c)^[n + k + 1] (fc c ((fc c)^[i] y)))) ∩ d.Γ = ∅) ∧
  (∀ i k, i + k + 1 = N → i ∉ C →
    c ∉ (d.toBase h hρ).piece (n + k) (fc c ((fc c)^[i] y)) ∧
    closure ((d.toBase h hρ).piece 1 ((fc c)^[n + k + 1] ((fc c)^[i] y))) ∩ d.Γ = ∅ ∧
    closure ((d.toBase h hρ).piece 1 ((fc c)^[n + k + 2] ((fc c)^[i] y))) ∩ d.Γ = ∅)

/-- **Transport of the modulus along an orbit** (stage S3, conditional route). Over a ray datum `d`:
if `y` lies in the domain of depth `n + N + 2` and the steps of the orbit `y, …, f^N y` are
good (`OrbitGood`), then
`mod(P_{n+1}(f^N y) ∖ P_{n+2}(f^N y)) ≤ 2^{#C} · mod(P_{n+N+1}(y) ∖ P_{n+N+2}(y))`: a critical step
costs a factor `2`, a univalent step nothing. -/
theorem puzzle_ring_modulus_orbit {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {n N : ℕ} {y : ℂ}
    (hy : y ∈ (d.toBase h hρ).domain (n + N + 2)) {C : Finset ℕ} (hC : C ⊆ Finset.range N)
    (hO : OrbitGood h d hρ n N y C) :
    (d.toBase h hρ).ringMod (n + 1) ((fc c)^[N] y) ≤
      2 ^ C.card * (d.toBase h hρ).ringMod (n + N + 1) y := by
  set a : ℕ → ℝ≥0∞ := fun j => (d.toBase h hρ).ringMod (n + (N - j) + 1) ((fc c)^[j] y) with ha
  set w : ℕ → ℝ≥0∞ := fun j => if j ∈ C then 2 else 1 with hw
  have hstep : ∀ j < N, a (j + 1) ≤ w j * a j := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, j + k + 1 = N := ⟨N - j - 1, by omega⟩
    have e1 : N - (j + 1) = k := by omega
    have e2 : N - j = k + 1 := by omega
    simp only [ha, hw, e1, e2, Function.iterate_succ_apply' (fc c) j y]
    have hx : (fc c)^[j] y ∈ (d.toBase h hρ).domain (n + k + 1 + 2) :=
      PuzzleBase.iterate_mem_domain (by rwa [show n + k + 1 + 2 + j = n + N + 2 by omega])
    by_cases hjC : j ∈ C
    · obtain ⟨hcr, hint⟩ := hO.1 j k hk hjC
      rw [ite_eq_left hjC]
      exact puzzle_ring_modulus_critical h d hρ hx hcr hint
    · obtain ⟨hcr, hint₁, hint₂⟩ := hO.2 j k hk hjC
      rw [ite_eq_right hjC, one_mul]
      have hx' : (fc c)^[j] y ∈ (d.toBase h hρ).domain (n + k + 3) := hx
      exact puzzle_ring_modulus_univalent h hc d hρ hx' hcr hint₁ hint₂
  have hchain := chain_le hstep
  have hprod : ∏ j ∈ Finset.range N, w j = 2 ^ C.card := by
    simp only [hw]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hC]
  rw [hprod] at hchain
  simpa [ha, Nat.add_comm] using hchain

/-- **A definite modulus at the end of an orbit is a definite modulus at its beginning**, with the
loss of a factor `2` per critical step. -/
theorem puzzle_ring_modulus_orbit_lower {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {n N : ℕ} {y : ℂ}
    (hy : y ∈ (d.toBase h hρ).domain (n + N + 2)) {C : Finset ℕ} (hC : C ⊆ Finset.range N)
    (hO : OrbitGood h d hρ n N y C) {δ : ℝ≥0∞}
    (hδ : δ ≤ (d.toBase h hρ).ringMod (n + 1) ((fc c)^[N] y)) :
    δ / 2 ^ C.card ≤ (d.toBase h hρ).ringMod (n + N + 1) y := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm]
  exact hδ.trans (puzzle_ring_modulus_orbit h hc d hρ hy hC hO)

end

end MLC.Quadratic
