import Mathlib

/-!
# Challenge: statements in the words of Mathlib only

`lake comparator` checks that `NsSolution.lean` proves exactly these statements (`comparator.json`). This file imports only Mathlib.

* `mandelbrot_locallyConnected`: the Mandelbrot set is locally connected. The proof goes through the necklace statement; it uses the external project and its estimates of the size of the copies.
* `strip_inequality`: the inequality for a strip that is invariant under an entire function near a repelling fixed point. The proof uses nothing of the external project.
* `exists_nest_model`: maps of an interval with the soft properties of the tuning maps and a nest that does not shrink. So compactness alone does not prove the necklace statement.

The necklace statement itself is not here: its words are the little copies, which are not in Mathlib.
-/

open Set Filter Topology Metric Complex
open scoped Real

theorem mandelbrot_locallyConnected : LocallyConnectedSpace {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} := by
  sorry

theorem strip_inequality {F : ℂ → ℂ} (hF : Differentiable ℂ F) {z L : ℂ} (hz : F z = z) (hL : exp L = deriv F z) (hLre : 0 < L.re) {m : ℕ} {E : ℂ → ℂ} {X T a b : ℝ} (hT : 0 < T) (hab : a < b)
    (hE : DifferentiableOn ℂ E {s | s.re < X ∧ a < s.im ∧ s.im < b}) (hne : ∀ s, s.re < X → a < s.im → s.im < b → E s ≠ z)
    (hlim : ∀ V ∈ 𝓝 z, ∃ Y, ∀ s : ℂ, s.re < Y → a < s.im → s.im < b → E s ∈ V) (hshift : ∀ s, s.re < X → a < s.im → s.im < b → F^[m] (E (s - T)) = E s)
    (hinj : ∀ s s' : ℂ, s.re < X → a < s.im → s.im < b → s'.re < X → a < s'.im → s'.im < b → |s.re - s'.re| < T → ∀ j : ℕ, F^[j] (E s') = E s → s = s') :
    ∃ w : ℂ, exp w = exp (m * L) ∧ (b - a) * ‖w‖ ^ 2 ≤ 2 * π * T * L.re := by
  sorry

theorem exists_nest_model : ∃ τ : ℕ → ℝ → ℝ, (∀ i, Continuous (τ i)) ∧ (∀ i, StrictMono (τ i)) ∧ (∀ i, MapsTo (τ i) (Icc 0 1) (Icc 0 1)) ∧
    (Pairwise fun i j => Disjoint (τ i '' Icc 0 1) (τ j '' Icc 0 1)) ∧ Tendsto (fun i => diam (τ i '' Icc 0 1)) atTop (𝓝 0) ∧
    (∀ l : ℕ → ℕ, (∃ b, ∀ n, l n ≤ b) → Tendsto (fun n => diam ((List.range n).foldr (fun k g => τ (l k) ∘ g) id '' Icc 0 1)) atTop (𝓝 0)) ∧
    ¬ ∀ l : ℕ → ℕ, Tendsto (fun n => diam ((List.range n).foldr (fun k g => τ (l k) ∘ g) id '' Icc 0 1)) atTop (𝓝 0) := by
  sorry
