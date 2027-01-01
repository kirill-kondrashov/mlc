module

public import Mathlib

@[expose] public section

/-! # Challenge: Theorem 4.1 of the preprint

This file imports only Mathlib. `comparator.json` asks that `Theorem41Solution.lean` proves exactly this
statement with the axioms `propext`, `Quot.sound`, `Classical.choice`. It is the statement of
M. Jaswal, *The Mandelbrot set is locally connected*: the set of all `c` for which the orbit of `0`
under `z ↦ z ^ 2 + c` is bounded, with the topology of `ℂ`, is a locally connected space. -/

/-- **Theorem 4.1.** The Mandelbrot set is locally connected. -/
theorem mandelbrot_locallyConnected : LocallyConnectedSpace
    {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} := by
  sorry
