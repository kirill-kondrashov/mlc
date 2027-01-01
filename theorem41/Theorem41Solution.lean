module

public import Mathlib
public import Theorem41

@[expose] public section

/-! # Solution of `Theorem41Challenge.lean`, from `MLC.Theorem41.theorem_4_1` (`Theorem41.lean`) -/

/-- **Theorem 4.1.** The Mandelbrot set is locally connected. -/
theorem mandelbrot_locallyConnected : LocallyConnectedSpace
    {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} :=
  MLC.Theorem41.theorem_4_1
