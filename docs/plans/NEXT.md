# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`primitive_roots.md`](primitive_roots.md), part B (Lemma T at other primitive roots, question Q41). Done: −7/4 (update 188), and for every n ≥ 3 the real root of period n with the angles (2ⁿ⁻¹ − 1)/(2ⁿ − 1), 2ⁿ⁻¹/(2ⁿ − 1) (update 190).
* **Next step:** the *common landing point at c₀*: remove the hypothesis `z = z'` from `PullBase.exists_primRoot` (`Mlc/Research/RealPrimitive.lean`). For real c₀ it is proved by symmetry (`conj_parabolic`, `Lands.one_sub`). In general it is (L) at a parabolic parameter; the section
  "The common landing point at c₀" of the plan has the idea and the point that must be checked first.
* **Then:** a first non-real primitive root from another pair (`PullBase`), and the question which primitive roots come from such pairs (Schleicher, Lemma 5.1).
* **Stop rule:** if the common landing point at c₀ is not in Lean after two sessions, write in the plan where it stops, and close the plan with updates 188–190 as its result. Do not add an axiom.
* **State:** the inner neighbourhood, P6 and the common landing point of the parameter rays are proved for any n (update 190). The next update is 191.
* **Waiting for the owner:** nothing.
