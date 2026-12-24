# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`primitive_roots.md`](primitive_roots.md), part B (Lemma T at other primitive roots, question Q41). Done: −7/4 (update 188), one real root for every period n ≥ 3 (update 190), one root that is not real for every period n ≥ 4 (update 191).
* **Next step:** *every primitive root*, section "Every primitive root: open" of the plan. First write the proof on paper in the plan, before any Lean: read Schleicher, Lemma 5.1, and settle step 3 (the data of `PullBase` over a wake, or only near c₀). Steps 1 and 2 after that.
* **If only an example is wanted:** another pair with `PullBase` whose tail lands at the fixed point α in another limb gives a new family through `PullBase.nonempty_parameterRealization`; the model is `Mlc/Research/ComplexPrimitive.lean`. This does not bring the general case closer.
* **Stop rule:** if step 3 has no proof on paper after one session, write in the plan where it stops, and close the plan with updates 188–191 as its result. Do not add an axiom.
* **State:** from the data of one pair of angles to Lemma T everything is proved, for any n (`PullBase.nonempty_parameterRealization`). The next update is 192.
* **Waiting for the owner:** nothing.
