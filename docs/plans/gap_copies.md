# Large copies by rays: `finite_large` without the external project

**The task (the owner, 2026-12-27):** carry `finite_large` (`MlcUnconditional/LargeCopies.lean`) over to the copies by rays (`RayCopy`), with nothing of the external project.

## The statement

For all `D` and `δ > 0` there is `Q`: if `q ≥ Q`, `C` is a copy by rays of period `q` at `c ∈ M`, and `c` has no puzzle period `q'` with `D < q' < q`, then `diam C.carrier < δ`.

* `D = 1`: the prime copies. Only finitely many periods have a large prime copy. This is `finite_large`.
* `D = q_m`: a nest shrinks if for every `k` some level has `q_{m+1} ≥ Q(q_m, 1/k)`. This is `shrinks_of_fast_levels`, and `Q` depends on the period only.

## The proof (paper, 2026-12-27; not from a source, except where the old files name one)

Let `P_n` be the parameter pieces of `C` at `c`, `K = ⋂ cl P_n`. Suppose the statement is false: copies `K_i`, `q_i → ∞`, `diam ≥ δ`. Take an ultrafilter and the limit set `A`: closed, connected, `diam A ≥ δ`.

1. **No crossing.** If `ξ` is an angle with `2^{l+p} ξ = 2^l ξ` mod 1 and `1 ≤ p < q`, then for large `n` no point of the parameter ray `ξ` is in `P_n`. (The angles of `P_n` are in `A_0` of `RayCopy.cycle`; `2^l ξ` would be in two different sets of the cycle.)
   For `x ∈ P_n ∩ M` and a ray graph `J` of rays with period `p < q` at `x`: `f_x^N(0)` is not in `J`, if `n` is large with respect to `N` (a point of `J` is fixed by `f^p`, or its ray is, so `f^N(0)` and `f^{N+p}(0)` would be in one piece of `C`).
2. **The domain of a system of rays** can be chosen as a component of an intersection of wakes whose rays have the same period `p`. So a deep `P_n` that meets the domain is in it, and by 1 it is in *one* parameter piece of `J`, of any given depth. Relations between the pieces of `J` are constant on `P_n`.
3. **Transfer.** So a puzzle period `q'` at a point `x ∈ ⋂ P_n ∩ M`, by rays of period `< q`, is a puzzle period at `c`.
   Hence `K_i ∩ K_j` is countable if `q_j` is large with respect to `C_i` and `q_i > D`: at a generic common point `q_i` is a puzzle period, so it is one at `c_j`.
4. **What `A` does not contain.** (a) No interior point of `M`: its component would be in two copies. (b) No point with an irrationally indifferent cycle: the retraction `cycleMap` is not constant on the limit of small parts of the `K_i`, so two copies would have an arc of indifferent parameters in common.
   (c) No regular ray-separable point `a`: the parameter pieces at `a` shrink to `a` (`iInter_closure_eq`), and `K_i` is in the closure of one of them by 2.
   The parabolic parameters and those with a finite critical orbit are countable, and `A` is not. So `A` contains a point `c` with a frame (`exists_frame`) whose first return is `> D`.
5. **Energy.** As in `LargeCopies.lean`: for `K_i` near `c` there are parameter pieces `V_i ⊇ P_n` with a bounded number of critical returns, so separating functions `u_i` with one energy bound, `u_i = 1` on `K_i` near `c`. And `V_i ∩ A = ∅` near `c`: if `b ∈ A ∩ V_i`, a later copy `K_j` meets `V_i` and comes
   as near to `c` as we like; the return of the frame at the depth where the orbit of `K_i` escapes holds on all of `P_n(C_j)`, so on `V_i`, a contradiction. Both `K_i` and `A` cross an annulus about `c` of large modulus: a contradiction to `log_le_energy`.

Where it is new with respect to the old files: no tuning maps, no roots, no small Julia sets, and no difference between primitive and satellite copies.

## State

| Step | File | State |
|---|---|---|
| 1, 2 | `RayDomain.lean`, `RayCrossing.lean` | **Lean**: `exists_convex_domain`, `RayCopy.no_ray`, `RayCopy.subset_famParaPiece` |
| 3 | `RayTransfer.lean` | **Lean**: `RayCopy.puzzlePeriod_of_mem`, `RayCopy.countable_inter` |
| 4 | `GapSequence.lean` | **Lean**: `GapSeq.exists_regular` |
| 5 | `GapCopies.lean` | **Lean**: `small_of_gap`, `small_of_prime`, `locallyConnectedAt_of_fast` |

Done. `Frame.lean`, `FrameTimes.lean`, `TwoGraphs.lean` import nothing of the external project any more; the energy lemmas are in `EnergyPieces.lean`.

Not proved: that a period has only finitely many copies by rays (as sets). So the statement is on the periods, and not on the number of copies.
