# Plan: separating rings for the prime primitive copies

**Status (2026-12-27): done in Lean for the nests with a primitive level; the purely satellite nests are open.** Written by an AI agent; no human reader.

**Goal.** Only finitely many prime copies have diameter `≥ δ`, without the size estimates. Then nests with fast levels of any type shrink. This is not the whole necklace statement: hard nests without fast levels and without long bounded windows
stay open.

**Source.** The result is Dudko's decoration theorem ([arXiv:1004.0633](https://arxiv.org/abs/1004.0633), 2010; read on 2026-12-27, up to the middle of its section 4.3). Two ideas below are from there and are marked (D). Dudko moves the rings to the parameter
plane by holomorphic motions; here this is done by energy, as in our proof of Yoccoz's theorem.

## 1. Done in Lean, without the size estimates

| file | content |
|---|---|
| `Separators.lean` | a function that is 1 on a continuum and 0 on another, both crossing `a < |z - c| < b`, has energy `≥ log(b/a)/2π` (`log_le_energy`); so copies with separating functions of bounded energy cannot be large near a bad nest |
| `EnergyFamily.lean` | `ParaFamily`: one energy bound for a family of parameter domains `V i` with maps `F_i(x) = f_x^{τ i}(x)`, if the number of solutions of `Φ_M(x)^(2^{τ i}) = w` in `V i` has one bound; `exists_separator`; `shrinks_of_domains` |
| `EnergyFamily.lean` | `paraFamily_of_pieces`: the parameter pieces of many centres are such a family if their numbers of critical returns are bounded |
| `ReturnCount.lean` | `critCount_le`: if the critical orbit follows a nest of period `P` to the depth `h` and then leaves it, the number of critical returns seen from a time `T ≥ h + P` is at most `2M + P + 2`, for every `h`, as long as the orbit does not come back to the critical piece of depth `M` before `T - M` |

| `AlphaCycle.lean` | the rays at the point `α` of a little copy: their period does not divide the period `n` of the copy |
| `PrimitiveGraph.lean` | `not_touch`: if the next level is primitive, the critical pieces of the graph of these rays do not touch the graph from some depth on |
| `PrimitiveNests.lean` | `domainsAt_of_primitive`: near a nest with a primitive level the prime primitive copies have parameter domains; `exists_satellite_nest`, `finite_large_of_satellite_nests`, `shrinks_of_satellite_nests` |

`DomainsAt S l c` (in `EnergyFamily.lean`) is what is needed at a point `c` of a nest `l`. It has no estimate in it: it is about the position of the critical orbit and the number of angles.
It is proved for the primitive copies at every nest with a primitive level.

## 2. Corrections to the first version of this plan

* **Separate from the next copy, not from the first one (D).** The copies `K` lie outside the first copy `C₁` of the bad nest, and they accumulate on the intersection, which is inside `C₂`. A ring around the whole decoration of `C₁` that contains `K`, its root included, is
  allowed to meet `C₁`; it only has to avoid `C₂`. So the root of the decoration is no difficulty.
* **The map of the domain of a decoration is not always injective.** The orbit can come back into the decoration in which its parameter lies (the "unsimple" case of Dudko). Then the time has to be the first entry into a renormalization domain `X` around the critical point, of a deeper level (D).

## 3. What is left

Let `c` be in the intersection of the bad nest, `x` in a copy `K` near `c`.

1. **Nests with a primitive level: done** (`PrimitiveNests.lean`). The proof: choose a finite graph of periodic rays, for `c`, whose critical pieces do not touch the graph. With `q` its first return, take the first time `T ≥ h + q` at which the piece of the orbit does not touch the graph. Then `critCount_le` applies, because
   every piece on the orbit between `h + q` and `T` touches the graph, and the critical piece does not. The graph is that of the rays at the point `α` of the level before the primitive one. The small Julia sets of `x` are not cut by it, because
   the period of `K` is large. The graphs of the maps `F_i` over the copies are in one compact set (`exists_compact_graphs`).
2. **Purely satellite nests: open, the next step.** There the critical pieces touch every such graph, and step 1 does not work. Follow Dudko's Lemma 4.4: two renormalization domains of levels `N` and `N + 2`, and the first entry into the critical one after the orbit has left the nest. Near the two
   vertices of the domain the orbit has to be followed further, until it leaves a neighbourhood of the periodic vertex. This is the harder case.

Step 1 gives (`shrinks_of_satellite_nests`): if the purely satellite nests shrink, all nests with fast levels shrink. This is a reduction of the fast part of Problem 4.4 to Problem 4.3. It does not treat nests with infinitely many primitive levels and no fast ones.
The proofs use Jaswal's results on nearly neutral cycles, through the classical facts of the external project, and no estimate of the size of a copy (`scripts/proof_size.lean`).

## 4. A way that does not work

The pieces of the rays at the root cycle of `C₁` with the first inner time: after the orbit leaves the nest it can come back to the critical piece at once and follow the nest again; the number of critical returns is then not bounded.
