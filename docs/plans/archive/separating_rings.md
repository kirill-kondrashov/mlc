# Separating rings for the prime copies: done

**Status (2026-12-27): proved in Lean, without a hypothesis and without the size estimates.** Written by an AI agent; no human reader.

**Theorems** (`MlcUnconditional/LargeCopies.lean`). `finite_large`: for every `δ > 0` only finitely many prime copies have diameter `≥ δ`. `shrinks_of_fast_levels`: nests with fast levels, of any type, shrink.
Hard nests without fast levels and without long bounded windows are not treated; see [`hard_nests.md`](hard_nests.md).

**Source.** The result is close to Dudko's decoration theorem ([arXiv:1004.0633](https://arxiv.org/abs/1004.0633), 2010; read in full on 2026-12-27), which says that for a fixed copy most decorations are small. Ideas from there are marked (D). Dudko moves the rings
to the parameter plane by holomorphic motions; here this is done by energy, as in our proof of Yoccoz's theorem.

**What is used from others.** Kurik's project for the classical facts (tuning, McMullen's theorems 7.1, 7.3 and 8.1, one period for all rays at a point), and through it Jaswal's results on nearly neutral cycles. No estimate of the size of a copy
(`scripts/proof_size.lean`).

## The proof

1. **A continuum** (`accumulation_at`). If infinitely many prime copies have diameter `≥ δ`, they accumulate on a continuum `A` in the intersection of a nest, and `M` is locally connected at most at one point of `A`. Take `c ∈ A` where it is not.
2. **Energy** (`Separators.lean`, `EnergyFamily.lean`). A function that is 1 on a continuum and 0 on another, both crossing `a < |z - c| < b`, has energy `≥ log(b/a)/2π`. So it is enough to find for the copies near `c` such functions with one bound for the energy. They come from
   parameter domains `V i` with maps `F_i(x) = f_x^{τ i}(x)`, if (i) the number of critical returns up to `τ i` has one bound, (ii) the values over the copies are in a compact set off the graph, (iii) `A` does not meet `V i`.
3. **Two graphs, a frame** (`exists_frame`). As `M` is not locally connected at `c`, every graph of rays that separates `0` from `f(0)` has a first return `q > 1`. Take such a graph `G`, let `p` be the period of its rays, and add rays that separate `0` from `f^p(0)`: the graph `J`. Let `P`
   be the rays of `J` that land at the landing points of `G`.
   * `inner`: the critical pieces of `J` are not corners at rays of `P`, from some depth on. If they were, `f^p(0)` would be in all of them.
   * `apart`: no piece of `J` is a corner at a ray of `P` and at another ray, from some depth on. The inverse branches of the return map on such a corner tend to both landing points (`landing_eq_of_corners`).
4. **The time** (`Frame.exists_time`). The critical orbit of the centre `x` of a copy leaves the critical nest of `G` at a depth `h`. Let `T` be the first time `≥ h + q` in the critical piece of `G` of the fixed depth. If the orbit is then not in a corner at a ray of `P`, take `T` and the graph `G`.
   Else follow it until it leaves these corners, and take the graph `J`. The two cases are (D), Lemma 4.4: away from the vertices of the renormalization domain, or near one.
5. **The count** (`critCount_le_of_subset`). There are at most `2M + q + 2` critical returns, for every `h`: before `h + q` they are counted by `G`, whose pieces contain those of `J`; between `h + q` and `T` there is none, by `inner`.
6. **The copy and `A`.** The small Julia sets of a primitive copy of a large period are not cut by the graphs, so the whole copy is in the parameter piece of its centre. At the points of `A` near `c` the critical orbit returns at all depths, and at `x` it does not; so `A` is not in the piece.
7. Satellite copies of period `q` have diameter `≤ 9/q`.

## What was wrong in the earlier versions of this plan

* Separate from the next copy, not from the first one (D).
* The map of the domain of a decoration is not always injective (the "unsimple" case of Dudko).
* We thought that the purely satellite nests need a graph chosen by their levels, and first proved the theorem for nests with a primitive level, then under the hypothesis that the satellite nests shrink (`PrimitiveNests.lean`). The type of the nest plays no role: rays that separate `0` from its orbit are enough.
* The pieces of the rays at the root cycle of `C₁` with the first inner time do not work: after the orbit leaves the nest it can follow it again, and the number of critical returns is not bounded. This is why there are two graphs.
