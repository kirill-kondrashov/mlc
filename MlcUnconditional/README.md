# The independent library `MlcUnconditional`

The library [`MlcUnconditional`](../MlcUnconditional.lean) (the name is historical) proves that the
necklace statement (NS) for copies defined by rays is equivalent to local connectivity of the
Mandelbrot set $M$ (MLC). It does not prove MLC; the Lean proof of MLC is in
[`theorem41/`](../theorem41/README.md). Its theorem `boundedOrbitMLC_iff_links` states what this
library leaves open for the set of parameters whose critical orbit is bounded. Both conditions ask
for rings of divergent total modulus around copies defined by rays.
[`BoundedLink` and `UnboundedLink`](RayRings.lean) concern bounded relative periods and the
remaining unbounded types. By Theorem 4.1 of the [preprint](../docs/independent/main.pdf) they
hold; this library does not prove them.

## Results and Lean declarations

* **NS for copies defined by rays is equivalent to MLC**: our own library only, not a line of the
  external project in either direction.
  [`rayNecklace_iff_locallyConnected`](OwnConverse.lean)
* **Copies by rays with a large gap in the periods are small**: for all $D,\delta$ there is $Q$ such
  that a copy of period $q\ge Q$ at $c$ has diameter $<\delta$ if $c$ has no puzzle period between
  $D$ and $q$. The case $D=1$ covers prime copies, primitive and satellite. So $M$ is locally
  connected at parameters with fast levels. Our own library only.
  [`small_of_gap`, `locallyConnectedAt_of_fast`](GapCopies.lean)
* **What is left, by rays**: $M$ is locally connected if and only if at every parameter of the core
  (unbounded puzzle periods without fast levels) there are nested copies with $\sum\kappa_n=\infty$
  and, at every level,

  $$\kappa_n\cdot\mathrm{diam}(K_{n+1})^2\le\mathrm{area}(\bar P_n\setminus\bar P_{n+2}).$$

  Our own library only.
  [`locallyConnectedSpace_iff_rayCoreLink`](RayCore.lean)
* **Rings around copies by rays, with moduli of divergent sum, give local connectivity**, with no
  theorem on rigidity; so what is left splits into the parameters of bounded type and the others
  ([plan](../docs/plans/bounded_satellites.md)). Our own library only.
  [`locallyConnectedAt_of_rings`, `locallyConnectedSpace_iff_links`](RayRings.lean)
* **The angles of a copy of period $q$ are within $2^{-(q-1)}$ of one of two angles**; no
  hypothesis on $M$, only our own library.
  [`RayCopy.exists_two_centers`](OwnConverse.lean)
* **The same without the external project**: the statement on nests of pieces in the parameter
  plane is equivalent to MLC; only our own library is used.
  [`locallyConnectedSpace_iff_detachedLink`](Detached.lean)
* **The Covering Lemma of Kahn and Lyubich** for proper holomorphic maps between domains conformal
  to the disc, after [Drach](https://arxiv.org/abs/2611.17326), by hyperbolic area and Hardy's
  inequality ([plan](../docs/plans/covering_lemma.md)).
  [`Covering.covering_proper`](CoveringDomains.lean)
* **The Quasi-Additivity Law of [Kahn and Lyubich](https://arxiv.org/abs/math/0505191)** in a domain
  conformal to the disc, with another proof, by hyperbolic area and Hardy's inequality; the error
  is linear in the number of islands.
  [`Covering.quasi_additivity_domain`](CoveringDomains.lean)
* **A bounded plane domain is covered by the disc**, holomorphically and with its deck
  transformations, and a loop in it gives an annular cover: a strip or a half plane with the
  translation by $1$.
  [`Waves.exists_discCov`, `exists_annular_cover`](AnnularCover.lean)
* **The universal cover of a ring is a strip**: for a compact connected $H$ around a disc in the
  unit disc $𝔻$, with connected $𝔻\setminus H$, the cover of
  $𝔻\setminus H$ by $\exp(2\pi i z)$ is conformally the strip
  $0\lt\mathrm{Im}(w)\lt h$, and the deck transformation is $w\mapsto w+1$.
  [`Waves.exists_strip`](RingCover.lean)
* **The Wave Lemma of [Dudko and Lyubich](https://arxiv.org/abs/2309.02107) in a strip**, one step
  to the bounded types: wide waves above a side of a small Julia set make its complement wide. If
  an iterate is a covering of degree at most $D$ between the complements, the waves above every
  side have width at most $56D/h+3h$, where $1/h$ is the width of the complement; for a tree in the
  whole plane $56D+3$. What is left is a statement on the angles of the sides
  ([plan](../docs/plans/bounded_satellites.md)).
  [`Waves.wave_lemma`](WaveLemma.lean), [`RingSystem.width_above_le`](WaveCovering.lean),
  [`width_above_le_of_plane`](WavePlane.lean)
* One inequality for an invariant strip at a repelling point, which contains those of Yoccoz and of
  Levin; the one-sided inequality for parameters off $M$.
  [`strip_inequality`](StripInequality.lean), [`one_sided_inequality`](BrokenRays.lean)
* A priori bounds for towers of bounded primitive type.
  [`PrimTower.a_priori_bounds`](PrimitiveBounds.lean)
* Uniform dilatation of the marking near a parameter.
  [`NearDisc.marking_qc`](NearDilatation.lean)
