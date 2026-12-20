# Issue #101: a preprint on shrinking satellite copies with angles ±1/q

First check of the suggestion of 15 December 2026 (issue
[#101](https://github.com/kirill-kondrashov/mlc/issues/101), opened by `todesstille`). Date of the
check: 19 December 2026. Status of the claim after the check: **claimed, not verified; consistent with
the literature and with our numerics; no Lean statement changes.**

The GitHub account `todesstille` shows no real name. The issue says “I have recently published two
preprints” and links to the two Zenodo records, whose creator is Dmitry Redkin. The owner of the repository
confirmed that the issue author is Dmitry Redkin.

## 1. What is claimed

Two Zenodo preprints by Dmitry Redkin (15 December 2026):

* **Part I**, doi:[10.5281/zenodo.25247529](https://doi.org/10.5281/zenodo.25247529), 21 pages.
  Let `X_0 = M` and `X_n = τ_{θ_1} ∘ … ∘ τ_{θ_n}(M)` with `θ_j = ε_j / q_j`, `ε_j ∈ {−1, 1}`,
  `q_j ≥ 2`, where `τ_θ` is tuning into the satellite of the main cardioid at the internal angle
  `θ`. **Theorem A.** If `q_j → ∞` and `q_{j+1} ≥ q_j` eventually, then `diam X_n → 0`. The signs are
  independent. Corollary 2.6, through Schleicher's theorem on trivial fibers, gives local
  connectivity of `M` at the common point of each such chain. Theorem 2.4 and Corollary 2.5 give a
  finite criterion that also allows decreases.
* **Part II**, doi:[10.5281/zenodo.25251537](https://doi.org/10.5281/zenodo.25251537), 13 pages. For
  all denominators above a threshold, **conditional on two analytic hypotheses that the author
  states are not established in general**, `diam ≤ C exp(−c √(log P))` for a copy of period `P`.

Both state that the pseudo-Siegel a priori bounds of Problem 4.3 are **not** established.

## 2. Provenance

* One author, who states a university background in mathematics and no professional position;
  no peer review, no journal, preprints on Zenodo.
* Part I discloses that generative AI proposed and developed arguments, searched the literature,
  checked intermediate steps and wrote the manuscript, and states: *“The full argument has not
  been independently verified or formally certified.”* A Lean formalization is not available
  (the issue says it was attempted for parts only).

## 3. Structure of the argument (as stated)

* Straighten one satellite at a time; at relative depth `d` a repelling cycle has a logarithm of
  the multiplier of size `O(1/T)`, its parent one of size `≈ 2π/Z`, with `Z = q_{j+1}`,
  `T = q_{j+2}`; this gives `0 < Re M ≲ 1/(Z² T²)`-type information (page 2).
* The comparison of logarithms `|Λ − M|² ≲ N p² Re Λ Re M` comes from an area calculation on two
  linearization tori and is claimed to be independent of the period of the deep cycle.
* The starting scale is the finite-height estimate of Kapiamba; the induction transports it back
  along the chain without reducing the height `d`.

## 4. Checks made

| Check | Result |
|---|---|
| The cited theorems exist: Kapiamba, arXiv:2103.03211 (“An optimal Yoccoz inequality for near-parabolic quadratic polynomials”), Theorems 1.3 and 1.4 (bounds `C_N/q²` on the size of limbs of bounded height) | Both theorems exist with the stated shape, and Theorem 1.3 states that `O(1/q²)` is optimal. The use made of them inside the proof was not checked. |
| The cited results of Schleicher (fibers, arXiv:math/9902155 and 9902156), Dudko–Lyubich 2023, Cheraghi–Shishikura (arXiv:1509.07843), Levin | They are real references of the field; the comparison in §1.2 (Cheraghi–Shishikura assume `q_{j+1} ≥ q_j²`, which excludes `q_j = Q + j`) agrees with our formalization. |
| Agreement with `Mlc/Research/PublishedCriteria.lean` | The theorem `exists_fast_tower_outside_published` states that the tower `q_k = k + 2` has no bounded window of any length, no quadratic growth, and neither of Levin's growth conditions. The preprint addresses exactly this tower. The Lean statement is unchanged, because the preprint's shrinking is a claim, and it does not give the a priori bounds that the Lean tree asks for. |
| Agreement with the necklace claims | The claim is the necklace claim N1 for the chains with windows `±1/q_j`, `q_j → ∞` nondecreasing. |
| Numerical consistency (`scripts/necklace_analytic.py` tools, double precision) | For `q_j = j + 2`, `j ≤ 5` (period up to 720) with four sign patterns, the lower bound `|z^{n+1} − z^n| ≤ diam X_n` satisfies `|z^{n+1} − z^n| · ∏_{k ≤ n} q_k² ∈ [0.80, 1.15]` for `n = 1..4`, for all signs. The lower bound for the diameter decays like `∏ q_k⁻²`, with a weak dependence on the signs. This is consistent with shrinking; it checks no upper bound for `diam X_n`, which is what the claim needs. |
| Consistency with Part II's rate | `exp(−c √(log P))` is weaker than the decay of the lower bound `P⁻²`-type that the numerics show, so there is no conflict. |
| Consistency with the literature on the geometry of satellite copies | Lomonaco–Petersen (arXiv:2504.16195): two satellite copies are quasiconformally equivalent iff their rotation numbers have the same denominator. The distortion of tuning at the root therefore depends on `q`; the preprint's multiplier comparison avoids quasiconformal constants, and no conflict with that result appears. |

## 5. What was not checked, and the risks

* The proofs of Propositions 2.1–2.2, Lemma 2.3 and of the comparison across a straightening
  (Sections 3–8), in particular that the constants are uniform in the period of the marked orbit and
  that the single choice of depth `d` makes every backward step work. This is the whole content of
  the claim; a first check cannot replace refereeing.
* The passage from shrinking of `X_n` to local connectivity (Corollary 2.6) uses containment of
  the parameter fiber in every tuned copy; the preprint says the copies need not be neighbourhoods
  of the limit point.
* Part II depends on two unproved hypotheses. Its theorem is conditional.

## 6. Decision

1. Record the claim as **`claimed`** (not `answered`) in `docs/programme/questions.json`
   (question Q19), with the exact hypotheses and the provenance above.
2. Do not import the claim into the Lean tree as a hypothesis or a field. If its proof is
   formalized (the author mentions a partial attempt), the natural statement is the shrinking of
   the chains `X_n` (necklace claim N1) for the windows `±1/q_j`, and it would give a Lean-closed
   case of the necklace statement; it would not close Lemma G or Lemma D.
3. Ask the author for: the location of the Lean formalization (repository, branch or files, even
   partial), the exact statement of the two analytic hypotheses of Part II, and the list of lemmas
   whose proofs are complete. The reply is in the untracked file `ISSUE_101_REPLY.md` of the root.
4. Re-run the first check when a referee report, a revised version or a formalization appears.

## 6a. Integration (second pass)

A closer reading of Section 2 of Part I and of the hypotheses of Part II, the numerical checks of Proposition 2.1 and a
Lean module `Mlc/Research/RedkinScheme.lean` (the combinatorial part, conditional) are in [`../redkin/README.md`](../redkin/README.md). Result: estimate (3.2) of Part I
((2.3) of Part II), `s_{j+1}/s_j = q_{j+1}^{-2}(1 + O(1/q))`, is the law L1 of the necklace study with `κ → 1`, and our extrapolation gives
`0.99 ± 0.02`; (2.2) holds numerically on three chains of five levels; Proposition 2.2 and the uniformity in the period
remain untested, and the status is still *claimed*.

## 7. The reply

The reply to the author, with the mathematics in LaTeX, is prepared as an untracked file of the repository root
(`ISSUE_101_REPLY.md`). Its content: thanks; the tower $q_k = k+2$ of Theorem A is the one of
`exists_fast_tower_outside_published`; the cited theorems of Kapiamba exist with the shape that is used; the numerical
check $0.80\le |z^{n+1}-z^n|\prod_{k\le n}q_k^2\le 1.15$ for $n\le 4$ (a lower bound for $\mathrm{diam}\,X_n$,
consistent with shrinking and no test of the upper bound); the claim is recorded as claimed; and three questions: the two
analytic hypotheses of Part II, the lemmas that are complete, and the location of the Lean formalization.

## 8. The author's answers (issue comment and review of PR #102, 2026-12-20)

**The hypotheses of Part II, stated exactly.** `R_{i,j;n}` is the maximum over the whole finite copy in plane `i` of the
smallest modulus of a logarithm of the level-`j` marked multiplier; `U_{i,j} = 1/R_{i,j;n}`, `S_b = q_b + q_{b+1}`,
`ℓ_b = 1 + log S_b`, `t_j = κ q_{j+1}`, `y_{i,j} = min{t_j, (U_{i,j} − T)_+}`. One choice of `d ≥ 4`, `T` large, `κ > 0`
small, `C_A > 0`, `K ≥ 1` and `Q_0` must work for every finite word with all `q_s ≥ Q_0`, independently of the signs, the
length and the drops. For `b ≥ 1`:

* (A) for `b + d ≤ j ≤ n − 2`: `U_{b−1,j} ≥ U_{b,j} − C_A S_b^{3/4}` (only `j − b < K ℓ_b` is needed; any fixed exponent in
  `(0, 1)` would do instead of `3/4`);
* (B) for `b + d ≤ m ≤ h ≤ n − 2` with `m − b ≥ K ℓ_b`: `Σ_{j=m}^{h} (y_{b,j} − y_{b−1,j}) ≤ K ℓ_b`, a bound independent of the
  length of the interval. Sections 5–6 of Part II give sufficient conditions; the author says that they are open in general.

So a numerical test of (A) needs `n ≥ 7`, and of (B) the separation `m − b ≥ K ℓ_b` (question Q22).

**Part I.** The author regards Part I as complete, subject to independent verification, and suggests checking Lemma 6.1
first, then Lemmas 7.1, 7.2 and the identification of the physical marked cycles in §3. Uniformity in the marked period:
in Proposition 2.2, `N` is the period of the straightened block; the deep marked orbit has period `ℓ = P_{b,j}` after
straightening and `N ℓ` before. The paired cells embed with disjoint interiors on the two linearization tori (first-exit
argument of Lemma 6.1), so `Σ_ν V_ν ≤ 2π Re M`, `Σ_ν U_ν ≤ 2π Re Λ`, and Cauchy–Schwarz on the cell bounds
`C p √(N U_ν V_ν)` gives the comparison without counting the `ℓ` points of the orbit.

**The review of the Lean scheme** (three points, all adopted in update 149, `Mlc/Research/RedkinScheme.lean`): the one-step
weight is `√q_{i+1} q_{i+2}` (Proposition 2.2 gives `E ≤ C_0 N p²` with `N = q_{i+1}`, `p = q_{i+2}`); the quadratic estimate
(2.2) is available only once `R ≤ c*` on the whole copy, so the transfer has two stages (`RedkinLogs.norm_le_cs_core`); the
ranges `d ≥ 3`, `i + d + 2 ≤ n` and `b + d + 1 ≤ n` are explicit.

**Further claims, not checked here.** An unpublished argument for qualitative shrinking with arbitrary drops, for signed
continued fractions of any fixed bounded length with all digits large depending on the length (AI-assisted review only). A
Lean-checked counterexample to both estimates of Cheraghi–Shishikura, arXiv:1509.07843, Lemma 3.13, as stated (the period
`1/α` of the lifted displacement varies with the parameter); the author's argument does not use them. The tree uses
Theorem D of that paper as a published input (`Published.QuadraticGrowth`, `PublishedCriteria`); whether Theorem D depends on
Lemma 3.13 in its stated form is to be checked when the counterexample is available.
