import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The backward scheme of Redkin for nested satellite copies (prototype, not part of the build)

Source: D. Redkin, *Shrinking satellite copies of the Mandelbrot set with angles ±1/q and growing
denominators* (Zenodo, doi:10.5281/zenodo.25247529), §2: Proposition 2.1 (reading a small mark and
starting the induction), Proposition 2.2 with Lemma 2.3 (one level of transfer), Theorem 2.4 (finite
criterion), Corollary 2.5 and the proof of Theorem A. The preprint is a claim: AI-assisted and not
independently verified (`docs/issues/101-satellite-copies-preprint.md`).

This file isolates the part of §2 that is combinatorial. The analytic inputs of the preprint are the
fields of `Hypotheses`; none of them is proved here, and none is a hypothesis of the tree of
`Mlc/`. The theorem `tendsto_diam` shows exactly what they give:

* `step`   is Lemma 2.3, the one-step transfer `R_{i+1,i+1+d;n} ≤ 2B/q_{i+d+2}` and
           `√(q_{i+1} q_{i+2}) ≤ δ q_{i+d+1} q_{i+d+2}` imply `R_{i,i+d;n} ≤ B/q_{i+d+1}`
           (consequence of Propositions 2.1 and 2.2);
* `start`  is estimate (2.4), the height-`d` start far along the word;
* `loc`    is estimate (2.2), the copy lies in the disk `B (r_d, C s_d / q_{d+1})` when `R_{0,d;n}` is small;
* `radius` is estimate (2.1), the radii tend to zero;
* `gap`    is the condition (2.12) for an unbounded set of depths.

Compile with `lake env lean docs/redkin/RedkinScheme.lean`.
-/

open Filter Metric Topology

namespace RedkinScheme

/-- The abstract data of the scheme: denominators `q` (indexed from `1`), the full copies `X n`,
the multiplier bounds `R n i j` (the maximum over the copy `X n` of the smallest logarithm of the
multiplier of the level `j` mark in the plane `i`), and the roots and scales `r d`, `s d`. -/
structure Data where
  q : ℕ → ℕ
  X : ℕ → Set ℂ
  R : ℕ → ℕ → ℕ → ℝ
  r : ℕ → ℂ
  s : ℕ → ℝ
  B : ℝ
  δ : ℝ
  C : ℝ

/-- The analytic inputs of the preprint, in the form that the scheme uses. -/
structure Hypotheses (D : Data) : Prop where
  B_nonneg : 0 ≤ D.B
  q_tendsto : Tendsto D.q atTop atTop
  nested : Antitone D.X
  step : ∀ n i d : ℕ,
    D.R n (i + 1) (i + 1 + d) ≤ 2 * D.B / (D.q (i + d + 2) : ℝ) →
    Real.sqrt ((D.q (i + 1) : ℝ) * D.q (i + 2)) ≤ D.δ * ((D.q (i + d + 1) : ℝ) * D.q (i + d + 2)) →
    D.R n i (i + d) ≤ D.B / (D.q (i + d + 1) : ℝ)
  start : ∀ d : ℕ, ∃ Q : ℕ, ∀ b n : ℕ, b + d + 1 ≤ n →
    (∀ l, b < l → l ≤ b + d + 1 → Q ≤ D.q l) → D.R n b (b + d) ≤ D.B / (D.q (b + d + 1) : ℝ)
  loc : ∀ n d : ℕ, d + 1 ≤ n → D.R n 0 d ≤ D.B / (D.q (d + 1) : ℝ) →
    D.X n ⊆ ball (D.r d) (D.C * D.s d / (D.q (d + 1) : ℝ))
  radius_nonneg : ∀ d : ℕ, 0 ≤ D.C * D.s d / (D.q (d + 1) : ℝ)
  radius : Tendsto (fun d : ℕ => D.C * D.s d / (D.q (d + 1) : ℝ)) atTop (𝓝 0)
  gap : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ ∀ i : ℕ,
    Real.sqrt ((D.q (i + 1) : ℝ) * D.q (i + 2)) ≤ D.δ * ((D.q (i + d + 1) : ℝ) * D.q (i + d + 2))

variable {D : Data}

/-- **Theorem 2.4 (the backward induction)**: from the plane `b` down to the plane `0`, with the
same depth `d`. -/
theorem backward (h : Hypotheses D) (n d : ℕ)
    (hgap : ∀ i : ℕ, Real.sqrt ((D.q (i + 1) : ℝ) * D.q (i + 2)) ≤
      D.δ * ((D.q (i + d + 1) : ℝ) * D.q (i + d + 2))) :
    ∀ b : ℕ, D.R n b (b + d) ≤ D.B / (D.q (b + d + 1) : ℝ) → D.R n 0 d ≤ D.B / (D.q (d + 1) : ℝ) := by
  intro b
  induction b with
  | zero => intro hb; simpa using hb
  | succ b ih =>
    intro hb
    have hq : (0 : ℝ) ≤ D.B / (D.q (b + d + 2) : ℝ) :=
      div_nonneg h.B_nonneg (Nat.cast_nonneg _)
    have hb' : D.R n (b + 1) (b + 1 + d) ≤ 2 * D.B / (D.q (b + d + 2) : ℝ) := by
      have : D.R n (b + 1) (b + 1 + d) ≤ D.B / (D.q (b + 1 + d + 1) : ℝ) := hb
      have e2 : b + 1 + d + 1 = b + d + 2 := by omega
      rw [e2] at this
      calc D.R n (b + 1) (b + 1 + d) ≤ D.B / (D.q (b + d + 2) : ℝ) := this
        _ ≤ 2 * D.B / (D.q (b + d + 2) : ℝ) := by
          rw [mul_div_assoc]; linarith
    exact ih (h.step n b d hb' (hgap b))

/-- **Corollary 2.5 and the proof of Theorem A**: the full copies shrink. -/
theorem tendsto_diam (h : Hypotheses D) :
    Tendsto (fun n : ℕ => Metric.diam (D.X n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h.radius) (ε / 2) (by linarith)
  obtain ⟨d, hdN, hgap⟩ := h.gap N
  obtain ⟨Q, hQ⟩ := h.start d
  obtain ⟨b, hb⟩ := (Filter.tendsto_atTop.1 h.q_tendsto Q).exists_forall_of_atTop
  set n₀ := b + d + 1 with hn₀
  have hstart : D.R n₀ b (b + d) ≤ D.B / (D.q (b + d + 1) : ℝ) :=
    hQ b n₀ le_rfl (fun l hl _ => hb l (le_of_lt hl))
  have hR : D.R n₀ 0 d ≤ D.B / (D.q (d + 1) : ℝ) := backward h n₀ d hgap b hstart
  have hsub : D.X n₀ ⊆ ball (D.r d) (D.C * D.s d / (D.q (d + 1) : ℝ)) :=
    h.loc n₀ d (by omega) hR
  refine ⟨n₀, fun m hm => ?_⟩
  have hX : D.X m ⊆ ball (D.r d) (D.C * D.s d / (D.q (d + 1) : ℝ)) :=
    (h.nested hm).trans hsub
  have hdiam : Metric.diam (D.X m) ≤ 2 * (D.C * D.s d / (D.q (d + 1) : ℝ)) :=
    (Metric.diam_mono hX Metric.isBounded_ball).trans (Metric.diam_ball (h.radius_nonneg d))
  have hrad : D.C * D.s d / (D.q (d + 1) : ℝ) < ε / 2 := by
    have := hN d hdN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.radius_nonneg d)] at this
    exact this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  linarith

end RedkinScheme
