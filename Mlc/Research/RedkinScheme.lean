import Mlc.Research.CopyChains
import Mlc.Research.PublishedCriteria

/-!
# Redkin's backward scheme for nested satellite copies

Source: D. Redkin, *Shrinking satellite copies of the Mandelbrot set with angles ±1/q and growing
denominators* (Zenodo, doi:10.5281/zenodo.25247529), §2: Proposition 2.1 (reading a small mark and
starting the induction), Proposition 2.2 with Lemma 2.3 (one level of transfer), Theorem 2.4 (finite
criterion), Corollary 2.5 and the proof of Theorem A. The preprint is a **claim**: AI-assisted and not
independently verified (`docs/issues/101-satellite-copies-preprint.md`, `docs/redkin/README.md`).

This file isolates the part of §2 that is combinatorial and connects it to the tree. The analytic
inputs of the preprint are the fields of `Analytic`. **None of them is proved here, and none is a
hypothesis of the root of the programme**: `Analytic D` is a hypothesis of the theorems of this file
only. What the file proves, with the analytic estimates as hypotheses:

* `backward` is Theorem 2.4: the backward induction from the plane `b` to the plane `0` at a fixed
  depth `d`.
* `gap_of_monotone` is the step of the proof of Theorem A that turns the growth hypothesis (the
  denominators are nondecreasing and tend to infinity) into the gap condition (2.12) for an
  unbounded set of depths; it is proved outright.
* `redkin_shrinking_of_analytic_inputs` is Corollary 2.5 with the proof of Theorem A: `diam X_n → 0`.
* `redkin_exists_unique_limit` joins it to `CopyChains.exists_unique_limit`: the nested compact copies
  have a unique common point.
* `polyTower_redkin_shrinks` applies it to the tower `rel k = k + 2` of
  `exists_fast_tower_outside_published`, the tower that no published criterion reaches.

The fields of `Analytic` are, in the numbering of the preprint, `step` Lemma 2.3 (a consequence of
Propositions 2.1 and 2.2: the one-step transfer of the multiplier bound), `start` the estimate (2.4),
`loc` the estimate (2.2) (the copy lies in the disk `B (r_d, C s_d / q_{d+1})` when `R_{0,d;n}` is
small) and `radius` the estimate (2.1) (the radii tend to zero).

**What this means for Problem 4.3.** If the analytic estimates hold for a tower, the nested copies of
that tower shrink, which is the necklace claim N1 for it. The preprint says that the result does not
give the pseudo-Siegel a priori bounds, that is, neither Lemma G nor Lemma D.
-/

namespace MLC.Research

open Filter Metric Topology

noncomputable section

namespace RedkinScheme

/-- The abstract data of the scheme over a tower `T` (the denominators are `T.rel`, indexed so that
`T.rel l` is the denominator of the `l`-th satellite): the full copies `X n`, the multiplier bounds
`R n i j` (the maximum over the copy `X n` of the smallest logarithm of the multiplier of the level `j`
mark in the plane `i`), the roots and the scales `r d`, `s d`, and the constants. -/
structure Data (T : WidthTower) where
  X : ℕ → Set ℂ
  R : ℕ → ℕ → ℕ → ℝ
  r : ℕ → ℂ
  s : ℕ → ℝ
  B : ℝ
  δ : ℝ
  C : ℝ

/-- The analytic inputs of the preprint, in the form that the scheme uses. They are a hypothesis of
the theorems of this file and of nothing else. -/
structure Analytic {T : WidthTower} (D : Data T) : Prop where
  B_nonneg : 0 ≤ D.B
  δ_pos : 0 < D.δ
  nested : Antitone D.X
  step : ∀ n i d : ℕ,
    D.R n (i + 1) (i + 1 + d) ≤ 2 * D.B / (T.rel (i + d + 2) : ℝ) →
    Real.sqrt ((T.rel (i + 1) : ℝ) * T.rel (i + 2)) ≤
      D.δ * ((T.rel (i + d + 1) : ℝ) * T.rel (i + d + 2)) →
    D.R n i (i + d) ≤ D.B / (T.rel (i + d + 1) : ℝ)
  start : ∀ d : ℕ, ∃ Q : ℕ, ∀ b n : ℕ, b + d + 1 ≤ n →
    (∀ l, b < l → l ≤ b + d + 1 → Q ≤ T.rel l) →
    D.R n b (b + d) ≤ D.B / (T.rel (b + d + 1) : ℝ)
  loc : ∀ n d : ℕ, d + 1 ≤ n → D.R n 0 d ≤ D.B / (T.rel (d + 1) : ℝ) →
    D.X n ⊆ ball (D.r d) (D.C * D.s d / (T.rel (d + 1) : ℝ))
  radius_nonneg : ∀ d : ℕ, 0 ≤ D.C * D.s d / (T.rel (d + 1) : ℝ)
  radius : Tendsto (fun d : ℕ => D.C * D.s d / (T.rel (d + 1) : ℝ)) atTop (𝓝 0)

variable {T : WidthTower} {D : Data T}

/-- **Theorem 2.4 (the backward induction)**: from the plane `b` down to the plane `0`, with the
same depth `d`, provided the gap condition holds at every step. -/
theorem backward (h : Analytic D) (n d : ℕ)
    (hgap : ∀ i : ℕ, Real.sqrt ((T.rel (i + 1) : ℝ) * T.rel (i + 2)) ≤
      D.δ * ((T.rel (i + d + 1) : ℝ) * T.rel (i + d + 2))) :
    ∀ b : ℕ, D.R n b (b + d) ≤ D.B / (T.rel (b + d + 1) : ℝ) →
      D.R n 0 d ≤ D.B / (T.rel (d + 1) : ℝ) := by
  intro b
  induction b with
  | zero => intro hb; simpa using hb
  | succ b ih =>
    intro hb
    have hb' : D.R n (b + 1) (b + 1 + d) ≤ 2 * D.B / (T.rel (b + d + 2) : ℝ) := by
      have h1 : D.R n (b + 1) (b + 1 + d) ≤ D.B / (T.rel (b + 1 + d + 1) : ℝ) := hb
      have e2 : b + 1 + d + 1 = b + d + 2 := by omega
      rw [e2] at h1
      have hq : (0 : ℝ) ≤ D.B / (T.rel (b + d + 2) : ℝ) :=
        div_nonneg h.B_nonneg (Nat.cast_nonneg _)
      calc D.R n (b + 1) (b + 1 + d) ≤ D.B / (T.rel (b + d + 2) : ℝ) := h1
        _ ≤ 2 * D.B / (T.rel (b + d + 2) : ℝ) := by
          rw [mul_div_assoc]; linarith
    exact ih (h.step n b d hb' (hgap b))

/-- **The gap condition for nondecreasing denominators** (the proof of Theorem A, the passage from
(2.12) to the growth hypothesis): if `q` is nondecreasing, positive and tends to infinity, then for
every `δ > 0` and every `N` there is a depth `d ≥ N` at which `√(q_{i+1} q_{i+2}) ≤ δ q_{i+d+1} q_{i+d+2}`
for all `i`. -/
theorem gap_of_monotone {q : ℕ → ℕ} (hmono : Monotone q) (htend : Tendsto q atTop atTop)
    (hq1 : ∀ k, 1 ≤ q k) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ d : ℕ, N ≤ d ∧ ∀ i : ℕ,
      Real.sqrt ((q (i + 1) : ℝ) * q (i + 2)) ≤ δ * ((q (i + d + 1) : ℝ) * q (i + d + 2)) := by
  obtain ⟨M, hM⟩ := (Filter.tendsto_atTop.1 htend ⌈δ⁻¹ ^ 2⌉₊).exists_forall_of_atTop
  refine ⟨max N M, le_max_left _ _, fun i => ?_⟩
  set d := max N M with hd
  have hA : (q (i + 1) : ℝ) ≤ q (i + d + 1) := by
    exact_mod_cast hmono (by omega)
  have hB : (q (i + 2) : ℝ) ≤ q (i + d + 2) := by
    exact_mod_cast hmono (by omega)
  have hA' : δ⁻¹ ^ 2 ≤ (q (i + d + 1) : ℝ) := by
    have h1 : ⌈δ⁻¹ ^ 2⌉₊ ≤ q (i + d + 1) := hM _ (by omega)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hB1 : (1 : ℝ) ≤ q (i + d + 2) := by exact_mod_cast hq1 _
  have hA0 : (0 : ℝ) ≤ q (i + 1) := Nat.cast_nonneg _
  have hP : (q (i + 1) : ℝ) * q (i + 2) ≤ (q (i + d + 1) : ℝ) * q (i + d + 2) :=
    mul_le_mul hA hB (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsq : Real.sqrt ((q (i + 1) : ℝ) * q (i + 2)) ≤
      Real.sqrt ((q (i + d + 1) : ℝ) * q (i + d + 2)) := Real.sqrt_le_sqrt hP
  set x := Real.sqrt ((q (i + d + 1) : ℝ) * q (i + d + 2)) with hx
  have hxsq : x ^ 2 = (q (i + d + 1) : ℝ) * q (i + d + 2) :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hge : δ⁻¹ ≤ x := by
    have h2 : δ⁻¹ ^ 2 ≤ x ^ 2 := by
      rw [hxsq]
      calc δ⁻¹ ^ 2 ≤ (q (i + d + 1) : ℝ) := hA'
        _ = (q (i + d + 1) : ℝ) * 1 := by ring
        _ ≤ (q (i + d + 1) : ℝ) * q (i + d + 2) :=
          mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg _)
    exact le_of_sq_le_sq h2 hx0
  have hδx : 1 ≤ δ * x := by
    have := mul_le_mul_of_nonneg_left hge hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at this
  calc Real.sqrt ((q (i + 1) : ℝ) * q (i + 2)) ≤ x := hsq
    _ = x * 1 := by ring
    _ ≤ x * (δ * x) := mul_le_mul_of_nonneg_left hδx hx0
    _ = δ * x ^ 2 := by ring
    _ = δ * ((q (i + d + 1) : ℝ) * q (i + d + 2)) := by rw [hxsq]

/-- **Corollary 2.5 with the proof of Theorem A**: under the analytic estimates, the full copies of a
tower with nondecreasing denominators tending to infinity shrink. -/
theorem redkin_shrinking_of_analytic_inputs (h : Analytic D)
    (hmono : Monotone T.rel) (htend : Tendsto T.rel atTop atTop) :
    Tendsto (fun n : ℕ => Metric.diam (D.X n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h.radius) (ε / 2) (by linarith)
  obtain ⟨d, hdN, hgap⟩ :=
    gap_of_monotone hmono htend (fun k => (T.two_le k).trans' (by norm_num)) h.δ_pos N
  obtain ⟨Q, hQ⟩ := h.start d
  obtain ⟨b, hb⟩ := (Filter.tendsto_atTop.1 htend Q).exists_forall_of_atTop
  set n₀ := b + d + 1 with hn₀
  have hstart : D.R n₀ b (b + d) ≤ D.B / (T.rel (b + d + 1) : ℝ) :=
    hQ b n₀ le_rfl (fun l hl _ => hb l (le_of_lt hl))
  have hR : D.R n₀ 0 d ≤ D.B / (T.rel (d + 1) : ℝ) := backward h n₀ d hgap b hstart
  have hsub : D.X n₀ ⊆ ball (D.r d) (D.C * D.s d / (T.rel (d + 1) : ℝ)) :=
    h.loc n₀ d (by omega) hR
  refine ⟨n₀, fun m hm => ?_⟩
  have hX : D.X m ⊆ ball (D.r d) (D.C * D.s d / (T.rel (d + 1) : ℝ)) :=
    (h.nested hm).trans hsub
  have hdiam : Metric.diam (D.X m) ≤ 2 * (D.C * D.s d / (T.rel (d + 1) : ℝ)) :=
    (Metric.diam_mono hX Metric.isBounded_ball).trans (Metric.diam_ball (h.radius_nonneg d))
  have hrad : D.C * D.s d / (T.rel (d + 1) : ℝ) < ε / 2 := by
    have := hN d hdN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.radius_nonneg d)] at this
    exact this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  linarith

/-- **The nested copies have a unique common point** (joined to `exists_unique_limit` of
`CopyChains.lean`, the necklace claim N1 for the chain `X`). -/
theorem redkin_exists_unique_limit (h : Analytic D)
    (hmono : Monotone T.rel) (htend : Tendsto T.rel atTop atTop)
    (hK : ∀ n, IsCompact (D.X n)) (hne : ∀ n, (D.X n).Nonempty) :
    ∃ x, (⋂ n, D.X n) = {x} := by
  obtain ⟨x, hx, -⟩ := Nest.exists_unique_limit hK hne h.nested
    (redkin_shrinking_of_analytic_inputs h hmono htend)
    (z := fun n => (hne n).choose) (fun n => (hne n).choose_spec)
  exact ⟨x, hx⟩

/-- **The tower outside the published criteria.** For the tower `rel k = k + 2` of
`exists_fast_tower_outside_published`, the analytic estimates of the preprint give the shrinking of
the full copies; no published criterion does. -/
theorem polyTower_redkin_shrinks (D : Data polyTower) (h : Analytic D) :
    Tendsto (fun n : ℕ => Metric.diam (D.X n)) atTop (𝓝 0) := by
  refine redkin_shrinking_of_analytic_inputs h ?_ ?_
  · intro a b hab
    show a + 2 ≤ b + 2
    omega
  · refine Filter.tendsto_atTop.2 fun P => ?_
    exact (polyTower_tendsto P).mono fun k hk => hk.le

end RedkinScheme

end

end MLC.Research
