import Mlc.Research.CopyChains
import Mlc.Research.Degeneration
import Mlc.Research.RedkinLogs

/-!
# Redkin's backward scheme for nested satellite copies

Source: D. Redkin, *Shrinking satellite copies of the Mandelbrot set with angles ±1/q and growing
denominators* (Zenodo, doi:10.5281/zenodo.25247529), §2: Proposition 2.1 (reading a small mark and
starting the induction), Proposition 2.2 with Lemma 2.3 (one level of transfer), Theorem 2.4 (finite
criterion), Corollary 2.5 and the proof of Theorem A. The preprint is a **claim**: AI-assisted and not
independently verified (`docs/issues/101-satellite-copies-preprint.md`, `docs/redkin/README.md`).

This file isolates the part of §2 that is combinatorial and connects it to the tree. The analytic
inputs of the preprint are the fields of `Base` and `Pointwise`. **None of them is proved here, and
none is a hypothesis of the root of the programme**: they are hypotheses of the theorems of this file
only. What the file proves, with the analytic estimates as hypotheses:

* `step_of_pointwise` derives the one-step transfer (the `step` field of `Analytic`) from the pointwise
  form of Propositions 2.1 and 2.2 (`Pointwise`), by `RedkinLogs.one_level_transfer`, the proved
  Lemma 2.3. This is the replacement of an assumed step by assumed *readings of one marked cycle*.
  The weight of one step is `√q_{i+1} q_{i+2}` (Proposition 2.2 gives `E ≤ C₀ N p²` with `N = q_{i+1}`,
  `p = q_{i+2}`), and the proof has the two stages of Lemma 2.3: `|Λ| ≤ c*` at every parameter, hence
  `R ≤ c*` on the whole copy, and only then the quadratic estimate (2.2) of Proposition 2.1. The
  indices stay in the range `d ≥ 3`, `i + d + 2 ≤ n` of Theorem 2.4. (These three points follow the
  review of D. Redkin on PR #102; the earlier version asked for an estimate stronger by a factor
  `q_{i+2}` and read (2.2) at a single parameter.)
* `backward` is Theorem 2.4: the backward induction from the plane `b` to the plane `0` at a fixed
  depth `d`.
* `gap_of_monotone` and `gap_of_growth` give the gap condition (2.12) for an unbounded set of depths
  from the growth hypothesis, the first for nondecreasing denominators (the proof of Theorem A), the
  second from (2.13) (Corollary 2.5). `exampleQ` is the example `q_{2k-1} = k^5 + 2`, `q_{2k} = k^3 + 2`
  of the preprint, whose ratios are unbounded.
* `redkin_shrinking_of_analytic_inputs` is Corollary 2.5 with the proof of Theorem A: `diam X_n → 0`;
  `redkin_shrinking_of_pointwise` assembles it from `Base` and `Pointwise`.
* `redkin_exists_unique_limit` joins it to `CopyChains.exists_unique_limit`: the nested compact copies
  have a unique common point.
* `shrinking_after_tuning` is the step "a fixed preliminary tuning again preserves shrinking", by
  uniform continuity, and `polyTowerFrom_redkin_shrinks` applies the scheme to the towers with
  denominators `k + m + 2` (the tower `rel k = k + 2` of `exists_fast_tower_outside_published` after
  discarding an initial word), which no published criterion reaches.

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
mark in the plane `i`), the roots and the scales `r d`, `s d`, and the constants `B`, `C`. -/
structure Data (T : WidthTower) where
  X : ℕ → Set ℂ
  R : ℕ → ℕ → ℕ → ℝ
  r : ℕ → ℂ
  s : ℕ → ℝ
  B : ℝ
  C : ℝ

/-- The analytic inputs that do not concern a single transfer step: nesting, the start (2.4), the
location (2.2) and the radii (2.1). They are a hypothesis of the theorems of this file and of nothing
else. -/
structure Base {T : WidthTower} (D : Data T) : Prop where
  B_nonneg : 0 ≤ D.B
  nested : Antitone D.X
  start : ∀ d : ℕ, ∃ Q : ℕ, ∀ b n : ℕ, b + d + 1 ≤ n →
    (∀ l, b < l → l ≤ b + d + 1 → Q ≤ T.rel l) →
    D.R n b (b + d) ≤ D.B / (T.rel (b + d + 1) : ℝ)
  loc : ∀ n d : ℕ, d + 1 ≤ n → D.R n 0 d ≤ D.B / (T.rel (d + 1) : ℝ) →
    D.X n ⊆ ball (D.r d) (D.C * D.s d / (T.rel (d + 1) : ℝ))
  radius_nonneg : ∀ d : ℕ, 0 ≤ D.C * D.s d / (T.rel (d + 1) : ℝ)
  radius : Tendsto (fun d : ℕ => D.C * D.s d / (T.rel (d + 1) : ℝ)) atTop (𝓝 0)

/-- The one-step transfer of the multiplier bound (Lemma 2.3 as it is used in Theorem 2.4) with the
gap constant `δ` and the common threshold `Q` of the denominators. The weight of one step is
`√q_{i+1} q_{i+2}` (Proposition 2.2 with `N = q_{i+1}`, `p = q_{i+2}`), and the indices stay in the range
`d ≥ 3`, `i + d + 2 ≤ n` of Theorem 2.4, where the marked cycles are available. -/
structure Analytic {T : WidthTower} (D : Data T) (Q : ℕ) (δ : ℝ) : Prop extends Base D where
  δ_pos : 0 < δ
  step : ∀ n i d : ℕ, 3 ≤ d → i + d + 2 ≤ n → (∀ l, i < l → l ≤ i + d + 2 → Q ≤ T.rel l) →
    D.R n (i + 1) (i + 1 + d) ≤ 2 * D.B / (T.rel (i + d + 2) : ℝ) →
    Real.sqrt (T.rel (i + 1) : ℝ) * T.rel (i + 2) ≤
      δ * ((T.rel (i + d + 1) : ℝ) * T.rel (i + d + 2)) →
    D.R n i (i + d) ≤ D.B / (T.rel (i + d + 1) : ℝ)

/-- The pointwise form of Propositions 2.1 and 2.2: `ρ n i j c` is the smallest logarithm of the
multiplier of the level `j` mark in the plane `i` at the parameter `c ∈ X n`, and `R n i j` is the
least upper bound of these values over the copy. Reading a mark at `c` (with `Z = q_{i+d+1}` and
`R = R n (i+1) (i+1+d) ≤ c*`) gives the parent logarithm `M` near `2πiθ` (2.3) and the logarithm `Λ`
of the comparison across one straightening (2.5), with the weight `E ≤ C₀ N p² = C₀ q_{i+1} q_{i+2}²` of
Proposition 2.2 (`N = q_{i+1}` is the period of the straightened block, `p = q_{i+2}`), and `Λ` bounds `ρ`.
The bound `Re Λ ≤ C |Λ|²` is (2.2) for `|Λ| ≤ c*`; Proposition 2.1 gives it only once `R n i (i+d) ≤ c*`
holds on the **whole copy**, so it is read under that hypothesis (the two stages of the proof of
Lemma 2.3). The indices are in the range `d ≥ 3`, `i + d + 2 ≤ n` of Theorem 2.4. -/
structure Pointwise {T : WidthTower} (D : Data T) (ρ : ℕ → ℕ → ℕ → ℂ → ℝ) (C C₀ cs : ℝ)
    (Q₀ : ℕ) : Prop where
  R_nonneg : ∀ n i j, 0 ≤ D.R n i j
  lub : ∀ n i j (b : ℝ), (∀ c ∈ D.X n, ρ n i j c ≤ b) → D.R n i j ≤ b
  read : ∀ n i d : ℕ, 3 ≤ d → i + d + 2 ≤ n → ∀ c ∈ D.X n,
    (∀ l, i < l → l ≤ i + d + 2 → Q₀ ≤ T.rel l) →
    D.R n (i + 1) (i + 1 + d) ≤ cs →
    ∃ (μ M Λ : ℂ) (E : ℝ),
      ‖μ‖ ≤ 2 * Real.pi / (T.rel (i + d + 1) : ℝ) ∧
      ‖M - μ‖ ≤ C * D.R n (i + 1) (i + 1 + d) / (T.rel (i + d + 1) : ℝ) ^ 2 ∧
      M.re ≤ C * D.R n (i + 1) (i + 1 + d) ^ 2 / (T.rel (i + d + 1) : ℝ) ^ 2 ∧
      0 < M.re ∧ 0 < Λ.re ∧ 0 ≤ E ∧ E ≤ C₀ * ((T.rel (i + 1) : ℝ) * (T.rel (i + 2) : ℝ) ^ 2) ∧
      ‖Λ - M‖ ^ 2 ≤ E * Λ.re * M.re ∧
      (D.R n i (i + d) ≤ cs → ‖Λ‖ ≤ cs → Λ.re ≤ C * ‖Λ‖ ^ 2) ∧
      ρ n i (i + d) c ≤ ‖Λ‖

/-- **The one-step transfer from the pointwise readings.** For the constants `C, C₀, c*` and every
`B ≥ 4π + 2 C c*` there are `η₀ > 0` and a threshold `Q₁ ≥ Q₀`, independent of the tower and of the
data, such that the `step` of `Analytic` holds with `δ = η₀` and `Q = Q₁`. -/
theorem step_of_pointwise {C C₀ cs B : ℝ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀) (hcs : 0 < cs)
    (hB : 4 * Real.pi + 2 * C * cs ≤ B) (Q₀ : ℕ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ Q₁ : ℕ, Q₀ ≤ Q₁ ∧
      ∀ {T : WidthTower} (D : Data T) (ρ : ℕ → ℕ → ℕ → ℂ → ℝ), D.B = B →
        Pointwise D ρ C C₀ cs Q₀ → ∀ n i d : ℕ, 3 ≤ d → i + d + 2 ≤ n →
          (∀ l, i < l → l ≤ i + d + 2 → Q₁ ≤ T.rel l) →
          D.R n (i + 1) (i + 1 + d) ≤ 2 * D.B / (T.rel (i + d + 2) : ℝ) →
          Real.sqrt (T.rel (i + 1) : ℝ) * T.rel (i + 2) ≤
            η₀ * ((T.rel (i + d + 1) : ℝ) * T.rel (i + d + 2)) →
          D.R n i (i + d) ≤ D.B / (T.rel (i + d + 1) : ℝ) := by
  obtain ⟨η₀, Z₀, hη, key⟩ := RedkinLogs.one_level_transfer hC hC₀ hcs hB
  have hpi := Real.pi_pos
  have hBpos : 0 < B := by
    have : 0 < C * cs := mul_pos (by linarith) hcs
    linarith
  refine ⟨η₀, hη, max Q₀ (max ⌈Z₀⌉₊ ⌈2 * B / cs⌉₊), le_max_left _ _, ?_⟩
  intro T D ρ hDB hP n i d hd hn hthr hR hw
  rw [hDB] at hR ⊢
  have hZ0 : Z₀ ≤ (T.rel (i + d + 1) : ℝ) := by
    have h1 : max Q₀ (max ⌈Z₀⌉₊ ⌈2 * B / cs⌉₊) ≤ T.rel (i + d + 1) :=
      hthr (i + d + 1) (by omega) (by omega)
    have h2 : ⌈Z₀⌉₊ ≤ T.rel (i + d + 1) := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
    exact (Nat.le_ceil Z₀).trans (by exact_mod_cast h2)
  have hT : 2 * B / cs ≤ (T.rel (i + d + 2) : ℝ) := by
    have h1 : max Q₀ (max ⌈Z₀⌉₊ ⌈2 * B / cs⌉₊) ≤ T.rel (i + d + 2) :=
      hthr (i + d + 2) (by omega) (by omega)
    have h2 : ⌈2 * B / cs⌉₊ ≤ T.rel (i + d + 2) := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
  have hTpos : 0 < (T.rel (i + d + 2) : ℝ) := lt_of_lt_of_le (by positivity) hT
  have hRcs : D.R n (i + 1) (i + 1 + d) ≤ cs := by
    refine hR.trans ?_
    rw [div_le_iff₀ hTpos]
    have := (div_le_iff₀ hcs).1 hT
    linarith
  have h1 : (2 : ℝ) ≤ T.rel (i + 1) := by exact_mod_cast T.two_le _
  have h2 : (2 : ℝ) ≤ T.rel (i + 2) := by exact_mod_cast T.two_le _
  have hs1 : (1 : ℝ) ≤ Real.sqrt (T.rel (i + 1) : ℝ) := Real.one_le_sqrt.2 (by linarith)
  have hw1 : (1 : ℝ) ≤ Real.sqrt (T.rel (i + 1) : ℝ) * T.rel (i + 2) := by nlinarith
  have hwsq : (Real.sqrt (T.rel (i + 1) : ℝ) * T.rel (i + 2)) ^ 2 =
      (T.rel (i + 1) : ℝ) * (T.rel (i + 2) : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hwB : Real.sqrt (T.rel (i + 1) : ℝ) * T.rel (i + 2) ≤
      η₀ * (T.rel (i + d + 1) : ℝ) * T.rel (i + d + 2) := by
    rw [mul_assoc]; exact hw
  -- the reading at one parameter: the first stage `‖Λ‖ ≤ c*`, and the second stage under (2.2)
  have hstage : ∀ c ∈ D.X n, ∃ Λ : ℂ, ρ n i (i + d) c ≤ ‖Λ‖ ∧ ‖Λ‖ ≤ cs ∧
      (D.R n i (i + d) ≤ cs → ‖Λ‖ ≤ B / (T.rel (i + d + 1) : ℝ)) := by
    intro c hc
    obtain ⟨μ, M, Λ, E, hμ, hM1, hM2, hMre, hΛre, hE, hEw, hcmp, hquad, hρ⟩ :=
      hP.read n i d hd hn c hc (fun l h1 h2 => (le_max_left _ _).trans (hthr l h1 h2)) hRcs
    have hEw' : E ≤ C₀ * (Real.sqrt (T.rel (i + 1) : ℝ) * T.rel (i + 2)) ^ 2 := by
      rwa [hwsq]
    obtain ⟨k1, k2⟩ := key _ _ _ _ _ μ M Λ hZ0 hT (hP.R_nonneg _ _ _) hw1 hR hwB hμ hM1 hM2 hMre
      hΛre hE hEw' hcmp
    exact ⟨Λ, hρ, k1, fun hRw => k2 (hquad hRw)⟩
  -- first stage on the whole copy: `R n i (i + d) ≤ c*`
  have hRw : D.R n i (i + d) ≤ cs := hP.lub _ _ _ _ fun c hc => by
    obtain ⟨Λ, hρ, k1, -⟩ := hstage c hc
    exact hρ.trans k1
  -- second stage: (2.2) is now available at every parameter
  apply hP.lub
  intro c hc
  obtain ⟨Λ, hρ, -, k2⟩ := hstage c hc
  exact hρ.trans (k2 hRw)

variable {T : WidthTower} {D : Data T}

/-- **Theorem 2.4 (the backward induction)**: from the plane `b` down to the plane `0`, with the
same depth `d`, provided the gap condition holds at every step and the denominators are above the
threshold `Q`. The depth is `d ≥ 3` and the start plane satisfies `b + d + 1 ≤ n`, so that every step
stays in the range `i + d + 2 ≤ n`. -/
theorem backward {Q : ℕ} {δ : ℝ} (h : Analytic D Q δ) (hQ : ∀ l, 1 ≤ l → Q ≤ T.rel l) (n d : ℕ)
    (hd : 3 ≤ d)
    (hgap : ∀ i : ℕ, Real.sqrt (T.rel (i + 1) : ℝ) * T.rel (i + 2) ≤
      δ * ((T.rel (i + d + 1) : ℝ) * T.rel (i + d + 2))) :
    ∀ b : ℕ, b + d + 1 ≤ n → D.R n b (b + d) ≤ D.B / (T.rel (b + d + 1) : ℝ) →
      D.R n 0 d ≤ D.B / (T.rel (d + 1) : ℝ) := by
  intro b
  induction b with
  | zero => intro _ hb; simpa using hb
  | succ b ih =>
    intro hn hb
    have hb' : D.R n (b + 1) (b + 1 + d) ≤ 2 * D.B / (T.rel (b + d + 2) : ℝ) := by
      have h1 : D.R n (b + 1) (b + 1 + d) ≤ D.B / (T.rel (b + 1 + d + 1) : ℝ) := hb
      have e2 : b + 1 + d + 1 = b + d + 2 := by omega
      rw [e2] at h1
      have hq : (0 : ℝ) ≤ D.B / (T.rel (b + d + 2) : ℝ) :=
        div_nonneg h.B_nonneg (Nat.cast_nonneg _)
      calc D.R n (b + 1) (b + 1 + d) ≤ D.B / (T.rel (b + d + 2) : ℝ) := h1
        _ ≤ 2 * D.B / (T.rel (b + d + 2) : ℝ) := by
          rw [mul_div_assoc]; linarith
    exact ih (by omega) (h.step n b d hd (by omega) (fun l h1 _ => hQ l (by omega)) hb' (hgap b))

/-- **The gap condition for nondecreasing denominators** (the proof of Theorem A, the passage from
(2.12) to the growth hypothesis): if `q` is nondecreasing, positive and tends to infinity, then for
every `δ > 0` and every `N` there is a depth `d ≥ N` at which `√q_{i+1} q_{i+2} ≤ δ q_{i+d+1} q_{i+d+2}`
for all `i`. The ratio of the two sides is at most `1/√q_{i+d+1}`. -/
theorem gap_of_monotone {q : ℕ → ℕ} (hmono : Monotone q) (htend : Tendsto q atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ d : ℕ, N ≤ d ∧ ∀ i : ℕ,
      Real.sqrt (q (i + 1) : ℝ) * q (i + 2) ≤ δ * ((q (i + d + 1) : ℝ) * q (i + d + 2)) := by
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
  set x := Real.sqrt (q (i + d + 1) : ℝ) with hx
  have hxsq : x ^ 2 = (q (i + d + 1) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hsq : Real.sqrt (q (i + 1) : ℝ) ≤ x := Real.sqrt_le_sqrt hA
  have hge : δ⁻¹ ≤ x := le_of_sq_le_sq (by rw [hxsq]; exact hA') hx0
  have hδx : 1 ≤ δ * x := by
    have := mul_le_mul_of_nonneg_left hge hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at this
  have hB0 : (0 : ℝ) ≤ q (i + d + 2) := Nat.cast_nonneg _
  calc Real.sqrt (q (i + 1) : ℝ) * q (i + 2) ≤ x * q (i + d + 2) :=
        mul_le_mul hsq hB (Nat.cast_nonneg _) hx0
    _ = 1 * (x * q (i + d + 2)) := by ring
    _ ≤ (δ * x) * (x * q (i + d + 2)) := mul_le_mul_of_nonneg_right hδx (mul_nonneg hx0 hB0)
    _ = δ * (x ^ 2 * q (i + d + 2)) := by ring
    _ = δ * ((q (i + d + 1) : ℝ) * q (i + d + 2)) := by rw [hxsq]

/-- The running maximum `max_{k ≤ l} q_k`. -/
def runMax (q : ℕ → ℕ) (l : ℕ) : ℕ := (Finset.range (l + 1)).sup q

theorem le_runMax (q : ℕ → ℕ) {k l : ℕ} (h : k ≤ l) : q k ≤ runMax q l :=
  Finset.le_sup (f := q) (Finset.mem_range.2 (Nat.lt_succ_of_le h))

/-- **The gap condition from the growth hypothesis (2.13).** The hypothesis `max_{k ≤ l} q_k^{3/2} =
o(q_l q_{l+1})` is written without a fractional power: for every `ε > 0` eventually
`(max_{k ≤ l} q_k)^3 ≤ ε (q_l q_{l+1})^2`. Then for every `δ > 0` and every `N` there is a depth `d ≥ N`
with `√q_{i+1} q_{i+2} ≤ δ q_{i+d+1} q_{i+d+2}` for all `i` (the gap condition (2.12)): the square of the
left side, `q_{i+1} q_{i+2}²`, is at most the cube of the running maximum through `i + d + 1`, which is
exactly the power of the growth hypothesis. -/
theorem gap_of_growth {q : ℕ → ℕ}
    (hgrow : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l, L ≤ l →
      (runMax q l : ℝ) ^ 3 ≤ ε * ((q l : ℝ) * q (l + 1)) ^ 2)
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ d : ℕ, N ≤ d ∧ ∀ i : ℕ,
      Real.sqrt (q (i + 1) : ℝ) * q (i + 2) ≤ δ * ((q (i + d + 1) : ℝ) * q (i + d + 2)) := by
  obtain ⟨L, hL⟩ := hgrow (δ ^ 2) (by positivity)
  refine ⟨max N L + 1, by omega, fun i => ?_⟩
  set l := i + (max N L + 1) + 1 with hl
  have hlL : L ≤ l := by omega
  have hqa : (q (i + 1) : ℝ) ≤ (runMax q l : ℝ) := by exact_mod_cast le_runMax q (by omega : i + 1 ≤ l)
  have hqb : (q (i + 2) : ℝ) ≤ (runMax q l : ℝ) := by exact_mod_cast le_runMax q (by omega : i + 2 ≤ l)
  set M : ℝ := (runMax q l : ℝ) with hM
  have ha0 : (0 : ℝ) ≤ q (i + 1) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ q (i + 2) := Nat.cast_nonneg _
  have hP : (q (i + (max N L + 1) + 1) : ℝ) * q (i + (max N L + 1) + 2) = (q l : ℝ) * q (l + 1) := by
    rw [hl]
  have hP0 : 0 ≤ (q l : ℝ) * q (l + 1) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h3 : M ^ 3 ≤ δ ^ 2 * ((q l : ℝ) * q (l + 1)) ^ 2 := hL l hlL
  have hlhs : (Real.sqrt (q (i + 1) : ℝ) * q (i + 2)) ^ 2 = (q (i + 1) : ℝ) * (q (i + 2) : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha0]
  have h4 : (q (i + 1) : ℝ) * (q (i + 2) : ℝ) ^ 2 ≤ M ^ 3 := by
    have h5 : (q (i + 2) : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hb0 hqb 2
    calc (q (i + 1) : ℝ) * (q (i + 2) : ℝ) ^ 2 ≤ M * M ^ 2 :=
          mul_le_mul hqa h5 (by positivity) (ha0.trans hqa)
      _ = M ^ 3 := by ring
  have h6 : (Real.sqrt (q (i + 1) : ℝ) * q (i + 2)) ^ 2 ≤ (δ * ((q l : ℝ) * q (l + 1))) ^ 2 := by
    rw [hlhs]
    calc (q (i + 1) : ℝ) * (q (i + 2) : ℝ) ^ 2 ≤ M ^ 3 := h4
      _ ≤ δ ^ 2 * ((q l : ℝ) * q (l + 1)) ^ 2 := h3
      _ = (δ * ((q l : ℝ) * q (l + 1))) ^ 2 := by ring
  rw [hP]
  exact le_of_sq_le_sq h6 (mul_nonneg hδ.le hP0)

/-- The example of the preprint after Corollary 2.5: `q_{2k-1} = k^5 + 2` and `q_{2k} = k^3 + 2`
(and `q_0 = 2`). The ratios `q_{2k-1}/q_{2k}` are unbounded. -/
def exampleQ (m : ℕ) : ℕ := if m % 2 = 1 then ((m + 1) / 2) ^ 5 + 2 else (m / 2) ^ 3 + 2

theorem exampleQ_pos (m : ℕ) : 1 ≤ exampleQ m := by
  unfold exampleQ; split_ifs <;> omega

theorem exampleQ_le (m : ℕ) : exampleQ m ≤ m ^ 5 + 2 := by
  unfold exampleQ
  split_ifs with h
  · have h1 : (m + 1) / 2 ≤ m := by omega
    have := Nat.pow_le_pow_left h1 5
    omega
  · have h1 : m / 2 ≤ m := Nat.div_le_self _ _
    have := Nat.pow_le_pow_left h1 5
    have h2 : (m / 2) ^ 3 ≤ (m / 2) ^ 5 := by
      rcases Nat.eq_zero_or_pos (m / 2) with h0 | h0
      · rw [h0]; norm_num
      · exact Nat.pow_le_pow_right h0 (by norm_num)
    omega

/-- `l^8 ≤ 256 q_l q_{l+1}` for the example: one of the two neighbours is `k^5 + 2`, the other
`k^3 + 2` or `(k+1)^3+2`, with `2k ≥ l`. -/
theorem exampleQ_product (l : ℕ) : l ^ 8 ≤ 256 * (exampleQ l * exampleQ (l + 1)) := by
  unfold exampleQ
  rcases Nat.even_or_odd' l with ⟨k, hk | hk⟩
  · subst hk
    have e2 : (2 * k + 1) % 2 = 1 := by omega
    have e3 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have e4 : (2 * k) / 2 = k := by omega
    rw [ite_eq_right (by omega), ite_eq_left e2, e3, e4]
    have h1 : k ^ 3 ≤ k ^ 3 + 2 := by omega
    have h2 : (k + 1) ^ 5 ≤ (k + 1) ^ 5 + 2 := by omega
    have h3 : k ^ 3 * k ^ 5 ≤ (k ^ 3 + 2) * ((k + 1) ^ 5 + 2) :=
      Nat.mul_le_mul h1 (le_trans (Nat.pow_le_pow_left (by omega) 5) h2)
    have h4 : (2 * k) ^ 8 = 256 * (k ^ 3 * k ^ 5) := by ring
    omega
  · subst hk
    have e1 : (2 * k + 1) % 2 = 1 := by omega
    have e3 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [ite_eq_left e1, ite_eq_right (by omega), e3]
    have e5 : (2 * k + 1 + 1) / 2 = k + 1 := e3
    have h1 : (k + 1) ^ 3 ≤ (k + 1) ^ 3 + 2 := by omega
    have h2 : (k + 1) ^ 5 ≤ (k + 1) ^ 5 + 2 := by omega
    have h3 : (k + 1) ^ 5 * (k + 1) ^ 3 ≤ ((k + 1) ^ 5 + 2) * ((k + 1) ^ 3 + 2) :=
      Nat.mul_le_mul h2 h1
    have h4 : (2 * k + 1) ^ 8 ≤ 256 * ((k + 1) ^ 5 * (k + 1) ^ 3) := by
      have : (2 * k + 1) ≤ 2 * (k + 1) := by omega
      have h5 := Nat.pow_le_pow_left this 8
      have h6 : (2 * (k + 1)) ^ 8 = 256 * ((k + 1) ^ 5 * (k + 1) ^ 3) := by ring
      omega
    omega

/-- The example satisfies the growth hypothesis (2.13). -/
theorem exampleQ_growth : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l, L ≤ l →
    (runMax exampleQ l : ℝ) ^ 3 ≤ ε * ((exampleQ l : ℝ) * exampleQ (l + 1)) ^ 2 := by
  intro ε hε
  obtain ⟨L, hL⟩ := exists_nat_ge (27 * 65536 / ε)
  refine ⟨max L 1, fun l hl => ?_⟩
  have hl1 : 1 ≤ l := (le_max_right _ _).trans hl
  have hlL : (L : ℝ) ≤ l := by exact_mod_cast (le_max_left _ _).trans hl
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl1
  have hM : (runMax exampleQ l : ℝ) ≤ 3 * (l : ℝ) ^ 5 := by
    have h1 : runMax exampleQ l ≤ l ^ 5 + 2 := by
      unfold runMax
      apply Finset.sup_le
      intro k hk
      have hk' : k ≤ l := by have := Finset.mem_range.1 hk; omega
      exact (exampleQ_le k).trans (by have := Nat.pow_le_pow_left hk' 5; omega)
    have h2 : (1 : ℝ) ≤ (l : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hl1)
    have h3 : (runMax exampleQ l : ℝ) ≤ (l : ℝ) ^ 5 + 2 := by exact_mod_cast h1
    linarith
  have hP : (l : ℝ) ^ 8 ≤ 256 * ((exampleQ l : ℝ) * exampleQ (l + 1)) := by
    exact_mod_cast exampleQ_product l
  have hM0 : (0 : ℝ) ≤ runMax exampleQ l := Nat.cast_nonneg _
  have h1 : (runMax exampleQ l : ℝ) ^ 3 ≤ 27 * (l : ℝ) ^ 15 := by
    calc (runMax exampleQ l : ℝ) ^ 3 ≤ (3 * (l : ℝ) ^ 5) ^ 3 := pow_le_pow_left₀ hM0 hM 3
      _ = 27 * (l : ℝ) ^ 15 := by ring
  have h2 : (l : ℝ) ^ 16 ≤ 65536 * ((exampleQ l : ℝ) * exampleQ (l + 1)) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hP 2
    calc (l : ℝ) ^ 16 = ((l : ℝ) ^ 8) ^ 2 := by ring
      _ ≤ (256 * ((exampleQ l : ℝ) * exampleQ (l + 1))) ^ 2 := this
      _ = 65536 * ((exampleQ l : ℝ) * exampleQ (l + 1)) ^ 2 := by ring
  have h3 : 27 * 65536 / ε ≤ l := hL.trans hlL
  have h4 : 27 * 65536 ≤ ε * l := by
    rw [div_le_iff₀ hε] at h3
    linarith
  calc (runMax exampleQ l : ℝ) ^ 3 ≤ 27 * (l : ℝ) ^ 15 := h1
    _ = 27 * 65536 * (l : ℝ) ^ 15 / 65536 := by ring
    _ ≤ ε * l * (l : ℝ) ^ 15 / 65536 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = ε * (l : ℝ) ^ 16 / 65536 := by ring
    _ ≤ ε * (65536 * ((exampleQ l : ℝ) * exampleQ (l + 1)) ^ 2) / 65536 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left h2 hε.le
    _ = ε * ((exampleQ l : ℝ) * exampleQ (l + 1)) ^ 2 := by ring

/-- **Corollary 2.5 with the proof of Theorem A**: under the analytic estimates, the full copies of a
tower with nondecreasing denominators tending to infinity (all above the threshold `Q`) shrink. -/
theorem redkin_shrinking_of_analytic_inputs {Q : ℕ} {δ : ℝ} (h : Analytic D Q δ)
    (hQ : ∀ l, 1 ≤ l → Q ≤ T.rel l)
    (hmono : Monotone T.rel) (htend : Tendsto T.rel atTop atTop) :
    Tendsto (fun n : ℕ => Metric.diam (D.X n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h.radius) (ε / 2) (by linarith)
  obtain ⟨d, hdN, hgap⟩ := gap_of_monotone hmono htend h.δ_pos (max N 3)
  obtain ⟨Q', hQ'⟩ := h.start d
  obtain ⟨b, hb⟩ := (Filter.tendsto_atTop.1 htend Q').exists_forall_of_atTop
  set n₀ := b + d + 1 with hn₀
  have hstart : D.R n₀ b (b + d) ≤ D.B / (T.rel (b + d + 1) : ℝ) :=
    hQ' b n₀ le_rfl (fun l hl _ => hb l (le_of_lt hl))
  have hR : D.R n₀ 0 d ≤ D.B / (T.rel (d + 1) : ℝ) :=
    backward h hQ n₀ d (le_of_max_le_right hdN) hgap b le_rfl hstart
  have hsub : D.X n₀ ⊆ ball (D.r d) (D.C * D.s d / (T.rel (d + 1) : ℝ)) :=
    h.loc n₀ d (by omega) hR
  refine ⟨n₀, fun m hm => ?_⟩
  have hX : D.X m ⊆ ball (D.r d) (D.C * D.s d / (T.rel (d + 1) : ℝ)) :=
    (h.nested hm).trans hsub
  have hdiam : Metric.diam (D.X m) ≤ 2 * (D.C * D.s d / (T.rel (d + 1) : ℝ)) :=
    (Metric.diam_mono hX Metric.isBounded_ball).trans (Metric.diam_ball (h.radius_nonneg d))
  have hrad : D.C * D.s d / (T.rel (d + 1) : ℝ) < ε / 2 := by
    have := hN d (le_of_max_le_left hdN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.radius_nonneg d)] at this
    exact this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  linarith

/-- **From the pointwise readings to the shrinking.** For the constants `C, C₀, c*`, `B ≥ 4π + 2 C c*`
and the start threshold `Q₀`, there is a threshold `Q₁`, independent of the tower, such that every tower
with nondecreasing denominators tending to infinity and all at least `Q₁` (after discarding an initial
word) has shrinking copies, given `Base` and `Pointwise`. -/
theorem redkin_shrinking_of_pointwise {C C₀ cs B : ℝ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀) (hcs : 0 < cs)
    (hB : 4 * Real.pi + 2 * C * cs ≤ B) (Q₀ : ℕ) :
    ∃ Q₁ : ℕ, ∀ {T : WidthTower} (D : Data T) (ρ : ℕ → ℕ → ℕ → ℂ → ℝ), D.B = B → Base D →
      Pointwise D ρ C C₀ cs Q₀ → (∀ l, 1 ≤ l → Q₁ ≤ T.rel l) → Monotone T.rel →
      Tendsto T.rel atTop atTop → Tendsto (fun n : ℕ => Metric.diam (D.X n)) atTop (𝓝 0) := by
  obtain ⟨η₀, hη, Q₁, -, hstep⟩ := step_of_pointwise hC hC₀ hcs hB Q₀
  refine ⟨Q₁, fun D ρ hDB hb hP hQ hmono htend => ?_⟩
  exact redkin_shrinking_of_analytic_inputs
    ⟨hb, hη, fun n i d hd hn hthr hR hw => hstep D ρ hDB hP n i d hd hn hthr hR hw⟩ hQ hmono htend

/-- **The nested copies have a unique common point** (joined to `exists_unique_limit` of
`CopyChains.lean`, the necklace claim N1 for the chain `X`). -/
theorem redkin_exists_unique_limit {Q : ℕ} {δ : ℝ} (h : Analytic D Q δ)
    (hQ : ∀ l, 1 ≤ l → Q ≤ T.rel l)
    (hmono : Monotone T.rel) (htend : Tendsto T.rel atTop atTop)
    (hK : ∀ n, IsCompact (D.X n)) (hne : ∀ n, (D.X n).Nonempty) :
    ∃ x, (⋂ n, D.X n) = {x} := by
  obtain ⟨x, hx, -⟩ := Nest.exists_unique_limit hK hne h.nested
    (redkin_shrinking_of_analytic_inputs h hQ hmono htend)
    (z := fun n => (hne n).choose) (fun n => (hne n).choose_spec)
  exact ⟨x, hx⟩

/-- **A fixed preliminary tuning preserves shrinking.** If the copies `X n` lie in a set `S` on which
`f` is uniformly continuous, are bounded, and `diam X n → 0`, then `diam f(X n) → 0`. This is the
step "the discarded tuning is uniformly continuous on the compact set `M`" of the proof of
Corollary 2.5. -/
theorem shrinking_after_tuning {X : ℕ → Set ℂ} {S : Set ℂ} {f : ℂ → ℂ}
    (hf : UniformContinuousOn f S) (hS : ∀ n, X n ⊆ S) (hb : ∀ n, Bornology.IsBounded (X n))
    (hX : Tendsto (fun n : ℕ => Metric.diam (X n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Metric.diam (f '' X n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.1 hf (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hX) δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hd : Metric.diam (X n) < δ := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at this
    exact this
  have h1 : Metric.diam (f '' X n) ≤ ε / 2 := by
    apply Metric.diam_le_of_forall_dist_le (by linarith)
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb', rfl⟩
    exact (hfδ a (hS n ha) b (hS n hb')
      (lt_of_le_of_lt (Metric.dist_le_diam_of_mem (hb n) ha hb') hd)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  linarith

/-- The towers `rel k = k + m + 2` (all satellite): the tower `rel k = k + 2` of
`exists_fast_tower_outside_published` after the first `m` levels are discarded. -/
def polyTowerFrom (m : ℕ) : WidthTower where
  rel k := k + m + 2
  two_le k := by omega
  kind _ := LevelKind.satellite
  width _ := 1
  width_pos _ := one_pos

/-- **The polynomial towers.** Under the analytic estimates with the constants `C, C₀, c*, B, Q₀`
there is `Q₁` such that for every `m ≥ Q₁` the nested copies of the tower `rel k = k + m + 2` shrink. No
published criterion reaches this tower (`exists_fast_tower_outside_published`). -/
theorem polyTowerFrom_redkin_shrinks {C C₀ cs B : ℝ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀) (hcs : 0 < cs)
    (hB : 4 * Real.pi + 2 * C * cs ≤ B) (Q₀ : ℕ) :
    ∃ Q₁ : ℕ, ∀ m : ℕ, Q₁ ≤ m → ∀ (D : Data (polyTowerFrom m)) (ρ : ℕ → ℕ → ℕ → ℂ → ℝ),
      D.B = B → Base D → Pointwise D ρ C C₀ cs Q₀ →
      Tendsto (fun n : ℕ => Metric.diam (D.X n)) atTop (𝓝 0) := by
  obtain ⟨Q₁, hQ₁⟩ := redkin_shrinking_of_pointwise hC hC₀ hcs hB Q₀
  refine ⟨Q₁, fun m hm D ρ hDB hb hP => hQ₁ D ρ hDB hb hP ?_ ?_ ?_⟩
  · intro l _
    show Q₁ ≤ l + m + 2
    omega
  · intro a b hab
    show a + m + 2 ≤ b + m + 2
    omega
  · refine Filter.tendsto_atTop.2 fun P => ?_
    filter_upwards [eventually_ge_atTop P] with k hk
    show P ≤ k + m + 2
    omega

end RedkinScheme

end

end MLC.Research
