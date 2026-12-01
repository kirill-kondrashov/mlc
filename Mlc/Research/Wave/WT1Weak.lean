import Mlc.Research.Wave.WT1OpenLC
import Mlc.Research.LevelTower

/-!
# Weakened forms of the phase–parameter comparison (cluster T: nodes T.2.2.2.2, T.2.2.4)

`Geometry.PhaseParameterComparison` (`Mlc/Research/LevelTower.lean`) asks, for a parameter with a
degeneration bound, for one connected nest `D` around `c` and one constant `Kd` with
`L.modulus k ≤ Kd * extWidth (D.loops k)` for **every** level `k`. That is stronger than what the
literature supplies and than what Lemma T needs. This module proves Lemma T from three weaker forms,
and from the common generalization of the three.

* **`ComparisonSub`** (subsequence): the comparison holds only along a strictly increasing sequence
  of levels `n k`, and compares the level `n k` with the *coarse* annulus `P_{n k} ∖ cl P_{n (k+1)}`
  of the nest (the block of parameter annuli between the two pieces). Grötzsch's coarse inequality
  (`ConnectedNest.sum_extWidth_loops_le_coarse`) says that grouping only increases the moduli, which
  is why a block comparison is as good as an annulus-by-annulus one.
* **`ComparisonNonuniform`**: the constants `Kd k` may depend on the level, provided
  `∑ 1/Kd k = ∞` (divergence is all that Grötzsch needs).
* **`ComparisonTruncated`**: the comparison is only needed for the dynamical modulus truncated at a
  constant `M0`: `min (L.modulus k) M0 ≤ Kd * extWidth (D.loops k)`. This is the form of
  Lyubich's Corollary 4.5 (Astérisque 261): once the dynamical modulus exceeds a threshold the
  parameter modulus is only claimed to exceed `log 2`.
* **`ComparisonGeneral`**: all three at once. `transfer_of_comparisonGeneral` is the theorem; the
  other three follow (`ComparisonSub.toGeneral`, ...).

The proofs rest on one observation: a bound `B` on the width of every level gives the modulus
`≥ 1/B` at *every* level, so only a lower bound for the moduli of infinitely many *disjoint* annuli
of the parameter plane enters, and the alignment of levels with parameter annuli plays no role.
`subnest` is the nest of every `n k`-th piece; its annuli are the coarse annuli.

Nothing here constructs a nest or a comparison: these are the hypotheses that the holomorphic-motion
transfer has to supply (nodes T.2.2.1, T.2.2.2.1).
-/

namespace MLC.Research.WT1

open MeasureTheory ENNReal Set Real Topology Metric

noncomputable section

/-! ### Subnests and coarse annuli -/

section Subnest

variable {S : Set ℂ} {c : ℂ} (D : ConnectedNest S c)

/-- The loops of the coarse annulus `P_a ∖ cl P_b`: the `C¹` loops in it that separate `cl P_b`
from the complement of `P_a`. -/
def coarseLoops (a b : ℕ) : Set (Measure ℂ) :=
  loopFamily (D.piece a \ closure (D.piece b)) (closure (D.piece b)) (D.piece a)

/-- The loops of a one-step coarse annulus are the loops of the annulus. -/
theorem coarseLoops_succ (j : ℕ) : coarseLoops D j (j + 1) = D.loops j := rfl

/-- The nest of the pieces `P_{n 0} ⊇ P_{n 1} ⊇ …` along a monotone sequence of indices. -/
def subnest (n : ℕ → ℕ) (hn : Monotone n) : ConnectedNest S c where
  piece k := D.piece (n k)
  open_piece _ := D.open_piece _
  contains _ := D.contains _
  connected _ := D.connected _
  compact_closure _ := D.compact_closure _
  nested k := D.antitone_piece (hn (Nat.le_succ k))

/-- The annuli of a subnest are the coarse annuli of the nest. -/
theorem subnest_loops (n : ℕ → ℕ) (hn : Monotone n) (k : ℕ) :
    (subnest D n hn).loops k = coarseLoops D (n k) (n (k + 1)) := rfl

/-- A strictly increasing sequence of indices does not change the kernel. -/
theorem kernel_subnest (n : ℕ → ℕ) (hn : StrictMono n) :
    (subnest D n hn.monotone).kernel = D.kernel := by
  refine subset_antisymm (fun z hz => mem_iInter.2 fun m => ?_) (fun z hz => mem_iInter.2 fun k => ?_)
  · have hz' : z ∈ closure (D.piece (n m)) := mem_iInter.1 hz m
    exact closure_mono (D.antitone_piece (hn.id_le m)) hz'
  · exact mem_iInter.1 hz (n k)

end Subnest

/-! ### Divergence along coarse annuli -/

section Core

variable {S : Set ℂ} {c : ℂ}

private lemma not_summable_const {a : ℝ} (ha : 0 < a) : ¬ Summable (fun _ : ℕ => a) := fun h =>
  absurd (tendsto_nhds_unique h.tendsto_atTop_zero (tendsto_const_nhds (x := a))) ha.ne

/-- **A divergent series of lower bounds for coarse annuli.** If the coarse annuli of a nest along a
strictly increasing sequence `n` have extremal widths at least `a k`, where `∑ a k = ∞`, the subnest
has divergent moduli. -/
theorem divergentModuli_subnest_of_lower (D : ConnectedNest S c) {n : ℕ → ℕ} (hn : StrictMono n)
    {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k) (ha : ¬ Summable a)
    (hlow : ∀ k, ENNReal.ofReal (a k) ≤ extWidth volume (coarseLoops D (n k) (n (k + 1)))) :
    (subnest D n hn.monotone).DivergentModuli := by
  intro C hC
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg ha0).1 ha
  obtain ⟨m, hm⟩ := (hdiv.eventually_gt_atTop C.toReal).exists
  refine ⟨m, ?_⟩
  have hsum : ENNReal.ofReal (∑ k ∈ Finset.range m, a k) ≤
      ∑ k ∈ Finset.range m, extWidth volume ((subnest D n hn.monotone).loops k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => ha0 k]
    exact Finset.sum_le_sum fun k _ => hlow k
  exact lt_of_lt_of_le ((ENNReal.lt_ofReal_iff_toReal_lt hC).2 hm) hsum

/-- Divergence along coarse annuli gives open local connectivity at the centre of the nest (the
nest itself, not only the subnest, has kernel `{c}`). -/
theorem openLCAt_of_divergent_coarse (D : ConnectedNest S c) (hc : c ∈ S) {n : ℕ → ℕ}
    (hn : StrictMono n) (h : (subnest D n hn.monotone).DivergentModuli) : OpenLCAt S c := by
  have hshr : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m, N ≤ m → closure (D.piece m) ⊆ ball c ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := h.shrinking hε
    exact ⟨n N, fun m hm => (closure_mono (D.antitone_piece hm)).trans (hN N le_rfl)⟩
  exact openLCAt_of_nest D hc (kernel_eq_singleton_of_shrinking hshr)

end Core

/-! ### The weakened comparisons and Lemma T -/

section Comparison

open MLC.Quadratic

variable (G : Geometry)

/-- A bound `B` on the width of every level bounds the modulus of every level below by `1/B`. -/
theorem ofReal_inv_le_modulus {c : ℂ} {B : ℝ} (hB : 0 < B) (hbound : G.HasBound c B)
    {L : LevelTower} (hL : G.tower c = some L.toWidthTower) (k : ℕ) :
    ENNReal.ofReal B⁻¹ ≤ L.modulus k := by
  obtain ⟨-, T, hT, hle⟩ := hbound
  have hTL : T = L.toWidthTower := Option.some.inj (hT.symm.trans hL)
  subst hTL
  rw [L.modulus_eq k]
  calc ENNReal.ofReal B⁻¹ = (ENNReal.ofReal B)⁻¹ := ENNReal.ofReal_inv_of_pos hB
    _ ≤ (ENNReal.ofReal (L.width k))⁻¹ := ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (hle k))

/-- **The comparison along a subsequence of levels and coarse annuli.** For a parameter of `M` with a
degeneration bound there are a level tower, a connected nest, a constant `Kd` and a strictly
increasing sequence `n` such that the modulus of the level `n k` is at most `Kd` times the modulus
of the coarse annulus `P_{n k} ∖ cl P_{n (k+1)}`. -/
def ComparisonSub : Prop :=
  ∀ c ∈ MandelbrotSet, ∀ (B : ℝ) (_ : 0 < B), G.HasBound c B →
    ∃ (L : LevelTower) (D : ConnectedNest MandelbrotSet c) (Kd : ℝ) (n : ℕ → ℕ),
      0 < Kd ∧ StrictMono n ∧ G.tower c = some L.toWidthTower ∧
      ∀ k, L.modulus (n k) ≤ ENNReal.ofReal Kd * extWidth volume (coarseLoops D (n k) (n (k + 1)))

/-- **The comparison with level-dependent constants.** The moduli of the parameter annuli are at
least `1 / (B Kd k)`, and `∑ 1 / Kd k = ∞`. -/
def ComparisonNonuniform : Prop :=
  ∀ c ∈ MandelbrotSet, ∀ (B : ℝ) (_ : 0 < B), G.HasBound c B →
    ∃ (L : LevelTower) (D : ConnectedNest MandelbrotSet c) (Kd : ℕ → ℝ),
      (∀ k, 0 < Kd k) ∧ ¬ Summable (fun k => (Kd k)⁻¹) ∧ G.tower c = some L.toWidthTower ∧
      ∀ k, L.modulus k ≤ ENNReal.ofReal (Kd k) * extWidth volume (D.loops k)

/-- **The comparison for the truncated dynamical modulus.** The dynamical modulus is cut off at a
constant `M0`: the parameter annulus is only required to have modulus at least `min (mod) M0 / Kd`. -/
def ComparisonTruncated : Prop :=
  ∀ c ∈ MandelbrotSet, ∀ (B : ℝ) (_ : 0 < B), G.HasBound c B →
    ∃ (L : LevelTower) (D : ConnectedNest MandelbrotSet c) (Kd M0 : ℝ),
      0 < Kd ∧ 0 < M0 ∧ G.tower c = some L.toWidthTower ∧
      ∀ k, min (L.modulus k) (ENNReal.ofReal M0) ≤ ENNReal.ofReal Kd * extWidth volume (D.loops k)

/-- **The three weakenings at once**: along a subsequence of levels and coarse annuli, with
level-dependent constants of divergent reciprocal sum, and with the dynamical modulus truncated. -/
def ComparisonGeneral : Prop :=
  ∀ c ∈ MandelbrotSet, ∀ (B : ℝ) (_ : 0 < B), G.HasBound c B →
    ∃ (L : LevelTower) (D : ConnectedNest MandelbrotSet c) (Kd : ℕ → ℝ) (M0 : ℝ) (n : ℕ → ℕ),
      0 < M0 ∧ StrictMono n ∧ (∀ k, 0 < Kd k) ∧ ¬ Summable (fun k => (Kd k)⁻¹) ∧
      G.tower c = some L.toWidthTower ∧
      ∀ k, min (L.modulus (n k)) (ENNReal.ofReal M0) ≤
        ENNReal.ofReal (Kd k) * extWidth volume (coarseLoops D (n k) (n (k + 1)))

/-- **Lemma T from the general weakened comparison.** The width bound gives `modulus ≥ 1/B` at every
level, hence the coarse annulus `k` has extremal width at least `min (1/B) M0 / Kd k`; these have an
infinite sum, so the subnest has divergent moduli and the pieces shrink
(`ConnectedNest.nonempty_parameterRealization`). -/
theorem transfer_of_comparisonGeneral (h : ComparisonGeneral G) : G.Transfer := by
  intro c hc B hB hbound
  obtain ⟨L, D, Kd, M0, n, hM0, hn, hKd, hsum, hL, hcmp⟩ := h c hc B hB hbound
  have hlow : ∀ k, ENNReal.ofReal (min B⁻¹ M0 / Kd k) ≤
      extWidth volume (coarseLoops D (n k) (n (k + 1))) := fun k => by
    have h1 : ENNReal.ofReal (min B⁻¹ M0) ≤ min (L.modulus (n k)) (ENNReal.ofReal M0) :=
      le_min ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (ofReal_inv_le_modulus G hB hbound hL _))
        (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    rw [ENNReal.ofReal_div_of_pos (hKd k)]
    exact ENNReal.div_le_of_le_mul' (h1.trans (hcmp k))
  have hmin : 0 < min B⁻¹ M0 := lt_min (inv_pos.2 hB) hM0
  have hdiv : ¬ Summable (fun k => min B⁻¹ M0 / Kd k) := by
    intro hs
    refine hsum ?_
    have := hs.mul_left (min B⁻¹ M0)⁻¹
    refine this.congr fun k => ?_
    field_simp
  exact (subnest D n hn.monotone).nonempty_parameterRealization
    (divergentModuli_subnest_of_lower D hn (fun k => div_nonneg hmin.le (hKd k).le) hdiv hlow) _

/-- The subsequence form is a case of the general one (constant `Kd`, `M0 = 1`). -/
theorem ComparisonSub.toGeneral (h : ComparisonSub G) : ComparisonGeneral G := by
  intro c hc B hB hbound
  obtain ⟨L, D, Kd, n, hKd, hn, hL, hcmp⟩ := h c hc B hB hbound
  exact ⟨L, D, fun _ => Kd, 1, n, one_pos, hn, fun _ => hKd, not_summable_const (inv_pos.2 hKd),
    hL, fun k => (min_le_left _ _).trans (hcmp k)⟩

/-- The nonuniform form is a case of the general one (`n = id`, `M0 = 1`). -/
theorem ComparisonNonuniform.toGeneral (h : ComparisonNonuniform G) : ComparisonGeneral G := by
  intro c hc B hB hbound
  obtain ⟨L, D, Kd, hKd, hsum, hL, hcmp⟩ := h c hc B hB hbound
  exact ⟨L, D, Kd, 1, id, one_pos, strictMono_id, hKd, hsum, hL,
    fun k => (min_le_left _ _).trans (hcmp k)⟩

/-- The truncated form is a case of the general one (`n = id`, constant `Kd`). -/
theorem ComparisonTruncated.toGeneral (h : ComparisonTruncated G) : ComparisonGeneral G := by
  intro c hc B hB hbound
  obtain ⟨L, D, Kd, M0, hKd, hM0, hL, hcmp⟩ := h c hc B hB hbound
  exact ⟨L, D, fun _ => Kd, M0, id, hM0, strictMono_id, fun _ => hKd,
    not_summable_const (inv_pos.2 hKd), hL, hcmp⟩

/-- **Lemma T from the subsequence comparison.** -/
theorem transfer_of_comparisonSub (h : ComparisonSub G) : G.Transfer :=
  transfer_of_comparisonGeneral G h.toGeneral

/-- **Lemma T from the comparison with level-dependent constants.** -/
theorem transfer_of_comparisonNonuniform (h : ComparisonNonuniform G) : G.Transfer :=
  transfer_of_comparisonGeneral G h.toGeneral

/-- **Lemma T from the comparison for the truncated dynamical modulus.** -/
theorem transfer_of_comparisonTruncated (h : ComparisonTruncated G) : G.Transfer :=
  transfer_of_comparisonGeneral G h.toGeneral

/-- The comparison of the repository (`PhaseParameterComparison`) is a case of the nonuniform
one. -/
theorem PhaseParameterComparison.toNonuniform (h : G.PhaseParameterComparison) :
    ComparisonNonuniform G := by
  intro c hc B hB hbound
  obtain ⟨L, D, Kd, hKd, hL, hcmp⟩ := h c hc B hB hbound
  exact ⟨L, D, fun _ => Kd, fun _ => hKd, not_summable_const (inv_pos.2 hKd), hL, hcmp⟩

end Comparison

end

end MLC.Research.WT1
