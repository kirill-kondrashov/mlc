import Mlc.Research.Collar
import Mlc.Foundations.FRiemInverse
import MlcUnconditional.Converse
import MlcUnconditional.Windows

/-!
# Rings of divergent height make a nest shrink

A *ring* around a copy is the image of a round annulus `s < |w| < 1` under a univalent map `ψ` of the disc, such that the copy is in `ψ(|w| ≤ s)`. Its height is `log (1/s)`.

* **`shrinks_of_rings`**: if a nest has nested rings around its copies whose heights have an infinite sum, it shrinks. The radii of the main components do not occur. The proof is
  the Grötzsch inequality of this repository (`ConnectedNest.DivergentModuli.shrinking`).
* `DivergentRings`: every hard nest has such rings. **`locallyConnected_of_divergentRings`**: this implies MLC.

* **`divergentRings_iff`**: the converse is true and easy, since round rings can be drawn around the copies of a nest that shrinks. So `DivergentRings` is equivalent to the
  necklace statement and to MLC. It says the same with rings in place of sizes; it is not a weaker statement, and it is open here without Jaswal's size estimates.

The rings are in the parameter plane. They are not the annuli around the small Julia sets, and how one gives the other is not treated.
-/

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace MLC.Necklace

noncomputable section

/-- **Nested rings around copies of the nest `l`.** The ring `n` is the image of `s n < |w| < 1` under `ψ n`; the copy of the level `level n` and the next ring are inside. -/
structure Rings (l : ℕ → T.P) where
  level : ℕ → ℕ
  ψ : ℕ → ℂ → ℂ
  s : ℕ → ℝ
  s_pos : ∀ n, 0 < s n
  s_lt : ∀ n, s n < 1
  diff : ∀ n, DifferentiableOn ℂ (ψ n) (ball 0 1)
  inj : ∀ n, InjOn (ψ n) (ball 0 1)
  copy : ∀ n, Subtype.val '' T.copy (T.pre l (level n)) ⊆ ψ n '' closedBall 0 (s n)
  nested : ∀ n, ψ (n + 1) '' ball 0 1 ⊆ ψ n '' closedBall 0 (s n)

namespace Rings

variable {l : ℕ → T.P} (Q : Rings l)

/-- The height of the ring `n`. -/
def height (n : ℕ) : ℝ := Real.log (1 / Q.s n)

lemma height_pos (n : ℕ) : 0 < Q.height n := Real.log_pos (by rw [lt_div_iff₀ (Q.s_pos n), one_mul]; exact Q.s_lt n)

lemma sub_ball (n : ℕ) : closedBall (0 : ℂ) (Q.s n) ⊆ ball 0 1 := closedBall_subset_ball (Q.s_lt n)

lemma isCompact_inner (n : ℕ) : IsCompact (Q.ψ n '' closedBall 0 (Q.s n)) := (isCompact_closedBall _ _).image_of_continuousOn ((Q.diff n).continuousOn.mono (Q.sub_ball n))

lemma isOpen_disc (n : ℕ) : IsOpen (Q.ψ n '' ball 0 1) := (MLC.Foundations.Riem.exists_holomorphic_inverse isOpen_ball (Q.diff n) (Q.inj n)).1

lemma closure_subset (n : ℕ) : closure (Q.ψ (n + 1) '' ball 0 1) ⊆ Q.ψ n '' closedBall 0 (Q.s n) := closure_minimal (Q.nested n) (Q.isCompact_inner n).isClosed

/-- The nest of the discs around a common point `c` of the copies. The disc `0` is left out, because it need not be bounded. -/
def nest {c : ℂ} (hc : ∀ n, c ∈ Subtype.val '' T.copy (T.pre l n)) : Research.ConnectedNest univ c where
  piece n := Q.ψ (n + 1) '' ball 0 1
  open_piece n := Q.isOpen_disc _
  contains n := image_mono (Q.sub_ball _) (Q.copy _ (hc _))
  connected n := by
    rw [inter_univ]
    exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image _ (Q.diff _).continuousOn
  compact_closure n := (Q.isCompact_inner n).of_isClosed_subset isClosed_closure (Q.closure_subset n)
  nested n := (Q.nested _).trans (image_mono (Q.sub_ball _))

/-- Every ring has a collar of half its height. -/
lemma collar (n : ℕ) : Research.IsCollar (closure (Q.ψ (n + 1) '' ball 0 1)) (Q.ψ n '' ball 0 1) 1 (Q.s n) √(Q.s n) := by
  classical
  have h0 := Q.s_pos n
  have h1 : Q.s n < √(Q.s n) := Real.lt_sqrt_of_sq_lt (by nlinarith [Q.s_lt n])
  have h2 : √(Q.s n) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using Q.s_lt n
  -- the chart, made measurable
  let φ : ℂ → ℂ := (ball (0 : ℂ) 1).indicator (Q.ψ n)
  have he : EqOn φ (Q.ψ n) (ball 0 1) := fun z hz => indicator_of_mem hz _
  have hd : DifferentiableOn ℂ φ (ball 0 1) := (Q.diff n).congr he
  have hi : InjOn φ (ball 0 1) := (Q.inj n).congr he.symm
  have hR : closedBall (0 : ℂ) √(Q.s n) ⊆ ball 0 1 := closedBall_subset_ball h2
  refine ⟨one_pos, h0, h1, ball 0 1, φ, 0, Research.QcEmbedding.of_holomorphic isOpen_ball hd hi fun z hz => MLC.Foundations.Riem.deriv_ne_zero_of_injOn isOpen_ball hd hi hz, ?_, hR, ?_, ?_⟩
  · have h := ContinuousOn.measurable_piecewise (g := fun _ => (0 : ℂ)) (Q.diff n).continuousOn continuousOn_const measurableSet_ball
    rwa [show φ = (ball (0 : ℂ) 1).piecewise (Q.ψ n) fun _ => 0 from (piecewise_eq_indicator).symm]
  · rw [(he.mono (Q.sub_ball n)).image_eq]; exact Q.closure_subset n
  · rw [(he.mono hR).image_eq]; exact image_mono hR

/-- The modulus of the annulus `j` of the nest is at least half the height of the ring `j + 1`, over `2π`. -/
lemma le_width {c : ℂ} (hc : ∀ n, c ∈ Subtype.val '' T.copy (T.pre l n)) (j : ℕ) :
    ENNReal.ofReal (Q.height (j + 1) / (4 * π)) ≤ Research.extWidth volume ((Q.nest hc).loops j) := by
  refine le_trans (le_of_eq ?_) (Q.collar (j + 1)).ofReal_le_extWidth
  have h0 := Q.s_pos (j + 1)
  congr 1
  rw [height, Real.log_div (Real.sqrt_pos.2 h0).ne' h0.ne', Real.log_sqrt h0.le, Real.log_div one_ne_zero h0.ne', Real.log_one]
  field_simp
  ring

/-- **Rings whose heights have an infinite sum have divergent moduli.** -/
theorem divergentModuli {c : ℂ} (hc : ∀ n, c ∈ Subtype.val '' T.copy (T.pre l n)) (h : ¬ Summable Q.height) : (Q.nest hc).DivergentModuli := by
  intro C hC
  have h1 : ¬ Summable fun j => Q.height (j + 1) / (4 * π) := by
    rw [summable_div_const_iff (by positivity)]
    exact fun h' => h ((summable_nat_add_iff 1).1 h')
  have h2 : ∀ j, 0 ≤ Q.height (j + 1) / (4 * π) := fun j => div_nonneg (Q.height_pos _).le (by positivity)
  obtain ⟨n, hn⟩ := ((not_summable_iff_tendsto_nat_atTop_of_nonneg h2).1 h1 |>.eventually_gt_atTop C.toReal).exists
  refine ⟨n, ?_⟩
  calc C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC).symm
    _ < ENNReal.ofReal (∑ j ∈ Finset.range n, Q.height (j + 1) / (4 * π)) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hn
    _ = ∑ j ∈ Finset.range n, ENNReal.ofReal (Q.height (j + 1) / (4 * π)) := ENNReal.ofReal_sum_of_nonneg fun j _ => h2 j
    _ ≤ _ := Finset.sum_le_sum fun j _ => Q.le_width hc j

end Rings

lemma copy_nonempty (w : List T.P) : (T.copy w).Nonempty := ⟨_, mem_range_self (⟨0, zero_mem_M⟩ : M)⟩

/-- The copies of a nest have a common point. -/
lemma exists_common (l : ℕ → T.P) : ∃ c : ℂ, ∀ n, c ∈ Subtype.val '' T.copy (T.pre l n) := by
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => T.copy (T.pre l n)) (fun n => antitone_copy l n.le_succ)
    (fun n => copy_nonempty _) (isCompact_copy _) fun n => (isCompact_copy _).isClosed
  exact ⟨c, fun n => ⟨c, mem_iInter.1 hc n, rfl⟩⟩

/-- **A nest with rings of divergent height shrinks.** Neither the sizes of the main components nor the depth of the levels occur. -/
theorem shrinks_of_rings {l : ℕ → T.P} (Q : Rings l) (h : ¬ Summable Q.height) : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := exists_common l
  refine shrinks_of_forall fun k => ?_
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
  obtain ⟨N, hN⟩ := (Q.divergentModuli hc h).shrinking (ε := 1 / ((k : ℝ) + 1) / 3) (by positivity)
  refine ⟨Q.level (N + 1), ?_⟩
  have h1 : Subtype.val '' T.copy (T.pre l (Q.level (N + 1))) ⊆ ball c (1 / ((k : ℝ) + 1) / 3) :=
    ((Q.copy _).trans (image_mono (Q.sub_ball _))).trans (subset_closure.trans (hN N le_rfl))
  have h2 : diam (T.copy (T.pre l (Q.level (N + 1)))) ≤ 2 * (1 / ((k : ℝ) + 1) / 3) := by
    rw [← isometry_subtype_coe.diam_image]
    exact (diam_mono h1 isBounded_ball).trans (diam_ball (by positivity))
  linarith

/-- **What is left, in terms of heights**: every hard nest has nested rings whose heights have an infinite sum. Open here. -/
def DivergentRings : Prop := ∀ l : ℕ → T.P, Hard l → ∃ Q : Rings l, ¬ Summable Q.height

/-- **Rings of divergent height around the hard nests imply the necklace statement.** -/
theorem statement_of_divergentRings (h : DivergentRings) : Statement := fun l => by
  by_cases hl : Hard l
  · obtain ⟨Q, hQ⟩ := h l hl
    exact shrinks_of_rings Q hQ
  · exact shrinks_of_not_hard hl

/-- **Rings of divergent height around the hard nests imply MLC.** -/
theorem locallyConnected_of_divergentRings (h : DivergentRings) : LocallyConnectedSpace M := locallyConnected_of_necklace (statement_of_divergentRings h)

/-- **The converse for one nest**: around the copies of a nest that shrinks there are round rings of height `log 2`. -/
theorem exists_rings_of_shrinks {l : ℕ → T.P} (h : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0)) : ∃ Q : Rings l, ¬ Summable Q.height := by
  obtain ⟨c, hc⟩ := exists_common l
  have hr : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  have hex : ∀ n : ℕ, ∃ m, diam (T.copy (T.pre l m)) < (1 / 2) ^ n * (1 / 2) := fun n => (h.eventually (gt_mem_nhds (by have := hr n; positivity))).exists
  choose m hm using hex
  have himg : ∀ n : ℕ, ∀ z ∈ closedBall c ((1 / 2 : ℝ) ^ n * (1 / 2)), z ∈ (fun w : ℂ => c + ((1 / 2 : ℝ) ^ n : ℝ) * w) '' closedBall 0 (1 / 2) := by
    intro n z hz
    have h0 : (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr n).ne'
    refine ⟨(z - c) / ((1 / 2 : ℝ) ^ n : ℝ), ?_, by simp only; rw [mul_div_cancel₀ _ h0]; ring⟩
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hr n).le, div_le_iff₀ (hr n), mul_comm]
    exact mem_closedBall_iff_norm.1 hz
  let Q : Rings l :=
    { level := m
      ψ := fun n w => c + ((1 / 2 : ℝ) ^ n : ℝ) * w
      s := fun _ => 1 / 2
      s_pos := fun _ => by norm_num
      s_lt := fun _ => by norm_num
      diff := fun n => by fun_prop
      inj := fun n x _ y _ hxy => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hr n).ne') (add_left_cancel hxy)
      copy := by
        rintro n _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyc⟩ := hc (m n)
        refine himg n _ (mem_closedBall.2 ?_)
        rw [← hyc, ← Subtype.dist_eq]
        exact (dist_le_diam_of_mem (isCompact_copy _).isBounded hx hy).trans (hm n).le
      nested := by
        rintro n _ ⟨w, hw, rfl⟩
        refine himg n _ (mem_closedBall_iff_norm.2 ?_)
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr _).le, ← pow_succ]
        exact mul_le_of_le_one_right (hr _).le (mem_ball_zero_iff.1 hw).le }
  refine ⟨Q, fun hs => ?_⟩
  have h2 : Real.log (1 / (1 / 2 : ℝ)) = 0 := tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero
  norm_num at h2

/-- **Rings of divergent height around the hard nests are equivalent to the necklace statement.** -/
theorem divergentRings_iff : DivergentRings ↔ Statement := ⟨statement_of_divergentRings, fun h l _ => exists_rings_of_shrinks (h l)⟩

end

end MLC.Necklace
