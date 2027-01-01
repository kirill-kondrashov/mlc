import MlcUnconditional.ArcWidth
import Mlc.Research.Wave.WD1Planar

/-!
# The thin-thick decomposition for a marked line

For stage 4 of `docs/plans/bounded_satellites.md`. Source: J. Kahn and M. Lyubich, *A priori bounds for some infinitely renormalizable quadratics: IV. Elephant Eyes* ([arXiv:2601.21905](https://arxiv.org/abs/2601.21905)), 3.1: the hyperbolic plane whose circle at infinity is divided into `p` intervals. No code of Kurik, no result of Jaswal, no quasiconformal maps.

Let `I_0 < I_1 < ⋯ < I_{n-1}` be disjoint intervals of the line, and let `W_{ij}` be the width of the arcs, in any set `G`, whose closure meets `I_i` and `I_j`.

* `width_local_le`: arcs that come to a disc of radius `r` and go to the distance `g` from there have width at most `π ((r + g) / g)²`.
* `width_joining_le`: if one of two sets is in a disc of radius `r` and their distance is at least `g`, the arcs that join them have width at most `π ((r + g) / g)²`.
* **`width_le_of_interleaved`** (the non-intersection principle, Lemma 3.3 there): for `i < k < j < l` one of `W_{ij}`, `W_{kl}` is at most `8`.
* **`thin_thick`** (Theorem 3.7 there): the pairs with `W_{ij} > 8` do not cross, there are at most `2n - 3` of them, and `∑ W_i ≤ 2 ∑ W_{ij} + 8 n²`, the second sum over these pairs, where `W_i` is the width of the arcs from `I_i` to all other intervals.

Differences from the paper. The proof here is by explicit metrics and subadditivity; the paper uses hyperbolic area. The error is `8 n²` in place of `O(n)`; for a bounded number of intervals this is no loss. The other inequality of the paper, `2 ∑ W_{ij} ≤ ∑ W_i` after a correction of each width by `2`, needs disjoint rectangles and is not proved here.
The version for holes in the plane (after Theorem 3.9 there), which stage 4 needs, is in `ThinThick.lean`, by another proof.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

open MLC.Research MLC.Foundations MLC.Research.WD1

noncomputable section

/-- The connected sets in `G` whose closure meets `I` and `J`. -/
def joining (G I J : Set ℂ) : Set (Set ℂ) := {T | T ⊆ G ∧ (closure T ∩ I).Nonempty ∧ (closure T ∩ J).Nonempty}

lemma joining_comm (G I J : Set ℂ) : joining G I J = joining G J I := by
  ext T; simp only [joining, mem_ofPred_eq]; tauto

lemma joining_mono {G I J J' : Set ℂ} (h : J ⊆ J') : joining G I J ⊆ joining G I J' :=
  fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.mono (inter_subset_inter_right _ h)⟩

/-- A connected set that comes near `y` and goes to the distance `g` has length at least `g` in the disc of radius `g`. -/
lemma le_length_ball {T : Set ℂ} (hT : IsArc T) {x y : ℂ} {g : ℝ} (hx : x ∈ closure T) (hy : y ∈ closure T) (hg : g ≤ dist x y) : ENNReal.ofReal g ≤ μH[1] (T ∩ closedBall y g) := by
  rcases le_or_gt g 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos h0]; exact zero_le
  set φ : ℂ → ℝ := fun z => min (dist z y) g with hφ
  have hφc : Continuous φ := by fun_prop
  have hφl : LipschitzWith 1 φ := (LipschitzWith.dist_left y).min_const g
  -- the values on `T` fill `(0, g)`
  have hsub : Ioo 0 g ⊆ φ '' (T ∩ closedBall y g) := by
    intro s hs
    have h1 : IsPreconnected (φ '' T) := hT.connected.image φ hφc.continuousOn
    have h2 : φ y ∈ closure (φ '' T) := image_closure_subset_closure_image hφc (mem_image_of_mem φ hy)
    have h3 : φ x ∈ closure (φ '' T) := image_closure_subset_closure_image hφc (mem_image_of_mem φ hx)
    have e2 : φ y = 0 := by simp [hφ, h0.le]
    have e3 : φ x = g := by simp only [hφ]; exact min_eq_right hg
    rw [e2] at h2
    rw [e3] at h3
    obtain ⟨u, hu, hu'⟩ := Metric.mem_closure_iff.1 h2 s hs.1
    obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.1 h3 (g - s) (sub_pos.2 hs.2)
    rw [Real.dist_eq, zero_sub, abs_neg] at hu'
    rw [Real.dist_eq] at hw'
    have hsw : s ∈ φ '' T := h1.ordConnected.out hu hw ⟨((le_abs_self u).trans_lt hu').le, by linarith [(abs_lt.1 hw').2]⟩
    obtain ⟨z, hz, hzs⟩ := hsw
    refine ⟨z, ⟨hz, ?_⟩, hzs⟩
    rw [mem_closedBall]
    by_contra h4
    have h5 : φ z = g := min_eq_right (not_le.1 h4).le
    rw [hzs] at h5
    exact hs.2.ne h5
  calc ENNReal.ofReal g = volume (Ioo 0 g) := by rw [Real.volume_Ioo, sub_zero]
    _ = μH[1] (Ioo 0 g) := by rw [hausdorffMeasure_real]
    _ ≤ μH[1] (φ '' (T ∩ closedBall y g)) := measure_mono hsub
    _ ≤ _ := by simpa using hφl.hausdorffMeasure_image_le zero_le_one (T ∩ closedBall y g)

/-- **Arcs that come to a disc and go to a definite distance from there.** -/
theorem width_local_le {𝒯 : Set (Set ℂ)} {m : ℂ} {r g : ℝ} (hg : 0 < g) (h : ∀ T ∈ 𝒯, IsArc T → ∃ x ∈ closure T, ∃ y ∈ closure T, y ∈ closedBall m r ∧ g ≤ dist x y) : width 𝒯 ≤ ENNReal.ofReal (π * ((r + g) / g) ^ 2) := by
  rcases lt_or_ge r 0 with hr | hr
  · -- then there are no such arcs
    refine (width_le_rhoArea (ρ := 0) measurable_const fun T hT hTa => ?_).trans ?_
    · obtain ⟨-, -, y, -, hy, -⟩ := h T hT hTa
      rw [closedBall_eq_empty.2 hr] at hy; exact hy.elim
    · simp [rhoArea]
  set ρ : ℂ → ℝ≥0∞ := (closedBall m (r + g)).indicator fun _ => ENNReal.ofReal (1 / g) with hρ
  have hρm : Measurable ρ := measurable_const.indicator measurableSet_closedBall
  refine (width_le_rhoArea hρm fun T hT hTa => ?_).trans ?_
  · obtain ⟨x, hx, y, hy, hyJ, hxy⟩ := h T hT hTa
    have h1 := le_length_ball hTa hx hy hxy
    have hsub : T ∩ closedBall y g ⊆ closedBall m (r + g) := fun z hz => by
      have h2 := mem_closedBall.1 hyJ
      have h3 := mem_closedBall.1 hz.2
      rw [mem_closedBall]; linarith [dist_triangle z y m]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 / g) * ENNReal.ofReal g := by rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hg.ne', ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (1 / g) * μH[1] (T ∩ closedBall y g) := by gcongr
      _ = ∫⁻ _ in T ∩ closedBall y g, ENNReal.ofReal (1 / g) ∂μH[1] := by rw [setLIntegral_const]
      _ ≤ ∫⁻ z in T ∩ closedBall y g, ρ z ∂μH[1] := setLIntegral_mono' (hTa.measurable.inter measurableSet_closedBall) fun z hz => by rw [hρ, indicator_of_mem (hsub hz)]
      _ ≤ _ := lintegral_mono_set inter_subset_left
  · have e : ∀ z, ρ z ^ 2 = (closedBall m (r + g)).indicator (fun _ => ENNReal.ofReal (1 / g) ^ 2) z := fun z => by
      by_cases hz : z ∈ closedBall m (r + g)
      · rw [hρ, indicator_of_mem hz, indicator_of_mem hz]
      · rw [hρ, indicator_of_notMem hz, indicator_of_notMem hz]; simp
    rw [rhoArea]
    simp only [e]
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const, Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    rw [show ((NNReal.pi : NNReal) : ℝ≥0∞) = ENNReal.ofReal π from (ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le).symm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp

/-- **Arcs that join a small set to a set at a distance.** -/
theorem width_joining_le {G I J : Set ℂ} {m : ℂ} {r g : ℝ} (hg : 0 < g) (hJ : J ⊆ closedBall m r) (hd : ∀ x ∈ I, ∀ y ∈ J, g ≤ dist x y) : width (joining G I J) ≤ ENNReal.ofReal (π * ((r + g) / g) ^ 2) :=
  width_local_le hg fun _ ⟨_, ⟨x, hx, hxI⟩, y, hy, hyJ⟩ _ => ⟨x, hx, y, hy, hJ hyJ, hd x hxI y hyJ⟩

/-- The intervals of a marked line. -/
def seg (a b : ℝ) : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc a b

lemma seg_subset (a b : ℝ) : seg a b ⊆ closedBall (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2) := by
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ht.1, ht.2]

lemma le_dist_seg {a b a' b' : ℝ} : ∀ x ∈ seg a b, ∀ y ∈ seg a' b', a' - b ≤ dist x y := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  exact (by linarith [hs.2, ht.1] : a' - b ≤ t - s).trans (le_abs_self _)

/-- Two intervals, one of them not longer than their distance. -/
lemma width_seg_le {G : Set ℂ} {a b a' b' : ℝ} (h1 : a ≤ b) (h2 : a' ≤ b') (hd : b < a') (hs : b - a ≤ a' - b ∨ b' - a' ≤ a' - b) : width (joining G (seg a b) (seg a' b')) ≤ 8 := by
  have hg : 0 < a' - b := sub_pos.2 hd
  have key : ∀ {l : ℝ}, 0 ≤ l → l ≤ a' - b → ENNReal.ofReal (π * ((l / 2 + (a' - b)) / (a' - b)) ^ 2) ≤ 8 := fun {l} h0 hl => by
    rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (l / 2 + (a' - b)) / (a' - b) ≤ 3 / 2 := by rw [div_le_iff₀ hg]; linarith
    have h4 : 0 ≤ (l / 2 + (a' - b)) / (a' - b) := by positivity
    nlinarith [Real.pi_lt_d2, Real.pi_pos, mul_le_mul h3 h3 h4 (by norm_num)]
  rcases hs with hs | hs
  · rw [joining_comm]
    exact (width_joining_le hg (seg_subset a b) fun x hx y hy => by rw [dist_comm]; exact le_dist_seg y hy x hx).trans (key (by linarith) hs)
  · exact (width_joining_le hg (seg_subset a' b') le_dist_seg).trans (key (by linarith) hs)

/-- **The non-intersection principle.** For intervals `I < K < J < L` of the line, the arcs from `I` to `J` or those from `K` to `L` have width at most `8`. -/
theorem width_le_of_interleaved {G : Set ℂ} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄) (h12 : b₁ < a₂) (h23 : b₂ < a₃) (h34 : b₃ < a₄) :
    width (joining G (seg a₁ b₁) (seg a₃ b₃)) ≤ 8 ∨ width (joining G (seg a₂ b₂) (seg a₄ b₄)) ≤ 8 := by
  rcases le_total (b₃ - a₃) (b₂ - a₂) with h | h
  · exact .inl (width_seg_le h1 h3 (by linarith) (.inr (by linarith)))
  · exact .inr (width_seg_le h2 h4 (by linarith) (.inl (by linarith)))

/-- Subadditivity for finitely many families. -/
lemma width_biUnion_le {ι : Type*} (s : Finset ι) (𝒮 : ι → Set (Set ℂ)) : width (⋃ i ∈ s, 𝒮 i) ≤ ∑ i ∈ s, width (𝒮 i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty]
    have h0 : ∀ T ∈ (∅ : Set (Set ℂ)), IsArc T → 1 ≤ ∫⁻ z in T, (0 : ℂ → ℝ≥0∞) z ∂μH[1] := fun T hT => (notMem_empty T hT).elim
    exact (width_le_rhoArea measurable_const h0).trans (by simp [rhoArea])
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (width_union_le _ _).trans (by gcongr)

/-- **The thin-thick decomposition for a marked line.** -/
theorem thin_thick {n : ℕ} (hn : 3 ≤ n) (G : Set ℂ) {a b : ℕ → ℝ} (hab : ∀ i, a i ≤ b i) (hlt : ∀ i, b i < a (i + 1)) :
    ∃ S : Finset (ℕ × ℕ), (∀ c ∈ S, c.1 < c.2 ∧ c.2 < n ∧ 8 < width (joining G (seg (a c.1) (b c.1)) (seg (a c.2) (b c.2)))) ∧ NonCrossing S ∧ S.card ≤ 2 * n - 3 ∧
      ∑ i ∈ Finset.range n, width (joining G (seg (a i) (b i)) (⋃ j ∈ (Finset.range n).erase i, seg (a j) (b j))) ≤
        2 * ∑ c ∈ S, width (joining G (seg (a c.1) (b c.1)) (seg (a c.2) (b c.2))) + 8 * n ^ 2 := by
  classical
  set W : ℕ → ℕ → ℝ≥0∞ := fun i j => width (joining G (seg (a i) (b i)) (seg (a j) (b j))) with hW
  have hWs : ∀ i j, W i j = W j i := fun i j => by simp only [hW, joining_comm G (seg (a i) (b i))]
  have hord : ∀ i j, i < j → b i < a j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact hlt i
    | succ j _ ih => linarith [hab j, hlt j]
  set P : Finset (ℕ × ℕ) := (Finset.range n ×ˢ Finset.range n).filter fun c => c.1 < c.2 with hP
  set S : Finset (ℕ × ℕ) := P.filter fun c => 8 < W c.1 c.2 with hS
  have hSmem : ∀ c ∈ S, c.1 < c.2 ∧ c.2 < n ∧ 8 < W c.1 c.2 := fun c hc => by
    simp only [hS, hP, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc
    exact ⟨hc.1.2, hc.1.1.2, hc.2⟩
  have hnc : NonCrossing S := by
    have key : ∀ c ∈ S, ∀ d ∈ S, ¬ (c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) := fun c hc d hd ⟨h1, h2, h3⟩ => by
      rcases width_le_of_interleaved (G := G) (hab c.1) (hab d.1) (hab c.2) (hab d.2) (hord _ _ h1) (hord _ _ h2) (hord _ _ h3) with h | h
      · exact absurd (hSmem c hc).2.2 (not_lt.2 h)
      · exact absurd (hSmem d hd).2.2 (not_lt.2 h)
    exact fun c hc d hd h => h.elim (key c hc d hd) (key d hd c hc)
  refine ⟨S, hSmem, hnc, card_noncrossing_le hn (fun c hc => ⟨(hSmem c hc).1, (hSmem c hc).2.1⟩) hnc, ?_⟩
  -- every family is a finite union
  have h1 : ∀ i ∈ Finset.range n, width (joining G (seg (a i) (b i)) (⋃ j ∈ (Finset.range n).erase i, seg (a j) (b j))) ≤ ∑ j ∈ (Finset.range n).erase i, W i j := fun i _ => by
    refine (width_mono fun T hT => ?_).trans (width_biUnion_le _ fun j => joining G (seg (a i) (b i)) (seg (a j) (b j)))
    obtain ⟨h1, h2, x, hx, hx'⟩ := hT
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
    exact mem_iUnion₂.2 ⟨j, hj, h1, h2, x, hx, hxj⟩
  refine (Finset.sum_le_sum h1).trans ?_
  -- the sum over ordered pairs is twice the sum over `i < j`
  have h2 : ∑ i ∈ Finset.range n, ∑ j ∈ (Finset.range n).erase i, W i j = 2 * ∑ c ∈ P, W c.1 c.2 := by
    have e1 : ∀ i ∈ Finset.range n, ∑ j ∈ (Finset.range n).erase i, W i j = ∑ j ∈ (Finset.range n).filter (fun j => i < j), W i j + ∑ j ∈ (Finset.range n).filter (fun j => j < i), W i j := fun i _ => by
      rw [← Finset.sum_union (Finset.disjoint_filter.2 fun j _ h h' => lt_asymm h h')]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨h, hj⟩
        exact (lt_or_gt_of_ne h).elim (fun h => .inr ⟨hj, h⟩) fun h => .inl ⟨hj, h⟩
      · rintro (⟨hj, h⟩ | ⟨hj, h⟩)
        · exact ⟨h.ne', hj⟩
        · exact ⟨h.ne, hj⟩
    have e2 : ∑ c ∈ P, W c.1 c.2 = ∑ i ∈ Finset.range n, ∑ j ∈ (Finset.range n).filter (fun j => i < j), W i j := by
      rw [hP, Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
    have e3 : ∑ i ∈ Finset.range n, ∑ j ∈ (Finset.range n).filter (fun j => j < i), W i j = ∑ c ∈ P, W c.1 c.2 := by
      rw [e2]
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hWs j i]
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, e3, ← e2, two_mul]
  rw [h2, show (8 : ℝ≥0∞) * n ^ 2 = 2 * (4 * n ^ 2) by ring, ← mul_add]
  gcongr
  -- the narrow pairs
  rw [← Finset.sum_filter_add_sum_filter_not P (fun c => 8 < W c.1 c.2)]
  gcongr
  have h3 : (P.filter fun c => ¬ 8 < W c.1 c.2).card * 2 ≤ n ^ 2 := by
    refine (Nat.mul_le_mul_right 2 (Finset.card_filter_le _ _)).trans ?_
    have e : P.card * 2 = (P.card + (P.image Prod.swap).card) := by
      rw [Finset.card_image_of_injective _ Prod.swap_injective, mul_two]
    have hdis : Disjoint P (P.image Prod.swap) := Finset.disjoint_left.2 fun c hc hc' => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc'
      exact lt_asymm (Finset.mem_filter.1 hc).2 (Finset.mem_filter.1 hd).2
    rw [e, ← Finset.card_union_of_disjoint hdis]
    refine (Finset.card_le_card (t := Finset.range n ×ˢ Finset.range n) (Finset.union_subset (Finset.filter_subset _ _) fun c hc => ?_)).trans (by rw [Finset.card_product, Finset.card_range, sq])
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    have := Finset.mem_product.1 (Finset.mem_filter.1 hd).1
    exact Finset.mem_product.2 ⟨this.2, this.1⟩
  calc ∑ c ∈ P.filter (fun c => ¬ 8 < W c.1 c.2), W c.1 c.2 ≤ ∑ _c ∈ P.filter (fun c => ¬ 8 < W c.1 c.2), (8 : ℝ≥0∞) := Finset.sum_le_sum fun c hc => not_lt.1 (Finset.mem_filter.1 hc).2
    _ = 4 * (((P.filter fun c => ¬ 8 < W c.1 c.2).card * 2 : ℕ) : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
    _ ≤ 4 * ((n ^ 2 : ℕ) : ℝ≥0∞) := by gcongr
    _ = _ := by push_cast; ring

end

end MLC.Waves
