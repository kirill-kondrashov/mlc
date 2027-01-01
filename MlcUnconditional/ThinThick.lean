import MlcUnconditional.DisjointArcs
import MlcUnconditional.PlanarBridges
import MlcUnconditional.ShortestCut

/-!
# The thin-thick decomposition for a plane domain with holes, by pairs of holes

For stage 4 of `docs/plans/bounded_satellites.md`; the statement after Theorem 3.9 of J. Kahn and M. Lyubich, *A priori bounds for some infinitely renormalizable quadratics: IV. Elephant Eyes* ([arXiv:2601.21905](https://arxiv.org/abs/2601.21905)). The proof here is another one: disjoint representatives of wide families (`exists_disjoint`) and a linear bound for disjoint bridges (`Drawn.card_le`). No code of Kurik, no result of Jaswal, no hyperbolic geometry.

Let `K_i` be `n` disjoint compact connected sets, `G` any set off them, and `W_{ij}` the width of the paths from `K_i` to `K_j` through `G`. A pair is *wide* if `W_{ij} > 81 π n²`.

* **`card_wide_le`**: at most `10 n` ordered pairs are wide.
* **`width_hole_le`**: `W_i ≤ ∑ W_{ij} + 81 π n³`, the sum over the wide pairs, where `W_i` is the width of the paths from `K_i` to all other holes. The factor is `1`.
* **`exists_wide_pair`**: if all `W_i ≥ w`, then `w ≤ 10 W_{ij} + 81 π n³` for some pair. The factor `10` does not depend on `n`; this is what the pull-off argument needs.

Differences from the paper. The arcs are sorted by their two holes, not by their homotopy class, and the arcs from a hole to itself are not counted here; for these see `LocalWidth.lean`. `exists_disjoint` holds for any finite number of families, so also for a finer sorting.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

open MLC.Plane

noncomputable section

variable {n : ℕ} {K : Fin n → Set ℂ} {G : Set ℂ}

/-- The width that is lost for each pair. -/
def narrow (n : ℕ) : ℝ≥0∞ := (n ^ 2 : ℕ) * ENNReal.ofReal (81 * π)

/-- The wide ordered pairs of holes. -/
def widePairs (G : Set ℂ) (K : Fin n → Set ℂ) : Finset (Fin n × Fin n) := by
  classical exact Finset.univ.filter fun p => p.1 ≠ p.2 ∧ narrow n < width (Bridges G (K p.1) (K p.2))

lemma mem_widePairs {p : Fin n × Fin n} : p ∈ widePairs G K ↔ p.1 ≠ p.2 ∧ narrow n < width (Bridges G (K p.1) (K p.2)) := by
  simp [widePairs]

/-- A path between two holes is a bridge. -/
lemma isBridge_of_mem {A B T : Set ℂ} (hAB : Disjoint A B) (hA : Disjoint G A) (hB : Disjoint G B) (h : T ∈ Bridges G A B) : IsBridge A B T := by
  obtain ⟨h1, h2⟩ := Bridges.exists_half h hAB hB
  obtain ⟨h3, h4⟩ := Bridges.exists_half (Bridges.symm h) hAB.symm hA
  refine ⟨Bridges.isCompact h, ?_, h1, h2, h3, h4⟩
  obtain ⟨γ, hγ, rfl, -⟩ := h
  exact isPreconnected_Icc.image _ hγ

/-- Disjoint compact sets are at a positive distance. -/
lemma exists_pos_dist {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) : ∃ ε > 0, ∀ x ∈ A, ∀ y ∈ B, ε ≤ dist x y := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨1, one_pos, by simp⟩
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨a, ha, b, hb, h⟩ := exists_shortest hA hAne hB.isClosed hBne
  exact ⟨dist a b, dist_pos.2 fun e => disjoint_left.1 hAB ha (e ▸ hb), h⟩

/-- **The number of wide pairs is linear in the number of holes.** -/
theorem card_wide_le (hK : ∀ i, IsCompact (K i)) (hc : ∀ i, IsPreconnected (K i)) (hne : ∀ i, (K i).Nonempty) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hG : ∀ i, Disjoint G (K i)) : (widePairs G K).card ≤ 10 * n := by
  classical
  -- one order for each pair
  set s := (widePairs G K).filter fun p => p.1 < p.2 with hs
  have hsw : ∀ p ∈ s, p.1 ≠ p.2 ∧ narrow n < width (Bridges G (K p.1) (K p.2)) := fun p hp => mem_widePairs.1 (Finset.mem_filter.1 hp).1
  obtain ⟨ε, hε, hεd⟩ : ∃ ε > 0, ∀ p ∈ s, ∀ x ∈ K p.1, ∀ y ∈ K p.2, ε ≤ dist x y := by
    have h1 : ∀ p : Fin n × Fin n, ∃ ε > 0, p ∈ s → ∀ x ∈ K p.1, ∀ y ∈ K p.2, ε ≤ dist x y := fun p => by
      by_cases hp : p ∈ s
      · obtain ⟨ε, h2, h3⟩ := exists_pos_dist (hK p.1) (hK p.2) (hd _ _ (hsw p hp).1)
        exact ⟨ε, h2, fun _ => h3⟩
      · exact ⟨1, one_pos, fun h => absurd h hp⟩
    choose e he hed using h1
    rcases s.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun p hp => by rw [h] at hp; exact absurd hp (Finset.notMem_empty _)⟩
    · exact ⟨s.inf' h e, (Finset.lt_inf'_iff _).2 fun p _ => he p, fun p hp x hx y hy => (Finset.inf'_le e hp).trans (hed p hp x hx y hy)⟩
  have hcard : s.card ≤ n ^ 2 := by
    refine (Finset.card_le_univ s).trans (le_of_eq ?_)
    simp [sq]
  obtain ⟨T, t1, t2⟩ := exists_disjoint hε s (fun p => Bridges G (K p.1) (K p.2)) (fun p hp T hT => by
    obtain ⟨⟨x, hx, hxA⟩, ⟨y, hy, hyB⟩, -⟩ := Bridges.ends hT
    exact ⟨Bridges.isCompact hT, (hεd p hp x hxA y hyB).trans (dist_le_diam_of_mem (Bridges.isCompact hT).isBounded hx hy)⟩) fun p hp => by
      refine lt_of_le_of_lt ?_ (hsw p hp).2
      rw [narrow]
      gcongr
  -- the same bridge for both orders
  set T' : Fin n × Fin n → Set ℂ := fun p => if p.1 < p.2 then T p else T p.swap with hT'
  have hsymm : ∀ p, p ∈ widePairs G K → p.swap ∈ widePairs G K := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_widePairs.1 hp
    exact mem_widePairs.2 ⟨h1.symm, by rw [Prod.fst_swap, Prod.snd_swap, bridges_comm]; exact h2⟩
  have hrep : ∀ p ∈ widePairs G K, ∃ q ∈ s, T' p = T q ∧ (q = p ∨ q = p.swap) := fun p hp => by
    by_cases h : p.1 < p.2
    · exact ⟨p, Finset.mem_filter.2 ⟨hp, h⟩, by simp [hT', h], .inl rfl⟩
    · refine ⟨p.swap, Finset.mem_filter.2 ⟨hsymm p hp, ?_⟩, by simp [hT', h], .inr rfl⟩
      exact lt_of_le_of_ne (not_lt.1 h) (mem_widePairs.1 hp).1.symm
  have hmem : ∀ p ∈ widePairs G K, T' p ∈ Bridges G (K p.1) (K p.2) := fun p hp => by
    obtain ⟨q, hq, e, rfl | rfl⟩ := hrep p hp
    · rw [e]; exact (t1 _ hq).1
    · rw [e, bridges_comm]; exact (t1 _ hq).1
  have hD : Drawn (Finset.univ : Finset (Fin n)) (widePairs G K) := by
    refine ⟨K, T', fun x y h => hsymm _ h, fun x h => (mem_widePairs.1 h).1 rfl, fun x _ _ => Finset.mem_univ x, fun x _ => hK x, fun x _ => hc x, fun x _ => hne x, fun x _ y _ h => hd x y h, fun x y h => isBridge_of_mem (hd _ _ (mem_widePairs.1 h).1) (hG x) (hG y) (hmem _ h), fun x y h z _ hzx hzy => ?_, fun p hp q hq h1 h2 => ?_⟩
    · exact (((hd x z hzx.symm).union_left (hd y z hzy.symm)).union_left (hG z)).mono_left (Bridges.ends (hmem _ h)).2.2
    · obtain ⟨p', hp', e, h3⟩ := hrep p hp
      obtain ⟨q', hq', e', h4⟩ := hrep q hq
      rw [e, e']
      refine t2 _ hp' _ hq' fun h5 => ?_
      rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl
      · exact h1 h5
      · exact h2 h5
      · exact h2 (by rw [← h5, Prod.swap_swap])
      · exact h1 (Prod.swap_injective h5)
  have := hD.card_le
  rwa [Finset.card_univ, Fintype.card_fin] at this

/-- The paths from one hole to all others. -/
def fromHole (G : Set ℂ) (K : Fin n → Set ℂ) (i : Fin n) : Set (Set ℂ) := Bridges G (K i) (⋃ j ∈ {j | j ≠ i}, K j)

/-- **The width of a hole is the sum over its wide pairs, up to a constant.** -/
theorem width_hole_le (G : Set ℂ) (K : Fin n → Set ℂ) (i : Fin n) : width (fromHole G K i) ≤ ∑ p ∈ (widePairs G K).filter (fun p => p.1 = i), width (Bridges G (K p.1) (K p.2)) + n * narrow n := by
  classical
  have h1 : fromHole G K i ⊆ ⋃ j ∈ Finset.univ.filter (fun j => j ≠ i), Bridges G (K i) (K j) := by
    rintro T ⟨γ, h1, h2, h3, h4, h5⟩
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 h4
    exact mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, γ, h1, h2, h3, hj', h5⟩
  refine ((width_mono h1).trans (width_biUnion_le _ _)).trans ?_
  have h2 : ∀ j ∈ Finset.univ.filter (fun j => j ≠ i), width (Bridges G (K i) (K j)) ≤ (if (i, j) ∈ widePairs G K then width (Bridges G (K i) (K j)) else 0) + narrow n := fun j hj => by
    by_cases h : (i, j) ∈ widePairs G K
    · rw [ite_eq_left h]; exact le_self_add
    · rw [ite_eq_right h, zero_add]
      by_contra hlt
      exact h (mem_widePairs.2 ⟨(Finset.mem_filter.1 hj).2.symm, not_le.1 hlt⟩)
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_filter]
    refine le_of_eq (Finset.sum_bij (fun j _ => (i, j)) (fun j hj => ?_) (fun j _ j' _ e => (Prod.mk.inj e).2) (fun p hp => ?_) fun j _ => rfl)
    · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).2, rfl⟩
    · obtain ⟨h3, rfl⟩ := Finset.mem_filter.1 hp
      exact ⟨p.2, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_widePairs.1 h3).1.symm⟩, h3⟩, rfl⟩
  · gcongr
    exact (Finset.card_le_univ _).trans (by simp)

/-- **A wide pair**: if every hole has width at least `w`, then some pair has a definite part of it, and the part does not depend on the number of holes. -/
theorem exists_wide_pair (hn : 0 < n) (hK : ∀ i, IsCompact (K i)) (hc : ∀ i, IsPreconnected (K i)) (hne : ∀ i, (K i).Nonempty) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hG : ∀ i, Disjoint G (K i)) {w : ℝ≥0∞} (hw : ∀ i, w ≤ width (fromHole G K i)) :
    w ≤ n * narrow n ∨ ∃ i j, i ≠ j ∧ w ≤ 10 * width (Bridges G (K i) (K j)) + n * narrow n := by
  classical
  by_cases hE : (widePairs G K).Nonempty
  swap
  · left
    refine (hw ⟨0, hn⟩).trans ((width_hole_le G K _).trans (le_of_eq ?_))
    rw [Finset.not_nonempty_iff_eq_empty.1 hE]; simp
  right
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ (fun p : Fin n × Fin n => width (Bridges G (K p.1) (K p.2))) hE
  refine ⟨p.1, p.2, (mem_widePairs.1 hp).1, ?_⟩
  have h1 : (n : ℝ≥0∞) * w ≤ n * (10 * width (Bridges G (K p.1) (K p.2)) + n * narrow n) := by
    calc (n : ℝ≥0∞) * w = ∑ _i : Fin n, w := by simp
      _ ≤ ∑ i : Fin n, (∑ q ∈ (widePairs G K).filter (fun q => q.1 = i), width (Bridges G (K q.1) (K q.2)) + n * narrow n) := Finset.sum_le_sum fun i _ => (hw i).trans (width_hole_le G K i)
      _ = ∑ q ∈ widePairs G K, width (Bridges G (K q.1) (K q.2)) + n * (n * narrow n) := by
        rw [Finset.sum_add_distrib, Finset.sum_fiberwise]; simp
      _ ≤ (widePairs G K).card • width (Bridges G (K p.1) (K p.2)) + n * (n * narrow n) := by
        gcongr; exact Finset.sum_le_card_nsmul _ _ _ hmax
      _ ≤ ((10 * n : ℕ) : ℝ≥0∞) * width (Bridges G (K p.1) (K p.2)) + n * (n * narrow n) := by
        rw [nsmul_eq_mul]; gcongr; exact card_wide_le hK hc hne hd hG
      _ = _ := by push_cast; ring
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  exact (ENNReal.mul_le_mul_iff_right hn0 (ENNReal.natCast_ne_top n)).1 h1

end

end MLC.Waves
