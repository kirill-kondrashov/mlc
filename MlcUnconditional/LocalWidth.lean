import MlcUnconditional.ThinThick
import MlcUnconditional.PlanarLoops

/-!
# The thin-thick decomposition with the arcs from a hole to itself

For stage 4 of `docs/plans/bounded_satellites.md`, after Theorem 3.9 of J. Kahn and M. Lyubich ([arXiv:2601.21905](https://arxiv.org/abs/2601.21905)), by the proof of `ThinThick.lean`. No code of Kurik, no result of Jaswal, no hyperbolic geometry.

Let `K_i` be `n` disjoint full compact connected holes, `G` a set off them, and `z₀` a point off `G` and off the holes (outside the domain). An arc from `K_i` to itself is sorted by the set `X` of the holes that it separates, together with `K_i`, from `z₀`. It counts if `X` is not empty: `Loops G K z₀ i X`.

* `exists_loop_size`: such arcs have a diameter bounded below.
* **`card_wideLoops_le`**: at most `2 n` of the classes `(i, X)` have width more than `81 π n 2ⁿ`.
* **`width_local_hole_le`**: the width of all these arcs from `K_i`, to other holes and to itself, is at most the sum over the wide classes and a constant that depends on `n` only.
* **`exists_wide_class`**: if this local width is at least `w` for every hole, then one class has width at least `w / 12`, up to a constant that depends on `n` only.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

open MLC.Plane

noncomputable section

variable {n : ℕ} {K : Fin n → Set ℂ} {G : Set ℂ} {z₀ : ℂ}

/-- The arcs from the hole `i` to itself that enclose the holes of `X`. -/
def Loops (G : Set ℂ) (K : Fin n → Set ℂ) (z₀ : ℂ) (i : Fin n) (X : Finset (Fin n)) : Set (Set ℂ) := {T | T ∈ Bridges G (K i) (K i) ∧ enclosed K z₀ i T = X}

/-- Such an arc is a loop in the sense of `PlanarLoops.lean`. -/
lemma isLoop_of_mem (hc : ∀ i, IsPreconnected (K i)) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hG : ∀ i, Disjoint G (K i)) (hz : ∀ i, z₀ ∉ K i) (hzG : z₀ ∉ G) {i : Fin n} {T : Set ℂ} (h : T ∈ Bridges G (K i) (K i)) : IsLoop K z₀ i T := by
  have hT := Bridges.ends h
  have hsub : T ⊆ K i ∪ G := fun z hz => (hT.2.2 hz).imp (fun h => h.elim id id) id
  obtain ⟨x, hx, hxK⟩ := hT.1
  obtain ⟨γ, h1, rfl, h2, h3, h4⟩ := h
  refine ⟨isCompact_Icc.image_of_continuousOn h1, (hc i).union x hxK hx (isPreconnected_Icc.image _ h1), ?_, fun k hk => disjoint_left.2 fun z hz hzk => ?_, fun h => ?_⟩
  · have e : γ '' Icc 0 1 \ K i = γ '' Ioo 0 1 := by
      ext z; constructor
      · rintro ⟨⟨t, ht, rfl⟩, hz⟩
        exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => hz (e ▸ h2), lt_of_le_of_ne ht.2 fun e => hz (e ▸ h3)⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, disjoint_left.1 (hG i) (h4 ⟨t, ht, rfl⟩)⟩
    rw [e]; exact isPreconnected_Ioo.image _ (h1.mono Ioo_subset_Icc_self)
  · exact (hsub hz).elim (fun h => disjoint_left.1 (hd k i hk) hzk h) fun h => disjoint_left.1 (hG k) h hzk
  · exact (hsub h).elim (hz i) hzG

/-- **Arcs that enclose a hole are not small.** -/
theorem exists_loop_size (hK : ∀ i, IsCompact (K i)) (hne : ∀ i, (K i).Nonempty) (hf : ∀ i, IsPreconnected (K i)ᶜ) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hz : ∀ i, z₀ ∉ K i) :
    ∃ ε > 0, ∀ i X, X.Nonempty → ∀ T ∈ Loops G K z₀ i X, ε ≤ diam T := by
  have h1 : ∀ p : Fin n × Fin n, ∃ ε > 0, p.2 ≠ p.1 → ∀ T ∈ Bridges G (K p.1) (K p.1), diam T < ε → ¬ Disjoint (K p.2) (outer (K p.1 ∪ T) z₀) := by
    rintro ⟨i, k⟩
    by_cases hki : k = i
    · exact ⟨1, one_pos, fun h => absurd hki h⟩
    obtain ⟨x, hx⟩ := hne k
    have hxi : x ∉ K i := disjoint_left.1 (hd k i hki) hx
    obtain ⟨L, l1, l2, l3, l4⟩ := TauCeti.exists_isCompact_isPreconnected_between ((isCompact_singleton (x := x)).insert z₀) (hK i).isClosed.isOpen_compl (hf i) (insert_subset (hz i) (singleton_subset_iff.2 hxi))
    have l3' := l3.trans interior_subset
    obtain ⟨ε, hε, h⟩ := exists_pos_dist (hK i) l1 (disjoint_left.2 fun z hz hz' => l4 hz' hz)
    refine ⟨ε, hε, fun _ T hT hlt => not_disjoint_iff.2 ⟨x, hx, ?_⟩⟩
    refine (?_ : L ⊆ outer (K i ∪ T) z₀) (l3' (mem_insert_of_mem _ rfl))
    refine l2.subset_connectedComponentIn (l3' (mem_insert _ _)) fun z hzL hz' => ?_
    rcases hz' with hz' | hz'
    · exact l4 hzL hz'
    · obtain ⟨⟨y, hy, hyK⟩, -⟩ := Bridges.ends hT
      have h2 := h y hyK z hzL
      have h3 := dist_le_diam_of_mem (Bridges.isCompact hT).isBounded hy hz'
      linarith
  choose e he hed using h1
  rcases (Finset.univ : Finset (Fin n × Fin n)).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun i => ?_⟩
    exact absurd (Finset.mem_univ (i, i)) (by rw [h]; exact Finset.notMem_empty _)
  refine ⟨Finset.univ.inf' h e, (Finset.lt_inf'_iff _).2 fun p _ => he p, fun i X hX T hT => ?_⟩
  obtain ⟨hT1, hT2⟩ := hT
  obtain ⟨k, hk⟩ := hX
  rw [← hT2] at hk
  obtain ⟨h2, h3⟩ := mem_enclosed.1 hk
  refine (Finset.inf'_le e (Finset.mem_univ (i, k))).trans ?_
  by_contra hlt
  exact hed (i, k) h2 T hT1 (not_le.1 hlt) h3

/-- The width that is lost for each class of loops. -/
def narrowLoop (n : ℕ) : ℝ≥0∞ := (n * 2 ^ n : ℕ) * ENNReal.ofReal (81 * π)

/-- The wide classes of loops. -/
def wideLoops (G : Set ℂ) (K : Fin n → Set ℂ) (z₀ : ℂ) : Finset (Fin n × Finset (Fin n)) := by
  classical exact Finset.univ.filter fun p => p.2.Nonempty ∧ narrowLoop n < width (Loops G K z₀ p.1 p.2)

lemma mem_wideLoops {p : Fin n × Finset (Fin n)} : p ∈ wideLoops G K z₀ ↔ p.2.Nonempty ∧ narrowLoop n < width (Loops G K z₀ p.1 p.2) := by
  simp [wideLoops]

/-- **The number of wide classes of loops is linear in the number of holes.** -/
theorem card_wideLoops_le (hK : ∀ i, IsCompact (K i)) (hc : ∀ i, IsPreconnected (K i)) (hne : ∀ i, (K i).Nonempty) (hf : ∀ i, IsPreconnected (K i)ᶜ) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hG : ∀ i, Disjoint G (K i)) (hz : ∀ i, z₀ ∉ K i) (hzG : z₀ ∉ G) :
    (wideLoops G K z₀).card ≤ 2 * n := by
  classical
  obtain ⟨ε, hε, hεd⟩ := exists_loop_size (G := G) hK hne hf hd hz
  have hcard : (wideLoops G K z₀).card ≤ n * 2 ^ n := (Finset.card_le_univ _).trans (le_of_eq (by simp))
  obtain ⟨T, t1, t2⟩ := exists_disjoint hε (wideLoops G K z₀) (fun p => Loops G K z₀ p.1 p.2) (fun p hp T hT => ⟨Bridges.isCompact hT.1, hεd _ _ (mem_wideLoops.1 hp).1 T hT⟩) fun p hp => by
    refine lt_of_le_of_lt ?_ (mem_wideLoops.1 hp).2
    rw [narrowLoop]
    gcongr
  exact card_loops_le hK hne hd hz hf (wideLoops G K z₀) T (fun p hp => ⟨isLoop_of_mem hc hd hG hz hzG (t1 p hp).1.1, (t1 p hp).1.2, (mem_wideLoops.1 hp).1⟩) t2

/-- The arcs from a hole to other holes, or to itself around another hole. -/
def localArcs (G : Set ℂ) (K : Fin n → Set ℂ) (z₀ : ℂ) (i : Fin n) : Set (Set ℂ) := fromHole G K i ∪ {T | T ∈ Bridges G (K i) (K i) ∧ (enclosed K z₀ i T).Nonempty}

/-- The error of the decomposition. -/
def thinError (n : ℕ) : ℝ≥0∞ := n * narrow n + (2 ^ n : ℕ) * narrowLoop n

/-- **The local width of a hole is the sum over the wide classes, up to a constant.** -/
theorem width_local_hole_le (G : Set ℂ) (K : Fin n → Set ℂ) (z₀ : ℂ) (i : Fin n) : width (localArcs G K z₀ i) ≤
    ∑ p ∈ (widePairs G K).filter (fun p => p.1 = i), width (Bridges G (K p.1) (K p.2)) + ∑ p ∈ (wideLoops G K z₀).filter (fun p => p.1 = i), width (Loops G K z₀ p.1 p.2) + thinError n := by
  classical
  have h1 : {T | T ∈ Bridges G (K i) (K i) ∧ (enclosed K z₀ i T).Nonempty} ⊆ ⋃ X ∈ Finset.univ.filter (fun X : Finset (Fin n) => X.Nonempty), Loops G K z₀ i X := fun T hT =>
    mem_iUnion₂.2 ⟨enclosed K z₀ i T, Finset.mem_filter.2 ⟨Finset.mem_univ _, hT.2⟩, hT.1, rfl⟩
  have h2 : width {T | T ∈ Bridges G (K i) (K i) ∧ (enclosed K z₀ i T).Nonempty} ≤ ∑ p ∈ (wideLoops G K z₀).filter (fun p => p.1 = i), width (Loops G K z₀ p.1 p.2) + (2 ^ n : ℕ) * narrowLoop n := by
    refine ((width_mono h1).trans (width_biUnion_le _ _)).trans ?_
    have h3 : ∀ X ∈ Finset.univ.filter (fun X : Finset (Fin n) => X.Nonempty), width (Loops G K z₀ i X) ≤ (if (i, X) ∈ wideLoops G K z₀ then width (Loops G K z₀ i X) else 0) + narrowLoop n := fun X hX => by
      by_cases h : (i, X) ∈ wideLoops G K z₀
      · rw [ite_eq_left h]; exact le_self_add
      · rw [ite_eq_right h, zero_add]
        by_contra hlt
        exact h (mem_wideLoops.2 ⟨(Finset.mem_filter.1 hX).2, not_le.1 hlt⟩)
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_filter]
      refine le_of_eq (Finset.sum_bij (fun X _ => (i, X)) (fun X hX => ?_) (fun X _ X' _ e => (Prod.mk.inj e).2) (fun p hp => ?_) fun X _ => rfl)
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hX).2, rfl⟩
      · obtain ⟨h4, rfl⟩ := Finset.mem_filter.1 hp
        exact ⟨p.2, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_wideLoops.1 h4).1⟩, h4⟩, rfl⟩
    · gcongr
      exact (Finset.card_le_univ _).trans (by simp)
  refine (width_union_le _ _).trans ((add_le_add (width_hole_le G K i) h2).trans (le_of_eq ?_))
  rw [thinError]; ring

/-- **A wide class.** If the local width of every hole is at least `w`, then the arcs between two holes, or the arcs from one hole to itself around one set of holes, have width at least `w / 12`, up to a constant that depends on the number of holes only. -/
theorem exists_wide_class (hn : 0 < n) (hK : ∀ i, IsCompact (K i)) (hc : ∀ i, IsPreconnected (K i)) (hne : ∀ i, (K i).Nonempty) (hf : ∀ i, IsPreconnected (K i)ᶜ) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hG : ∀ i, Disjoint G (K i)) (hz : ∀ i, z₀ ∉ K i) (hzG : z₀ ∉ G)
    {w : ℝ≥0∞} (hw : ∀ i, w ≤ width (localArcs G K z₀ i)) :
    w ≤ thinError n ∨ (∃ i j, i ≠ j ∧ w ≤ 12 * width (Bridges G (K i) (K j)) + thinError n) ∨ ∃ i X, X.Nonempty ∧ w ≤ 12 * width (Loops G K z₀ i X) + thinError n := by
  classical
  set f : Fin n × Fin n → ℝ≥0∞ := fun p => width (Bridges G (K p.1) (K p.2)) with hf'
  set g : Fin n × Finset (Fin n) → ℝ≥0∞ := fun p => width (Loops G K z₀ p.1 p.2) with hg'
  set M := max ((widePairs G K).sup f) ((wideLoops G K z₀).sup g) with hM
  -- the sum of all classes
  have h1 : (n : ℝ≥0∞) * w ≤ n * (12 * M + thinError n) := by
    calc (n : ℝ≥0∞) * w = ∑ _i : Fin n, w := by simp
      _ ≤ ∑ i : Fin n, (∑ p ∈ (widePairs G K).filter (fun p => p.1 = i), f p + ∑ p ∈ (wideLoops G K z₀).filter (fun p => p.1 = i), g p + thinError n) := Finset.sum_le_sum fun i _ => (hw i).trans (width_local_hole_le G K z₀ i)
      _ = ∑ p ∈ widePairs G K, f p + ∑ p ∈ wideLoops G K z₀, g p + n * thinError n := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_fiberwise, Finset.sum_fiberwise]; simp
      _ ≤ (widePairs G K).card • M + (wideLoops G K z₀).card • M + n * thinError n := by
        gcongr
        · exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.le_sup (f := f) hp).trans (le_max_left _ _)
        · exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.le_sup (f := g) hp).trans (le_max_right _ _)
      _ ≤ ((10 * n : ℕ) : ℝ≥0∞) * M + ((2 * n : ℕ) : ℝ≥0∞) * M + n * thinError n := by
        rw [nsmul_eq_mul, nsmul_eq_mul]
        gcongr
        · exact card_wide_le hK hc hne hd hG
        · exact card_wideLoops_le hK hc hne hf hd hG hz hzG
      _ = _ := by push_cast; ring
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : w ≤ 12 * M + thinError n := (ENNReal.mul_le_mul_iff_right hn0 (ENNReal.natCast_ne_top n)).1 h1
  rcases le_total ((wideLoops G K z₀).sup g) ((widePairs G K).sup f) with h | h
  · rw [hM, max_eq_left h] at h2
    rcases (widePairs G K).eq_empty_or_nonempty with e | e
    · left; rw [e, Finset.sup_empty] at h2; simpa using h2
    · obtain ⟨p, hp, e'⟩ := Finset.exists_mem_eq_sup _ e f
      rw [e'] at h2
      exact .inr (.inl ⟨p.1, p.2, (mem_widePairs.1 hp).1, h2⟩)
  · rw [hM, max_eq_right h] at h2
    rcases (wideLoops G K z₀).eq_empty_or_nonempty with e | e
    · left; rw [e, Finset.sup_empty] at h2; simpa using h2
    · obtain ⟨p, hp, e'⟩ := Finset.exists_mem_eq_sup _ e g
      rw [e'] at h2
      exact .inr (.inr ⟨p.1, p.2, (mem_wideLoops.1 hp).1, h2⟩)

end

end MLC.Waves
