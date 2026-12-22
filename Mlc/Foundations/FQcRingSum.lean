import Mlc.Foundations.FQcCrossing
import Mlc.Foundations.FFormWidth

/-!
# The Grötzsch sum for nested rings, in the joining-curve form

Let `P₀ ⊇ P₁ ⊇ … ⊇ P_N` be open sets with `closure P_{j+1} ⊆ P_j`. The *ring* of level `j` is
`closure P_j ∖ P_{j+1}` and its *modulus* the extremal length of the simple rectifiable curves
of the ring joining `∂P_{j+1}` to `∂P_j` (as in `FQcAnnulusComparison.lean`: no conformal chart
of the ring is used).

**`extLength_ring_sum_le`**: the moduli of the rings of levels `j < N` add up to at most the
modulus of the total ring `closure P₀ ∖ P_N` (curves joining `∂P_N` to `∂P₀`).

A curve of the total ring crosses the levels in order. Cut it at the last time it meets `∂P_{j+1}`
and the next time it meets `∂P_j`: the cuts lie in the open rings `P_j ∖ closure P_{j+1}` up to
their endpoints, which are `H¹`-null, and they are `H¹`-disjoint. The series law
`extLength_series_finset` then applies to the families of arcs in the *open* rings, whose
extremal length is at least that of the (larger) families of the closed rings.
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology MLC.Research

noncomputable section

/-- **A path that does not meet the frontier of an open set stays in it** once one of its points
is in it: the image of the path is connected, and the open set and the complement of its closure
split the complement of the frontier. -/
lemma path_mem_of_no_frontier {Q : Set ℂ} (hQ : IsOpen Q) {φ : ℝ → ℂ} {a b : ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hfr : ∀ r ∈ Icc a b, φ r ∉ frontier Q) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Icc a b) (hQr : φ r₀ ∈ Q) : ∀ r ∈ Icc a b, φ r ∈ Q := by
  have hconn : IsPreconnected (φ '' Icc a b) := isPreconnected_Icc.image φ hφ
  have hsub : φ '' Icc a b ⊆ Q ∪ (closure Q)ᶜ := by
    rintro _ ⟨r, hr, rfl⟩
    by_cases h : φ r ∈ Q
    · exact Or.inl h
    · refine Or.inr fun hcl => hfr r hr ?_
      rw [frontier, hQ.interior_eq]
      exact ⟨hcl, h⟩
  have hdis : Disjoint Q (closure Q)ᶜ := disjoint_compl_right.mono_left subset_closure
  have := hconn.subset_left_of_subset_union hQ isClosed_closure.isOpen_compl hdis hsub
    ⟨φ r₀, mem_image_of_mem φ hr₀, hQr⟩
  exact fun r hr => this (mem_image_of_mem φ hr)

/-- The curves of the ring that stay in the *open* ring, up to their endpoints: the length
measures of the rectifiable simple curves `η` with `η 0 ∈ E`, `η 1 ∈ F` and `η t ∈ A` for
`0 < t < 1`. -/
def ringArcs (A E F : Set ℂ) : Set (Measure ℂ) :=
  curveMeasure '' {η | IsRectifiable η ∧ η 0 ∈ E ∧ η 1 ∈ F ∧ ∀ t ∈ Ioo (0 : ℝ) 1, η t ∈ A}

/-- A point of the plane is `H¹`-null. -/
lemma hausdorff_one_singleton (z : ℂ) : μH[1] ({z} : Set ℂ) = 0 := by
  have := Measure.nullSingletonClass_hausdorff ℂ (zero_lt_one : (0 : ℝ) < 1)
  exact measure_singleton z

/-- A pair of points of the plane is `H¹`-null. -/
lemma hausdorff_one_pair (z w : ℂ) : μH[1] ({z, w} : Set ℂ) = 0 := by
  have := Measure.nullSingletonClass_hausdorff ℂ (zero_lt_one : (0 : ℝ) < 1)
  exact (Set.toFinite {z, w}).measure_zero _

/-- An arc of the open ring has its length measure supported in the open ring. -/
lemma ringArcs_support {A E F : Set ℂ} (hA : MeasurableSet A) {μ : Measure ℂ}
    (hμ : μ ∈ ringArcs A E F) : μ Aᶜ = 0 := by
  obtain ⟨η, ⟨hη, h0, h1, hmid⟩, rfl⟩ := hμ
  rw [curveMeasure, Measure.restrict_apply hA.compl]
  refine measure_mono_null (t := {η 0, η 1}) ?_ (hausdorff_one_pair _ _)
  rintro _ ⟨hzA, t, ht, rfl⟩
  by_cases h0t : t = 0
  · simp [h0t]
  by_cases h1t : t = 1
  · simp [h1t]
  exact absurd (hmid t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0t), lt_of_le_of_ne ht.2 h1t⟩) hzA

/-! ### The times at which a joining arc crosses the frontiers -/

section Times

variable {P : ℕ → Set ℂ}

lemma nest_anti (hnest : ∀ j, closure (P (j + 1)) ⊆ P j) :
    ∀ j k, j ≤ k → P k ⊆ P j := by
  intro j k hjk
  induction hjk with
  | refl => exact subset_rfl
  | step _ ih => exact subset_closure.trans ((hnest _).trans ih)

lemma nest_closure (hnest : ∀ j, closure (P (j + 1)) ⊆ P j) :
    ∀ j k, j < k → closure (P k) ⊆ P j := by
  intro j k hjk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact (hnest k').trans (nest_anti hnest j k' (by omega))

/-- **The crossing times of a joining arc.** An arc `δ` with `δ 0 ∈ ∂P_N` and `δ 1 ∈ ∂P₀` has
for each `j < N` times `s j < u j` with `δ (s j) ∈ ∂P_{j+1}`, `δ (u j) ∈ ∂P_j`, the arc between
them inside the open ring `P_j ∖ closure P_{j+1}`, and the intervals `[s k, u k]`, `[s j, u j]`
ordered: `u k ≤ s j` for `j < k`. -/
lemma exists_ring_times (hP : ∀ j, IsOpen (P j)) (hnest : ∀ j, closure (P (j + 1)) ⊆ P j)
    {N : ℕ} {δ : ℝ → ℂ} (hδ : ContinuousOn δ (Icc 0 1)) (h0 : δ 0 ∈ frontier (P N))
    (h1 : δ 1 ∈ frontier (P 0)) :
    ∃ s u : ℕ → ℝ, (∀ j < N, 0 ≤ s j ∧ s j < u j ∧ u j ≤ 1 ∧ δ (s j) ∈ frontier (P (j + 1)) ∧
      δ (u j) ∈ frontier (P j) ∧ ∀ r ∈ Ioo (s j) (u j), δ r ∈ P j \ closure (P (j + 1))) ∧
      ∀ j k, j < k → k < N → u k ≤ s j := by
  have hanti := nest_anti hnest
  have hcl := nest_closure hnest
  have hfr : ∀ j, frontier (P j) = closure (P j) \ P j := fun j => by
    rw [frontier, (hP j).interior_eq]
  have hout : ∀ j, δ 1 ∉ P j := fun j hj => by
    have := (hP 0).inter_frontier_eq
    have h1' : δ 1 ∈ P 0 ∩ frontier (P 0) := ⟨hanti 0 j (Nat.zero_le _) hj, h1⟩
    rw [this] at h1'
    exact h1'
  have hmemcl : ∀ j, frontier (P j) ⊆ closure (P j) := fun j => frontier_subset_closure
  have hdisj : ∀ j z, z ∈ frontier (P j) → z ∉ P j := fun j z hz hzP => by
    have := (hP j).inter_frontier_eq
    have h' : z ∈ P j ∩ frontier (P j) := ⟨hzP, hz⟩
    rw [this] at h'
    exact h'
  -- the last time on `∂P_{j+1}`
  have hlast : ∀ j < N, ∃ s, IsGreatest {t | t ∈ Icc (0 : ℝ) 1 ∧ δ t ∈ frontier (P (j + 1))} s := by
    intro j hj
    have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ δ ⁻¹' frontier (P (j + 1))) :=
      hδ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier
    have hcpt : IsCompact (Icc (0 : ℝ) 1 ∩ δ ⁻¹' frontier (P (j + 1))) :=
      isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    refine hcpt.exists_isGreatest ?_
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hno : ∀ r ∈ Icc (0 : ℝ) 1, δ r ∉ frontier (P (j + 1)) := fun r hr hfr' => by
      have : r ∈ Icc (0 : ℝ) 1 ∩ δ ⁻¹' frontier (P (j + 1)) := ⟨hr, hfr'⟩
      rw [hne] at this
      exact this
    have h0cl : δ 0 ∈ closure (P (j + 1)) :=
      closure_mono (hanti (j + 1) N (by omega)) (hmemcl N h0)
    have h0P : δ 0 ∈ P (j + 1) := by
      by_contra hn
      exact hno 0 ⟨le_rfl, zero_le_one⟩ (by rw [hfr]; exact ⟨h0cl, hn⟩)
    exact hout (j + 1) (path_mem_of_no_frontier (hP (j + 1)) hδ hno
      (r₀ := 0) ⟨le_rfl, zero_le_one⟩ h0P 1 ⟨zero_le_one, le_rfl⟩)
  choose! s hs using hlast
  -- after the last time on `∂P_{j+1}` the arc is outside `closure P_{j+1}`
  have hafter : ∀ j < N, ∀ t ∈ Ioc (s j) 1, δ t ∉ closure (P (j + 1)) := by
    intro j hj t ht
    have hQ : IsOpen (closure (P (j + 1)))ᶜ := isClosed_closure.isOpen_compl
    have hsj := hs j hj
    have hfr' : ∀ r ∈ Icc t 1, δ r ∉ frontier (closure (P (j + 1)))ᶜ := fun r hr hfrQ => by
      rw [frontier_compl] at hfrQ
      have hfr2 : δ r ∈ frontier (P (j + 1)) := frontier_closure_subset hfrQ
      have hr0 : (0 : ℝ) ≤ r := le_trans hsj.1.1.1 (le_trans (le_of_lt ht.1) hr.1)
      have := hsj.2 ⟨⟨hr0, hr.2⟩, hfr2⟩
      exact absurd (lt_of_lt_of_le ht.1 hr.1) (not_lt.2 this)
    have h1Q : δ 1 ∈ (closure (P (j + 1)))ᶜ := fun hc => hout 0 (hcl 0 (j + 1) (by omega) hc)
    have ht0 : (0 : ℝ) ≤ t := le_trans hsj.1.1.1 (le_of_lt ht.1)
    exact path_mem_of_no_frontier hQ (hδ.mono (Icc_subset_Icc_left ht0)) hfr'
      (r₀ := 1) ⟨ht.2, le_rfl⟩ h1Q t ⟨le_rfl, ht.2⟩
  -- the first time on `∂P_j` after the last time on `∂P_{j+1}`
  have hfirst : ∀ j < N, ∃ u, IsLeast {t | t ∈ Icc (s j) 1 ∧ δ t ∈ frontier (P j)} u := by
    intro j hj
    have hsj := hs j hj
    have hsub : Icc (s j) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hsj.1.1.1
    have hclosed : IsClosed (Icc (s j) 1 ∩ δ ⁻¹' frontier (P j)) :=
      (hδ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier
    have hcpt : IsCompact (Icc (s j) 1 ∩ δ ⁻¹' frontier (P j)) :=
      isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    refine hcpt.exists_isLeast ?_
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hno : ∀ r ∈ Icc (s j) 1, δ r ∉ frontier (P j) := fun r hr hfr' => by
      have : r ∈ Icc (s j) 1 ∩ δ ⁻¹' frontier (P j) := ⟨hr, hfr'⟩
      rw [hne] at this
      exact this
    have hsjP : δ (s j) ∈ P j := hcl j (j + 1) (by omega) (hmemcl _ hsj.1.2)
    exact hout j (path_mem_of_no_frontier (hP j) (hδ.mono hsub) hno
      (r₀ := s j) ⟨le_rfl, hsj.1.1.2⟩ hsjP 1 ⟨hsj.1.1.2, le_rfl⟩)
  choose! u hu using hfirst
  refine ⟨s, u, fun j hj => ?_, fun j k hjk hk => ?_⟩
  · have hsj := hs j hj
    have huj := hu j hj
    have hsjP : δ (s j) ∈ P j := hcl j (j + 1) (by omega) (hmemcl _ hsj.1.2)
    have hsu : s j < u j := by
      refine lt_of_le_of_ne huj.1.1.1 fun heq => hdisj j _ huj.1.2 ?_
      rw [← heq]; exact hsjP
    have hsub : Icc (s j) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hsj.1.1.1
    refine ⟨hsj.1.1.1, hsu, huj.1.1.2, hsj.1.2, huj.1.2, fun r hr => ⟨?_, ?_⟩⟩
    · have hru : r ≤ 1 := le_trans (le_of_lt hr.2) huj.1.1.2
      have hsub' : Icc (s j) r ⊆ Icc (0 : ℝ) 1 := fun x hx =>
        ⟨le_trans hsj.1.1.1 hx.1, le_trans hx.2 hru⟩
      refine path_mem_of_no_frontier (hP j) (hδ.mono hsub') ?_ (r₀ := s j)
        ⟨le_rfl, le_of_lt hr.1⟩ hsjP r ⟨le_of_lt hr.1, le_rfl⟩
      intro r' hr' hfr'
      have := huj.2 ⟨⟨hr'.1, le_trans hr'.2 hru⟩, hfr'⟩
      exact absurd (lt_of_le_of_lt hr'.2 hr.2) (not_lt.2 this)
    · exact hafter j hj r ⟨hr.1, le_trans (le_of_lt hr.2) huj.1.1.2⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk' : k' < N := by omega
    have hsk' := hs k' hk'
    have huk := hu (k' + 1) hk
    have hsk := hs (k' + 1) hk
    have hu0 : (0 : ℝ) ≤ u (k' + 1) := le_trans hsk.1.1.1 huk.1.1.1
    have h1 : u (k' + 1) ≤ s k' := hsk'.2 ⟨⟨hu0, huk.1.1.2⟩, huk.1.2⟩
    have hj : j < N := by omega
    have h2 : s k' ≤ s j := by
      by_contra hlt
      rw [not_le] at hlt
      refine hafter j hj (s k') ⟨hlt, hsk'.1.1.2⟩ ?_
      exact closure_mono (hanti (j + 1) (k' + 1) (by omega)) (hmemcl _ hsk'.1.2)
    exact le_trans h1 h2

end Times

/-! ### The arcs in the rings and the series law -/

section Sum

variable {P : ℕ → Set ℂ}

/-- A point of the frontier of an open set is not in the set. -/
lemma not_mem_of_mem_frontier {A : Set ℂ} (hA : IsOpen A) {z : ℂ} (hz : z ∈ frontier A) :
    z ∉ A := fun hzA => by
  have h : z ∈ A ∩ frontier A := ⟨hzA, hz⟩
  rw [hA.inter_frontier_eq] at h
  exact h

/-- Two points of a continuous path of finite length, at parameters `a ≤ b`, are joined by an arc
that is injective on the whole parameter interval and lies in the trace of the stretch `[a, b]`. -/
lemma exists_arc_between {δ : ℝ → ℂ} (hδc : ContinuousOn δ (Icc 0 1))
    (hδf : μH[1] (trace δ) ≠ ⊤) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (hne : δ a ≠ δ b) :
    ∃ η : ℝ → ℂ, IsRectifiable η ∧ InjOn η (Icc 0 1) ∧ η 0 = δ a ∧ η 1 = δ b ∧
      trace η ⊆ δ '' Icc a b := by
  let l := AffineMap.lineMap a b (k := ℝ)
  have hl : MapsTo l (Icc 0 1) (Icc 0 1) := fun _ ht => (convex_Icc _ _).lineMap_mem ha hb ht
  have hl' : MapsTo l (Icc 0 1) (Icc a b) := fun _ ht =>
    (convex_Icc a b).lineMap_mem ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ ht
  have hc : Continuous l := by simp only [l]; fun_prop
  have hsub : trace (δ ∘ l) ⊆ δ '' Icc a b := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨l t, hl' ht, rfl⟩
  have hsubδ : trace (δ ∘ l) ⊆ trace δ := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨l t, hl ht, rfl⟩
  have hcont : ContinuousOn (δ ∘ l) (Icc 0 1) := hδc.comp hc.continuousOn hl
  have hfin : μH[1] (trace (δ ∘ l)) ≠ ⊤ := ne_top_of_le_ne_top hδf (measure_mono hsubδ)
  have hx : δ a ∈ trace (δ ∘ l) := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [l]⟩
  have hy : δ b ∈ trace (δ ∘ l) := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [l]⟩
  obtain ⟨η, hη, hinj, h0, h1, ht⟩ := exists_rectifiable_simple_subarc hcont hfin hx hy hne
  exact ⟨η, hη, hinj, h0, h1, ht.trans hsub⟩

/-- **Cutting a joining arc along the rings.** An arc `δ` from `∂P_N` to `∂P₀` contains, for every
`j < N`, an arc of the open ring `P_j ∖ closure P_{j+1}` from `∂P_{j+1}` to `∂P_j`, and the length
measures of these arcs add up to at most that of `δ`. -/
lemma exists_ring_arcs (hP : ∀ j, IsOpen (P j)) (hnest : ∀ j, closure (P (j + 1)) ⊆ P j)
    {N : ℕ} {δ : ℝ → ℂ} (hδ : IsRectifiable δ) (hinj : InjOn δ (Icc 0 1))
    (h0 : δ 0 ∈ frontier (P N)) (h1 : δ 1 ∈ frontier (P 0)) :
    ∃ ν : ℕ → Measure ℂ, (∀ j < N, ν j ∈ ringArcs (P j \ closure (P (j + 1)))
      (frontier (P (j + 1))) (frontier (P j))) ∧ ∑ j ∈ Finset.range N, ν j ≤ curveMeasure δ := by
  have hcont : ContinuousOn δ (Icc 0 1) := hδ.1.1
  obtain ⟨s, u, hsu, hord⟩ := exists_ring_times hP hnest hcont h0 h1
  have hcl := nest_closure hnest
  have harc : ∀ j < N, ∃ η : ℝ → ℂ, IsRectifiable η ∧ InjOn η (Icc 0 1) ∧ η 0 = δ (s j) ∧
      η 1 = δ (u j) ∧ trace η ⊆ δ '' Icc (s j) (u j) := by
    intro j hj
    obtain ⟨hs0, hlt, hu1, hsf, huf, -⟩ := hsu j hj
    refine exists_arc_between hδ.1.1 hδ.2 ⟨hs0, le_trans (le_of_lt hlt) hu1⟩ ⟨le_trans hs0 (le_of_lt hlt), hu1⟩
      (le_of_lt hlt) fun heq => not_mem_of_mem_frontier (hP j) huf ?_
    rw [← heq]
    exact hcl j (j + 1) (by omega) (frontier_subset_closure hsf)
  choose! η hη using harc
  refine ⟨fun j => curveMeasure (η j), fun j hj => ?_, ?_⟩
  · obtain ⟨hs0, hlt, hu1, hsf, huf, hmid⟩ := hsu j hj
    obtain ⟨hrect, hinjη, h0η, h1η, hsub⟩ := hη j hj
    refine ⟨η j, ⟨hrect, h0η ▸ hsf, h1η ▸ huf, fun t ht => ?_⟩, rfl⟩
    obtain ⟨r, hr, hrt⟩ := hsub ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    have hr0 : r ≠ s j := fun hrs => by
      rw [hrs, ← h0η] at hrt
      exact absurd (hinjη ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ⟨le_rfl, zero_le_one⟩ hrt.symm)
        (ne_of_gt ht.1)
    have hr1 : r ≠ u j := fun hru => by
      rw [hru, ← h1η] at hrt
      exact absurd (hinjη ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ⟨zero_le_one, le_rfl⟩ hrt.symm)
        (ne_of_lt ht.2)
    rw [← hrt]
    exact hmid r ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), lt_of_le_of_ne hr.2 hr1⟩
  · rw [Measure.le_iff]
    intro S hS
    set D : ℕ → Set ℂ := fun j => δ '' Icc (s j) (u j) with hD
    have hIcc : ∀ j < N, Icc (s j) (u j) ⊆ Icc (0 : ℝ) 1 := fun j hj x hx =>
      ⟨le_trans (hsu j hj).1 hx.1, le_trans hx.2 (hsu j hj).2.2.1⟩
    have hDm : ∀ j < N, MeasurableSet (D j) := fun j hj =>
      (isCompact_Icc.image_of_continuousOn (hcont.mono (hIcc j hj))).isClosed.measurableSet
    have hDsub : ∀ j < N, D j ⊆ trace δ := fun j hj => image_mono (hIcc j hj)
    have hae : Set.Pairwise (↑(Finset.range N) : Set ℕ) (Function.onFun (AEDisjoint μH[1]) fun j => S ∩ D j) := by
      have key : ∀ j k, j < k → k < N → AEDisjoint μH[1] (S ∩ D j) (S ∩ D k) := by
        intro j k hjk hk
        have hj : j < N := by omega
        refine measure_mono_null (t := {δ (s j)}) ?_ (hausdorff_one_singleton _)
        rintro _ ⟨⟨_, a, ha, rfl⟩, ⟨_, b, hb, hba⟩⟩
        have hbu : b ≤ s j := le_trans hb.2 (hord j k hjk hk)
        have hab : b = a := hinj ⟨le_trans (hsu k hk).1 hb.1, le_trans hb.2 (hsu k hk).2.2.1⟩
          ⟨le_trans (hsu j hj).1 ha.1, le_trans ha.2 (hsu j hj).2.2.1⟩ hba
        have : a = s j := le_antisymm (hab ▸ hbu) ha.1
        rw [this]
        exact mem_singleton _
      intro j hj k hk hjk
      rcases lt_or_gt_of_ne hjk with h | h
      · exact key j k h (Finset.mem_range.1 hk)
      · exact (key k j h (Finset.mem_range.1 hj)).symm
    simp only [FunLike.coe_sum, Finset.sum_apply, curveMeasure, Measure.restrict_apply hS]
    calc ∑ j ∈ Finset.range N, μH[1] (S ∩ trace (η j))
        ≤ ∑ j ∈ Finset.range N, μH[1] (S ∩ D j) :=
          Finset.sum_le_sum fun j hj => measure_mono
            (inter_subset_inter_right _ (hη j (Finset.mem_range.1 hj)).2.2.2.2)
      _ = μH[1] (⋃ j ∈ Finset.range N, S ∩ D j) :=
          (measure_biUnion_finset₀ hae fun j hj =>
            (hS.inter (hDm j (Finset.mem_range.1 hj))).nullMeasurableSet).symm
      _ ≤ μH[1] (S ∩ trace δ) := measure_mono
          (iUnion₂_subset fun j hj => inter_subset_inter_right _ (hDsub j (Finset.mem_range.1 hj)))

/-- The arcs of the open ring are curves of the closed ring. -/
lemma ringArcs_subset (hP : ∀ j, IsOpen (P j)) (hnest : ∀ j, closure (P (j + 1)) ⊆ P j) (j : ℕ) :
    ringArcs (P j \ closure (P (j + 1))) (frontier (P (j + 1))) (frontier (P j)) ⊆
      joinFamilyMeasures (closure (P j) \ P (j + 1)) (frontier (P (j + 1))) (frontier (P j)) := by
  have hanti := nest_anti hnest
  rintro _ ⟨η, ⟨hη, h0, h1, hmid⟩, rfl⟩
  have hE : frontier (P (j + 1)) ⊆ closure (P j) \ P (j + 1) := fun z hz =>
    ⟨closure_mono (hanti j (j + 1) (by omega)) (frontier_subset_closure hz),
      not_mem_of_mem_frontier (hP _) hz⟩
  have hF : frontier (P j) ⊆ closure (P j) \ P (j + 1) := fun z hz =>
    ⟨frontier_subset_closure hz, fun hzP => not_mem_of_mem_frontier (hP j) hz
      (hanti j (j + 1) (by omega) hzP)⟩
  have hA : P j \ closure (P (j + 1)) ⊆ closure (P j) \ P (j + 1) := fun z hz =>
    ⟨subset_closure hz.1, fun hzP => hz.2 (subset_closure hzP)⟩
  refine ⟨η, ⟨⟨hη.1, ?_, ⟨η 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, h0⟩,
    ⟨η 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, h1⟩⟩, hη⟩, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  by_cases h0t : t = 0
  · rw [h0t]; exact hE h0
  by_cases h1t : t = 1
  · rw [h1t]; exact hF h1
  exact hA (hmid t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0t), lt_of_le_of_ne ht.2 h1t⟩)

/-- **The Grötzsch sum of nested rings, for joining curves.** If `P₀ ⊇ P₁ ⊇ …` are open with
`closure P_{j+1} ⊆ P_j`, the extremal lengths of the curves joining `∂P_{j+1}` to `∂P_j` in the
rings `closure P_j ∖ P_{j+1}` (`j < N`) add up to at most the extremal length of the curves joining
`∂P_N` to `∂P₀` in `closure P₀ ∖ P_N`. -/
lemma ring_sum_le_global (hP : ∀ j, IsOpen (P j)) (hnest : ∀ j, closure (P (j + 1)) ⊆ P j)
    (N : ℕ) :
    ∑ j ∈ Finset.range N, extLength volume (joinFamilyMeasures (closure (P j) \ P (j + 1))
      (frontier (P (j + 1))) (frontier (P j))) ≤
      extLength volume (joinFamilyMeasures (closure (P 0) \ P N) (frontier (P N))
        (frontier (P 0))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hanti := nest_anti hnest
  have hcl := nest_closure hnest
  calc ∑ j ∈ Finset.range N, extLength volume (joinFamilyMeasures (closure (P j) \ P (j + 1))
        (frontier (P (j + 1))) (frontier (P j)))
      ≤ ∑ j ∈ Finset.range N, extLength volume (ringArcs (P j \ closure (P (j + 1)))
        (frontier (P (j + 1))) (frontier (P j))) :=
        Finset.sum_le_sum fun j _ => extLength_mono fun μ hμ =>
          ⟨μ, ringArcs_subset hP hnest j hμ, le_rfl⟩
    _ ≤ _ := by
      refine MLC.Foundations.Form.extLength_series_finset (m := volume) (Finset.range N)
        (Ω := fun j => P j \ closure (P (j + 1))) (fun j _ => (hP j).measurableSet.diff
          isClosed_closure.measurableSet) ?_ (fun j _ μ hμ => ringArcs_support
          ((hP j).measurableSet.diff isClosed_closure.measurableSet) hμ) ?_
      · intro j _ k _ hjk
        rcases lt_or_gt_of_ne hjk with h | h
        · refine Set.disjoint_left.2 fun z hzj hzk => hzj.2 ?_
          exact closure_mono (hanti (j + 1) k (by omega)) (subset_closure hzk.1)
        · refine Set.disjoint_left.2 fun z hzj hzk => hzk.2 ?_
          exact closure_mono (hanti (k + 1) j (by omega)) (subset_closure hzj.1)
      · rintro μ ⟨γ, ⟨⟨hsimp, htr, ⟨x, hxγ, hxE⟩, ⟨y, hyγ, hyF⟩⟩, hrect⟩, rfl⟩
        have hne : x ≠ y := fun hxy =>
          not_mem_of_mem_frontier (hP 0) hyF
            (hcl 0 N hN (hxy ▸ frontier_subset_closure hxE))
        obtain ⟨δ, hδr, hδinj, hδ0, hδ1, hδtr⟩ :=
          exists_rectifiable_simple_subarc hsimp.1 hrect.2 hxγ hyγ hne
        obtain ⟨ν, hν, hsum⟩ := exists_ring_arcs hP hnest hδr hδinj (hδ0 ▸ hxE) (hδ1 ▸ hyF)
        exact ⟨ν, fun j hj => hν j (Finset.mem_range.1 hj),
          hsum.trans (Measure.restrict_mono_set _ hδtr)⟩

/-- **The Grötzsch sum of nested rings, for joining curves (finite form).** If `P₀, …, P_N` are
open with `closure P_{j+1} ⊆ P_j` for `j < N`, the extremal lengths of the curves joining
`∂P_{j+1}` to `∂P_j` in the rings `closure P_j ∖ P_{j+1}` (`j < N`) add up to at most the
extremal length of the curves joining `∂P_N` to `∂P₀` in `closure P₀ ∖ P_N`. -/
theorem extLength_ring_sum_le {N : ℕ} (hP : ∀ j ≤ N, IsOpen (P j))
    (hnest : ∀ j < N, closure (P (j + 1)) ⊆ P j) :
    ∑ j ∈ Finset.range N, extLength volume (joinFamilyMeasures (closure (P j) \ P (j + 1))
      (frontier (P (j + 1))) (frontier (P j))) ≤
      extLength volume (joinFamilyMeasures (closure (P 0) \ P N) (frontier (P N))
        (frontier (P 0))) := by
  classical
  -- truncate: the sets `P j` for `j ≤ N`, then the empty set
  let Q : ℕ → Set ℂ := fun j => if j ≤ N then P j else ∅
  have hQ : ∀ j, IsOpen (Q j) := fun j => by
    by_cases h : j ≤ N
    · simp only [Q, ite_eq_left h]; exact hP j h
    · simp only [Q, ite_eq_right h]; exact isOpen_empty
  have hQn : ∀ j, closure (Q (j + 1)) ⊆ Q j := fun j => by
    by_cases h : j + 1 ≤ N
    · simp only [Q, ite_eq_left h, ite_eq_left (le_trans (Nat.le_succ j) h)]; exact hnest j (by omega)
    · simp only [Q, ite_eq_right h, closure_empty]; exact empty_subset _
  have := ring_sum_le_global hQ hQn N
  have e1 : ∀ j ∈ Finset.range N, Q j = P j ∧ Q (j + 1) = P (j + 1) := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    exact ⟨ite_eq_left (by omega), ite_eq_left (by omega)⟩
  have e0 : Q 0 = P 0 := ite_eq_left (Nat.zero_le _)
  have eN : Q N = P N := ite_eq_left le_rfl
  rw [e0, eN] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) this
  rw [(e1 j hj).1, (e1 j hj).2]

end Sum

end

end MLC.Foundations.Qc
