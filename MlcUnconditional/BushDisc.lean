import MlcUnconditional.SmallLoops
import MlcUnconditional.OuterLogs
import MlcUnconditional.ContinuumRing

/-!
# Regions made of small pieces do not enclose holes

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, primitive levels. No code of Kurik, no result of Jaswal.

* **`subset_outer_of_pieces`**: let `K` be a compact connected set and `A` a connected set, such that no set `T` of diameter less than `d` together with `K` separates `A` from infinity. If every point of the open set `V` is joined with `K` by a compact connected set of diameter less than `d / 4` off `A`, then no compact subset of `V` separates `A` from infinity.

The logarithm of `z - x`, `x ∈ A`, is continued from `K` along the pieces. Two pieces at one point give the same value, since their union is small.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles

noncomputable section

variable {K A V : Set ℂ} {d : ℝ}

/-- A small set that joins the point `z` with `K` off `A`. -/
structure Piece (K A : Set ℂ) (d : ℝ) (z : ℂ) (T : Set ℂ) : Prop where
  compact : IsCompact T
  conn : IsPreconnected T
  mem : z ∈ T
  meets : (T ∩ K).Nonempty
  off : Disjoint A T
  small : diam T < d / 4

/-- **Regions made of small pieces do not enclose `A`.** -/
theorem subset_outer_of_pieces (hK : IsCompact K) (hKc : IsPreconnected K) (hAc : IsPreconnected A) (hAK : Disjoint A K) (hd : 0 < d) (hloop : ∀ T : Set ℂ, IsCompact T → Disjoint A (K ∪ T) → Disjoint A (outer (K ∪ T)) → d ≤ diam T) (hV : IsOpen V)
    (hp : ∀ z ∈ V, ∃ T, Piece K A d z T) {C : Set ℂ} (hC : IsCompact C) (hCV : C ⊆ V) : A ⊆ outer C := by
  intro x hx
  -- small sets do not separate `x` from infinity
  have hout : ∀ T : Set ℂ, IsCompact T → Disjoint A T → diam T < d → x ∈ outer (K ∪ T) := fun T hT hAT hs => by
    have h1 : Disjoint A (K ∪ T) := hAK.union_right hAT
    obtain ⟨y, hyA, hyO⟩ := not_disjoint_iff.1 fun h => absurd (hloop T hT h1 h) (not_le.2 hs)
    have hKT := hK.union hT
    rw [← outer_eq hKT hyO]
    exact hAc.subset_connectedComponentIn hyA (subset_compl_iff_disjoint_right.2 h1) hx
  have hxK : x ∉ K := disjoint_left.1 hAK hx
  -- the logarithm on `K`
  obtain ⟨ℓ, hℓ, hℓe⟩ : ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ K ∧ ∀ z ∈ K, exp (ℓ z) = z - x := by
    have h1 := hout ∅ isCompact_empty (disjoint_empty _) (by rw [diam_empty]; exact hd)
    rw [union_empty] at h1
    exact exists_log_on hK h1
  -- the logarithm on `K` with a small connected set
  have hext : ∀ T : Set ℂ, IsCompact T → Disjoint A T → diam T < d → ∃ L : ℂ → ℂ, ContinuousOn L (K ∪ T) ∧ (∀ z ∈ K ∪ T, exp (L z) = z - x) ∧ ∀ z ∈ K, L z = ℓ z := fun T hT hAT hs => by
    obtain ⟨L, h1, h2⟩ := exists_log_on (hK.union hT) (hout T hT hAT hs)
    obtain ⟨n, hn⟩ := log_unique_on hKc hℓ (h1.mono subset_union_left) fun z hz => (hℓe z hz).trans (h2 z (.inl hz)).symm
    refine ⟨fun z => L z + n * (2 * Real.pi * I), h1.add continuousOn_const, fun z hz => ?_, fun z hz => (hn z hz).symm⟩
    rw [exp_add, h2 z hz, exp_int_mul_two_pi_mul_I, mul_one]
  -- two such logarithms agree on a common connected set that meets `K`
  have huni : ∀ {T : Set ℂ} {L L' : ℂ → ℂ}, IsPreconnected T → (T ∩ K).Nonempty → ContinuousOn L (K ∪ T) → ContinuousOn L' (K ∪ T) → (∀ z ∈ K ∪ T, exp (L z) = z - x) → (∀ z ∈ K ∪ T, exp (L' z) = z - x) → (∀ z ∈ K, L z = ℓ z) → (∀ z ∈ K, L' z = ℓ z) → ∀ z ∈ T, L z = L' z := by
    rintro T L L' hT ⟨y, hyT, hyK⟩ h1 h2 h3 h4 h5 h6 z hz
    obtain ⟨n, hn⟩ := log_unique_on hT (h1.mono subset_union_right) (h2.mono subset_union_right) fun z hz => (h3 z (.inr hz)).trans (h4 z (.inr hz)).symm
    have h7 := hn y hyT
    rw [h5 y hyK, h6 y hyK] at h7
    have h8 : (n : ℂ) * (2 * Real.pi * I) = 0 := by simpa using h7.symm
    rw [hn z hz, h8, add_zero]
  -- the continued logarithm
  have hval : ∀ z ∈ V, ∃ v : ℂ, ∀ T, Piece K A d z T → ∀ L : ℂ → ℂ, ContinuousOn L (K ∪ T) → (∀ w ∈ K ∪ T, exp (L w) = w - x) → (∀ w ∈ K, L w = ℓ w) → L z = v := by
    intro z hz
    obtain ⟨T₀, h0⟩ := hp z hz
    obtain ⟨L₀, a1, a2, a3⟩ := hext T₀ h0.compact h0.off (by linarith [h0.small])
    refine ⟨L₀ z, fun T h L b1 b2 b3 => ?_⟩
    have hs : diam (T ∪ T₀) < d := by
      have := diam_union' (s := T) (t := T₀) ⟨z, h.mem, h0.mem⟩
      linarith [h.small, h0.small]
    obtain ⟨L₁, c1, c2, c3⟩ := hext (T ∪ T₀) (h.compact.union h0.compact) (h.off.union_right h0.off) hs
    have e1 : K ∪ T ⊆ K ∪ (T ∪ T₀) := union_subset_union_right _ subset_union_left
    have e2 : K ∪ T₀ ⊆ K ∪ (T ∪ T₀) := union_subset_union_right _ subset_union_right
    rw [huni h.conn h.meets b1 (c1.mono e1) b2 (fun w hw => c2 w (e1 hw)) b3 c3 z h.mem, huni h0.conn h0.meets a1 (c1.mono e2) a2 (fun w hw => c2 w (e2 hw)) a3 c3 z h0.mem]
  choose! Λ hΛ using hval
  -- it is continuous
  have hΛc : ContinuousOn Λ V := by
    intro z hz
    obtain ⟨T, h⟩ := hp z hz
    obtain ⟨r, hr, hrA⟩ : ∃ r > 0, Disjoint A (closedBall z r) ∧ closedBall z r ⊆ V ∧ diam T + 2 * r < d / 4 := by
      obtain ⟨r₁, hr₁, h1⟩ := Metric.isOpen_iff.1 hV z hz
      have h2 : 0 < d / 4 - diam T := sub_pos.2 h.small
      have hr : 0 < min (r₁ / 2) ((d / 4 - diam T) / 4) := lt_min (by linarith) (by linarith)
      have h3 : closedBall z (min (r₁ / 2) ((d / 4 - diam T) / 4)) ⊆ V := (closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))).trans h1
      refine ⟨_, hr, disjoint_left.2 fun w hwA hw => ?_, h3, ?_⟩
      · obtain ⟨T', h4⟩ := hp w (h3 hw)
        exact disjoint_left.1 h4.off hwA h4.mem
      · have := min_le_right (r₁ / 2) ((d / 4 - diam T) / 4)
        linarith
    obtain ⟨h1, h2, h3⟩ := hrA
    have hb : diam (closedBall z r) ≤ 2 * r := diam_closedBall hr.le
    have hs : diam (T ∪ closedBall z r) < d := by
      have := diam_union' (s := T) (t := closedBall z r) ⟨z, h.mem, mem_closedBall_self hr.le⟩
      linarith
    obtain ⟨L, c1, c2, c3⟩ := hext _ (h.compact.union (isCompact_closedBall z r)) (h.off.union_right h1) hs
    have h4 : ∀ w ∈ closedBall z r, Λ w = L w := fun w hw => by
      have hseg : segment ℝ z w ⊆ closedBall z r := (convex_closedBall z r).segment_subset (mem_closedBall_self hr.le) hw
      have hT' : Piece K A d w (T ∪ segment ℝ z w) := by
        refine ⟨h.compact.union (by rw [segment_eq_image_lineMap]; exact isCompact_Icc.image AffineMap.lineMap_continuous), h.conn.union z h.mem (left_mem_segment ℝ z w) (convex_segment z w).isPreconnected, .inr (right_mem_segment ℝ z w), h.meets.mono (inter_subset_inter_left _ subset_union_left), h.off.union_right (h1.mono_right hseg), ?_⟩
        have h5 := diam_union' (s := T) (t := segment ℝ z w) ⟨z, h.mem, left_mem_segment ℝ z w⟩
        have h6 := diam_mono hseg isBounded_closedBall
        linarith
      have e1 : K ∪ (T ∪ segment ℝ z w) ⊆ K ∪ (T ∪ closedBall z r) := union_subset_union_right _ (union_subset_union_right _ hseg)
      exact (hΛ w (h2 hw) _ hT' L (c1.mono e1) (fun v hv => c2 v (e1 hv)) c3).symm
    have h5 : ContinuousAt L z := (c1.mono (subset_union_right.trans subset_union_right)).continuousAt (closedBall_mem_nhds z hr)
    refine (h5.congr ?_).continuousWithinAt
    filter_upwards [closedBall_mem_nhds z hr] with w hw using (h4 w hw).symm
  have hΛe : ∀ z ∈ V, exp (Λ z) = z - x := fun z hz => by
    obtain ⟨T, h⟩ := hp z hz
    obtain ⟨L, c1, c2, c3⟩ := hext T h.compact h.off (by linarith [h.small])
    rw [← hΛ z hz T h L c1 c2 c3]; exact c2 z (.inr h.mem)
  have hxC : x ∉ C := fun h => by
    obtain ⟨T, h1⟩ := hp x (hCV h)
    exact disjoint_left.1 h1.off hx h1.mem
  exact mem_outer_of_log hC hxC (hΛc.mono hCV) fun z hz => hΛe z (hCV hz)

end

end MLC.Waves
