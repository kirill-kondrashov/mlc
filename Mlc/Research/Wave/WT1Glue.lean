import Mathlib

/-!
# Continuity from small pieces (node T.2.1.2.3.2.1.1; Lyubich, Acta 1997, Lemma 11.1)

Let `P i` be closed regular pieces of the plane (each is the closure of its interior, with pairwise
disjoint interiors; in the application, closed Jordan discs of a puzzle), let `X` be the skeleton
`ℂ ∖ ⋃ int (P i)`, and let `h : ℂ → F` be continuous on `X` and on every `P i`. If the oscillation
of `h` on `P i` tends to `0` along the cofinite filter (the images `h (P i)` shrink), then `h` is
continuous on `ℂ`. This is the continuity argument in the proof of Lemma 11.1 (for `z ∈ X` and `ζ`
in a piece `P j`, the segment `[z, ζ]` meets `∂P j` at a point `u` of `X`, and
`|h ζ - h z| ≤ |h ζ - h u| + |h u - h z|`).

Lyubich's lemma also asserts that `h` is a homeomorphism and that two such maps agreeing on `X` are
homotopic rel `X`; only the continuity is formalized here.
-/

namespace MLC.Research.WT1

open Set Topology Metric Filter

/-- **Continuity from small pieces.** -/
theorem continuous_of_small_pieces {F ι : Type*} [PseudoMetricSpace F] {P : ι → Set ℂ} {h : ℂ → F}
    (hP : ∀ i, IsClosed (P i)) (hreg : ∀ i, P i ⊆ closure (interior (P i)))
    (hdisj : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (hX : ContinuousOn h (⋃ i, interior (P i))ᶜ) (hPc : ∀ i, ContinuousOn h (P i))
    (hsmall : ∀ ε > 0, ∀ᶠ i in cofinite, ∀ a ∈ P i, ∀ b ∈ P i, dist (h a) (h b) ≤ ε) :
    Continuous h := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ ⋃ i, interior (P i)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact (hPc i).continuousAt (mem_interior_iff_mem_nhds.1 hi)
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.1 (hX z hz) (ε / 2) (half_pos hε)
  have hS := eventually_cofinite.1 (hsmall (ε / 2) (half_pos hε))
  have hloc : ∀ᶠ ζ in 𝓝 z, ∀ i ∈ {i | ¬ ∀ a ∈ P i, ∀ b ∈ P i, dist (h a) (h b) ≤ ε / 2},
      ζ ∈ P i → dist (h ζ) (h z) < ε := by
    refine (eventually_all_finite hS).2 fun i _ => ?_
    by_cases hzP : z ∈ P i
    · have := Metric.continuousWithinAt_iff'.1 ((hPc i) z hzP) ε hε
      rw [eventually_nhdsWithin_iff] at this
      exact this
    · exact ((hP i).isOpen_compl.eventually_mem hzP).mono fun ζ hζ hζP => absurd hζP hζ
  filter_upwards [ball_mem_nhds z hδ0, hloc] with ζ hζb hζloc
  by_cases hζ : ζ ∈ ⋃ i, interior (P i)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hζ
    have hζP : ζ ∈ P i := interior_subset hi
    by_cases hbig : ∀ a ∈ P i, ∀ b ∈ P i, dist (h a) (h b) ≤ ε / 2
    · by_cases hzP : z ∈ P i
      · exact lt_of_le_of_lt (hbig ζ hζP z hzP) (half_lt_self hε)
      have hseg : (segment ℝ z ζ ∩ frontier (P i)).Nonempty := by
        by_contra hne
        have hcov : segment ℝ z ζ ⊆ interior (P i) ∪ (P i)ᶜ := by
          intro y hy
          by_cases h1 : y ∈ interior (P i)
          · exact Or.inl h1
          by_cases h2 : y ∈ P i
          · exact absurd ⟨y, hy, (⟨subset_closure h2, h1⟩ : y ∈ frontier (P i))⟩ hne
          · exact Or.inr h2
        obtain ⟨y, _, hy1, hy2⟩ := (convex_segment z ζ).isPreconnected (interior (P i)) (P i)ᶜ
          isOpen_interior (hP i).isOpen_compl hcov ⟨ζ, right_mem_segment ℝ z ζ, hi⟩
          ⟨z, left_mem_segment ℝ z ζ, hzP⟩
        exact hy2 (interior_subset hy1)
      obtain ⟨u, hus, huf⟩ := hseg
      have huP : u ∈ P i := (hP i).closure_eq ▸ huf.1
      have huX : u ∈ (⋃ j, interior (P j))ᶜ := by
        intro hu
        obtain ⟨j, hj⟩ := mem_iUnion.1 hu
        have hji : j ≠ i := fun hji => huf.2 (hji ▸ hj)
        obtain ⟨w, hwj, hwi⟩ := mem_closure_iff.1 (hreg i huP) (interior (P j)) isOpen_interior hj
        exact disjoint_left.1 (hdisj hji) hwj hwi
      have hud : dist u z ≤ dist ζ z :=
        mem_closedBall.1 ((convex_closedBall z (dist ζ z)).segment_subset
          (mem_closedBall_self dist_nonneg) (mem_closedBall.2 le_rfl) hus)
      have h1 := hδ huX (lt_of_le_of_lt hud (mem_ball.1 hζb))
      have h2 := hbig ζ hζP u huP
      calc dist (h ζ) (h z) ≤ dist (h ζ) (h u) + dist (h u) (h z) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h2 h1
        _ = ε := add_halves ε
    · exact hζloc i hbig hζP
  · exact lt_trans (hδ hζ (mem_ball.1 hζb)) (half_lt_self hε)

end MLC.Research.WT1
