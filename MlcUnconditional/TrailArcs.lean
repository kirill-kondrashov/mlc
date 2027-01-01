import MlcUnconditional.GoodArcs
import MlcUnconditional.OneTile
import MlcUnconditional.IslandWalks

/-!
# From a good piece to an arc of a trail

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Sections 10 to 12. No code of Kurik, no result of Jaswal.

`P'` covers the domain `Y'` over `Y`, with `f ∘ P' = P`. A piece of an arc goes from an island to an island. Its marks are the marks of its image in `Y`. If the image is in the class of a perpendicular, the lift of the perpendicular between these marks joins the same two islands.

* `isPreconnected_union_of_closure`: a connected set together with a connected set that meets its closure.
* `lift_reaches`: the geodesic that ends in the inner part of a mark comes to the island of this mark.
* **`exists_trail_arc`**: a piece can be replaced by the lift of the perpendicular of the class of its image.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles

noncomputable section

variable {P P' f : ℂ → ℂ} {Y Y' : Set ℂ} {m : Moebius}

lemma isPreconnected_union_of_closure {A B : Set ℂ} (hA : IsPreconnected A) (hB : IsPreconnected B) (h : (closure A ∩ B).Nonempty) : IsPreconnected (A ∪ B) := by
  obtain ⟨x, hx, hxB⟩ := h
  have h1 : IsPreconnected (insert x A) := hA.subset_closure (subset_insert _ _) (insert_subset hx subset_closure)
  have h2 := h1.union x (mem_insert _ _) hxB hB
  have e : insert x A ∪ B = A ∪ B := by
    rw [insert_union]; exact insert_eq_of_mem (show x ∈ A ∪ B from Or.inr hxB)
  rwa [e] at h2

variable {k k' : ℕ} {E' : Set ℂ} {z' : ℂ} {K : Fin k → Set ℂ} {I : Fin k' → Set ℂ} {Pa : Fin k → ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} {b : Fin k' → Fin k}

/-- **A geodesic that ends in the inner part of a mark** comes to the island of this mark. -/
theorem lift_reaches (H' : HoledDomain Y' E' I z' Pa') (hP' : Dom Y' P') (hR : ∀ i, RingCov Y (K i) (Pa i)) (hKc : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) (hf : Continuous f) (he : ∀ z ∈ ball (0 : ℂ) 1, f (P' z) = P z) (hfib : ∀ i y, f y ∈ K i → ∃ c, b c = i ∧ y ∈ I c)
    {a : Fin k} (hm : Coord P (Pa a) m) (hrs : 0 < m.r * m.s) {x y : ℝ} (hx : x ∈ Ioo (m.onLine 0) (m.p / m.r)) (hxy : x ≠ y) (e : Fin k') {τ : ℝ → ℂ} (hτ : Begins τ m) (hlim : Tendsto (fun t => infDist ((P' ∘ uncayley) (τ t)) (I e)) (𝓝[>] 0) (𝓝 0)) :
    IsPreconnected ((P' ∘ uncayley) '' geod x y ∪ I e) := by
  have hgu : geod x y ⊆ upper := fun z hz => hz.1
  have hcon : IsPreconnected ((P' ∘ uncayley) '' geod x y) := (isPreconnected_geod hxy).image _ (hP'.cov.halfPlane.1.continuousOn.mono hgu)
  refine isPreconnected_union_of_closure hcon (H'.pieces.conn e) ?_
  -- points of the geodesic near its end
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 (left_mem_closure_geod hxy)
  have hux' : Tendsto u atTop (𝓝[upper] (x : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hux, .of_forall fun n => hgu (hu n)⟩
  have h0 : Tendsto (fun n => infDist ((P' ∘ uncayley) (u n)) (I e)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨θ, hθ, h1⟩ := collar_over_island (b := b) H' hP' hR hKc hKn hf he hfib hm e hε
    filter_upwards [hux'.eventually (eventually_sector hrs hx hθ)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    exact h1 τ hτ hlim _ hn
  obtain ⟨w, -, φ, hφ, hw⟩ := tendsto_subseq_of_bounded H'.pieces.bounded (x := fun n => (P' ∘ uncayley) (u n)) fun n => hP'.cov.halfPlane.2.1 (hgu (hu n))
  refine ⟨w, mem_closure_of_tendsto hw (.of_forall fun n => ⟨_, hu _, rfl⟩), ?_⟩
  exact ((H'.compact e).isClosed.mem_iff_infDist_zero (H'.nonempty e)).2 (tendsto_nhds_unique (((continuous_infDist_pt (I e)).tendsto w).comp hw) (h0.comp hφ.tendsto_atTop))

/-- **A piece can be replaced by the lift of a perpendicular.** `β` is a path between the islands `I d` and `I d'`; `L`, `M` are the marks of its image, and `x`, `y` are inner points of them. Then the image of the geodesic from `x` to `y` in `Y'` joins the two islands, and `f` maps it onto its image in `Y`. -/
theorem exists_trail_arc {l : Fin k → ℝ} {i₀ : Fin k} {P₀ P₀' : ℂ → ℂ} (S : HoleSystem Y K Pa l i₀ P₀) (H' : HoledDomain Y' E' I z' Pa') (hP' : Dom Y' P₀') (hf : Continuous f) (he : ∀ z ∈ ball (0 : ℂ) 1, f (P₀' z) = P₀ z) (hfib : ∀ i y, f y ∈ K i → ∃ c, b c = i ∧ y ∈ I c)
    {d d' : Fin k'} (hd : b d ≠ i₀) (hd' : b d' ≠ i₀) {β : ℝ → ℂ} (hβ : IsPath Y' (I d) (I d') β) (hfβ : ∀ t ∈ Ioo (0 : ℝ) 1, f (β t) ∈ Y) (hfI : ∀ c, MapsTo f (I c) (K (b c))) :
    ∃ (σ : ℝ → ℂ) (L M : Seg), IsLift P₀' β σ ∧ L ∈ over₁ (P₀ ∘ uncayley) K (b d) ∧ M ∈ over₁ (P₀ ∘ uncayley) K (b d') ∧ MarksOf P₀ (Pa (b d)) (Pa (b d')) (f ∘ β) L M ∧
      ∀ x ∈ Ioo L.a L.b, ∀ y ∈ Ioo M.a M.b, x ≠ y → Joins ((P₀' ∘ uncayley) '' geod x y) (I d) (I d') ∧ (P₀' ∘ uncayley) '' geod x y ⊆ Y' ∧ f '' ((P₀' ∘ uncayley) '' geod x y) = (P₀ ∘ uncayley) '' geod x y := by
  -- a lift of the piece is a lift of its image
  obtain ⟨m', n', σ, l1, hm', hn', b1, b2⟩ := exists_hasMarks hP' (H'.ringCov d) (H'.ringCov d') hβ
  have hR := S.ringCov
  have hle : ∀ z ∈ upper, f ((P₀' ∘ uncayley) z) = (P₀ ∘ uncayley) z := fun z hz => he _ (uncayley_mem hz)
  have l2 : IsLift P₀ (f ∘ β) σ := ⟨l1.cont, l1.maps, fun t ht => by
    rw [← hle _ (l1.maps ht), l1.eq t ht]; rfl⟩
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  have hpath : IsPath Y (K (b d)) (K (b d')) (f ∘ β) := by
    have key : ∀ {β : ℝ → ℂ} {c : Fin k'}, MapsTo β (Ioo 0 1) Y' → Tendsto (fun t => infDist (β t) (I c)) (𝓝[>] 0) (𝓝 0) → Tendsto (fun t => infDist ((f ∘ β) t) (K (b c))) (𝓝[>] 0) (𝓝 0) := by
      intro β c hm hl
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hU : IsOpen {y | infDist (f y) (K (b c)) < ε} := isOpen_lt ((continuous_infDist_pt _).comp hf) continuous_const
      obtain ⟨δ, hδ, h2⟩ := (H'.compact c).exists_thickening_subset_open hU fun y hy => by show infDist (f y) (K (b c)) < ε; rw [infDist_zero_of_mem (hfI c hy)]; exact hε
      filter_upwards [hl.eventually (gt_mem_nhds hδ)] with t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
      exact h2 ((mem_thickening_iff_infDist_lt (H'.nonempty c)).2 ht)
    exact ⟨hf.comp_continuousOn hβ.cont, hfβ, key hβ.maps hβ.first, key (β := rev β) (fun t ht => hβ.maps (mem_rev ht)) hβ.last⟩
  obtain ⟨m, n, σ₂, l3, hm, hn, b3, b4⟩ := exists_hasMarks S.dom (hR _) (hR _) hpath
  -- the lift `σ` begins at a mark over the bush
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨g, g1, g2, -⟩ := S.cover.halfPlane.2.2.2 _ (l3.maps hhalf) _ (l2.maps hhalf) ((l3.eq _ hhalf).trans (l2.eq _ hhalf).symm)
  have l4 : IsLift P₀ (f ∘ β) (g.onPlane ∘ σ₂) := ⟨(Branch.onPlane_diff g).continuousOn.comp l3.cont l3.maps, fun t ht => Moebius.onPlane_im (l3.maps ht), fun t ht => (g2 _ (l3.maps ht)).trans (l3.eq t ht)⟩
  have h1 : EqOn (g.onPlane ∘ σ₂) σ (Ioo 0 1) := l4.eqOn S.cover l2 hhalf g1
  have hm2 := hm.deck g2
  have hn2 := hn.deck g2
  have b5 : Begins σ (g.comp m) := (b3.moebius g).congr_path h1
  have b6 : Begins (rev σ) (g.comp n) := (b4.moebius g).congr_path (rev_eqOn h1)
  obtain ⟨L, hL, La, Lb⟩ := S.exists_seg hd hm2
  obtain ⟨M, hM, Ma, Mb⟩ := S.exists_seg hd' hn2
  refine ⟨σ, L, M, l1, hL, hM, ⟨σ, _, _, l2, hm2, hn2, b5, b6, ⟨La, Lb⟩, ⟨Ma, Mb⟩⟩, fun x hx y hy hxy => ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨z, hz⟩ := (nonempty_geod hxy); exact ⟨_, z, hz, rfl⟩
  · exact (isPreconnected_geod hxy).image _ (hP'.cov.halfPlane.1.continuousOn.mono fun z hz => hz.1)
  · rw [La, Lb] at hx
    exact lift_reaches (b := b) H' hP' hR S.compact S.nonempty hf he hfib hm2 (S.rs _ hd _ hm2) hx hxy d b5 (hβ.first.congr' (by filter_upwards [hI] with t ht; rw [l1.eq t ht]))
  · rw [Ma, Mb] at hy
    rw [geod_symm]
    exact lift_reaches (b := b) H' hP' hR S.compact S.nonempty hf he hfib hn2 (S.rs _ hd' _ hn2) hy hxy.symm d' b6 (hβ.last.congr' (by filter_upwards [hI] with t ht; rw [l1.reverse.eq t ht]))
  · rintro _ ⟨z, hz, rfl⟩; exact hP'.cov.halfPlane.2.1 hz.1
  · rw [image_image]; exact image_congr fun z hz => hle z hz.1

end

end MLC.Waves
