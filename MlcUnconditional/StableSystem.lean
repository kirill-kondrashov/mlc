import MlcUnconditional.WideClasses

/-!
# The stable system of wide classes

For stage 7 of `docs/plans/bounded_satellites.md`; Theorem "stable system" of `docs/independent`, Section 11. No code of Kurik, no result of Jaswal; the idea is Kahn's.

* `Trivial.of_larger`: a path in the smaller domain that is trivial in the larger one is trivial in the smaller one.
* `trivial_of_image`: if the image of a piece is trivial, the piece is trivial.
* **`exists_stable_system`**: there is a time `t ≤ 27 k` such that every class that is wide at the time `t` contains a simple arc all whose pieces between the islands are trivial or have images in classes that are wide at the time `t`, and not trivial.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Research MLC.Foundations MLC.Foundations.Riem MLC.Covering

noncomputable section

variable {P P' P₁ P₁' f : ℂ → ℂ} {Y Y' K : Set ℂ} {γ : ℝ → ℂ} {m n : Moebius}

/-- **Trivial in the larger domain, trivial in the smaller one.** -/
theorem Trivial.of_larger (h : Trivial Y K γ) (hP : Dom Y P) (hP' : Dom Y' P') (hsub : Y' ⊆ Y) (hesc : Escapes Y Y') (hK : RingCov Y K P₁) (hK' : RingCov Y' K P₁') {ε : ℝ} (hε : 0 < ε) (hfar : ∀ y ∈ Y, infDist y K < ε → y ∈ Y') (hγ : IsPath Y' K K γ) : Trivial Y' K γ := by
  have hγY : IsPath Y K K γ := ⟨hγ.cont, hγ.maps.mono_right hsub, hγ.first, hγ.last⟩
  obtain ⟨m, n, hmn⟩ := exists_hasMarks hP hK hK hγY
  have heq := (trivial_iff hP hK hmn).1 h
  obtain ⟨σ, l1, hm, hn, b1, b2⟩ := hmn
  have b3 : Begins (rev σ) m := (heq _).2 b2
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hz₀u : σ (1 / 2) ∈ upper := l1.maps hhalf
  have hz₀Y : (P ∘ uncayley) (σ (1 / 2)) ∈ Y' := by rw [l1.eq _ hhalf]; exact hγ.maps hhalf
  obtain ⟨i, j, hI, hi, -⟩ := exists_inclusion_iso hP.cov hP'.cov hP.isOpen hP'.isOpen hP'.conn hsub hesc hz₀u hz₀Y
  set X := part (P ∘ uncayley) Y' (σ (1 / 2)) with hX
  have hin : ∀ A : Set ℂ, IsPreconnected A → A ⊆ upper → (∀ z ∈ A, (P ∘ uncayley) z ∈ Y') → (A ∩ X).Nonempty → A ⊆ X := fun A hA hAu hAY ⟨z, hz, hzX⟩ => by
    rw [hX, part, connectedComponentIn_eq hzX]
    exact hA.subset_connectedComponentIn hz fun w hw => ⟨hAu hw, hAY w hw⟩
  have hσX : MapsTo σ (Ioo 0 1) X := fun t ht =>
    hin _ (isPreconnected_Ioo.image _ l1.cont) (image_subset_iff.2 l1.maps) (by rintro _ ⟨s, hs, rfl⟩; rw [l1.eq s hs]; exact hγ.maps hs) ⟨_, ⟨_, hhalf, rfl⟩, mem_connectedComponentIn ⟨hz₀u, hz₀Y⟩⟩ ⟨t, ht, rfl⟩
  obtain ⟨l, r1⟩ := hK.ring
  obtain ⟨l', r1'⟩ := hK'.ring
  -- a small collar is in the component
  obtain ⟨θ, hθ, h3⟩ := exists_low_near r1 hε
  have hqu : sector m θ ⊆ upper := by rintro _ ⟨z, hz, rfl⟩; exact Moebius.onPlane_im hz.1
  have hc : sector m θ ⊆ X := by
    refine hin _ (isPreconnected_sector m θ) hqu ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine hfar _ (hP.cov.halfPlane.2.1 (Moebius.onPlane_im hz.1)) ?_
      rw [hm z hz.1]; exact h3 z hz.1 hz.2
    · obtain ⟨t, ht, ht'⟩ := b1.exists_mem hθ
      exact ⟨_, ht', hσX ht⟩
  obtain ⟨M, hM, hM'⟩ := exists_begins_image hP'.cov hK'.cov hP'.isOpen hP'.conn r1' r1 hI.holo.continuousOn hI.maps hi hm hθ hc
  exact ⟨P', P₁', M, M, hP', hK', ⟨i ∘ σ, ⟨hI.holo.continuousOn.comp l1.cont hσX, hI.maps.comp hσX, fun t ht => (hi _ (hσX ht)).trans (l1.eq t ht)⟩, hM, hM, hM' _ b1, hM' _ b3⟩, fun _ => Iff.rfl⟩

/-- **A small collar of a mark is over a small neighbourhood of one island.** `m` is a mark over the hole `K a` for the covering `P`; the same half plane covers `Y'` by `P'`. -/
theorem collar_over_island {k k' : ℕ} {E' : Set ℂ} {z' : ℂ} {K : Fin k → Set ℂ} {I : Fin k' → Set ℂ} {Pa : Fin k → ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} {b : Fin k' → Fin k}
    (H' : HoledDomain Y' E' I z' Pa') (hP' : Dom Y' P') (hR : ∀ i, RingCov Y (K i) (Pa i)) (hKc : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) (hf : Continuous f) (he : ∀ z ∈ ball (0 : ℂ) 1, f (P' z) = P z) (hfib : ∀ i y, f y ∈ K i → ∃ c, b c = i ∧ y ∈ I c)
    {a : Fin k} (hm : Coord P (Pa a) m) (e : Fin k') {ε : ℝ} (hε : 0 < ε) : ∃ θ₁ > 0, ∀ τ : ℝ → ℂ, Begins τ m → Tendsto (fun t => infDist ((P' ∘ uncayley) (τ t)) (I e)) (𝓝[>] 0) (𝓝 0) → ∀ z ∈ sector m θ₁, infDist ((P' ∘ uncayley) z) (I e) < ε := by
  classical
  have hs : ∀ q : Moebius, ∀ θ, sector q θ ⊆ upper := fun q θ => by rintro _ ⟨z, hz, rfl⟩; exact Moebius.onPlane_im hz.1
  obtain ⟨l, r1⟩ := (hR a).ring
  -- distinct islands have a positive distance
  obtain ⟨l₀, hl₀⟩ := H'.exists_system
  obtain ⟨P₀, S⟩ := hl₀ e
  obtain ⟨ρ, hρ, hdist⟩ := S.exists_dist
  set ε' := min ε (ρ / 3) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  -- points of `Y'` with images near `K a` are near the islands
  obtain ⟨η, hη, h1⟩ : ∃ η > 0, ∀ y ∈ Y', infDist (f y) (K a) < η → ∃ g, infDist y (I g) < ε' := by
    obtain ⟨R, hRb⟩ := H'.pieces.bounded.subset_closedBall 0
    set W := closedBall (0 : ℂ) R ∩ ⋂ g, {y | ε' ≤ infDist y (I g)} with hW
    have hWc : IsCompact W := (isCompact_closedBall _ _).inter_right (isClosed_iInter fun g => isClosed_le continuous_const (continuous_infDist_pt _))
    have hin : ∀ y ∈ Y', (∀ g, ε' ≤ infDist y (I g)) → y ∈ W := fun y hy h => ⟨hRb hy, mem_iInter.2 h⟩
    rcases W.eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun y hy _ => ?_⟩
      by_contra hno
      push Not at hno
      have := hin y hy hno; rw [h0] at this; exact this
    · obtain ⟨y₀, hy₀, hmin⟩ := hWc.exists_isMinOn h0 ((continuous_infDist_pt (K a)).comp hf).continuousOn
      refine ⟨infDist (f y₀) (K a), ((hKc a).isClosed.notMem_iff_infDist_pos (hKn a)).1 fun h => ?_, fun y hy h => ?_⟩
      · obtain ⟨g, -, hg⟩ := hfib a y₀ h
        have := mem_iInter.1 hy₀.2 g
        rw [mem_ofPred_eq, infDist_zero_of_mem hg] at this; linarith
      · by_contra hno
        push Not at hno
        exact absurd h (not_lt.2 (hmin (hin y hy hno)))
  obtain ⟨θ₁, hθ₁, h2⟩ := exists_low_near r1 hη
  refine ⟨θ₁, hθ₁, fun τ hτ hlim => ?_⟩
  -- the image of the collar is connected
  have hcon : IsPreconnected ((P' ∘ uncayley) '' sector m θ₁) := (isPreconnected_sector m θ₁).image _ (hP'.cov.halfPlane.1.continuousOn.mono (hs m θ₁))
  have hsubY : ∀ z ∈ sector m θ₁, (P' ∘ uncayley) z ∈ Y' := fun z hz => hP'.cov.halfPlane.2.1 (hs m θ₁ hz)
  have hcover : ∀ z ∈ sector m θ₁, ∃ g, infDist ((P' ∘ uncayley) z) (I g) < ε' := by
    rintro _ ⟨w, ⟨hw, hwa⟩, rfl⟩
    refine h1 _ (hsubY _ ⟨w, ⟨hw, hwa⟩, rfl⟩) ?_
    have := h2 w hw hwa
    rw [← hm w hw] at this
    rwa [Function.comp_apply, he _ (uncayley_mem (Moebius.onPlane_im hw))]
  set U : Set ℂ := {y | infDist y (I e) < ε'} with hU
  set V : Set ℂ := ⋃ g ∈ {g : Fin k' | g ≠ e}, {y | infDist y (I g) < ε'} with hV
  have hUo : IsOpen U := isOpen_lt (continuous_infDist_pt _) continuous_const
  have hVo : IsOpen V := isOpen_biUnion fun g _ => isOpen_lt (continuous_infDist_pt _) continuous_const
  have hUV : Disjoint U V := by
    rw [disjoint_left]
    intro y hy hyV
    obtain ⟨g, hg, hyg⟩ := mem_iUnion₂.1 hyV
    have hy' : infDist y (I e) < ε' := hy
    have hyg' : infDist y (I g) < ε' := hyg
    obtain ⟨p, hp, hp'⟩ := (infDist_lt_iff (H'.nonempty e)).1 hy'
    obtain ⟨q, hq, hq'⟩ := (infDist_lt_iff (H'.nonempty g)).1 hyg'
    have h3 := hdist e g (Ne.symm hg) p hp q hq
    have h4 := dist_triangle_left p q y
    have h5 : ε' ≤ ρ / 3 := min_le_right ε (ρ / 3)
    linarith
  obtain ⟨t, t1, t2⟩ := ((hτ θ₁ hθ₁).and (hlim.eventually (gt_mem_nhds hε'0))).exists
  have hne' : (((P' ∘ uncayley) '' sector m θ₁) ∩ U).Nonempty := ⟨_, ⟨_, t1, rfl⟩, t2⟩
  have hsubU : (P' ∘ uncayley) '' sector m θ₁ ⊆ U := hcon.subset_left_of_subset_union hUo hVo hUV (by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨g, hg⟩ := hcover z hz
    by_cases h : g = e
    · subst h; exact .inl hg
    · exact .inr (mem_iUnion₂.2 ⟨g, h, hg⟩)) hne'
  exact fun z hz => (show infDist _ _ < ε' from hsubU ⟨z, hz, rfl⟩).trans_le (min_le_left _ _)

/-- **If the image of a piece is trivial, the piece is trivial.** `I c` are the islands, the components of `f⁻¹ K` for the holes `K`. -/
theorem trivial_of_image {k k' : ℕ} {E' : Set ℂ} {z' : ℂ} {K : Fin k → Set ℂ} {I : Fin k' → Set ℂ} {Pa : Fin k → ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} {b : Fin k' → Fin k}
    (H' : HoledDomain Y' E' I z' Pa') (hP' : Dom Y' P') (hP : Dom Y P) (hR : ∀ i, RingCov Y (K i) (Pa i)) (hKc : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) (hf : Continuous f) (he : ∀ z ∈ ball (0 : ℂ) 1, f (P' z) = P z) (hfI : ∀ c, MapsTo f (I c) (K (b c))) (hfib : ∀ i y, f y ∈ K i → ∃ c, b c = i ∧ y ∈ I c)
    {c d : Fin k'} (hγ : IsPath Y' (I c) (I d) γ) (hcd : b c = b d) (h : Trivial Y (K (b c)) (f ∘ γ)) : c = d ∧ Trivial Y' (I c) γ := by
  classical
  obtain ⟨m', n', σ, l1, hm', hn', b1, b2⟩ := exists_hasMarks hP' (H'.ringCov c) (H'.ringCov d) hγ
  set a := b c with ha
  -- the image has marks with the same lift
  have hnear0 : ∀ {J : Set ℂ} {e : Fin k'} {q : Moebius}, J = I e → b e = a → Coord P' (Pa' e) q → ∀ ε > 0, ∃ θ > 0, ∀ z ∈ sector q θ, z ∈ upper → infDist ((P ∘ uncayley) (id z)) (K a) < ε := by
    rintro _ e q rfl hea hq ε hε
    obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ y, infDist y (I e) < δ → infDist (f y) (K a) < ε := by
      have hU : IsOpen {y | infDist (f y) (K a) < ε} := isOpen_lt ((continuous_infDist_pt _).comp hf) continuous_const
      obtain ⟨δ, hδ, h2⟩ := (H'.compact e).exists_thickening_subset_open hU fun y hy => by show infDist (f y) (K a) < ε; rw [infDist_zero_of_mem (hea ▸ hfI e hy)]; exact hε
      exact ⟨δ, hδ, fun y hy => h2 ((mem_thickening_iff_infDist_lt (H'.nonempty e)).2 hy)⟩
    obtain ⟨s, hs⟩ := (H'.ringCov e).ring
    obtain ⟨θ, hθ, h3⟩ := exists_low_near hs hδ
    refine ⟨θ, hθ, ?_⟩
    rintro _ ⟨w, ⟨hw, hwa⟩, rfl⟩ hz
    have h4 := h3 w hw hwa
    rw [← hq w hw] at h4
    have h5 := h1 _ h4
    rwa [Function.comp_apply, he _ (uncayley_mem hz)] at h5
  have hs : ∀ q : Moebius, ∀ θ, sector q θ ⊆ upper := fun q θ => by rintro _ ⟨z, hz, rfl⟩; exact Moebius.onPlane_im hz.1
  obtain ⟨l, r1⟩ := (hR a).ring
  obtain ⟨m, hm, hm2⟩ := exists_begins_of_near hP.cov (hR a).cov hP.isOpen hP.conn r1 (k := id) continuousOn_id (mapsTo_id _) one_pos (hs m' 1) (hnear0 rfl rfl hm')
  obtain ⟨n, hn, hn2⟩ := exists_begins_of_near hP.cov (hR a).cov hP.isOpen hP.conn r1 (k := id) continuousOn_id (mapsTo_id _) one_pos (hs n' 1) (hnear0 rfl hcd.symm hn')
  have hmarks : HasMarks P (Pa a) (Pa a) (f ∘ γ) m n := ⟨σ, ⟨l1.cont, l1.maps, fun t ht => by
    show _ = f (γ t)
    rw [← l1.eq t ht]; exact (he _ (uncayley_mem (l1.maps ht))).symm⟩, hm, hn, hm2 _ b1, hn2 _ b2⟩
  have heq := (trivial_iff hP (hR a) hmarks).1 h
  have c1 : Begins σ m := hm2 _ b1
  have c2 : Begins (rev σ) m := (heq _).2 (hn2 _ b2)
  -- distinct islands have a positive distance
  obtain ⟨l₀, hl₀⟩ := H'.exists_system
  obtain ⟨P₀, S⟩ := hl₀ c
  obtain ⟨ρ, hρ, hdist⟩ := S.exists_dist
  have hsmall : ∀ (e : Fin k'), ∀ ε > 0, ∃ θ₁ > 0, ∀ τ : ℝ → ℂ, Begins τ m → Tendsto (fun t => infDist ((P' ∘ uncayley) (τ t)) (I e)) (𝓝[>] 0) (𝓝 0) → ∀ z ∈ sector m θ₁, infDist ((P' ∘ uncayley) z) (I e) < ε := fun e ε hε =>
    collar_over_island (b := b) H' hP' hR hKc hKn hf he hfib hm e hε
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  have t1 : Tendsto (fun t => infDist ((P' ∘ uncayley) (σ t)) (I c)) (𝓝[>] 0) (𝓝 0) := hγ.first.congr' (by filter_upwards [hI] with t ht; rw [l1.eq t ht])
  have t2 : Tendsto (fun t => infDist ((P' ∘ uncayley) (rev σ t)) (I d)) (𝓝[>] 0) (𝓝 0) := hγ.last.congr' (by filter_upwards [hI] with t ht; rw [l1.reverse.eq t ht])
  -- so the two islands are one
  have hcd' : c = d := by
    by_contra hne
    obtain ⟨θ₁, hθ₁, g1⟩ := hsmall c (ρ / 3) (by positivity)
    obtain ⟨θ₂, hθ₂, g2⟩ := hsmall d (ρ / 3) (by positivity)
    obtain ⟨z, hz⟩ := sector_nonempty m (lt_min hθ₁ hθ₂)
    obtain ⟨p, hp, hp'⟩ := (infDist_lt_iff (H'.nonempty c)).1 (g1 σ c1 t1 z (sector_mono m (min_le_left _ _) hz))
    obtain ⟨q, hq, hq'⟩ := (infDist_lt_iff (H'.nonempty d)).1 (g2 _ c2 t2 z (sector_mono m (min_le_right _ _) hz))
    have h3 := hdist c d hne p hp q hq
    have h4 := dist_triangle_left p q ((P' ∘ uncayley) z)
    linarith
  subst hcd'
  refine ⟨rfl, P', Pa' c, m', n', hP', H'.ringCov c, ⟨σ, l1, hm', hn', b1, b2⟩, ?_⟩
  -- and the two marks have a common point in small collars
  obtain ⟨l', r1'⟩ := (H'.ringCov c).ring
  obtain ⟨θ₀, hθ₀, hsec⟩ := exists_sector hP'.cov (H'.ringCov c).cov hP'.isOpen hP'.conn r1'
  obtain ⟨θ₃, hθ₃, hsep⟩ := r1'.sep
  set θ := min θ₀ θ₃ with hθ
  have hθ0 : 0 < θ := lt_min hθ₀ hθ₃
  obtain ⟨ε, hε, g1⟩ := hsec θ ⟨hθ0, min_le_left _ _⟩
  obtain ⟨θ₁, hθ₁, g2⟩ := hsmall c ε hε
  obtain ⟨q, hq, -, g3⟩ := g1 (sector m θ₁) (hs m θ₁) (isPreconnected_sector _ _) (sector_nonempty m hθ₁) (g2 σ c1 t1)
  obtain ⟨t, t3, t4⟩ := ((c1 θ₁ hθ₁).and (b1 θ hθ0)).exists
  obtain ⟨s, s3, s4⟩ := ((c2 θ₁ hθ₁).and (b2 θ hθ0)).exists
  have e1 : sector m' θ = sector n' θ := (g3 m' hm' ⟨_, t3, t4⟩).trans (g3 n' hn' ⟨_, s3, s4⟩).symm
  have hsep' : ∀ z ∈ upper, ∀ w ∈ upper, arg z < θ → arg w < θ → (Pa' c ∘ uncayley) z = (Pa' c ∘ uncayley) w → arg z = arg w := fun z hz w hw h1 h2 => hsep z hz w hw (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _))
  have key : ∀ {q q' : Moebius}, Coord P' (Pa' c) q → Coord P' (Pa' c) q' → sector q θ = sector q' θ → ∀ τ, Begins τ q → Begins τ q' := fun {q q'} h h' hs τ hτ θ' hθ' => by
    filter_upwards [hτ (min θ' θ) (lt_min hθ' hθ0)] with t ht
    rw [sector_eq_of_eq hsep' h h' hs (lt_min hθ' hθ0) (min_le_right _ _)] at ht
    exact sector_mono q' (min_le_left _ _) ht
  exact fun τ => ⟨key hm' hn' e1 τ, key hn' hm' e1.symm τ⟩

/-- **The stable system.** `Y t` are the domains without the holes `K`, `Y' t` lies over `Y t` by `f`, inside `Y (t + 1)`, with the islands `I c` as holes. The thresholds grow fast enough. Then there is a time `t ≤ 27 k` such that every class of `Y t` of width more than `M t` contains a simple arc in `Y (t + 1)` all whose pieces between the islands are trivial, or have images that are not trivial and belong to classes of `Y t` of width more than `M t`. -/
theorem exists_stable_system {k k' : ℕ} {K : Fin k → Set ℂ} {I : Fin k' → Set ℂ} {b : Fin k' → Fin k} {Y Y' E E' : ℕ → Set ℂ} {z z' : ℕ → ℂ} {P P' : ℕ → ℂ → ℂ} {Pa : ℕ → Fin k → ℂ → ℂ} {Pa' : ℕ → Fin k' → ℂ → ℂ} {f : ℂ → ℂ}
    (H : ∀ t, HoledDomain (Y t) (E t) K (z t) (Pa t)) (hP : ∀ t, Dom (Y t) (P t)) (H' : ∀ t, HoledDomain (Y' t) (E' t) I (z' t) (Pa' t)) (hP' : ∀ t, Dom (Y' t) (P' t))
    (hsub : ∀ s t, s ≤ t → Y t ⊆ Y s) (hesc : ∀ s t, s ≤ t → Escapes (Y s) (Y t)) (hfar : ∀ s t, s ≤ t → ∀ i, ∃ ε > 0, ∀ y ∈ Y s, infDist y (K i) < ε → y ∈ Y t)
    (hf : Continuous f) (he : ∀ t, ∀ w ∈ ball (0 : ℂ) 1, f (P' t w) = P t w) (hfI : ∀ c, MapsTo f (I c) (K (b c))) (hfib : ∀ i y, f y ∈ K i → ∃ c, b c = i ∧ y ∈ I c)
    {M : ℕ → ℝ≥0∞} (hM0 : (27 * k + 1 : ℕ) * ENNReal.ofReal (81 * Real.pi) + ENNReal.ofReal classError ≤ M 0) (hM : ∀ t, (27 * k' : ℕ) * (M t + ENNReal.ofReal (81 * Real.pi)) + ENNReal.ofReal classError ≤ M (t + 1)) (hMm : Monotone M) :
    ∃ t ≤ 27 * k, ∀ (i j : Fin k) (δ : ℝ → ℂ), IsPath (Y t) (K i) (K j) δ → (i = j → ¬ Trivial (Y t) (K i) δ) → M t < pathWidth (Y t) (K i) (K j) δ →
      ∃ γ, Bridge (Y (t + 1)) (K i) (K j) γ ∧ SameLifts (P 0) (Pa 0 i) (Pa 0 j) γ δ ∧ IsArc (γ '' Icc 0 1) ∧ ∀ (s u : ℝ) (c d : Fin k'), 0 ≤ s → s < u → u ≤ 1 → γ s ∈ I c → γ u ∈ I d → MapsTo γ (Ioo s u) (Y' t) →
        (c = d ∧ Trivial (Y' t) (I c) (piece γ s u)) ∨
          (IsPath (Y t) (K (b c)) (K (b d)) (f ∘ piece γ s u) ∧ (b c = b d → ¬ Trivial (Y t) (K (b c)) (f ∘ piece γ s u)) ∧ M t < pathWidth (Y t) (K (b c)) (K (b d)) (f ∘ piece γ s u)) := by
  obtain ⟨t, ht, hst⟩ := exists_stable_time H hP hsub hesc hMm hM0
  refine ⟨t, ht, fun i j δ hδ hnt hw => ?_⟩
  have hR := fun s i => (H s).ringCov i
  -- triviality is the same in all the domains
  have htr : ∀ {s : ℕ} {i : Fin k} {δ : ℝ → ℂ}, IsPath (Y s) (K i) (K i) δ → Trivial (Y 0) (K i) δ → Trivial (Y s) (K i) δ := fun {s i δ} h h' => by
    obtain ⟨ε, hε, h1⟩ := hfar 0 s (Nat.zero_le _) i
    exact h'.of_larger (hP 0) (hP s) (hsub 0 s (Nat.zero_le _)) (hesc 0 s (Nat.zero_le _)) (hR 0 i) (hR s i) hε h1 h
  have hpath0 : ∀ {s : ℕ} {i j : Fin k} {δ : ℝ → ℂ}, IsPath (Y s) (K i) (K j) δ → IsPath (Y 0) (K i) (K j) δ := fun {s i j δ} h => ⟨h.cont, h.maps.mono_right (hsub 0 s (Nat.zero_le _)), h.first, h.last⟩
  obtain ⟨δ', h1, h2, h3⟩ := hst i j δ hδ (fun e h => by subst e; exact hnt rfl (htr hδ h)) hw
  have hnt' : i = j → ¬ Trivial (Y (t + 1)) (K i) δ' := fun e h => by
    subst e
    have h4 := h.of_subdomain (hP 0) (hsub 0 (t + 1) (Nat.zero_le _)) (hesc 0 (t + 1) (Nat.zero_le _)) (hR 0 i) (hpath0 h1)
    exact hnt rfl (htr hδ ((h2.trivial_iff (hP 0) (hR 0 i)).1 h4))
  obtain ⟨γ, g1, g2, g3, g4⟩ := exists_good_arc (H (t + 1)) (hP (t + 1)) (H' t) (hP' t) (hP t) (hR t) hf (he t) hfI h1 hnt' ((hM t).trans_lt h3)
  -- the class in the first domain
  have g5 : SameLifts (P 0) (Pa 0 i) (Pa 0 j) γ δ' := by
    obtain ⟨ε₁, hε₁, f1⟩ := hfar 0 (t + 1) (Nat.zero_le _) i
    obtain ⟨ε₂, hε₂, f2⟩ := hfar 0 (t + 1) (Nat.zero_le _) j
    obtain ⟨l₁, r1⟩ := (hR 0 i).ring
    obtain ⟨l₂, r2⟩ := (hR 0 j).ring
    obtain ⟨l₃, r3⟩ := (hR (t + 1) i).ring
    obtain ⟨l₄, r4⟩ := (hR (t + 1) j).ring
    exact (sameLifts_iff (hP 0).cov (hP (t + 1)).cov (hP 0).isOpen (hP (t + 1)).isOpen (hP 0).conn (hP (t + 1)).conn (hsub 0 (t + 1) (Nat.zero_le _)) (hesc 0 (t + 1) (Nat.zero_le _)) (hR 0 i).cov (hR 0 j).cov (hR (t + 1) i).cov (hR (t + 1) j).cov r1 r2 r3 r4 (lt_min hε₁ hε₂)
      (fun y hy h => h.elim (fun h => f1 y hy (h.trans_le (min_le_left _ _))) fun h => f2 y hy (h.trans_le (min_le_right _ _))) g1.maps h1.maps).1 g2
  refine ⟨γ, g1, g5.trans (hP 0).cov (hR 0 i) (hR 0 j) h2, g3, fun s u c d h0 hsu hu1 hs hu hm => ?_⟩
  have hb : Bridge (Y' t) (I c) (I d) (piece γ s u) := g1.piece h0 hsu hu1 hs hu hm
  by_cases htriv : c = d ∧ Trivial (Y' t) (I c) (piece γ s u)
  · exact .inl htriv
  refine .inr ⟨?_, fun e h => htriv (trivial_of_image (H' t) (hP' t) (hP t) (hR t) (H t).compact (H t).nonempty hf (he t) hfI hfib hb.isPath e h), (g4 s u c d h0 hsu hu1 hs hu hm).resolve_left htriv⟩
  -- the image is a path
  have hfm : ∀ y ∈ Y' t, f y ∈ Y t := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := (hP' t).cov.surjOn (hP' t).isOpen (hP' t).conn ⟨0, mem_ball_self one_pos⟩ hy
    rw [he t w hw]; exact (hP t).cov.maps hw
  have hb' : ∀ {A B : Set ℂ} {β : ℝ → ℂ} {e e' : Fin k'}, Bridge (Y' t) (I e) (I e') β → Tendsto (fun x => infDist ((f ∘ β) x) (K (b e))) (𝓝[>] 0) (𝓝 0) := fun {_ _ β e e'} h => by
    have h5 : Tendsto β (𝓝[>] 0) (𝓝 (β 0)) := (h.cont 0 ⟨le_rfl, zero_le_one⟩).mono_left (by
      rw [← nhdsWithin_Ioo_eq_nhdsGT (one_pos : (0 : ℝ) < 1)]; exact nhdsWithin_mono _ Ioo_subset_Icc_self)
    have h6 := (((continuous_infDist_pt (K (b e))).comp hf).tendsto (β 0)).comp h5
    rwa [Function.comp_apply, infDist_zero_of_mem (hfI e h.first)] at h6
  exact ⟨hf.comp_continuousOn hb.isPath.cont, fun x hx => hfm _ (hb.maps hx), hb' (A := ∅) (B := ∅) hb, hb' (A := ∅) (B := ∅) hb.reverse⟩

end

end MLC.Waves
