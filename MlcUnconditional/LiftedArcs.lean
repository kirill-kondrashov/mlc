import MlcUnconditional.Reachable
import MlcUnconditional.StableSystem

/-!
# The two lifts of an arc of a system

For stage 7 of `docs/plans/bounded_satellites.md`; the vertical arcs of `docs/independent`, Sections 10 and 11. No code of Kurik, no result of Jaswal.

`P'` covers the domain `Y'` over `Y`, with `f ∘ P' = P`; the holes of `Y'` are the islands `I c`, the components of the preimages of the holes `K a` of `Y`.

* **`exists_island_of_mark`**: over a mark at the hole `K a` for `P` the map `P'` comes to one island.
* `begins_of_begins`: the marks of `P` at `K a` are marks of `P'` at this island.
* **`sameLifts_of_image`**: two paths in `Y'` with images of one class, whose lifts begin and end at the same marks, are of one class.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

noncomputable section

variable {P P' f : ℂ → ℂ} {Y Y' : Set ℂ} {m m' n n' : Moebius} {k k' : ℕ} {E' : Set ℂ} {z' : ℂ} {K : Fin k → Set ℂ} {I : Fin k' → Set ℂ} {Pa : Fin k → ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} {b : Fin k' → Fin k} {a : Fin k} {σ : ℝ → ℂ}

/-- **Over a mark there is one island.** -/
theorem exists_island_of_mark (H' : HoledDomain Y' E' I z' Pa') (hP' : Dom Y' P') (hR : ∀ i, RingCov Y (K i) (Pa i)) (hKc : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) (hf : Continuous f) (he : ∀ z ∈ ball (0 : ℂ) 1, f (P' z) = P z) (hfib : ∀ i y, f y ∈ K i → ∃ c, b c = i ∧ y ∈ I c)
    (hm : Coord P (Pa a) m) : ∃ c, b c = a ∧ ∀ ε > 0, ∃ θ > 0, ∀ z ∈ sector m θ, infDist ((P' ∘ uncayley) z) (I c) < ε := by
  classical
  have hs : ∀ θ, sector m θ ⊆ upper := fun θ => by rintro _ ⟨z, hz, rfl⟩; exact Moebius.onPlane_im hz.1
  obtain ⟨l, r1⟩ := (hR a).ring
  have h3 := H'.three
  obtain ⟨l₀, hl₀⟩ := H'.exists_system
  obtain ⟨P₀, S⟩ := hl₀ ⟨0, by omega⟩
  obtain ⟨ρ, hρ, hdist⟩ := S.exists_dist
  -- small collars are near the islands over `K a`
  have hnear : ∀ ε > 0, ∃ θ > 0, ∀ z ∈ sector m θ, ∃ c, b c = a ∧ infDist ((P' ∘ uncayley) z) (I c) < ε := by
    intro ε hε
    obtain ⟨η, hη, h1⟩ : ∃ η > 0, ∀ y ∈ Y', infDist (f y) (K a) < η → ∃ c, b c = a ∧ infDist y (I c) < ε := by
      obtain ⟨R, hRb⟩ := H'.pieces.bounded.subset_closedBall 0
      set W := closedBall (0 : ℂ) R ∩ ⋂ g ∈ {g | b g = a}, {y | ε ≤ infDist y (I g)} with hW
      have hWc : IsCompact W := (isCompact_closedBall _ _).inter_right (isClosed_biInter fun g _ => isClosed_le continuous_const (continuous_infDist_pt _))
      have hin : ∀ y ∈ Y', (∀ g, b g = a → ε ≤ infDist y (I g)) → y ∈ W := fun y hy h => ⟨hRb hy, mem_iInter₂.2 h⟩
      rcases W.eq_empty_or_nonempty with h0 | h0
      · refine ⟨1, one_pos, fun y hy _ => ?_⟩
        by_contra hno
        push Not at hno
        have := hin y hy hno; rw [h0] at this; exact this
      · obtain ⟨y₀, hy₀, hmin⟩ := hWc.exists_isMinOn h0 ((continuous_infDist_pt (K a)).comp hf).continuousOn
        refine ⟨infDist (f y₀) (K a), ((hKc a).isClosed.notMem_iff_infDist_pos (hKn a)).1 fun h => ?_, fun y hy h => ?_⟩
        · obtain ⟨g, hg1, hg⟩ := hfib a y₀ h
          have : ε ≤ infDist y₀ (I g) := mem_iInter₂.1 hy₀.2 g hg1
          rw [infDist_zero_of_mem hg] at this; linarith
        · by_contra hno
          push Not at hno
          exact absurd h (not_lt.2 (hmin (hin y hy hno)))
    obtain ⟨θ, hθ, h2⟩ := exists_low_near r1 hη
    refine ⟨θ, hθ, ?_⟩
    rintro _ ⟨w, ⟨hw, hwa⟩, rfl⟩
    refine h1 _ (hP'.cov.halfPlane.2.1 (Moebius.onPlane_im hw)) ?_
    have := h2 w hw hwa
    rw [← hm w hw] at this
    rwa [Function.comp_apply, he _ (uncayley_mem (Moebius.onPlane_im hw))]
  -- two islands are not near one point
  have huniq : ∀ {y : ℂ} {c c' : Fin k'}, infDist y (I c) < ρ / 3 → infDist y (I c') < ρ / 3 → c = c' := fun {y c c'} h h' => by
    by_contra hne
    obtain ⟨p, hp, hp'⟩ := (infDist_lt_iff (H'.nonempty c)).1 h
    obtain ⟨q, hq, hq'⟩ := (infDist_lt_iff (H'.nonempty c')).1 h'
    have h3 := hdist c c' hne p hp q hq
    have h4 := dist_triangle_left p q y
    linarith
  obtain ⟨θ₀, hθ₀, h1⟩ := hnear (ρ / 3) (by positivity)
  obtain ⟨z₀, hz₀⟩ := sector_nonempty m hθ₀
  obtain ⟨c, hc, hc'⟩ := h1 z₀ hz₀
  -- the image of the collar is connected
  have hall : ∀ z ∈ sector m θ₀, infDist ((P' ∘ uncayley) z) (I c) < ρ / 3 := by
    have hcon : IsPreconnected ((P' ∘ uncayley) '' sector m θ₀) := (isPreconnected_sector m θ₀).image _ (hP'.cov.halfPlane.1.continuousOn.mono (hs θ₀))
    have hUo : ∀ g, IsOpen {y | infDist y (I g) < ρ / 3} := fun g => isOpen_lt (continuous_infDist_pt _) continuous_const
    have hne' : (((P' ∘ uncayley) '' sector m θ₀) ∩ {y | infDist y (I c) < ρ / 3}).Nonempty := ⟨_, ⟨z₀, hz₀, rfl⟩, hc'⟩
    have hsub : (P' ∘ uncayley) '' sector m θ₀ ⊆ {y | infDist y (I c) < ρ / 3} := hcon.subset_left_of_subset_union (hUo c) (isOpen_biUnion fun g (_ : g ∈ {g | g ≠ c}) => hUo g) (disjoint_left.2 fun y hy hy' => by
      obtain ⟨g, hg, hyg⟩ := mem_iUnion₂.1 hy'
      exact hg (huniq hyg hy)) (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨g, -, hg⟩ := h1 z hz
      by_cases h : g = c
      · subst h; exact .inl hg
      · exact .inr (mem_iUnion₂.2 ⟨g, h, hg⟩)) hne'
    exact fun z hz => hsub ⟨z, hz, rfl⟩
  refine ⟨c, hc, fun ε hε => ?_⟩
  obtain ⟨θ, hθ, h2⟩ := hnear (min ε (ρ / 3)) (lt_min hε (by positivity))
  refine ⟨min θ θ₀, lt_min hθ hθ₀, fun z hz => ?_⟩
  obtain ⟨g, -, hg⟩ := h2 z (sector_mono m (min_le_left _ _) hz)
  have e : g = c := huniq (hg.trans_le (min_le_right _ _)) (hall z (sector_mono m (min_le_right _ _) hz))
  rw [← e]; exact hg.trans_le (min_le_left _ _)

/-- **Marks for `P` are marks for `P'`.** If one path begins at the mark `m` for `P` and at the mark `m'` for `P'`, every path that begins at `m` begins at `m'`. -/
theorem begins_of_begins (H' : HoledDomain Y' E' I z' Pa') (hP' : Dom Y' P') {c : Fin k'} (hc : ∀ ε > 0, ∃ θ > 0, ∀ z ∈ sector m θ, infDist ((P' ∘ uncayley) z) (I c) < ε) (hm' : Coord P' (Pa' c) m') (b1 : Begins σ m) (b2 : Begins σ m') {τ : ℝ → ℂ} (hτ : Begins τ m) : Begins τ m' := by
  obtain ⟨l', r1'⟩ := (H'.ringCov c).ring
  obtain ⟨θ₀, hθ₀, hsec⟩ := MLC.Waves.exists_sector hP'.cov (H'.ringCov c).cov hP'.isOpen hP'.conn r1'
  intro θ hθ
  set θ₂ := min θ θ₀ with hθ₂
  have hθ₂0 : 0 < θ₂ := lt_min hθ hθ₀
  obtain ⟨ε, hε, g1⟩ := hsec θ₂ ⟨hθ₂0, min_le_right _ _⟩
  obtain ⟨θ₁, hθ₁, g2⟩ := hc ε hε
  obtain ⟨q, hq, g0, g3⟩ := g1 (sector m θ₁) (by rintro _ ⟨z, hz, rfl⟩; exact Moebius.onPlane_im hz.1) (isPreconnected_sector _ _) (sector_nonempty m hθ₁) g2
  obtain ⟨t, t3, t4⟩ := ((b1 θ₁ hθ₁).and (b2 θ₂ hθ₂0)).exists
  have e1 : sector m' θ₂ = sector q θ₂ := g3 m' hm' ⟨_, t3, t4⟩
  filter_upwards [hτ θ₁ hθ₁] with t ht
  exact sector_mono m' (min_le_left _ _) (by rw [e1]; exact g0 ht)

/-- A given lift has marks. -/
theorem IsLift.exists_marks {γ : ℝ → ℂ} {A B : Set ℂ} {P₁ P₂ : ℂ → ℂ} (hP : Dom Y P) (hA : RingCov Y A P₁) (hB : RingCov Y B P₂) (hγ : IsPath Y A B γ) (l : IsLift P γ σ) : ∃ m n, Coord P P₁ m ∧ Coord P P₂ n ∧ Begins σ m ∧ Begins (rev σ) n := by
  obtain ⟨m, n, σ₂, l3, hm, hn, b3, b4⟩ := exists_hasMarks hP hA hB hγ
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨g, g1, g2, -⟩ := hP.cov.halfPlane.2.2.2 _ (l3.maps hhalf) _ (l.maps hhalf) ((l3.eq _ hhalf).trans (l.eq _ hhalf).symm)
  have l4 : IsLift P γ (g.onPlane ∘ σ₂) := ⟨(Branch.onPlane_diff g).continuousOn.comp l3.cont l3.maps, fun t ht => Moebius.onPlane_im (l3.maps ht), fun t ht => (g2 _ (l3.maps ht)).trans (l3.eq t ht)⟩
  have h1 : EqOn (g.onPlane ∘ σ₂) σ (Ioo 0 1) := l4.eqOn hP.cov l hhalf g1
  exact ⟨g.comp m, g.comp n, hm.deck g2, hn.deck g2, (b3.moebius g).congr_path h1, (b4.moebius g).congr_path (rev_eqOn h1)⟩

/-- **A path whose image is of the class of a path `δ` of `Y`** is of the class of a lift of `δ`. -/
theorem exists_lifted_path (hP : Dom Y P) (H' : HoledDomain Y' E' I z' Pa') (hP' : Dom Y' P') (hR : ∀ i, RingCov Y (K i) (Pa i)) (hKc : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) (hf : Continuous f) (he : ∀ z ∈ ball (0 : ℂ) 1, f (P' z) = P z) (hfib : ∀ i y, f y ∈ K i → ∃ c, b c = i ∧ y ∈ I c)
    {c d : Fin k'} {β δ : ℝ → ℂ} (hβ : IsPath Y' (I c) (I d) β) (hfβ : IsPath Y (K (b c)) (K (b d)) (f ∘ β)) (h : SameLifts P (Pa (b c)) (Pa (b d)) (f ∘ β) δ) : ∃ β', IsPath Y' (I c) (I d) β' ∧ SameLifts P' (Pa' c) (Pa' d) β' β ∧ ∀ t ∈ Ioo (0 : ℝ) 1, f (β' t) = δ t := by
  obtain ⟨m', n', σ, l1, hm', hn', b1, b2⟩ := exists_hasMarks hP' (H'.ringCov c) (H'.ringCov d) hβ
  have hle : ∀ z ∈ upper, f ((P' ∘ uncayley) z) = (P ∘ uncayley) z := fun z hz => he _ (uncayley_mem hz)
  have l2 : IsLift P (f ∘ β) σ := ⟨l1.cont, l1.maps, fun t ht => by rw [← hle _ (l1.maps ht), l1.eq t ht]; rfl⟩
  obtain ⟨m, n, hm, hn, b3, b4⟩ := l2.exists_marks hP (hR _) (hR _) hfβ
  obtain ⟨σ₂, l3, b5, b6⟩ := h.symm.lift_to hP.cov (hR _) (hR _) l2 hm hn b3 b4
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  -- the island over a mark is the one of `β`
  have hisl : ∀ {q : Moebius} {e : Fin k'} {τ : ℝ → ℂ}, Coord P (Pa (b e)) q → Begins τ q → Tendsto (fun t => infDist ((P' ∘ uncayley) (τ t)) (I e)) (𝓝[>] 0) (𝓝 0) → ∀ ε > 0, ∃ θ > 0, ∀ z ∈ sector q θ, infDist ((P' ∘ uncayley) z) (I e) < ε := by
    intro q e τ hq hτ hl
    obtain ⟨g, -, hg⟩ := exists_island_of_mark (b := b) H' hP' hR hKc hKn hf he hfib hq
    suffices hge : g = e by rw [← hge]; exact hg
    by_contra hne
    have h3 := H'.three
    obtain ⟨l₀, hl₀⟩ := H'.exists_system
    obtain ⟨P₀, S⟩ := hl₀ ⟨0, by omega⟩
    obtain ⟨ρ, hρ, hdist⟩ := S.exists_dist
    obtain ⟨θ, hθ, h4⟩ := hg (ρ / 3) (by positivity)
    obtain ⟨t, t1, t2⟩ := ((hτ θ hθ).and (hl.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ρ / 3)))).exists
    obtain ⟨p, hp, hp'⟩ := (infDist_lt_iff (H'.nonempty g)).1 (h4 _ t1)
    obtain ⟨r, hr, hr'⟩ := (infDist_lt_iff (H'.nonempty e)).1 t2
    have h5 := hdist g e hne p hp r hr
    have h6 := dist_triangle_left p r ((P' ∘ uncayley) (τ t))
    linarith
  have c1 := hisl hm b3 (hβ.first.congr' (by filter_upwards [hI] with t ht; rw [l1.eq t ht]))
  have c2 := hisl hn b4 (hβ.last.congr' (by filter_upwards [hI] with t ht; rw [l1.reverse.eq t ht]))
  have b7 : Begins σ₂ m' := begins_of_begins H' hP' c1 hm' b3 b1 b5
  have b8 : Begins (rev σ₂) n' := begins_of_begins H' hP' c2 hn' b4 b2 b6
  have hlift : IsLift P' ((P' ∘ uncayley) ∘ σ₂) σ₂ := ⟨l3.cont, l3.maps, fun _ _ => rfl⟩
  have hlim : ∀ {q : Moebius} {e : Fin k'} {τ : ℝ → ℂ}, (∀ ε > 0, ∃ θ > 0, ∀ z ∈ sector q θ, infDist ((P' ∘ uncayley) z) (I e) < ε) → Begins τ q → Tendsto (fun t => infDist ((P' ∘ uncayley) (τ t)) (I e)) (𝓝[>] 0) (𝓝 0) := by
    intro q e τ h1 h2
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨θ, hθ, h3⟩ := h1 ε hε
    filter_upwards [h2 θ hθ] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]; exact h3 _ ht
  exact ⟨(P' ∘ uncayley) ∘ σ₂, ⟨hP'.cov.halfPlane.1.continuousOn.comp l3.cont l3.maps, fun t ht => hP'.cov.halfPlane.2.1 (l3.maps ht), hlim c1 b5, hlim c2 b6⟩, ⟨σ₂, σ, m', n', hlift, l1, hm', hn', b7, b1, b8, b2⟩, fun t ht => (hle _ (l3.maps ht)).trans (l3.eq t ht)⟩

/-- **Two lifts under a quadratic map differ by a sign.** -/
theorem eq_or_neg_of_lifts {c : ℂ} {β e : ℝ → ℂ} (h1 : ContinuousOn β (Ioo 0 1)) (h2 : ContinuousOn e (Ioo 0 1)) (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, e t ≠ 0) (h : ∀ t ∈ Ioo (0 : ℝ) 1, MLC.Quadratic.fc c (β t) = MLC.Quadratic.fc c (e t)) : (∀ t ∈ Ioo (0 : ℝ) 1, β t = e t) ∨ ∀ t ∈ Ioo (0 : ℝ) 1, β t = -e t := by
  have hsq : ∀ t ∈ Ioo (0 : ℝ) 1, β t = e t ∨ β t = -e t := fun t ht => by
    have := h t ht
    rw [MLC.Quadratic.fc_eq, MLC.Quadratic.fc_eq] at this
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (add_right_cancel this)
  set q : ℝ → ℂ := fun t => β t / e t with hq
  have hqc : ContinuousOn q (Ioo 0 1) := h1.div h2 h0
  have hq1 : ∀ t ∈ Ioo (0 : ℝ) 1, q t = 1 ∨ q t = -1 := fun t ht => (hsq t ht).imp (fun h => by simp only [hq]; rw [h, div_self (h0 t ht)]) fun h => by simp only [hq]; rw [h, neg_div, div_self (h0 t ht)]
  have hpre : IsPreconnected (q '' Ioo 0 1) := isPreconnected_Ioo.image _ hqc
  have hor : q '' Ioo 0 1 ⊆ {1} ∨ q '' Ioo 0 1 ⊆ {-1} := isPreconnected_iff_subset_of_disjoint_closed.1 hpre {1} {-1} isClosed_singleton isClosed_singleton (by rintro _ ⟨t, ht, rfl⟩; exact hq1 t ht) (by
    have : ({1} : Set ℂ) ∩ {-1} = ∅ := by rw [singleton_inter_eq_empty]; norm_num
    rw [this, inter_empty])
  refine hor.imp (fun h t ht => ?_) fun h t ht => ?_
  · have h3 : β t / e t = 1 := h ⟨t, ht, rfl⟩
    exact (div_eq_one_iff_eq (h0 t ht)).1 h3
  · have h3 : β t / e t = -1 := h ⟨t, ht, rfl⟩
    rw [div_eq_iff (h0 t ht)] at h3; rw [h3]; ring

end

end MLC.Waves
