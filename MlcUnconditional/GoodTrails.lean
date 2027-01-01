import MlcUnconditional.TrailArcs
import MlcUnconditional.PieceChains

/-!
# The chain of the nontrivial pieces of a simple closed arc

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

* `Essential Y' I γ s u`: the piece of `γ` between the times `s` and `u` is not trivial.
* `exists_min_length`: such pieces have a definite length in time.
* **`Bridge.exists_chain`**: they form a finite chain from the island of the beginning of `γ` to that of its end.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

noncomputable section

variable {Y₁ Y' A B E' : Set ℂ} {z' : ℂ} {k' : ℕ} {I : Fin k' → Set ℂ} {Pa' : Fin k' → ℂ → ℂ} {γ : ℝ → ℂ}

/-- The piece between `s` and `u` is not trivial. -/
def Essential (Y' : Set ℂ) (I : Fin k' → Set ℂ) (γ : ℝ → ℂ) (s u : ℝ) : Prop := ¬ ∃ c, γ s ∈ I c ∧ γ u ∈ I c ∧ Trivial Y' (I c) (piece γ s u)

/-- **Pieces that are not trivial have a definite length in time.** -/
theorem exists_min_length (H' : HoledDomain Y' E' I z' Pa') (hγ : ContinuousOn γ (Icc 0 1)) : ∃ η > 0, ∀ s u : ℝ, 0 ≤ s → s < u → u ≤ 1 → (∃ c, γ s ∈ I c) → (∃ c, γ u ∈ I c) → MapsTo γ (Ioo s u) Y' → Essential Y' I γ s u → η ≤ u - s := by
  have h3 := H'.three
  obtain ⟨l, hl⟩ := H'.exists_system
  obtain ⟨P₀, S⟩ := hl ⟨0, by omega⟩
  obtain ⟨ρ, hρ, hdist⟩ := S.exists_dist
  choose δ hδ hδt using S.exists_trivial
  have : Nonempty (Fin k') := ⟨⟨0, by omega⟩⟩
  obtain ⟨o, ho⟩ := Finite.exists_min δ
  have hm : 0 < min ρ (δ o) := lt_min hρ (hδ o)
  -- uniform continuity
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hγ) _ hm
  refine ⟨η, hη, fun s u h0 hsu hu1 ⟨c, hc⟩ ⟨d, hd⟩ hmap hess => ?_⟩
  by_contra hlt
  have hclose : ∀ t ∈ Icc s u, dist (γ t) (γ s) < min ρ (δ o) := fun t ht =>
    huc t ⟨h0.trans ht.1, ht.2.trans hu1⟩ s ⟨h0, hsu.le.trans hu1⟩ (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith [ht.2, not_le.1 hlt])
  have hcd : c = d := by
    by_contra hne
    have h4 := hdist c d hne _ hc _ hd
    have h5 := hclose u ⟨hsu.le, le_rfl⟩
    rw [dist_comm] at h5
    exact absurd (h5.trans_le (min_le_left _ _)) (not_lt.2 h4)
  subst hcd
  refine hess ⟨c, hc, hd, hδt c _ ?_ fun t ht => ?_⟩
  · have hpos : 0 < u - s := sub_pos.2 hsu
    have hI : ∀ t ∈ Icc (0 : ℝ) 1, s + (u - s) * t ∈ Icc s u := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hO : ∀ t ∈ Ioo (0 : ℝ) 1, s + (u - s) * t ∈ Ioo s u := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hpc : ContinuousOn (piece γ s u) (Icc 0 1) := hγ.comp (by fun_prop) fun t ht => ⟨h0.trans (hI t ht).1, (hI t ht).2.trans hu1⟩
    -- the ends
    have hend : ∀ {β : ℝ → ℂ}, ContinuousOn β (Icc 0 1) → β 0 ∈ I c → Tendsto (fun t => infDist (β t) (I c)) (𝓝[>] 0) (𝓝 0) := fun {β} hβ h => by
      have h6 : Tendsto β (𝓝[>] 0) (𝓝 (β 0)) := (hβ 0 ⟨le_rfl, zero_le_one⟩).mono_left (by
        rw [← nhdsWithin_Ioo_eq_nhdsGT (one_pos : (0 : ℝ) < 1)]; exact nhdsWithin_mono _ Ioo_subset_Icc_self)
      have h7 := ((continuous_infDist_pt (I c)).tendsto (β 0)).comp h6
      rwa [infDist_zero_of_mem h] at h7
    exact ⟨hpc.mono Ioo_subset_Icc_self, fun t ht => hmap (hO t ht), hend hpc (by simpa [piece] using hc), hend (β := rev (piece γ s u)) (hpc.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by simpa [piece, rev] using hd)⟩
  · have hI : s + (u - s) * t ∈ Icc s u := ⟨by nlinarith [ht.1, sub_pos.2 hsu], by nlinarith [ht.2, sub_pos.2 hsu]⟩
    exact ((infDist_le_dist_of_mem hc).trans_lt (hclose _ hI)).trans_le ((min_le_right _ _).trans (ho c))

/-- **The chain of the pieces that are not trivial.** `Y₁` is the domain of the arc; off the islands it is in `Y'`. -/
theorem Bridge.exists_chain (H' : HoledDomain Y' E' I z' Pa') (hγ : Bridge Y₁ A B γ) (hY : ∀ y ∈ Y₁, y ∉ ⋃ c, I c → y ∈ Y') {a b : Fin k'} (ha : γ 0 ∈ I a) (hb : γ 1 ∈ I b) : ∃ l, Chain γ I (Essential Y' I γ) 0 a b l := by
  obtain ⟨η, hη, h1⟩ := exists_min_length H' hγ.cont
  have hmap : ∀ s u : ℝ, 0 ≤ s → u ≤ 1 → (∀ t ∈ Ioo s u, γ t ∉ ⋃ c, I c) → MapsTo γ (Ioo s u) Y' := fun s u h0 hu1 h t ht => hY _ (hγ.maps ⟨h0.trans_lt ht.1, ht.2.trans_le hu1⟩) (h t ht)
  -- the essential pieces between islands
  set N : ℝ → ℝ → Prop := fun s u => Essential Y' I γ s u ∧ ((∃ c, γ s ∈ I c) ∧ (∃ c, γ u ∈ I c) ∧ ∀ t ∈ Ioo s u, γ t ∉ ⋃ c, I c) with hN
  -- a trivial piece returns to its island
  have hret : ∀ s u c c', 0 ≤ s → s < u → u ≤ 1 → γ s ∈ I c → γ u ∈ I c' → (∀ t ∈ Ioo s u, γ t ∉ ⋃ c, I c) → ¬ N s u → c = c' := by
    intro s u c c' h0 hsu hu1 hc hc' hgap hn
    have h2 : ¬ Essential Y' I γ s u := fun h => hn ⟨h, ⟨c, hc⟩, ⟨c', hc'⟩, hgap⟩
    obtain ⟨d, hd, hd', -⟩ := not_not.1 h2
    have huniq : ∀ {t c c'}, γ t ∈ I c → γ t ∈ I c' → c = c' := fun {t c c'} h h' => by by_contra hne; exact disjoint_left.1 (H'.disj c c' hne) h h'
    exact (huniq hc hd).trans (huniq hd' hc')
  have hlen : ∀ s u, 0 ≤ s → s < u → u ≤ 1 → N s u → η ≤ u - s := fun s u h0 hsu hu1 hn => h1 s u h0 hsu hu1 hn.2.1 hn.2.2.1 (hmap s u h0 hu1 hn.2.2.2) hn.1
  obtain ⟨l, hl⟩ := MLC.Waves.exists_chain hγ.cont (fun c => (H'.compact c).isClosed) H'.disj hb hret hη hlen ⟨le_rfl, zero_le_one⟩ ha
  exact ⟨l, hl.imp fun s u h => h.1⟩

end

end MLC.Waves
