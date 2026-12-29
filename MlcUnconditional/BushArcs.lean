import MlcUnconditional.AnnularTheorem
import MlcUnconditional.PrimitiveTheorem
import Mlc.Foundations.FQcSubarc

/-!
# The arcs that leave a bush of a primitive level

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, the first part of the proof of the corollary on discs. No code of Kurik, no result of Jaswal.

* `exists_simple`: an arc of finite length that leaves the bush contains a simple one with the same ends.
* `exists_vertical`: a simple arc that leaves the smaller surface contains a vertical arc.
* **`PrimLevel.leaving_le`**: the width of the arcs that leave the bush `K i` is at most `V + 27 k (M + 81 π)` and the sum of the widths of the classes at `K i`.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

/-- **A simple subarc.** -/
lemma exists_simple {Y : Set ℂ} {γ : ℝ → ℂ} (h1 : ContinuousOn γ (Icc 0 1)) (h2 : MapsTo γ (Ioo 0 1) Y) (hne : γ 0 ≠ γ 1) (hf : μH[1] (γ '' Icc 0 1) ≠ ⊤) :
    ∃ δ : ℝ → ℂ, ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧ δ 0 = γ 0 ∧ δ 1 = γ 1 ∧ MapsTo δ (Ioo 0 1) Y ∧ δ '' Icc 0 1 ⊆ γ '' Icc 0 1 := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨δ, d1, d2, d3, d4, d5⟩ := MLC.Foundations.Qc.exists_rectifiable_simple_subarc h1 hf ⟨0, m0, rfl⟩ ⟨1, m1, rfl⟩ hne
  refine ⟨δ, d1.1.1, d2, d3, d4, fun t ht => ?_, d5⟩
  obtain ⟨s, hs, e⟩ := d5 ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  rcases eq_or_lt_of_le hs.1 with h | h
  · exact absurd (d2 (Ioo_subset_Icc_self ht) m0 (by rw [← e, ← h, d3])) ht.1.ne'
  rcases eq_or_lt_of_le hs.2 with h' | h'
  · exact absurd (d2 (Ioo_subset_Icc_self ht) m1 (by rw [← e, h', d4])) ht.2.ne
  rw [← e]; exact h2 ⟨h, h'⟩

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {Δ Γ : Set ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k}

/-- **An arc that does not stay in the smaller surface contains a vertical arc.** -/
lemma Nest.exists_vertical (H : Nest ω c Δ Γ K next) {t₁ : ℕ} (ht₁ : 0 < t₁) {i : Fin k} {δ : ℝ → ℂ} (h1 : ContinuousOn δ (Icc 0 1)) (h2 : InjOn δ (Icc 0 1)) (h3 : δ 0 ∈ K i) (h4 : MapsTo δ (Ioo 0 1) (tsurf ω c Δ K 0)) (h5 : δ 1 ∉ Δ ∨ ∃ j, δ 1 ∈ K j)
    (h6 : ¬ (MapsTo δ (Ioo 0 1) (tsurf ω c Δ K t₁) ∧ ∃ j, δ 1 ∈ K j)) : ∃ T ∈ vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K t₁) (K i), T ⊆ δ '' Icc 0 1 := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set A : Set ℝ := Icc 0 1 ∩ δ ⁻¹' (foldDisc ω c Δ t₁)ᶜ with hA
  have hAc : IsClosed A := h1.preimage_isClosed_of_isClosed isClosed_Icc (H.tower.isOpen_disc t₁).isClosed_compl
  have hAn : A.Nonempty := by
    rcases h5 with h | h
    · exact ⟨1, m1, fun h' => h (H.tower.disc_anti (Nat.zero_le t₁) h')⟩
    · by_contra hno
      refine h6 ⟨fun t ht => ⟨?_, (h4 ht).2⟩, h⟩
      by_contra h7
      exact hno ⟨t, Ioo_subset_Icc_self ht, h7⟩
  have hAb : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  set s := sInf A with hs
  have hsA : s ∈ A := hAc.csInf_mem hAn hAb
  have hlt : ∀ t ∈ Icc (0 : ℝ) 1, t < s → δ t ∈ foldDisc ω c Δ t₁ := fun t ht hts => by
    by_contra h; exact absurd (csInf_le hAb (show t ∈ A from ⟨ht, h⟩)) (not_le.2 hts)
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hsA.1.1 fun h => ?_
    have := hsA.2; rw [← h] at this; exact this (H.sub_disc t₁ i h3)
  have hs1 : s < 1 := by
    refine lt_of_le_of_ne hsA.1.2 fun h => ?_
    rcases h5 with h5 | ⟨j, h5⟩
    · -- the end would be in the closure of the domain
      have h8 : Tendsto δ (𝓝[<] 1) (𝓝 (δ 1)) := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT one_pos]; exact (h1 1 m1).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
      refine h5 (H.inner (mem_closure_of_tendsto h8 ?_))
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using H.tower.disc_anti (show 1 ≤ t₁ from ht₁) (hlt t (Ioo_subset_Icc_self ht) (h ▸ ht.2))
    · have h7 := hsA.2; rw [h] at h7; exact h7 (H.sub_disc t₁ j h5)
  have hm : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → s * t ∈ Icc (0 : ℝ) 1 := fun {t} ht => ⟨mul_nonneg hs0.le ht.1, by nlinarith [ht.2]⟩
  have hm' : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → s * t ∈ Ioo (0 : ℝ) 1 ∧ s * t < s := fun {t} ht => ⟨⟨mul_pos hs0 ht.1, by nlinarith [ht.2, ht.1]⟩, by nlinarith [ht.2]⟩
  refine ⟨(fun t => δ (s * t)) '' Icc 0 1, ⟨fun t => δ (s * t), h1.comp (by fun_prop) fun t ht => hm ht, by simpa using h3, fun t ht => ?_, ?_, fun a ha b hb e => ?_, rfl⟩, ?_⟩
  · exact ⟨hlt _ (Ioo_subset_Icc_self (hm' ht).1) (hm' ht).2, (h4 (hm' ht).1).2⟩
  · show δ (s * 1) ∈ _
    rw [mul_one]
    exact ⟨h4 ⟨hs0, hs1⟩, fun h => hsA.2 h.1⟩
  · exact mul_left_cancel₀ hs0.ne' (h2 (hm (Ioo_subset_Icc_self ha)) (hm (Ioo_subset_Icc_self hb)) e)
  · rintro _ ⟨t, ht, rfl⟩; exact ⟨s * t, hm ht, rfl⟩

namespace PrimLevel

variable {P₀ P₁ : ℂ → ℂ} {Pa : Fin k → ℂ → ℂ} {l : Fin (k + 1) → ℝ} {t n : ℕ} {M : ℝ≥0∞} {q : Fin n → Fin k × Fin k × (ℝ → ℂ)} {L N : Fin n → Seg} {xs ys : Fin n → ℝ} {N₀ : ℕ} {E : Set ℂ} {U : Bool → Set ℂ} {e : ZMod k → Fin k}
variable (D : PrimLevel ω c Δ Γ K next P₀ P₁ Pa l t M q L N xs ys N₀ E U e)
include D

/-- **The arcs that leave a bush.** -/
theorem leaving_le {t₁ : ℕ} (ht : t ≤ t₁) (ht₁ : 0 < t₁) (i : Fin k) :
    width (leaving (tsurf ω c Δ K 0) Δᶜ K i) ≤ width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K t₁) (K i)) + ((27 * k : ℕ) * (M + ENNReal.ofReal (81 * Real.pi)) + atBush ω c Δ K P₀ q xs ys i) := by
  classical
  obtain ⟨z₁, Pa₁, H₁⟩ := D.nest.exists_holed t
  set 𝒢 : Fin n → Set (Set ℂ) := fun a => {T | ∃ γ', InjOn γ' (Ioo 0 1) ∧ SameLifts P₀ (Pa (q a).1) (Pa (q a).2.1) γ' (arcPath P₀ xs ys a) ∧ γ' '' Ioo 0 1 ⊆ T} with h𝒢
  set 𝒩 : Set (Set ℂ) := {T | ∃ (i j : Fin k) (γ : ℝ → ℂ), Bridge (tsurf ω c Δ K t) (K i) (K j) γ ∧ (i = j → ¬ Trivial (tsurf ω c Δ K t) (K i) γ) ∧ pathWidth (tsurf ω c Δ K t) (K i) (K j) γ ≤ M ∧ T = γ '' Icc 0 1} with h𝒩
  have hG : ∀ a, width (𝒢 a) ≤ pw ω c Δ K P₀ q xs ys a := fun a => width_class_le D.frame.dom (D.frame.ring _) (D.frame.ring _) (D.frame.path a)
  have hsum : width (⋃ a ∈ Finset.univ.filter (fun a => (q a).1 = i ∨ (q a).2.1 = i), 𝒢 a) ≤ atBush ω c Δ K P₀ q xs ys i := (width_biUnion_le _ _).trans (Finset.sum_le_sum fun a _ => hG a)
  refine le_trans ?_ ((width_union_le _ _).trans (add_le_add le_rfl ((width_union_le _ _).trans (add_le_add (H₁.width_narrow_le M) hsum))))
  -- arcs of infinite length do not matter
  obtain ⟨R, hR⟩ := D.nest.tower.bounded.closure.subset_closedBall 0
  have hbd : ∀ T ∈ leaving (tsurf ω c Δ K 0) Δᶜ K i, T ⊆ closedBall 0 R := by
    rintro _ ⟨γ, g1, g2, g3, g4, rfl⟩
    refine Subset.trans ?_ hR
    rw [← closure_Ioo (zero_ne_one' ℝ)] at g1 ⊢
    exact g1.image_closure.trans (closure_mono (image_subset_iff.2 fun y hy => (g3 hy).1))
  have hsplit : leaving (tsurf ω c Δ K 0) Δᶜ K i ⊆ {T | T ∈ leaving (tsurf ω c Δ K 0) Δᶜ K i ∧ μH[1] T ≠ ⊤} ∪ {T | T ⊆ closedBall 0 R ∧ μH[1] T = ⊤} := fun T hT => by
    by_cases h : μH[1] T = ⊤
    · exact .inr ⟨hbd T hT, h⟩
    · exact .inl ⟨hT, h⟩
  refine (width_mono hsplit).trans ((width_union_le _ _).trans ?_)
  rw [width_infinite_length isBounded_closedBall measurableSet_closedBall, add_zero]
  refine width_le_of_overflow ?_
  rintro _ ⟨⟨γ, g1, g2, g3, g4, rfl⟩, hf⟩ -
  have hne : γ 0 ≠ γ 1 := fun h => by
    rw [h] at g2
    rcases g4 with g4 | ⟨j, hj, g4⟩
    · exact g4 (D.nest.inD i g2)
    · exact disjoint_left.1 (D.cyc.disj j i hj) g4 g2
  obtain ⟨δ, d1, d2, d3, d4, d5, d6⟩ := exists_simple g1 g3 hne hf
  have hsubf : ∀ {T : Set ℂ}, T ⊆ δ '' Icc 0 1 → μH[1] T ≠ ⊤ := fun h => ne_top_of_le_ne_top hf (measure_mono (h.trans d6))
  by_cases hstay : MapsTo δ (Ioo 0 1) (tsurf ω c Δ K t₁) ∧ ∃ j, δ 1 ∈ K j
  · obtain ⟨h1, j, hj⟩ := hstay
    have hij : j ≠ i := by
      rintro rfl
      rw [d4] at hj
      rcases g4 with g4 | ⟨j', hj', g4⟩
      · exact g4 (D.nest.inD _ hj)
      · exact disjoint_left.1 (D.cyc.disj j' _ hj') g4 hj
    have hsub : tsurf ω c Δ K t₁ ⊆ tsurf ω c Δ K t := D.nest.surf_anti ht
    have hb : Bridge (tsurf ω c Δ K t) (K i) (K j) δ := ⟨d1, by rw [d3]; exact g2, hj, fun x hx => hsub (h1 hx), d2.mono Ioo_subset_Icc_self⟩
    refine ⟨δ '' Icc 0 1, .inr ?_, .of_isCompact (isCompact_Icc.image_of_continuousOn d1) (isPreconnected_Icc.image _ d1) (hsubf subset_rfl), d6⟩
    by_cases hw : pathWidth (tsurf ω c Δ K t) (K i) (K j) δ ≤ M
    · exact .inl ⟨i, j, δ, hb, fun h => absurd h.symm hij, hw, rfl⟩
    · refine .inr ?_
      obtain ⟨a, ha⟩ := D.wide.all i j δ ⟨hb.isPath, fun h => absurd h.symm hij, not_le.1 hw⟩
      rcases ha with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · dsimp only at e1 e2
        refine mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl e1⟩, δ, d2.mono Ioo_subset_Icc_self, ?_, image_mono Ioo_subset_Icc_self⟩
        rw [e1, e2]; exact e3
      · dsimp only at e1 e2
        refine mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, .inr e1⟩, rev δ, fun x hx y hy h => ?_, ?_, ?_⟩
        · have := d2 (Ioo_subset_Icc_self (mem_rev hx)) (Ioo_subset_Icc_self (mem_rev hy)) h; linarith
        · have := e3.reverse
          rw [rev_rev] at this; rw [e1, e2]; exact this
        · rw [image_rev]; exact image_mono Ioo_subset_Icc_self
  · obtain ⟨T, hT, hTδ⟩ := D.nest.exists_vertical ht₁ d1 d2 (by rw [d3]; exact g2) d5 (by
      rw [d4]
      rcases g4 with g4 | ⟨j, -, g4⟩
      · exact .inl g4
      · exact .inr ⟨j, g4⟩) hstay
    obtain ⟨η, n1, -, -, -, -, rfl⟩ := id hT
    exact ⟨_, .inl hT, .of_isCompact (isCompact_Icc.image_of_continuousOn n1) (isPreconnected_Icc.image _ n1) (hsubf hTδ), hTδ.trans d6⟩

end PrimLevel

end

end MLC.Waves
