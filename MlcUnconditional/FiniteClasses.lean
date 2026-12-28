import MlcUnconditional.DisjointArcs

/-!
# Finitely many classes carry almost the whole width

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

* **`exists_finite_classes`**: let the arcs of a family be sorted into classes, possibly infinitely many, so that at most `N` disjoint arcs have pairwise different classes. Then there are at most `N` classes such that the arcs of all other classes together have width at most `81 π N`.

Take an arc of almost the smallest diameter, drop the arcs of its class and the arcs that meet it, and go on with the rest. For homotopy classes of arcs in a surface this replaces the bound for the narrow part of the thin-thick decomposition; the number `N` has to be bounded separately.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

noncomputable section

theorem exists_finite_classes {α : Type*} (cls : Set ℂ → α) {ε : ℝ} (hε : 0 < ε) (F : Set (Set ℂ)) (hF : ∀ T ∈ F, IsCompact T ∧ ε ≤ diam T) (N : ℕ)
    (hN : ∀ s : Finset (Set ℂ), (∀ T ∈ s, T ∈ F ∧ IsArc T) → (∀ T ∈ s, ∀ S ∈ s, T ≠ S → Disjoint T S ∧ cls T ≠ cls S) → s.card ≤ N) :
    ∃ s : Finset (Set ℂ), s.card ≤ N ∧ (∀ T ∈ s, T ∈ F ∧ IsArc T) ∧ (∀ T ∈ s, ∀ S ∈ s, T ≠ S → Disjoint T S ∧ cls T ≠ cls S) ∧ width {T | T ∈ F ∧ ∀ S ∈ s, cls T ≠ cls S} ≤ N * ENNReal.ofReal (81 * π) := by
  classical
  set P : ℕ → Prop := fun k => ∃ s : Finset (Set ℂ), s.card = k ∧ (∀ T ∈ s, T ∈ F ∧ IsArc T) ∧ (∀ T ∈ s, ∀ S ∈ s, T ≠ S → Disjoint T S ∧ cls T ≠ cls S) ∧
    width {T | T ∈ F ∧ IsArc T ∧ (∀ S ∈ s, cls T ≠ cls S) ∧ ∃ S ∈ s, ¬ Disjoint T S} ≤ k * ENNReal.ofReal (81 * π) with hP
  have hempty : ∀ {𝒯 : Set (Set ℂ)}, (∀ T ∈ 𝒯, ¬ IsArc T) → width 𝒯 = 0 := fun {𝒯} h => by
    by_contra h0
    obtain ⟨T, hT, hTa⟩ := exists_arc (pos_iff_ne_zero.2 h0)
    exact h T hT hTa
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp, by rw [hempty fun T hT => by simp at hT]; exact zero_le⟩
  have hPN : ∀ k, P k → k ≤ N := fun k ⟨s, h1, h2, h3, _⟩ => h1 ▸ hN s h2 h3
  set k := Nat.findGreatest P N with hk
  obtain ⟨s, s1, s2, s3, s4⟩ : P k := Nat.findGreatest_spec (Nat.zero_le N) hP0
  have hkN : k ≤ N := Nat.findGreatest_le N
  -- the arcs of other classes that meet no chosen arc
  set R : Set (Set ℂ) := {T | T ∈ F ∧ IsArc T ∧ (∀ S ∈ s, cls T ≠ cls S) ∧ ∀ S ∈ s, Disjoint T S} with hR
  have hR0 : width R = 0 := by
    by_contra h0
    set D : Set ℝ := {t | ∃ T ∈ R, diam T = t} with hD
    have hDb : ∀ t ∈ D, ε ≤ t := by rintro _ ⟨T, hT, rfl⟩; exact (hF T hT.1).2
    have hDne : D.Nonempty := by
      obtain ⟨T, hT, -⟩ := exists_arc (pos_iff_ne_zero.2 h0)
      exact ⟨_, T, hT, rfl⟩
    have hd0 : 0 < sInf D := hε.trans_le (le_csInf hDne hDb)
    obtain ⟨_, ⟨T₀, ⟨r1, r2, r3, r4⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hDne (show sInf D < 2 * sInf D by linarith)
    have hT₀c := (hF T₀ r1).1
    have hT₀s : T₀ ∉ s := fun h => r3 T₀ h rfl
    -- one arc more
    have h1 : P (k + 1) := by
      refine ⟨insert T₀ s, by rw [Finset.card_insert_of_notMem hT₀s, s1], fun T hT => ?_, fun T hT S hS hTS => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hT with rfl | hT
        · exact ⟨r1, r2⟩
        · exact s2 T hT
      · rcases Finset.mem_insert.1 hT with h | hT <;> rcases Finset.mem_insert.1 hS with h' | hS
        · exact absurd (h.trans h'.symm) hTS
        · rw [h]; exact ⟨r4 S hS, r3 S hS⟩
        · rw [h']; exact ⟨(r4 T hT).symm, (r3 T hT).symm⟩
        · exact s3 T hT S hS hTS
      · have h2 : {T | T ∈ F ∧ IsArc T ∧ (∀ S ∈ insert T₀ s, cls T ≠ cls S) ∧ ∃ S ∈ insert T₀ s, ¬ Disjoint T S} ⊆
            {T | T ∈ F ∧ IsArc T ∧ (∀ S ∈ s, cls T ≠ cls S) ∧ ∃ S ∈ s, ¬ Disjoint T S} ∪ {T | T ∈ R ∧ (T ∩ T₀).Nonempty} := by
          rintro T ⟨a1, a2, a3, S, hS, a4⟩
          have a3' : ∀ S ∈ s, cls T ≠ cls S := fun S hS => a3 S (Finset.mem_insert_of_mem hS)
          by_cases h : ∃ S ∈ s, ¬ Disjoint T S
          · exact .inl ⟨a1, a2, a3', h⟩
          · push Not at h
            rcases Finset.mem_insert.1 hS with rfl | hS
            · exact .inr ⟨⟨a1, a2, a3', h⟩, not_disjoint_iff_nonempty_inter.1 a4⟩
            · exact absurd (h S hS) a4
        refine (width_mono h2).trans ((width_union_le _ _).trans ?_)
        rw [Nat.cast_succ, add_mul, one_mul]
        refine add_le_add s4 (width_meeting_le hd0 (fun x hx y hy => (dist_le_diam_of_mem hT₀c.isBounded hx hy).trans hlt.le) ?_)
        rintro T ⟨hT, hne⟩
        obtain ⟨x, hx, y, hy, hxy⟩ := exists_dist_eq_diam (hF T hT.1).1 hne.left
        exact ⟨hne, x, hx, y, hy, (csInf_le ⟨ε, hDb⟩ ⟨T, hT, rfl⟩ : sInf D ≤ diam T).trans_eq hxy.symm⟩
    have h2 := Nat.le_findGreatest (hPN _ h1) h1
    omega
  refine ⟨s, s1 ▸ hkN, s2, s3, ?_⟩
  have h1 : width {T | T ∈ F ∧ ∀ S ∈ s, cls T ≠ cls S} ≤ width ({T | T ∈ F ∧ IsArc T ∧ (∀ S ∈ s, cls T ≠ cls S) ∧ ∃ S ∈ s, ¬ Disjoint T S} ∪ R) := by
    refine width_le_of_overflow fun T hT hTa => ⟨T, ?_, hTa, Subset.rfl⟩
    by_cases h : ∃ S ∈ s, ¬ Disjoint T S
    · exact .inl ⟨hT.1, hTa, hT.2, h⟩
    · push Not at h; exact .inr ⟨hT.1, hTa, hT.2, h⟩
  refine h1.trans ((width_union_le _ _).trans ?_)
  rw [hR0, add_zero]
  exact s4.trans (by gcongr)

end

end MLC.Waves
