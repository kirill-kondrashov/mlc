import Mlc.Research.CellFamily

/-!
# Open connected neighbourhoods from closed ones

Let `𝒞` be a set of points of `M` such that every `y ∈ 𝒞` has arbitrarily small connected neighbourhoods `N` in `M`, and every point of `N` is
in the relative interior of `N` or in `𝒞`. Then every `y ∈ 𝒞` has arbitrarily small open neighbourhoods `U` with `U ∩ M` connected
(`exists_open_connected_of_class`): to the points of `N` on its relative boundary one attaches smaller neighbourhoods, and so on; the sizes
are summable. This replaces the approximation of the boundary pairs from inside.
-/

open Set Metric Topology

namespace MLC.Quadratic

noncomputable section

theorem exists_open_connected_of_class {M 𝒞 : Set ℂ}
    (h : ∀ y ∈ 𝒞, ∀ ε > (0 : ℝ), ∃ N ⊆ M, y ∈ N ∧ IsPreconnected N ∧ N ⊆ ball y ε ∧ (∃ O, IsOpen O ∧ y ∈ O ∧ O ∩ M ⊆ N) ∧
      ∀ x ∈ N, x ∈ 𝒞 ∨ ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ M ⊆ N) {y : ℂ} (hy : y ∈ 𝒞) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ y ∈ U ∧ IsConnected (U ∩ M) ∧ U ⊆ ball y ε := by
  choose! N hNM hyN hNc hNb hNo hNx using h
  set r : ℕ → ℝ := fun n => ε / 2 / 2 ^ n / 2 with hr
  have hrpos : ∀ n, 0 < r n := fun n => by simp only [hr]; positivity
  -- the increasing sequence
  let V : ℕ → Set ℂ := fun n => n.rec (N y (r 0)) fun n W => W ∪ ⋃ x ∈ W ∩ 𝒞, N x (r (n + 1))
  have hV0 : V 0 = N y (r 0) := rfl
  have hVs : ∀ n, V (n + 1) = V n ∪ ⋃ x ∈ V n ∩ 𝒞, N x (r (n + 1)) := fun n => rfl
  have hmono : ∀ n, V n ⊆ V (n + 1) := fun n => by rw [hVs]; exact subset_union_left
  have hyV : ∀ n, y ∈ V n := fun n => by
    induction n with
    | zero => exact hyN y hy _ (hrpos 0)
    | succ n ih => exact hmono n ih
  have hVM : ∀ n, V n ⊆ M := fun n => by
    induction n with
    | zero => exact hNM y hy _ (hrpos 0)
    | succ n ih =>
      rw [hVs]
      exact union_subset ih (iUnion₂_subset fun x hx => hNM x hx.2 _ (hrpos _))
  have hVc : ∀ n, IsPreconnected (V n) := fun n => by
    induction n with
    | zero => exact hNc y hy _ (hrpos 0)
    | succ n ih =>
      rw [hVs, show V n ∪ ⋃ x ∈ V n ∩ 𝒞, N x (r (n + 1)) = V n ∪ ⋃ x ∈ V n ∩ 𝒞, (V n ∪ N x (r (n + 1))) by
        ext z; simp only [mem_union, mem_iUnion]
        constructor
        · rintro (h | ⟨x, hx, h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x, hx, Or.inr h⟩
        · rintro (h | ⟨x, hx, h | h⟩)
          · exact Or.inl h
          · exact Or.inl h
          · exact Or.inr ⟨x, hx, h⟩]
      have h1 : ∀ x ∈ V n ∩ 𝒞, IsPreconnected (V n ∪ N x (r (n + 1))) := fun x hx =>
        ih.union x hx.1 (hyN x hx.2 _ (hrpos _)) (hNc x hx.2 _ (hrpos _))
      rcases (V n ∩ 𝒞).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
      · rw [he]; simpa using ih
      · refine ih.union y (hyV n) (mem_iUnion₂.2 ⟨x₀, hx₀, Or.inl (hyV n)⟩) ?_
        rw [← sUnion_image]
        exact isPreconnected_sUnion y _ (by rintro _ ⟨x, -, rfl⟩; exact Or.inl (hyV n)) (by rintro _ ⟨x, hx, rfl⟩; exact h1 x hx)
  have hVb : ∀ n, V n ⊆ ball y (ε / 2 - r n) := fun n => by
    induction n with
    | zero =>
      refine (hNb y hy _ (hrpos 0)).trans (ball_subset_ball (le_of_eq ?_))
      simp only [hr]; ring
    | succ n ih =>
      have e : r n = 2 * r (n + 1) := by simp only [hr, pow_succ]; field_simp
      rw [hVs]
      refine union_subset (ih.trans (ball_subset_ball (by linarith [hrpos (n + 1)]))) (iUnion₂_subset fun x hx z hz => ?_)
      have h1 := mem_ball.1 (ih hx.1)
      have h2 := mem_ball.1 (hNb x hx.2 _ (hrpos _) hz)
      rw [mem_ball]
      linarith [dist_triangle z x y]
  set A := ⋃ n, V n with hA
  have hAM : A ⊆ M := iUnion_subset hVM
  have hAc : IsPreconnected A := isPreconnected_iUnion ⟨y, mem_iInter.2 hyV⟩ hVc
  have hAb : A ⊆ ball y ε := iUnion_subset fun n => (hVb n).trans (ball_subset_ball (by linarith [hrpos n]))
  have hAo : ∀ x ∈ A, ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ M ⊆ A := by
    have key : ∀ n, ∀ x ∈ V n, ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ M ⊆ A := by
      have hC : ∀ n, ∀ x ∈ V n, x ∈ 𝒞 → ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ M ⊆ A := fun n x hx hx𝒞 => by
        obtain ⟨O, h1, h2, h3⟩ := hNo x hx𝒞 _ (hrpos (n + 1))
        refine ⟨O, h1, h2, h3.trans (Subset.trans ?_ (subset_iUnion V (n + 1)))⟩
        rw [hVs]
        exact subset_union_of_subset_right (subset_biUnion_of_mem (u := fun x => N x (r (n + 1))) (show x ∈ V n ∩ 𝒞 from ⟨hx, hx𝒞⟩)) _
      intro n
      induction n with
      | zero =>
        intro x hx
        rcases hNx y hy _ (hrpos 0) x hx with h | ⟨O, h1, h2, h3⟩
        · exact hC 0 x hx h
        · exact ⟨O, h1, h2, h3.trans (subset_iUnion V 0)⟩
      | succ n ih =>
        intro x hx
        have hx' := hx
        rw [hVs] at hx'
        rcases hx' with hx' | hx'
        · exact ih x hx'
        · obtain ⟨x', hx₁, hx₂⟩ := mem_iUnion₂.1 hx'
          rcases hNx x' hx₁.2 _ (hrpos _) x hx₂ with h | ⟨O, h1, h2, h3⟩
          · exact hC (n + 1) x hx h
          · refine ⟨O, h1, h2, h3.trans (Subset.trans ?_ (subset_iUnion V (n + 1)))⟩
            rw [hVs]
            exact subset_union_of_subset_right (subset_biUnion_of_mem (u := fun x => N x (r (n + 1))) hx₁) _
    rintro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact key n x hn
  choose! O hO₁ hO₂ hO₃ using hAo
  have hyA : y ∈ A := mem_iUnion.2 ⟨0, hyV 0⟩
  have hU : (⋃ x ∈ A, O x) ∩ ball y ε ∩ M = A := by
    apply Subset.antisymm
    · rintro z ⟨⟨h1, -⟩, h2⟩
      obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 h1
      exact hO₃ x hx ⟨hz, h2⟩
    · exact fun z hz => ⟨⟨mem_iUnion₂.2 ⟨z, hz, hO₂ z hz⟩, hAb hz⟩, hAM hz⟩
  refine ⟨(⋃ x ∈ A, O x) ∩ ball y ε, (isOpen_biUnion hO₁).inter isOpen_ball, ⟨mem_iUnion₂.2 ⟨y, hyA, hO₂ y hyA⟩, mem_ball_self hε⟩, ?_,
    inter_subset_right⟩
  rw [hU]
  exact ⟨⟨y, hyA⟩, hAc⟩

end

end MLC.Quadratic
