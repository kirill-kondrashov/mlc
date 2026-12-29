import MlcUnconditional.Islands

/-!
# A continuum whose loops around the others are not small

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, primitive levels. No code of Kurik, no result of Jaswal.

* `mem_outer_of_far`: points far away are in the outer component; `mem_of_closure_outer`: the boundary of the outer component of the complement of `Z` is in `Z`.
* **`exists_large_loops`**: among `n` compact connected sets there is one, `K i`, such that every compact set `T` that together with `K i` separates another `K j` from infinity has diameter at least `diam (K i) / n`.

The proof takes a cycle of pairs with small `T i`. The boundary of the outer component of the union is in the sets `T i`. A line through a point of the largest `K i` in the cycle meets this boundary, so the projections of the `T i` cover that of `K i`.
-/

open Set Filter Topology Metric Complex MeasureTheory

namespace MLC.Tiles

/-- Points far away are in the outer component. -/
lemma mem_outer_of_far {Z : Set ℂ} {R : ℝ} (hZ : Z ⊆ closedBall 0 R) {z : ℂ} (hz : R < ‖z‖) : z ∈ outer Z := by
  have h1 : (closedBall (0 : ℂ) R)ᶜ ⊆ Zᶜ := compl_subset_compl.2 hZ
  have hz' : z ∈ (closedBall (0 : ℂ) R)ᶜ := by simpa using hz
  have h2 : IsPreconnected (closedBall (0 : ℂ) R)ᶜ := (TauCeti.isPathConnected_compl_closedBall (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0 R).isConnected.isPreconnected
  refine ⟨h1 hz', fun hb => ?_⟩
  have h3 := h2.subset_connectedComponentIn hz' h1
  obtain ⟨R', hR'⟩ := (hb.subset h3).subset_closedBall 0
  set T : ℝ := max R' (max R 0) + 1 with hT
  have hT0 : 0 < T := by have := le_max_right R' (max R 0); have := le_max_right R 0; linarith
  have h4 : (T : ℂ) ∈ (closedBall (0 : ℂ) R)ᶜ := by
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hT0.le, not_le]
    have := le_max_right R' (max R 0); have := le_max_left R 0; linarith
  have h5 := hR' h4
  rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hT0.le] at h5
  have := le_max_left R' (max R 0); linarith

/-- The boundary of the outer component. -/
lemma mem_of_closure_outer {Z : Set ℂ} (hZ : IsCompact Z) {p : ℂ} (h1 : p ∈ closure (outer Z)) (h2 : p ∉ outer Z) : p ∈ Z := by
  by_contra hp
  have hO : IsOpen (connectedComponentIn Zᶜ p) := hZ.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨w, hw, hwO⟩ := mem_closure_iff.1 h1 _ hO (mem_connectedComponentIn hp)
  refine h2 ⟨hp, ?_⟩
  rw [connectedComponentIn_eq hw, outer_eq hZ hwO]
  exact not_isBounded_outer hZ

/-- A ray from a point of `Z` meets the boundary of the outer component. -/
lemma exists_boundary_on_ray {Z : Set ℂ} (hZc : IsCompact Z) {z w : ℂ} (hz : z ∈ Z) (hw : ‖w‖ = 1) : ∃ t : ℝ, z + (t : ℂ) * w ∈ closure (outer Z) ∧ z + (t : ℂ) * w ∉ outer Z := by
  have hLc : Continuous fun t : ℝ => z + (t : ℂ) * w := by fun_prop
  obtain ⟨R, hR⟩ := hZc.isBounded.subset_closedBall 0
  have hfar : ∀ t : ℝ, |R| + ‖z‖ < t → z + (t : ℂ) * w ∈ outer Z := fun t ht => by
    refine mem_outer_of_far hR ?_
    have h1 : ‖(t : ℂ) * w‖ = t := by
      rw [norm_mul, hw, Complex.norm_real, Real.norm_of_nonneg (by have := abs_nonneg R; have := norm_nonneg z; linarith), mul_one]
    have h2 := norm_sub_le (z + (t : ℂ) * w) z
    rw [add_sub_cancel_left, h1] at h2
    have := le_abs_self R; linarith
  set A : Set ℝ := {t | 0 ≤ t ∧ z + (t : ℂ) * w ∉ outer Z} with hA
  have hAc : IsClosed A := isClosed_Ici.inter ((isOpen_outer hZc).isClosed_compl.preimage hLc)
  have hA0 : (0 : ℝ) ∈ A := ⟨le_rfl, fun h => by
    rw [ofReal_zero, zero_mul, add_zero] at h; exact outer_subset Z h hz⟩
  have hAb : BddAbove A := ⟨|R| + ‖z‖, fun t ht => not_lt.1 fun h => ht.2 (hfar t h)⟩
  have ht₀A : sSup A ∈ A := hAc.csSup_mem ⟨0, hA0⟩ hAb
  refine ⟨sSup A, ?_, ht₀A.2⟩
  have h1 : Tendsto (fun t : ℝ => z + (t : ℂ) * w) (𝓝[>] sSup A) (𝓝 (z + ((sSup A : ℝ) : ℂ) * w)) := (hLc.tendsto _).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  by_contra h
  have ht' : sSup A < t := ht
  exact absurd (le_csSup hAb (show t ∈ A from ⟨ht₀A.1.trans ht'.le, h⟩)) (not_le.2 ht')

/-- **The diameter of a connected set and the boundary of the outer component.** If this boundary is in the sets `T i`, a connected set in `Z` has at most the sum of their diameters. -/
theorem diam_le_sum_of_outer {ι : Type*} {Z K : Set ℂ} (hZc : IsCompact Z) (hK : IsCompact K) (hKc : IsPreconnected K) (hKn : K.Nonempty) (hKZ : K ⊆ Z) (P : Finset ι) {T : ι → Set ℂ} (hT : ∀ i, IsCompact (T i)) (hbd : ∀ p ∈ closure (outer Z), p ∉ outer Z → ∃ i ∈ P, p ∈ T i) : diam K ≤ ∑ i ∈ P, diam (T i) := by
  have hsum : 0 ≤ ∑ i ∈ P, diam (T i) := Finset.sum_nonneg fun i _ => diam_nonneg
  set D := diam K with hD
  rcases eq_or_lt_of_le (diam_nonneg : 0 ≤ diam K) with h0 | hD0
  · rw [hD, ← h0]; exact hsum
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ K, ∃ y ∈ K, dist x y = D := by
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmx⟩ := ((hK).prod (hK)).exists_isMaxOn ((hKn).prod (hKn)) (continuous_dist.continuousOn (s := K ×ˢ K))
    refine ⟨x, hx, y, hy, le_antisymm (dist_le_diam_of_mem (hK).isBounded hx hy) ?_⟩
    exact diam_le_of_forall_dist_le dist_nonneg fun a ha b hb => hmx (show (a, b) ∈ K ×ˢ K from ⟨ha, hb⟩)
  -- the projection to the line through `x` and `y`
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v = (y - x) / D := ⟨_, rfl⟩
  have hvn : ‖v‖ = 1 := by
    rw [hv, norm_div, Complex.norm_real, Real.norm_of_nonneg hD0.le, ← dist_eq_norm, dist_comm, hxy, div_self hD0.ne']
  have hvv : v.re * v.re + v.im * v.im = 1 := by
    have := Complex.sq_norm v
    rw [hvn, normSq_apply] at this; linarith
  set φ : ℂ → ℝ := fun z => (z - x).re * v.re + (z - x).im * v.im with hφ
  have hφc : Continuous φ := by fun_prop
  have hφd : ∀ a b, φ a - φ b ≤ dist a b := fun a b => by
    have e : φ a - φ b = (a - b).re * v.re + (a - b).im * v.im := by simp only [hφ, sub_re, sub_im]; ring
    rw [e, dist_eq_norm]
    have h1 := Complex.sq_norm (a - b)
    rw [normSq_apply] at h1
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h1]
    nlinarith [sq_nonneg ((a - b).re * v.im - (a - b).im * v.re)]
  have hφx : φ x = 0 := by simp [hφ]
  have hφy : φ y = D := by
    have e : y - x = D * v := by rw [hv]; exact (mul_div_cancel₀ (y - x) (ofReal_ne_zero.2 hD0.ne')).symm
    simp only [hφ, e, re_ofReal_mul, im_ofReal_mul]
    linear_combination D * hvv
  -- every point of the segment is the projection of a point of some `T i`
  have hcov : Icc 0 D ⊆ ⋃ i ∈ P, φ '' T i := by
    intro r hr
    obtain ⟨z, hz, hzr⟩ : r ∈ φ '' K := by
      have h1 := hKc.image φ hφc.continuousOn
      have h2 := h1.ordConnected.out (mem_image_of_mem φ hx) (mem_image_of_mem φ hy)
      rw [hφx, hφy] at h2; exact h2 hr
    obtain ⟨t, h1, h2⟩ := exists_boundary_on_ray hZc (hKZ hz) (w := I * v) (by rw [norm_mul, norm_I, hvn, one_mul])
    obtain ⟨i, hi, hp⟩ := hbd _ h1 h2
    refine mem_iUnion₂.2 ⟨i, hi, _, hp, ?_⟩
    have e1 : (z + (t : ℂ) * (I * v) - x).re = (z - x).re - t * v.im := by simp; ring
    have e2 : (z + (t : ℂ) * (I * v) - x).im = (z - x).im + t * v.re := by simp; ring
    show (z + (t : ℂ) * (I * v) - x).re * v.re + (z + (t : ℂ) * (I * v) - x).im * v.im = r
    rw [e1, e2, ← hzr]
    show _ = (z - x).re * v.re + (z - x).im * v.im
    ring
  -- the lengths
  have h1 : volume (Icc 0 D) ≤ ∑ i ∈ P, ENNReal.ofReal (diam (T i)) := by
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le P _).trans (Finset.sum_le_sum fun i _ => ?_))
    refine (Real.volume_le_diam _).trans (ediam_le fun a ha b hb => ?_)
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (dist_le_diam_of_mem (hT i).isBounded ha hb))
    rw [Real.dist_eq, abs_le]
    exact ⟨by have := hφd b a; rw [dist_comm] at this; linarith, hφd a b⟩
  rwa [Real.volume_Icc, sub_zero, ← ENNReal.ofReal_sum_of_nonneg fun i _ => diam_nonneg, ENNReal.ofReal_le_ofReal_iff hsum] at h1

/-- **A set whose loops around the others are not small.** -/
theorem exists_large_loops {n : ℕ} (hn : 0 < n) {K : Fin n → Set ℂ} (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKn : ∀ i, (K i).Nonempty) :
    ∃ i, ∀ (T : Set ℂ) (j : Fin n), IsCompact T → Disjoint (K j) (K i ∪ T) → Disjoint (K j) (outer (K i ∪ T)) → diam (K i) ≤ n * diam T := by
  classical
  by_contra hno
  push Not at hno
  choose T g hT hd ho hlt using hno
  -- the points on cycles
  obtain ⟨x₀, m, hm, hx₀⟩ : ∃ x, ∃ m > 0, g^[m] x = x := by
    have hinf : ¬ Function.Injective fun r : ℕ => g^[r] ⟨0, hn⟩ := not_injective_infinite_finite _
    simp only [Function.Injective, not_forall] at hinf
    obtain ⟨a, b, hab, hne⟩ := hinf
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨g^[a] ⟨0, hn⟩, b - a, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact hab.symm
    · refine ⟨g^[b] ⟨0, hn⟩, a - b, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact hab
  set P : Finset (Fin n) := (Finset.range m).image fun r => g^[r] x₀ with hP
  have hPne : P.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 hm)⟩
  have hPs : ∀ i ∈ P, ∃ i' ∈ P, g i' = i := fun i hi => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hi
    have hr' := Finset.mem_range.1 hr
    cases r with
    | zero =>
      refine ⟨g^[m - 1] x₀, Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)), ?_⟩
      rw [← Function.iterate_succ_apply' g, show (m - 1).succ = m by omega, hx₀]; rfl
    | succ r => exact ⟨g^[r] x₀, Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)), (Function.iterate_succ_apply' g r x₀).symm⟩
  set Z : Set ℂ := ⋃ i ∈ P, (K i ∪ T i) with hZ
  have hZc : IsCompact Z := P.isCompact_biUnion fun i _ => (hK i).union (hT i)
  have hO : IsPreconnected (outer Z) := isPreconnected_outer hZc
  -- the boundary of the outer component is in the sets `T i`
  have hbd : ∀ p ∈ closure (outer Z), p ∉ outer Z → ∃ i ∈ P, p ∈ T i := fun p h1 h2 => by
    obtain ⟨i, hi, hp⟩ := mem_iUnion₂.1 (mem_of_closure_outer hZc h1 h2)
    rcases hp with hp | hp
    swap
    · exact ⟨i, hi, hp⟩
    exfalso
    obtain ⟨i', hi', rfl⟩ := hPs i hi
    have hSc : IsCompact (K i' ∪ T i') := (hK i').union (hT i')
    have hpS : p ∉ K i' ∪ T i' := disjoint_left.1 (hd i') hp
    obtain ⟨w, hw, hwO⟩ := mem_closure_iff.1 h1 _ hSc.isClosed.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hpS)
    have hsub : outer Z ⊆ (K i' ∪ T i')ᶜ := (outer_subset Z).trans (compl_subset_compl.2 (subset_biUnion_of_mem (u := fun i => K i ∪ T i) hi'))
    have h3 : outer Z ⊆ connectedComponentIn (K i' ∪ T i')ᶜ p := by
      rw [connectedComponentIn_eq hw]; exact hO.subset_connectedComponentIn hwO hsub
    exact disjoint_left.1 (ho i') hp ⟨hpS, fun hb => not_isBounded_outer hZc (hb.subset h3)⟩
  -- the largest set in the cycle
  obtain ⟨i₀, hi₀, hmax⟩ := P.exists_max_image (fun i => diam (K i)) hPne
  set D := diam (K i₀) with hD
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : 0 < D := lt_of_le_of_lt (mul_nonneg hn'.le diam_nonneg) (hlt i₀)
  have h1 : D ≤ ∑ i ∈ P, diam (T i) := diam_le_sum_of_outer hZc (hK i₀) (hKc i₀) (hKn i₀) (fun z hz => mem_iUnion₂.2 ⟨i₀, hi₀, .inl hz⟩) P hT hbd
  have h2 : ∑ i ∈ P, (n : ℝ) * diam (T i) < ∑ i ∈ P, D := Finset.sum_lt_sum_of_nonempty hPne fun i hi => (hlt i).trans_le (hmax i hi)
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : (P.card : ℝ) ≤ n := by
    have := Finset.card_le_univ P
    rw [Fintype.card_fin] at this; exact_mod_cast this
  nlinarith

end MLC.Tiles
