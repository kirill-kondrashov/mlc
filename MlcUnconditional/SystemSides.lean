import MlcUnconditional.PrimCycle

/-!
# The arcs of an invariant system do not cross the cut, at all times

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

One cut `E` is used for all times: the bush of `c` with a lift of order `N` of a ray. A path between two islands of the time `n ≤ N + 1` whose image under `f^n` is in a class of the system need not avoid the preimage of `E`. But the two islands are on one side of it. This is proved from `n = N + 1`, where the path can be replaced by a lift of the perpendicular, down to all `n`: the class contains an arc whose pieces are trivial or belong to classes of the system at the time `n + 1`.

* `const_of_gaps`: a locally constant function on a closed set of times that does not change across the gaps is constant.
* **`Level.same_side`**: the two islands are on one side.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

/-- **A locally constant function on a closed set that does not change across the gaps.** -/
theorem const_of_gaps {A : Set ℝ} (hA : IsClosed A) (h0 : (0 : ℝ) ∈ A) (h1 : (1 : ℝ) ∈ A) {g : ℝ → Bool} (hloc : ∀ t ∈ A, ∀ᶠ u in 𝓝[A] t, g u = g t)
    (hgap : ∀ s ∈ A, ∀ v ∈ A, 0 ≤ s → s < v → v ≤ 1 → (∀ u ∈ Ioo s v, u ∉ A) → g s = g v) : g 0 = g 1 := by
  have hloc' : ∀ t ∈ A, ∃ ε > 0, ∀ u ∈ A, |u - t| < ε → g u = g t := fun t ht => by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 (hloc t ht)
    exact ⟨ε, hε, fun u hu h' => h ⟨by rw [mem_ball, Real.dist_eq]; exact h', hu⟩⟩
  set S : Set ℝ := {t | t ∈ A ∧ t ∈ Icc (0 : ℝ) 1 ∧ ∀ u ∈ A, 0 ≤ u → u ≤ t → g u = g 0} with hS
  have hS0 : (0 : ℝ) ∈ S := ⟨h0, ⟨le_rfl, zero_le_one⟩, fun u _ h h' => by rw [le_antisymm h' h]⟩
  have hSb : BddAbove S := ⟨1, fun t ht => ht.2.1.2⟩
  set m := sSup S with hm
  have hmc : m ∈ closure S := csSup_mem_closure ⟨0, hS0⟩ hSb
  have hmA : m ∈ A := closure_minimal (show S ⊆ A from fun t ht => ht.1) hA hmc
  have hm0 : 0 ≤ m := le_csSup hSb hS0
  have hm1 : m ≤ 1 := csSup_le ⟨0, hS0⟩ fun t ht => ht.2.1.2
  obtain ⟨ε, hε, h2⟩ := hloc' m hmA
  obtain ⟨t, htS, ht⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ (show m - ε < m by linarith)
  have htm : t ≤ m := le_csSup hSb htS
  have hgm : g m = g 0 := by
    rw [← h2 t htS.1 (by rw [abs_lt]; constructor <;> linarith)]
    exact htS.2.2 t htS.1 htS.2.1.1 le_rfl
  have hmS : ∀ u ∈ A, 0 ≤ u → u ≤ m → g u = g 0 := fun u hu h3 h4 => by
    rcases le_or_gt u t with h5 | h5
    · exact htS.2.2 u hu h3 h5
    · rw [h2 u hu (by rw [abs_lt]; constructor <;> linarith), hgm]
  rcases eq_or_lt_of_le hm1 with h3 | h3
  · rw [h3] at hgm; exact hgm.symm
  exfalso
  set B : Set ℝ := {u | u ∈ A ∧ m < u ∧ u ≤ 1} with hB
  have hB1 : (1 : ℝ) ∈ B := ⟨h1, h3, le_rfl⟩
  have hBb : BddBelow B := ⟨m, fun u hu => hu.2.1.le⟩
  set v := sInf B with hv
  have hvA : v ∈ A := closure_minimal (show B ⊆ A from fun t ht => ht.1) hA (csInf_mem_closure ⟨1, hB1⟩ hBb)
  have hmv : m ≤ v := le_csInf ⟨1, hB1⟩ fun u hu => hu.2.1.le
  have hv1 : v ≤ 1 := csInf_le hBb hB1
  rcases eq_or_lt_of_le hmv with h4 | h4
  · obtain ⟨u, huB, hu⟩ := exists_lt_of_csInf_lt ⟨1, hB1⟩ (show v < m + ε by linarith)
    have : u ∈ S := ⟨huB.1, ⟨hm0.trans huB.2.1.le, huB.2.2⟩, fun w hw h5 h6 => by
      rcases le_or_gt w m with h7 | h7
      · exact hmS w hw h5 h7
      · rw [h2 w hw (by rw [abs_lt]; constructor <;> linarith), hgm]⟩
    exact absurd (le_csSup hSb this) (not_le.2 huB.2.1)
  · have h5 := hgap m hmA v hvA hm0 h4 hv1 fun u hu hu' => absurd (csInf_le hBb (show u ∈ B from ⟨hu', hu.1, hu.2.le.trans hv1⟩)) (not_le.2 hu.2)
    have : v ∈ S := ⟨hvA, ⟨hm0.trans hmv, hv1⟩, fun w hw h6 h7 => by
      rcases le_or_gt w m with h8 | h8
      · exact hmS w hw h6 h8
      · have h9 : v ≤ w := csInf_le hBb ⟨hw, h8, h7.trans hv1⟩
        rw [le_antisymm h7 h9, ← h5, hgm]⟩
    exact absurd (le_csSup hSb this) (not_le.2 h4)

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {k : ℕ} {Y : Set ℂ} {P : ℂ → ℂ} {K : Fin k → Set ℂ} {Pa : Fin k → ℂ → ℂ} {next : Fin k → Fin k} {α : Type*} {xs ys : α → ℝ} {h h' : α → Fin k} {E : Set ℂ} {U : Bool → Set ℂ} {N n : ℕ}

lemma IsPath.reverse {A B : Set ℂ} {γ : ℝ → ℂ} (h : IsPath Y A B γ) : IsPath Y B A (rev γ) := ⟨h.cont.comp (by fun_prop) fun _ ht => mem_rev ht, fun _ ht => h.maps (mem_rev ht), h.last, by rw [rev_rev]; exact h.first⟩

lemma Trivial.congr {A : Set ℂ} {γ γ' : ℝ → ℂ} (h : Trivial Y A γ) (e : EqOn γ γ' (Ioo 0 1)) : Trivial Y A γ' := by
  obtain ⟨P, P₁, m, n, h1, h2, ⟨σ, l, h3⟩, h4⟩ := h
  exact ⟨P, P₁, m, n, h1, h2, ⟨σ, ⟨l.cont, l.maps, fun t ht => (l.eq t ht).trans (e ht)⟩, h3⟩, h4⟩

/-- A piece of a path that comes near `A` and `B` at its ends. -/
lemma isPath_piece {Z A B : Set ℂ} {β : ℝ → ℂ} {s v : ℝ} (hβ : ContinuousOn β (Ioo 0 1)) (h0 : 0 ≤ s) (hsv : s < v) (hv1 : v ≤ 1) (l1 : Tendsto (fun u => infDist (β u) A) (𝓝[Ioo 0 1] s) (𝓝 0)) (l2 : Tendsto (fun u => infDist (β u) B) (𝓝[Ioo 0 1] v) (𝓝 0))
    (hm : MapsTo β (Ioo s v) Z) : IsPath Z A B (piece β s v) := by
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  have hd0 : 0 < v - s := sub_pos.2 hsv
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, s + (v - s) * t ∈ Ioo s v := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hsub : Ioo s v ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨h0.trans_lt ht.1, ht.2.trans_le hv1⟩
  have hcp : Continuous fun t : ℝ => s + (v - s) * t := by fun_prop
  have hcr : Continuous fun t : ℝ => s + (v - s) * (1 - t) := by fun_prop
  have t1 : Tendsto (fun t : ℝ => s + (v - s) * t) (𝓝[>] 0) (𝓝[Ioo 0 1] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 := hcp.tendsto 0
      rw [mul_zero, add_zero] at h3; exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [hI] with t ht using hsub (hmem t ht)
  have t2 : Tendsto (fun t : ℝ => s + (v - s) * (1 - t)) (𝓝[>] 0) (𝓝[Ioo 0 1] v) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 := hcr.tendsto 0
      rw [sub_zero, mul_one, add_sub_cancel] at h3; exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [hI] with t ht using hsub (hmem _ (mem_rev ht))
  exact ⟨hβ.comp hcp.continuousOn fun t ht => hsub (hmem t ht), fun t ht => hm (hmem t ht), l1.comp t1, l2.comp t2⟩

/-- The image of a path between islands. -/
lemma Level.image_path {k' : ℕ} {I : Fin k' → Set ℂ} {b : Fin k' → Fin k} {P' : ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} (L : Level ω c Y P K n I b P' Pa') {d d' : Fin k'} {β : ℝ → ℂ} (hβ : IsPath ((fold ω c)^[n] ⁻¹' Y) (I d) (I d') β) : IsPath Y (K (b d)) (K (b d')) ((fold ω c)^[n] ∘ β) := by
  have hf : Continuous (fold ω c)^[n] := (continuous_fold (ω := ω) (c := c)).iterate n
  obtain ⟨E', z', H'⟩ := L.holed
  have key : ∀ {d : Fin k'} {β : ℝ → ℂ}, Tendsto (fun t => infDist (β t) (I d)) (𝓝[>] 0) (𝓝 0) → Tendsto (fun t => infDist (((fold ω c)^[n] ∘ β) t) (K (b d))) (𝓝[>] 0) (𝓝 0) := by
    intro d β h1
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hU : IsOpen {y | infDist ((fold ω c)^[n] y) (K (b d)) < ε} := isOpen_lt ((continuous_infDist_pt _).comp hf) continuous_const
    obtain ⟨δ, hδ, h2⟩ := (H'.compact d).exists_thickening_subset_open hU fun y hy => by show infDist ((fold ω c)^[n] y) (K (b d)) < ε; rw [infDist_zero_of_mem (L.maps d hy)]; exact hε
    filter_upwards [h1.eventually (gt_mem_nhds hδ)] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    exact h2 ((mem_thickening_iff_infDist_lt (H'.nonempty d)).2 ht)
  exact ⟨hf.comp_continuousOn hβ.cont, fun t ht => hβ.maps ht, key hβ.first, key hβ.last⟩

/-- **The arcs of the system do not change the side.** `β` is a path between two islands of the time `n`, and its image is in a class of the system. If the islands are on sides of the cut, these are equal. -/
theorem Level.same_side (H : PrimCycle ω c K next) (hs : Function.Surjective next) (hP : Dom Y P) (hKY : ∀ i, Disjoint (K i) Y) (hR : ∀ i, RingCov Y (K i) (Pa i)) (hinv : InvariantSystem ω c Y P K Pa xs ys h h') (hne : ∀ a, xs a ≠ ys a)
    (D : Cut ω c K (sysSet (P ∘ uncayley) K xs ys) E N U) (hL : ∀ n, ∃ (k' : ℕ) (I : Fin k' → Set ℂ) (b : Fin k' → Fin k) (P' : ℂ → ℂ) (Pa' : Fin k' → ℂ → ℂ), Level ω c Y P K n I b P' Pa') (m : ℕ) :
    ∀ (n : ℕ), n + m = N + 1 → ∀ {k' : ℕ} {I : Fin k' → Set ℂ} {b : Fin k' → Fin k} {P' : ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ}, Level ω c Y P K n I b P' Pa' → ∀ (a : α) (d d' : Fin k') (β : ℝ → ℂ), IsPath ((fold ω c)^[n] ⁻¹' Y) (I d) (I d') β → b d = h a → b d' = h' a →
      SameLifts P (Pa (h a)) (Pa (h' a)) ((fold ω c)^[n] ∘ β) (arcPath P xs ys a) → ∀ σ τ, I d ⊆ U σ → I d' ⊆ U τ → σ = τ := by
  have hKF : ⋃ i, K i ⊆ sysSet (P ∘ uncayley) K xs ys := subset_union_left
  have hYK : ∀ y ∈ Y, y ∉ ⋃ i, K i := fun y hy h1 => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1; exact disjoint_left.1 (hKY i) hi hy
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  -- a path that comes near an island on a side is on this side near its beginning
  have hnear : ∀ {A : Set ℂ} {β : ℝ → ℂ} {l : Filter ℝ} {σ : Bool}, IsCompact A → A.Nonempty → A ⊆ U σ → Tendsto (fun t => infDist (β t) A) l (𝓝 0) → ∀ᶠ t in l, β t ∈ U σ := by
    intro A β l σ hA hAn hAU hl
    obtain ⟨δ, hδ, h2⟩ := hA.exists_thickening_subset_open (D.isOpen σ) hAU
    filter_upwards [hl.eventually (gt_mem_nhds hδ)] with t ht
    exact h2 ((mem_thickening_iff_infDist_lt hAn).2 ht)
  induction m with
  | zero =>
    rintro n hn k' I b P' Pa' L a d d' β hβ hd hd' hsame σ τ hσ hτ
    obtain rfl : n = N + 1 := by omega
    have hf : Continuous (fold ω c)^[N + 1] := (continuous_fold (ω := ω) (c := c)).iterate _
    obtain ⟨E', z', H'⟩ := L.holed
    -- the lift of the perpendicular
    have hfβ := L.image_path hβ
    rw [← hd, ← hd'] at hsame
    obtain ⟨β', p1, -, p3⟩ := exists_lifted_path (b := b) hP H' L.dom hR H.compact H.nonempty hf L.eq L.fib hβ hfβ hsame
    obtain ⟨ρ, hρ⟩ := D.one_side (A := β' '' Ioo 0 1) (isPreconnected_Ioo.image _ p1.cont) (by
      rintro _ ⟨t, ht, rfl⟩ hE
      have h1 : (fold ω c)^[N] (fold ω c (β' t)) = arcPath P xs ys a t := by rw [← p3 t ht, Function.iterate_succ_apply]
      obtain ⟨i, -, hi⟩ := D.off _ hE (by rw [h1]; exact .inr (mem_iUnion.2 ⟨a, _, geodPath_mem (hne a) ht, rfl⟩))
      have h2 : (fold ω c)^[N + 1] (β' t) ∈ Y := p1.maps ht
      rw [Function.iterate_succ_apply] at h2
      exact hYK _ h2 (H.mapsTo.iterate N (mem_iUnion.2 ⟨i, hi⟩)))
    obtain ⟨t, t1, t2⟩ := ((hnear (H'.compact d) (H'.nonempty d) hσ p1.first).and hI).exists
    obtain ⟨s, s1, s2⟩ := ((hnear (H'.compact d') (H'.nonempty d') hτ p1.last).and hI).exists
    exact (D.unique t1 (hρ ⟨t, t2, rfl⟩)).trans (D.unique s1 (hρ ⟨_, mem_rev s2, rfl⟩)).symm
  | succ m ih =>
    rintro n hn k' I b P' Pa' L a d d' β hβ hd hd' hsame σ τ hσ hτ
    have hf : Continuous (fold ω c)^[n] := (continuous_fold (ω := ω) (c := c)).iterate _
    have hf1 : Continuous (fold ω c)^[n + 1] := (continuous_fold (ω := ω) (c := c)).iterate _
    obtain ⟨E', z', H'⟩ := L.holed
    obtain ⟨γ, g1, g2, g3, g4⟩ := hinv a
    -- the lift of the good arc
    obtain ⟨β', p1, -, p3⟩ : ∃ β', IsPath ((fold ω c)^[n] ⁻¹' Y) (I d) (I d') β' ∧ True ∧ ∀ t ∈ Ioo (0 : ℝ) 1, (fold ω c)^[n] (β' t) = γ t := by
      have h1 := hsame.trans hP.cov (hR _) (hR _) g2.symm
      rw [← hd, ← hd'] at h1
      obtain ⟨β', p1, -, p3⟩ := exists_lifted_path (b := b) hP H' L.dom hR H.compact H.nonempty hf L.eq L.fib hβ (L.image_path hβ) h1
      exact ⟨β', p1, trivial, p3⟩
    obtain ⟨k₁, I₁, b₁, P₁, Pa₁, L₁⟩ := hL (n + 1)
    obtain ⟨E₁, z₁, H₁⟩ := L₁.holed
    have p4 : ∀ t ∈ Ioo (0 : ℝ) 1, (fold ω c)^[n + 1] (β' t) = fold ω c (γ t) := fun t ht => by rw [Function.iterate_succ_apply', p3 t ht]
    -- the visits
    set A : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' (fold ω c ⁻¹' ⋃ i, K i) with hA
    have hAc : IsClosed A := g1.cont.preimage_isClosed_of_isClosed isClosed_Icc ((isCompact_iUnion H.compact).isClosed.preimage (continuous_fold (ω := ω) (c := c)))
    have hmA : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → fold ω c (γ t) ∈ ⋃ i, K i → t ∈ A := fun h1 h2 => ⟨h1, h2⟩
    have h0A : (0 : ℝ) ∈ A := hmA ⟨le_rfl, zero_le_one⟩ (H.mapsTo (mem_iUnion.2 ⟨_, g1.first⟩))
    have h1A : (1 : ℝ) ∈ A := hmA ⟨zero_le_one, le_rfl⟩ (H.mapsTo (mem_iUnion.2 ⟨_, g1.last⟩))
    -- an island of the time `n` is in one of the time `n + 1`
    have hup : ∀ d, ∃ e, I d ⊆ I₁ e := fun d => by
      obtain ⟨w, hw⟩ := H'.nonempty d
      have hm : ∀ z ∈ I d, (fold ω c)^[n + 1] z ∈ ⋃ i, K i := fun z hz => by
        rw [Function.iterate_succ_apply']; exact H.mapsTo (mem_iUnion.2 ⟨_, L.maps d hz⟩)
      have hm' : ∀ z ∈ I d, z ∈ ⋃ e, I₁ e := fun z hz => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hm z hz)
        obtain ⟨e, -, he⟩ := L₁.fib i z hi
        exact mem_iUnion.2 ⟨e, he⟩
      obtain ⟨e, he⟩ := mem_iUnion.1 (hm' w hw)
      exact ⟨e, subset_one (fun e => (H₁.compact e).isClosed) H₁.disj (H'.pieces.conn d) hm' ⟨w, hw, he⟩⟩
    -- the island of a visit
    have hlab : ∀ t ∈ A, ∃ e, Tendsto (fun u => infDist (β' u) (I₁ e)) (𝓝[Ioo 0 1] t) (𝓝 0) ∧ (t ∈ Ioo (0 : ℝ) 1 → β' t ∈ I₁ e) ∧ (t = 0 → I d ⊆ I₁ e) ∧ (t = 1 → I d' ⊆ I₁ e) ∧ ∃ ρ, I₁ e ⊆ U ρ := by
      -- if the image of a visited island is on the cut, the island is the bush over `c`
      have hside : ∀ e, (∃ z ∈ I₁ e, ∀ i, c ∈ K (next i) → z ∉ K i) → ∃ ρ, I₁ e ⊆ U ρ := fun e ⟨z, hz, h1⟩ => by
        exact D.side_of_island H hKF (H₁.pieces.conn e) (n := n) (by omega) (fun w hw => mem_iUnion.2 ⟨_, L₁.maps e hw⟩) (fun i hi h2 => h1 i hi (h2 hz)) hs
      have hsideI : ∀ {d σ e}, I d ⊆ U σ → I d ⊆ I₁ e → ∃ ρ, I₁ e ⊆ U ρ := fun {d σ e} h1 h2 => by
        obtain ⟨w, hw⟩ := H'.nonempty d
        refine hside e ⟨w, h2 hw, fun i hi hwi => ?_⟩
        exact (D.cover w).2 ⟨σ, h1 hw⟩ (D.bush _ hi (H.image i ▸ mem_image_of_mem _ hwi))
      have hbig : ∀ {A B : Set ℂ} {l : Filter ℝ} {β : ℝ → ℂ}, A.Nonempty → A ⊆ B → Tendsto (fun u => infDist (β u) A) l (𝓝 0) → Tendsto (fun u => infDist (β u) B) l (𝓝 0) := fun hAn hAB hl => squeeze_zero (fun _ => infDist_nonneg) (fun u => infDist_le_infDist_of_subset hAB hAn) hl
      intro t ht
      rcases eq_or_lt_of_le ht.1.1 with h0 | h0
      · obtain ⟨e, he⟩ := hup d
        refine ⟨e, ?_, fun h1 => absurd h1.1 (by linarith), fun _ => he, fun h1 => absurd (h0.trans h1) (by norm_num), hsideI hσ he⟩
        rw [← h0, nhdsWithin_Ioo_eq_nhdsGT one_pos]
        exact hbig (H'.nonempty d) he p1.first
      rcases eq_or_lt_of_le ht.1.2 with h1 | h1
      · obtain ⟨e, he⟩ := hup d'
        refine ⟨e, ?_, fun h2 => absurd h2.2 (by linarith), fun h2 => absurd (h1.symm.trans h2) (by norm_num), fun _ => he, hsideI hτ he⟩
        rw [h1, nhdsWithin_Ioo_eq_nhdsLT one_pos]
        have h2 : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h3 : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
            rw [sub_self] at h3; exact h3.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u hu
            have : u < 1 := hu
            show 0 < 1 - u; linarith
        have h3 := (hbig (H'.nonempty d') he p1.last).comp h2
        refine h3.congr fun u => ?_
        show infDist (rev β' (1 - u)) (I₁ e) = _
        rw [rev, sub_sub_cancel]
      · have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 (show fold ω c (γ t) ∈ ⋃ i, K i from ht.2)
        obtain ⟨e, -, he⟩ := L₁.fib i (β' t) (by rw [p4 t htI]; exact hi)
        refine ⟨e, ?_, fun _ => he, fun h2 => absurd h0 (by rw [h2]; exact lt_irrefl _), fun h2 => absurd h1 (by rw [h2]; exact lt_irrefl _), hside e ⟨_, he, fun i _ hz => ?_⟩⟩
        · have h2 := ((continuous_infDist_pt (I₁ e)).tendsto (β' t)).comp (p1.cont t htI)
          rwa [infDist_zero_of_mem he] at h2
        · exact hYK _ (p1.maps htI) (H.mapsTo.iterate n (mem_iUnion.2 ⟨i, hz⟩))
    have : Nonempty (Fin k₁) := ⟨⟨0, by have := H₁.three; omega⟩⟩
    choose! lab l1 l2 l3 l4 l5 using hlab
    choose! g hg using l5
    have hc1 := const_of_gaps hAc h0A h1A (g := g) (fun t ht => ?_) fun s hs' v hv h0 hsv hv1 hgap => ?_
    · -- the first and the last island
      obtain ⟨w, hw⟩ := H'.nonempty d
      obtain ⟨w', hw'⟩ := H'.nonempty d'
      rw [D.unique (hσ hw) (hg 0 h0A (l3 0 h0A rfl hw)), hc1]
      exact D.unique (hg 1 h1A (l4 1 h1A rfl hw')) (hτ hw')
    · -- near a visit
      have h2 := hnear (H₁.compact _) (H₁.nonempty _) (hg t ht) (l1 t ht)
      rw [eventually_nhdsWithin_iff] at h2 ⊢
      have h3 : ∀ x : ℝ, ∀ᶠ u in 𝓝 t, u = x → u = t := fun x => by
        by_cases hx : t = x
        · exact .of_forall fun u hu => hu.trans hx.symm
        · filter_upwards [isOpen_ne.mem_nhds hx] with u hu hu'; exact absurd hu' hu
      filter_upwards [h2, h3 0, h3 1] with u u1 u2 u3 hu
      rcases eq_or_lt_of_le hu.1.1 with h4 | h4
      · rw [u2 h4.symm]
      rcases eq_or_lt_of_le hu.1.2 with h5 | h5
      · rw [u3 h5]
      · exact D.unique (hg u hu (l2 u hu ⟨h4, h5⟩)) (u1 ⟨h4, h5⟩)
    · -- across a gap
      have hd0 : 0 < v - s := sub_pos.2 hsv
      have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, s + (v - s) * t ∈ Ioo s v := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      have hsub : Ioo s v ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨h0.trans_lt ht.1, ht.2.trans_le hv1⟩
      have hY1 : ∀ t ∈ Ioo s v, fold ω c (γ t) ∈ Y := fun t ht => g3 t (hsub ht) fun h1 => hgap t ht (hmA ⟨(hsub ht).1.le, (hsub ht).2.le⟩ h1)
      have hpp : IsPath ((fold ω c)^[n + 1] ⁻¹' Y) (I₁ (lab s)) (I₁ (lab v)) (piece β' s v) := isPath_piece p1.cont h0 hsv hv1 (l1 s hs') (l1 v hv) fun t ht => by
        show (fold ω c)^[n + 1] (β' t) ∈ Y
        rw [p4 t (hsub ht)]; exact hY1 t ht
      have heq : EqOn (fold ω c ∘ piece γ s v) ((fold ω c)^[n + 1] ∘ piece β' s v) (Ioo 0 1) := fun t ht => (p4 _ (hsub (hmem t ht))).symm
      -- the labels of the two islands
      have hfs : ∀ t ∈ A, fold ω c (γ t) ∈ K (b₁ (lab t)) := by
        intro t ht
        have hfix : ∀ {w : ℂ} {d₀ : Fin k'} {i : Fin k}, w ∈ K i → b d₀ = i → I d₀ ⊆ I₁ (lab t) → fold ω c w ∈ K (b₁ (lab t)) := by
          intro w d₀ i hw hdi hsubI
          obtain ⟨z, hz⟩ := H'.nonempty d₀
          have h2 := L₁.maps _ (hsubI hz)
          have h3 : (fold ω c)^[n + 1] z ∈ K (next i) := by
            rw [Function.iterate_succ_apply']; exact H.image i ▸ mem_image_of_mem _ (hdi ▸ L.maps d₀ hz)
          have h4 : next i = b₁ (lab t) := by
            by_contra hne'; exact disjoint_left.1 (H.disj _ _ hne') h3 h2
          rw [← h4]; exact H.image i ▸ mem_image_of_mem _ hw
        rcases eq_or_lt_of_le ht.1.1 with h2 | h2
        · subst h2; exact hfix g1.first hd (l3 0 ht rfl)
        rcases eq_or_lt_of_le ht.1.2 with h3 | h3
        · subst h3; exact hfix g1.last hd' (l4 1 ht rfl)
        · rw [← p4 t ⟨h2, h3⟩]; exact L₁.maps _ (l2 t ht ⟨h2, h3⟩)
      rcases g4 s v _ _ h0 hsv hv1 (hfs s hs') (hfs v hv) hY1 with ⟨e1, htr⟩ | ⟨a', ⟨e1, e2, hs2⟩ | ⟨e1, e2, hs2⟩⟩
      · -- a trivial piece returns to its island
        have h2 := (trivial_of_image (b := b₁) H₁ L₁.dom hP hR H.compact H.nonempty hf1 L₁.eq L₁.maps L₁.fib hpp e1 (htr.congr heq)).1
        obtain ⟨w, hw⟩ := H₁.nonempty (lab s)
        exact D.unique (hg s hs' hw) (hg v hv (h2 ▸ hw))
      · refine ih (n + 1) (by omega) L₁ a' _ _ _ hpp e1.symm e2.symm ?_ _ _ (hg s hs') (hg v hv)
        rw [e1, e2]; exact hs2.congr_left heq
      · refine (ih (n + 1) (by omega) L₁ a' _ _ _ hpp.reverse e2.symm e1.symm ?_ _ _ (hg v hv) (hg s hs')).symm
        have h2 := (hs2.congr_left heq).reverse
        rw [rev_rev] at h2
        rw [e1, e2]; exact h2

end

end MLC.Waves
