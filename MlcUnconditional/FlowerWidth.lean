import MlcUnconditional.GoodWalks
import MlcUnconditional.ClassSums

/-!
# Arcs inside the flowers

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, primitive levels. No code of Kurik, no result of Jaswal.

`T` is a multiple of the number `p` of the bushes. Two bushes of one flower of the time `T` touch one tile of the time `T`. A good arc between them contains a piece from one of the two bushes to the other, or two disjoint pieces in this tile.

* `Frame.start_of_tile`: an island with the address of a bush in the tile is this bush.
* **`Frame.width_own_le`**: if no class of the system is its own lift under `f^T`, the arcs of the first kind have width at most `27 k (M + 81 π)`.
* **`Frame.width_two_le`**: those of the second kind have width at most a quarter of the sum of the widths of the classes inside the flowers, up to twice the sum of the widths of the other classes.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {k : ℕ} {Y : Set ℂ} {P : ℂ → ℂ} {K : Fin k → Set ℂ} {Pa : Fin k → ℂ → ℂ} {next : Fin k → Fin k} {α : Type*} {xs ys : α → ℝ} {h h' : α → Fin k} {E : Set ℂ} {U : Bool → Set ℂ} {N : ℕ} {p : ℕ} {e : ZMod p → Fin k} {k' T : ℕ} {I : Fin k' → Set ℂ} {b : Fin k' → Fin k} {P' : ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} {s : ZMod p → Bool}

namespace Frame

variable (X : Frame ω c Y P K Pa next xs ys h h' E N U e)
include X

/-- **An island with the address of a bush in a tile is this bush.** -/
theorem start_of_tile (hs : TwoSides (fold ω c) (K ∘ e) U s) (T : ℕ) : ∀ {a b' : ZMod p} {A A' : Set ℂ} {w : Address p}, visits (steady s) T a b' = 1 → HasAddr (fold ω c) (K ∘ e) U T (A, A') w → w.1 = tileOf (steady s) T a b' → w.2.1 = a + T → A ⊆ K (e a) := by
  induction T with
  | zero =>
    intro a b' A A' w _ hw _ h2
    have h3 : A ⊆ K (e w.2.1) := hw.2.1
    rwa [h2, Nat.cast_zero, add_zero] at h3
  | succ T ih =>
    rintro a b' A A' w hv ⟨σ, w', rfl, ⟨h1, -⟩, h3⟩ h4 h5
    obtain ⟨-, hv'⟩ := visits_one_succ hv
    obtain ⟨h6, h7⟩ : σ = (if a = 0 then s b' else s a) ∧ w'.1 = tileOf (steady s) T (a + 1) (b' + 1) := List.cons.inj h4
    have h8 : fold ω c '' A ⊆ K (e (a + 1)) := ih hv' h3 h7 (by
      have h9 : w'.2.1 = a + ((T + 1 : ℕ) : ZMod p) := h5
      rw [h9]; push_cast; ring)
    intro z hz
    have hfz := h8 (mem_image_of_mem _ hz)
    rw [← X.step] at hfz
    by_cases ha : a = 0
    · refine X.cyc.prim (e a) ?_ hfz
      rw [X.step, ha, zero_add]; exact X.base
    · -- both are on one side
      rw [ite_eq_right ha] at h6
      have h9 : ¬ fold ω c '' A ⊆ K (e 1) := fun h => by
        have h10 := h (mem_image_of_mem _ hz)
        rw [X.step] at hfz
        exact disjoint_left.1 (hs.bushes (a + 1) 1 fun h => ha (by simpa using h)) hfz h10
      have h10 : A ⊆ U σ := h1.resolve_left h9
      rw [← X.cyc.image] at hfz
      obtain ⟨y, hy, hyz⟩ := hfz
      rwa [← X.cut.inj σ (by rw [h6]; exact hs.side a ha hy) (h10 hz) hyz]

/-- The same for the other end. -/
theorem end_of_tile (hs : TwoSides (fold ω c) (K ∘ e) U s) {T : ℕ} {a b' : ZMod p} (hab : a ≠ b') {A A' : Set ℂ} {w : Address p} (hv : visits (steady s) T a b' = 1) (hw : HasAddr (fold ω c) (K ∘ e) U T (A, A') w) (h1 : w.1 = tileOf (steady s) T a b') (h2 : w.2.2 = b' + T) : A' ⊆ K (e b') :=
  X.start_of_tile hs T (a := b') (b' := a) (by rw [(treeDist_visits (steady s) T).symm]; exact hv) hw.swap (by rw [← tileOf_comm hab hv]; exact h1) h2

/-- **The arcs that contain a piece from one bush to the other are few**, if no class of the system is its own lift. `Y₂` is the surface in which the classes that are wide for the threshold `M` belong to the system. -/
theorem width_own_le (hs : TwoSides (fold ω c) (K ∘ e) U s) (hT : (T : ZMod p) = 0) (L : Level ω c Y P K T I b P' Pa') {Y₁ Y₂ E₂ : Set ℂ} {z₂ : ℂ} {Pa₂ : Fin k → ℂ → ℂ} (H₂ : HoledDomain Y₂ E₂ K z₂ Pa₂) (hY : Y₁ ⊆ Y₂) {M : ℝ≥0∞}
    (hwide : ∀ i j δ, i ≠ j → IsPath Y₂ (K i) (K j) δ → M < pathWidth Y₂ (K i) (K j) δ → ∃ a, SysClass P Pa xs ys h h' a i j δ)
    (huniq : ∀ a a' i j γ γ', i ≠ j → SysClass P Pa xs ys h h' a i j γ → SysClass P Pa xs ys h h' a' i j γ' → SameLifts P (Pa i) (Pa j) γ γ')
    (hown : ∀ i j β, i ≠ j → IsPath ((fold ω c)^[T] ⁻¹' Y) (K i) (K j) β → IsPath Y (K i) (K j) ((fold ω c)^[T] ∘ β) → ¬ SameLifts P (Pa i) (Pa j) β ((fold ω c)^[T] ∘ β)) :
    width {R | ∃ (a b' : ZMod p) (γ : ℝ → ℂ) (S : Set ℂ), a ≠ b' ∧ visits (steady s) T a b' = 1 ∧ Bridge Y₁ (K (e a)) (K (e b')) γ ∧ R = γ '' Icc 0 1 ∧ S ∈ pieceFam ω c Y P K Pa xs ys h h' U e T I b (tileOf (steady s) T a b', a, b') ∧ S ⊆ R} ≤ (27 * k : ℕ) * (M + ENNReal.ofReal (81 * Real.pi)) := by
  refine (width_le_of_overflow ?_).trans (H₂.width_narrow_le M)
  rintro _ ⟨a, b', γ, S, hab, hv, hγ, rfl, ⟨d, d', β, a', hβ, rfl, hcl, had⟩, hS⟩ hA
  obtain ⟨E', z', H'⟩ := L.holed
  have hij : e a ≠ e b' := fun h => hab (X.bij.1 h)
  -- the piece goes from one bush to the other
  have h1 : I d ⊆ K (e a) := X.start_of_tile hs T hv had rfl (by rw [hT, add_zero])
  have h2 : I d' ⊆ K (e b') := X.end_of_tile hs hab hv had rfl (by rw [hT, add_zero])
  have hlab : ∀ {d : Fin k'} {i : Fin k}, MapsTo (fold ω c)^[T] (I d) (K i) → b d = i := fun {d i} hm => by
    obtain ⟨z, hz⟩ := H'.nonempty d
    by_contra hne; exact disjoint_left.1 (X.cyc.disj _ _ hne) (L.maps d hz) (hm hz)
  obtain ⟨m1, m2⟩ := had.labels
  have e1 : b d = e a := hlab m1
  have e2 : b d' = e b' := hlab m2
  have hcl' : β '' Icc 0 1 ⊆ γ '' Icc 0 1 := by
    have h3 : β '' closure (Ioo 0 1) ⊆ closure (β '' Ioo 0 1) := ContinuousOn.image_closure (by rw [closure_Ioo zero_ne_one]; exact hβ.cont)
    rw [closure_Ioo zero_ne_one] at h3
    exact h3.trans (closure_minimal hS (isCompact_Icc.image_of_continuousOn hγ.cont).isClosed)
  have hoff : ∀ y, (fold ω c)^[T] y ∈ Y → ∀ i, y ∉ K i := fun y hy i hi => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (X.cyc.mapsTo.iterate T (mem_iUnion.2 ⟨i, hi⟩))
    exact disjoint_left.1 (X.off j) hj hy
  have hb : Bridge Y₂ (K (e a)) (K (e b')) β := by
    refine ⟨hβ.cont, h1 hβ.first, h2 hβ.last, fun t ht => ?_, hβ.inj⟩
    have h3 : (fold ω c)^[T] (β t) ∈ Y := hβ.maps ht
    obtain ⟨u, hu, he⟩ := hS ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le hu.1 with h4 | h4
    · exact absurd (by rw [← he, ← h4]; exact hγ.first) (hoff _ h3 (e a))
    rcases eq_or_lt_of_le hu.2 with h5 | h5
    · exact absurd (by rw [← he, h5]; exact hγ.last) (hoff _ h3 (e b'))
    · rw [← he]; exact hY (hγ.maps ⟨h4, h5⟩)
  refine ⟨β '' Icc 0 1, ⟨e a, e b', β, hb, fun h => absurd h hij, ?_, rfl⟩, ?_, hcl'⟩
  · by_contra hM
    obtain ⟨a₂, ha₂⟩ := hwide _ _ _ hij hb.isPath (not_le.1 hM)
    have h5 := L.image_path hβ.isPath
    rw [e1, e2] at hcl h5
    exact hown _ _ β hij ⟨hβ.cont.mono Ioo_subset_Icc_self, hβ.maps, hb.isPath.first, hb.isPath.last⟩ h5 (huniq _ _ _ _ _ _ hij ha₂ hcl)
  · refine ⟨(isCompact_Icc.image_of_continuousOn hβ.cont).isSigmaCompact, isPreconnected_Icc.image _ hβ.cont, ?_⟩
    have := hA.sigmaFinite
    exact Measure.sigmaFinite_of_le _ (Measure.restrict_mono hcl' le_rfl)

/-- **The arcs with two pieces in the tile.** The classes between bushes of one flower are counted once, with the factor `1 / 4`. -/
theorem width_two_le [Fintype α] [NeZero p] (L : Level ω c Y P K T I b P' Pa') (g : α → Prop) [DecidablePred g] (hg : ∀ a, g a ↔ ∃ x y : ZMod p, h a = e x ∧ h' a = e y ∧ y - x ∈ (treeDist_visits (steady s) T).nextTo) (hloop : ∀ a, h a ≠ h' a) :
    width {R | ∃ (x y j j' : ZMod p) (S S' : Set ℂ), x ≠ y ∧ y - x ∈ (treeDist_visits (steady s) T).nextTo ∧ j ≠ x ∧ j' ≠ j ∧ S ∈ pieceFam ω c Y P K Pa xs ys h h' U e T I b (tileOf (steady s) T x y, x, j) ∧ S' ∈ pieceFam ω c Y P K Pa xs ys h h' U e T I b (tileOf (steady s) T x y, j, j') ∧ IsArc S ∧ IsArc S' ∧ S ⊆ R ∧ S' ⊆ R ∧ Disjoint S S'} ≤
      (∑ a with g a, pathWidth Y (K (h a)) (K (h' a)) (arcPath P xs ys a)) / 4 + 2 * ∑ a with ¬ g a, pathWidth Y (K (h a)) (K (h' a)) (arcPath P xs ys a) := by
  classical
  set D := treeDist_visits (steady s) T with hD
  set G := D.nextTo with hG
  have hmem : ∀ {x y : ZMod p}, x ≠ y → y - x ∈ G → visits (steady s) T x y = 1 := fun {x y} hxy hG => by
    rcases TreeDist.mem_nextTo.1 hG with h | h
    · exact absurd (sub_eq_zero.1 h).symm hxy
    · have := h x; rwa [add_sub_cancel] at this
  have hcongr : ∀ {x y y' : ZMod p}, x ≠ y → x ≠ y' → y - x ∈ G → y' - x ∈ G → tileOf (steady s) T x y = tileOf (steady s) T x y' := fun {x y y'} h1 h2 h3 h4 => by
    refine tileOf_congr h1 h2 (hmem h1 h3) (hmem h2 h4) ?_
    by_cases hy : y = y'
    · exact .inl hy
    · refine .inr (hmem hy ?_)
      have := G.sub_mem h4 h3; rwa [sub_sub_sub_cancel_right] at this
  have hcomm : ∀ {x y : ZMod p}, x ≠ y → y - x ∈ G → tileOf (steady s) T x y = tileOf (steady s) T y x := fun h1 h2 => tileOf_comm h1 (hmem h1 h2)
  -- the tile of a bush
  by_cases hG0 : ∃ δ ∈ G, δ ≠ 0
  swap
  · refine le_trans (le_of_eq ?_) (zero_le (a := _))
    have h0 : ∀ {A : Set (Set ℂ)}, A = ∅ → width A = 0 := fun h => by rw [h]; simpa using width_biUnion_le (∅ : Finset ℕ) fun _ => (∅ : Set (Set ℂ))
    refine h0 (eq_empty_of_forall_notMem ?_)
    rintro R ⟨x, y, -, -, -, -, hxy, hyG, -⟩
    exact hG0 ⟨_, hyG, sub_ne_zero.2 (Ne.symm hxy)⟩
  obtain ⟨δ, hδ, hδ0⟩ := hG0
  set Ω : ZMod p → List Bool := fun x => tileOf (steady s) T x (x + δ) with hΩ
  have hΩe : ∀ {x y : ZMod p}, x ≠ y → y - x ∈ G → tileOf (steady s) T x y = Ω x := fun {x y} h1 h2 => hcongr h1 (fun h => hδ0 (by simpa using h.symm)) h2 (by rwa [add_sub_cancel_left])
  have hΩs : ∀ {x y : ZMod p}, x ≠ y → y - x ∈ G → Ω x = Ω y := fun {x y} h1 h2 => by
    rw [← hΩe h1 h2, hcomm h1 h2]; exact hΩe h1.symm (by rw [← neg_sub]; exact G.neg_mem h2)
  -- the numbers of the bushes
  choose r hr using X.bij.2
  have hre : ∀ x, r (e x) = x := fun x => X.bij.1 (hr (e x))
  have hgr : ∀ a, g a ↔ r (h' a) - r (h a) ∈ G := fun a => by
    rw [hg]; constructor
    · rintro ⟨x, y, h1, h2, h3⟩; rw [h1, h2, hre, hre]; exact h3
    · exact fun h3 => ⟨_, _, (hr _).symm, (hr _).symm, h3⟩
  -- the families of lifts
  set F : List Bool → α → Set (Set ℂ) := fun v a => liftFam ω c Y P K Pa xs ys h h' U e T I b a v with hF
  have hin : ∀ {x j : ZMod p} {S : Set ℂ} {v : List Bool}, x ≠ j → v = Ω x → S ∈ pieceFam ω c Y P K Pa xs ys h h' U e T I b (v, x, j) → (j - x ∈ G ∧ ∃ a, g a ∧ S ∈ F (Ω (r (h a))) a) ∨ ∃ a, ¬ g a ∧ (S ∈ F (Ω (r (h a))) a ∨ S ∈ F (Ω (r (h' a))) a) := by
    rintro x j S v hxj rfl hS
    obtain ⟨a, h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := X.exists_liftFam L hS
    · have e1 : r (h a) = x := by rw [h2]; exact hre x
      have e2 : r (h' a) = j := by rw [h3]; exact hre j
      by_cases hga : g a
      · left; refine ⟨?_, a, hga, by rw [e1]; exact h1⟩
        rw [hgr, e1, e2] at hga; exact hga
      · exact .inr ⟨a, hga, .inl (by rw [e1]; exact h1)⟩
    · have e1 : r (h' a) = x := by rw [h2]; exact hre x
      have e2 : r (h a) = j := by rw [h3]; exact hre j
      by_cases hga : g a
      · have hga' := hga
        rw [hgr, e1, e2] at hga'
        have h4 : j - x ∈ G := by rw [← neg_sub]; exact G.neg_mem hga'
        left; refine ⟨h4, a, hga, ?_⟩
        rw [e2, ← hΩs hxj h4]; exact h1
      · exact .inr ⟨a, hga, .inr (by rw [e1]; exact h1)⟩
  set 𝒜 : Set (Set ℂ) := {R | ∃ S S' : Set ℂ, (∃ a : {a // g a}, S ∈ F (Ω (r (h a))) a) ∧ (∃ a : {a // g a}, S' ∈ F (Ω (r (h a))) a) ∧ IsArc S ∧ IsArc S' ∧ S ⊆ R ∧ S' ⊆ R ∧ Disjoint S S'} with h𝒜
  set ℬ : Set (Set ℂ) := (⋃ a ∈ Finset.univ.filter fun a => ¬ g a, F (Ω (r (h a))) a) ∪ ⋃ a ∈ Finset.univ.filter fun a => ¬ g a, F (Ω (r (h' a))) a with hℬ
  have hcov : ∀ R ∈ {R | ∃ (x y j j' : ZMod p) (S S' : Set ℂ), x ≠ y ∧ y - x ∈ G ∧ j ≠ x ∧ j' ≠ j ∧ S ∈ pieceFam ω c Y P K Pa xs ys h h' U e T I b (tileOf (steady s) T x y, x, j) ∧ S' ∈ pieceFam ω c Y P K Pa xs ys h h' U e T I b (tileOf (steady s) T x y, j, j') ∧ IsArc S ∧ IsArc S' ∧ S ⊆ R ∧ S' ⊆ R ∧ Disjoint S S'}, IsArc R → ∃ S ∈ 𝒜 ∪ ℬ, IsArc S ∧ S ⊆ R := by
    rintro R ⟨x, y, j, j', S, S', hxy, hyG, hjx, hjj, hS, hS', a1, a2, a3, a4, a5⟩ hR
    rcases hin hjx.symm (hΩe hxy hyG) hS with ⟨hjG, a, ha, hSa⟩ | ⟨a, ha, hSa⟩
    · rcases hin hjj.symm ((hΩe hxy hyG).trans (hΩs hjx.symm hjG)) hS' with ⟨-, a', ha', hSa'⟩ | ⟨a', ha', hSa'⟩
      · exact ⟨R, .inl ⟨S, S', ⟨⟨a, ha⟩, hSa⟩, ⟨⟨a', ha'⟩, hSa'⟩, a1, a2, a3, a4, a5⟩, hR, Subset.rfl⟩
      · exact ⟨S', .inr (hSa'.imp (fun h => mem_iUnion₂.2 ⟨a', by simpa using ha', h⟩) fun h => mem_iUnion₂.2 ⟨a', by simpa using ha', h⟩), a2, a4⟩
    · exact ⟨S, .inr (hSa.imp (fun h => mem_iUnion₂.2 ⟨a, by simpa using ha, h⟩) fun h => mem_iUnion₂.2 ⟨a, by simpa using ha, h⟩), a1, a3⟩
  refine (width_le_of_overflow hcov).trans ((width_union_le _ _).trans (add_le_add ?_ ?_))
  · -- two pieces cost four times as much
    have h4 := sum_sq_mul_width_le (Finset.univ : Finset Unit) (U := fun _ => univ) (fun _ _ => MeasurableSet.univ) (fun _ _ _ _ h => absurd rfl h) (𝒯 := fun _ => 𝒜) (fun _ _ _ _ => subset_univ _) (𝒮 := fun a : {a // g a} => F (Ω (r (h a))) a) (fun _ => 2) (by
      rintro - - R ⟨S, S', h1, h2, a1, a2, a3, a4, a5⟩ -
      refine ⟨![S, S'], fun q => ?_, fun q q' hq => ?_⟩
      · fin_cases q
        exacts [⟨h1, a1, a3⟩, ⟨h2, a2, a4⟩]
      · fin_cases q <;> fin_cases q'
        exacts [absurd rfl hq, a5, a5.symm, absurd rfl hq])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul] at h4
    have h5 : ∑ a : {a // g a}, width (F (Ω (r (h a))) a) ≤ ∑ a with g a, pathWidth Y (K (h a)) (K (h' a)) (arcPath P xs ys a) := by
      rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
      exact Finset.sum_le_sum fun a _ => X.width_lift_le L (hloop a) _
    rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num)), mul_comm]
    refine le_trans (le_of_eq ?_) (h4.trans h5)
    norm_num
  · refine (width_union_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add ((width_biUnion_le _ _).trans (Finset.sum_le_sum fun a _ => X.width_lift_le L (hloop a) _)) ((width_biUnion_le _ _).trans (Finset.sum_le_sum fun a _ => X.width_lift_le L (hloop a) _))

/-- **Good arcs inside the flowers.** -/
theorem width_flower_le [Fintype α] [NeZero p] (hs : TwoSides (fold ω c) (K ∘ e) U s) (hTN : T ≤ N + 1) (hT : (T : ZMod p) = 0) (L : Level ω c Y P K T I b P' Pa') (g : α → Prop) [DecidablePred g] (hg : ∀ a, g a ↔ ∃ x y : ZMod p, h a = e x ∧ h' a = e y ∧ y - x ∈ (treeDist_visits (steady s) T).nextTo) (hloop : ∀ a, h a ≠ h' a)
    {Y₁ Y₂ E₂ : Set ℂ} {z₂ : ℂ} {Pa₂ : Fin k → ℂ → ℂ} (H₂ : HoledDomain Y₂ E₂ K z₂ Pa₂) (hY : Y₁ ⊆ Y₂) (hY₁ : ∀ y ∈ Y₁, y ∉ ⋃ d, I d → (fold ω c)^[T] y ∈ Y) {M : ℝ≥0∞}
    (hwide : ∀ i j δ, i ≠ j → IsPath Y₂ (K i) (K j) δ → M < pathWidth Y₂ (K i) (K j) δ → ∃ a, SysClass P Pa xs ys h h' a i j δ)
    (huniq : ∀ a a' i j γ γ', i ≠ j → SysClass P Pa xs ys h h' a i j γ → SysClass P Pa xs ys h h' a' i j γ' → SameLifts P (Pa i) (Pa j) γ γ')
    (hown : ∀ i j β, i ≠ j → IsPath ((fold ω c)^[T] ⁻¹' Y) (K i) (K j) β → IsPath Y (K i) (K j) ((fold ω c)^[T] ∘ β) → ¬ SameLifts P (Pa i) (Pa j) β ((fold ω c)^[T] ∘ β)) :
    width {R | ∃ (x y : ZMod p) (γ : ℝ → ℂ), x ≠ y ∧ y - x ∈ (treeDist_visits (steady s) T).nextTo ∧ Bridge Y₁ (K (e x)) (K (e y)) γ ∧ GoodAt ω c Y P Pa xs ys h h' T I b γ ∧ R = γ '' Icc 0 1} ≤
      (27 * k : ℕ) * (M + ENNReal.ofReal (81 * Real.pi)) + ((∑ a with g a, pathWidth Y (K (h a)) (K (h' a)) (arcPath P xs ys a)) / 4 + 2 * ∑ a with ¬ g a, pathWidth Y (K (h a)) (K (h' a)) (arcPath P xs ys a)) := by
  refine le_trans ?_ ((width_union_le _ _).trans (add_le_add (X.width_own_le hs hT L H₂ hY hwide huniq hown) (X.width_two_le (s := s) L g hg hloop)))
  refine width_le_of_overflow ?_
  rintro _ ⟨x, y, γ, hxy, hyG, hγ, hgood, rfl⟩ hA
  refine ⟨_, ?_, hA, Subset.rfl⟩
  have hv : visits (steady s) T x y = 1 := by
    rcases TreeDist.mem_nextTo.1 hyG with h | h
    · exact absurd (sub_eq_zero.1 h).symm hxy
    · have := h x; rwa [add_sub_cancel] at this
  obtain ⟨l, h1, h2, h3⟩ := X.exists_walk hs hTN L hY₁ hγ hA hgood
  rcases exists_essential hxy hv h1 with h4 | ⟨j, j', h4, -, h6, h7⟩
  · obtain ⟨q, hq, hqe⟩ := List.mem_map.1 h4
    obtain ⟨h5, -, h7⟩ := h3 q hq
    rw [hqe, hT, add_zero, add_zero] at h5
    exact .inl ⟨x, y, γ, q.2, hxy, hv, hγ, rfl, h5, h7⟩
  · obtain ⟨m, hm, hme⟩ := List.sublist_map_iff.1 h7
    obtain ⟨q, q', rfl⟩ := List.length_eq_two.1 (by have := congrArg List.length hme; simpa using this.symm)
    obtain ⟨e1, e2⟩ : (tileOf (steady s) T x y, x + T, j) = q.1 ∧ (tileOf (steady s) T x y, j, j') = q'.1 := by simpa using hme
    have h8 := h3 q (hm.subset (by simp))
    have h9 := h3 q' (hm.subset (by simp))
    have h10 := h2.sublist hm
    rw [← e1, hT, add_zero] at h8
    rw [← e2] at h9
    rw [hT, add_zero] at h4
    exact .inr ⟨x, y, j, j', q.2, q'.2, hxy, hyG, h4, h6, h8.1, h9.1, h8.2.1, h9.2.1, h8.2.2, h9.2.2, by simpa using h10⟩

end Frame

end

end MLC.Waves
