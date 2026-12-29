import MlcUnconditional.SystemSides
import MlcUnconditional.CutWalks

/-!
# The addresses of the pieces of an arc

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

A piece of the time `T` is an arc between two islands of the time `T` whose image under `f^T` is in a class of the invariant system.

* `Frame`: a primitive cycle, an invariant system and a cut of order `N`.
* **`Frame.sided`**: for `T ≤ N + 1` the images of the two islands of a piece are on one side of the cut at all times.
* **`Frame.lift_unique`**: a lift of a path between different bushes under `f^T` is determined by the sides in its address.
* **`Frame.width_lift_le`**: the pieces with given sides that belong to one class have together at most the width of this class.
* **`Frame.width_fits_le`**: the pieces with given sides whose last image leaves a given bush have together at most the width of the classes of the system at this bush.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {k : ℕ} {Y : Set ℂ} {P : ℂ → ℂ} {K : Fin k → Set ℂ} {Pa : Fin k → ℂ → ℂ} {next : Fin k → Fin k} {α : Type*} {xs ys : α → ℝ} {h h' : α → Fin k} {E : Set ℂ} {U : Bool → Set ℂ} {N : ℕ} {p : ℕ} {e : ZMod p → Fin k}

/-- A primitive cycle with an invariant system and a cut; `e` numbers the bushes along the cycle, from the bush over `c`, which is `e 1`. -/
structure Frame (ω : ℂ ≃ₜ ℂ) (c : ℂ) (Y : Set ℂ) (P : ℂ → ℂ) (K : Fin k → Set ℂ) (Pa : Fin k → ℂ → ℂ) (next : Fin k → Fin k) (xs ys : α → ℝ) (h h' : α → Fin k) (E : Set ℂ) (N : ℕ) (U : Bool → Set ℂ) (e : ZMod p → Fin k) : Prop where
  cyc : PrimCycle ω c K next
  dom : Dom Y P
  off : ∀ i, Disjoint (K i) Y
  ring : ∀ i, RingCov Y (K i) (Pa i)
  inv : InvariantSystem ω c Y P K Pa xs ys h h'
  ne : ∀ a, xs a ≠ ys a
  path : ∀ a, IsPath Y (K (h a)) (K (h' a)) (arcPath P xs ys a)
  cut : Cut ω c K (sysSet (P ∘ uncayley) K xs ys) E N U
  lev : ∀ n, ∃ (k' : ℕ) (I : Fin k' → Set ℂ) (b : Fin k' → Fin k) (P' : ℂ → ℂ) (Pa' : Fin k' → ℂ → ℂ), Level ω c Y P K n I b P' Pa'
  bij : Function.Bijective e
  step : ∀ a, next (e a) = e (a + 1)
  base : c ∈ K (e 1)

lemma _root_.MLC.Tiles.Sided.swap {f : ℂ → ℂ} {C : ZMod p → Set ℂ} {T : ℕ} : ∀ {A B : Set ℂ}, Sided f C U T (A, B) → Sided f C U T (B, A) := by
  induction T with
  | zero => exact fun h => ⟨h.2, h.1⟩
  | succ T ih => exact fun ⟨⟨σ, h1, h2⟩, h3⟩ => ⟨⟨σ, h2, h1⟩, ih h3⟩

lemma _root_.MLC.Tiles.HasAddr.labels {f : ℂ → ℂ} {C : ZMod p → Set ℂ} {T : ℕ} : ∀ {x : Set ℂ × Set ℂ} {w : Address p}, HasAddr f C U T x w → MapsTo f^[T] x.1 (C w.2.1) ∧ MapsTo f^[T] x.2 (C w.2.2) := by
  induction T with
  | zero => exact fun h => ⟨h.2.1, h.2.2⟩
  | succ T ih =>
    rintro x w ⟨σ, w', rfl, -, h3⟩
    obtain ⟨h4, h5⟩ := ih h3
    exact ⟨fun z hz => by rw [Function.iterate_succ_apply]; exact h4 (mem_image_of_mem f hz), fun z hz => by rw [Function.iterate_succ_apply]; exact h5 (mem_image_of_mem f hz)⟩

lemma tendsto_infDist_mono {A B : Set ℂ} {l : Filter ℝ} {β : ℝ → ℂ} (hAn : A.Nonempty) (hAB : A ⊆ B) (hl : Tendsto (fun u => infDist (β u) A) l (𝓝 0)) : Tendsto (fun u => infDist (β u) B) l (𝓝 0) := squeeze_zero (fun _ => infDist_nonneg) (fun _ => infDist_le_infDist_of_subset hAB hAn) hl

lemma eventually_mem_of_infDist {A V : Set ℂ} {l : Filter ℝ} {β : ℝ → ℂ} (hA : IsCompact A) (hAn : A.Nonempty) (hV : IsOpen V) (hAV : A ⊆ V) (hl : Tendsto (fun u => infDist (β u) A) l (𝓝 0)) : ∀ᶠ t in l, β t ∈ V := by
  obtain ⟨δ, hδ, h2⟩ := hA.exists_thickening_subset_open hV hAV
  filter_upwards [hl.eventually (gt_mem_nhds hδ)] with t ht
  exact h2 ((mem_thickening_iff_infDist_lt hAn).2 ht)

/-- Two compact sets that a path comes near at the same time meet. -/
lemma inter_nonempty_of_near {A B : Set ℂ} {l : Filter ℝ} [l.NeBot] {β : ℝ → ℂ} (hA : IsCompact A) (hAn : A.Nonempty) (hB : IsCompact B) (hBn : B.Nonempty) (h1 : Tendsto (fun u => infDist (β u) A) l (𝓝 0)) (h2 : Tendsto (fun u => infDist (β u) B) l (𝓝 0)) : (A ∩ B).Nonempty := by
  by_contra hd
  obtain ⟨δ, hδ, h3⟩ := (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hd)).exists_thickenings hA hB.isClosed
  obtain ⟨t, t1, t2⟩ := ((h1.eventually (gt_mem_nhds hδ)).and (h2.eventually (gt_mem_nhds hδ))).exists
  exact disjoint_left.1 h3 ((mem_thickening_iff_infDist_lt hAn).2 t1) ((mem_thickening_iff_infDist_lt hBn).2 t2)

/-- The image of a path under a continuous map comes near the image of the compact set. -/
lemma tendsto_infDist_image {f : ℂ → ℂ} (hf : Continuous f) {A : Set ℂ} {l : Filter ℝ} {β : ℝ → ℂ} (hA : IsCompact A) (hAn : A.Nonempty) (h1 : Tendsto (fun u => infDist (β u) A) l (𝓝 0)) : Tendsto (fun u => infDist ((f ∘ β) u) (f '' A)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hU : IsOpen {y | infDist (f y) (f '' A) < ε} := isOpen_lt ((continuous_infDist_pt _).comp hf) continuous_const
  filter_upwards [eventually_mem_of_infDist hA hAn hU (fun y hy => by show infDist (f y) (f '' A) < ε; rw [infDist_zero_of_mem (mem_image_of_mem f hy)]; exact hε) h1] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]; exact ht

/-- A connected set over a bush is in one island. -/
lemma Level.island_of {n k' : ℕ} {I : Fin k' → Set ℂ} {b : Fin k' → Fin k} {P' : ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} (L : Level ω c Y P K n I b P' Pa') {A : Set ℂ} (hA : IsPreconnected A) (hAn : A.Nonempty) {i : Fin k} (hm : MapsTo (fold ω c)^[n] A (K i)) : ∃ d, b d = i ∧ A ⊆ I d := by
  obtain ⟨E', z', H'⟩ := L.holed
  obtain ⟨w, hw⟩ := hAn
  obtain ⟨d, hd1, hdw⟩ := L.fib i w (hm hw)
  exact ⟨d, hd1, subset_one (fun e => (H'.compact e).isClosed) H'.disj hA (fun z hz => by obtain ⟨d, -, h1⟩ := L.fib i z (hm hz); exact mem_iUnion.2 ⟨d, h1⟩) ⟨w, hw, hdw⟩⟩

namespace Frame

variable (X : Frame ω c Y P K Pa next xs ys h h' E N U e)
include X

lemma surj : Function.Surjective next := fun i => by
  obtain ⟨a, rfl⟩ := X.bij.2 i
  exact ⟨e (a - 1), by rw [X.step, sub_add_cancel]⟩

/-- An island is over the bush of `c`, or on one side. -/
lemma side_or {n : ℕ} (hn : n ≤ N) {A : Set ℂ} (hA : IsPreconnected A) (hm : MapsTo (fold ω c)^[n + 1] A (⋃ i, K i)) : fold ω c '' A ⊆ K (e 1) ∨ ∃ σ, A ⊆ U σ := by
  by_cases h0 : ∃ i, c ∈ K (next i) ∧ A ⊆ K i
  · obtain ⟨i, hi, hAi⟩ := h0
    left
    have h1 : next i = e 1 := by
      by_contra hne; exact disjoint_left.1 (X.cyc.disj _ _ hne) hi X.base
    rw [← h1, ← X.cyc.image i]; exact image_mono hAi
  · right
    push Not at h0
    exact X.cut.side_of_island X.cyc subset_union_left hA hn hm h0 X.surj

/-- **The images of the two islands of a piece are on one side.** -/
theorem sided_forward (T : ℕ) (hT : T ≤ N + 1) : ∀ {A A' : Set ℂ} {β : ℝ → ℂ} {a : α}, IsCompact A → IsPreconnected A → A.Nonempty → IsCompact A' → IsPreconnected A' → A'.Nonempty → IsPath ((fold ω c)^[T] ⁻¹' Y) A A' β → MapsTo (fold ω c)^[T] A (K (h a)) → MapsTo (fold ω c)^[T] A' (K (h' a)) →
    SameLifts P (Pa (h a)) (Pa (h' a)) ((fold ω c)^[T] ∘ β) (arcPath P xs ys a) → Sided (fold ω c) (K ∘ e) U T (A, A') := by
  induction T with
  | zero =>
    intro A A' β a _ _ _ _ _ _ _ m1 m2 _
    obtain ⟨i, hi⟩ := X.bij.2 (h a)
    obtain ⟨j, hj⟩ := X.bij.2 (h' a)
    exact ⟨⟨i, by rw [Function.comp_apply, hi]; exact m1⟩, ⟨j, by rw [Function.comp_apply, hj]; exact m2⟩⟩
  | succ T ih =>
    intro A A' β a c1 p1 n1 c2 p2 n2 hβ m1 m2 hs
    have hfc := continuous_fold (ω := ω) (c := c)
    refine ⟨?_, ih (by omega) (β := fold ω c ∘ β) (a := a) (c1.image hfc) (p1.image _ hfc.continuousOn) (n1.image _) (c2.image hfc) (p2.image _ hfc.continuousOn) (n2.image _) ⟨hfc.comp_continuousOn hβ.cont, fun t ht => ?_, tendsto_infDist_image hfc c1 n1 hβ.first, tendsto_infDist_image hfc c2 n2 hβ.last⟩ ?_ ?_ ?_⟩
    · obtain ⟨k', I, b, P', Pa', L⟩ := X.lev (T + 1)
      obtain ⟨E', z', H'⟩ := L.holed
      obtain ⟨d, hd, hAd⟩ := L.island_of p1 n1 m1
      obtain ⟨d', hd', hAd'⟩ := L.island_of p2 n2 m2
      have hb : IsPath ((fold ω c)^[T + 1] ⁻¹' Y) (I d) (I d') β := ⟨hβ.cont, hβ.maps, tendsto_infDist_mono n1 hAd hβ.first, tendsto_infDist_mono n2 hAd' hβ.last⟩
      have hU : ∀ d, MapsTo (fold ω c)^[T + 1] (I d) (⋃ i, K i) := fun d z hz => mem_iUnion.2 ⟨_, L.maps d hz⟩
      rcases X.side_or (by omega) (H'.pieces.conn d) (hU d) with h1 | ⟨σ, h1⟩ <;> rcases X.side_or (by omega) (H'.pieces.conn d') (hU d') with h2 | ⟨τ, h2⟩
      · exact ⟨true, .inl ((image_mono hAd).trans h1), .inl ((image_mono hAd').trans h2)⟩
      · exact ⟨τ, .inl ((image_mono hAd).trans h1), .inr (hAd'.trans h2)⟩
      · exact ⟨σ, .inr (hAd.trans h1), .inl ((image_mono hAd').trans h2)⟩
      · obtain rfl := Level.same_side X.cyc X.surj X.dom X.off X.ring X.inv X.ne X.cut X.lev (N - T) (T + 1) (by omega) L a d d' β hb hd hd' hs σ τ h1 h2
        exact ⟨σ, .inr (hAd.trans h1), .inr (hAd'.trans h2)⟩
    · have := hβ.maps ht
      show (fold ω c)^[T] (fold ω c (β t)) ∈ Y
      rw [← Function.iterate_succ_apply]; exact this
    · rintro _ ⟨z, hz, rfl⟩; rw [← Function.iterate_succ_apply]; exact m1 hz
    · rintro _ ⟨z, hz, rfl⟩; rw [← Function.iterate_succ_apply]; exact m2 hz
    · rw [Function.iterate_succ, Function.comp_assoc] at hs; exact hs

/-- **The images of the two islands of a piece are on one side**, in both directions. -/
theorem sided {T : ℕ} (hT : T ≤ N + 1) {A A' : Set ℂ} {β : ℝ → ℂ} {a : α} {i j : Fin k} (c1 : IsCompact A) (p1 : IsPreconnected A) (n1 : A.Nonempty) (c2 : IsCompact A') (p2 : IsPreconnected A') (n2 : A'.Nonempty) (hβ : IsPath ((fold ω c)^[T] ⁻¹' Y) A A' β) (m1 : MapsTo (fold ω c)^[T] A (K i)) (m2 : MapsTo (fold ω c)^[T] A' (K j))
    (hs : SysClass P Pa xs ys h h' a i j ((fold ω c)^[T] ∘ β)) : Sided (fold ω c) (K ∘ e) U T (A, A') := by
  rcases hs with ⟨rfl, rfl, hs⟩ | ⟨rfl, rfl, hs⟩
  · exact X.sided_forward T hT c1 p1 n1 c2 p2 n2 hβ m1 m2 hs
  · refine (X.sided_forward T hT (β := rev β) c2 p2 n2 c1 p1 n1 hβ.reverse m2 m1 ?_).swap
    have h2 := hs.reverse
    rw [rev_rev] at h2; exact h2

lemma zero_notMem (σ : Bool) : ω.symm 0 ∉ U σ := fun h0 => (X.cut.cover _).2 ⟨σ, h0⟩ (X.cut.bush _ X.base (by rw [fold_crit]; exact X.base))

/-- Two paths that differ by the sign and begin at islands on one side. -/
lemma not_neg {T : ℕ} {σ : Bool} {A B : Set ℂ} {β δ : ℝ → ℂ} (c1 : IsCompact A) (p1 : IsPreconnected A) (n1 : A.Nonempty) (c2 : IsCompact B) (n2 : B.Nonempty) (m1 : MapsTo (fold ω c)^[T + 1] A (⋃ i, K i)) (h1 : Tendsto (fun t => infDist (β t) A) (𝓝[>] 0) (𝓝 0)) (h2 : Tendsto (fun t => infDist (δ t) B) (𝓝[>] 0) (𝓝 0))
    (s1 : fold ω c '' A ⊆ K (e 1) ∨ A ⊆ U σ) (s2 : fold ω c '' B ⊆ K (e 1) ∨ B ⊆ U σ) (h0 : ¬ fold ω c '' A ⊆ K (e 1)) (hneg : ∀ t ∈ Ioo (0 : ℝ) 1, β t = foldNeg ω (δ t)) : False := by
  have hfc := continuous_fold (ω := ω) (c := c)
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  have hA := s1.resolve_left h0
  rcases s2 with s2 | s2
  · -- the images begin at one island
    have h3 := tendsto_infDist_image hfc c1 n1 h1
    have h4 := tendsto_infDist_mono (n2.image _) s2 (tendsto_infDist_image hfc c2 n2 h2)
    have h5 : Tendsto (fun t => infDist ((fold ω c ∘ β) t) (K (e 1))) (𝓝[>] 0) (𝓝 0) := h4.congr' (by
      filter_upwards [hI] with t ht
      rw [Function.comp_apply, Function.comp_apply, hneg t ht, fold_foldNeg])
    exact h0 (X.cyc.island T (p1.image _ hfc.continuousOn) (by
      rintro _ ⟨z, hz, rfl⟩; rw [← Function.iterate_succ_apply]; exact m1 hz) (inter_nonempty_of_near (c1.image hfc) (n1.image _) (X.cyc.compact _) (X.cyc.nonempty _) h3 h5))
  · obtain ⟨t, ⟨t1, t2⟩, t3⟩ := (((eventually_mem_of_infDist c1 n1 (X.cut.isOpen σ) hA h1).and (eventually_mem_of_infDist c2 n2 (X.cut.isOpen σ) s2 h2)).and hI).exists
    have h3 : β t = δ t := X.cut.inj σ t1 t2 (by rw [hneg t t3, fold_foldNeg])
    have h4 : δ t = ω.symm 0 := eq_crit_of_foldNeg (h3.symm.trans (hneg t t3))
    exact X.zero_notMem σ (h4 ▸ t2)

/-- **A lift is determined by the sides in its address.** -/
theorem lift_unique {i j : Fin k} (hij : i ≠ j) (T : ℕ) : ∀ {A A' B B' : Set ℂ} {β δ : ℝ → ℂ} {w w' : Address p}, IsCompact A → IsPreconnected A → A.Nonempty → IsCompact A' → IsPreconnected A' → A'.Nonempty → IsCompact B → IsPreconnected B → B.Nonempty → IsCompact B' → IsPreconnected B' → B'.Nonempty →
    IsPath ((fold ω c)^[T] ⁻¹' Y) A A' β → IsPath ((fold ω c)^[T] ⁻¹' Y) B B' δ → MapsTo (fold ω c)^[T] A (K i) → MapsTo (fold ω c)^[T] A' (K j) → MapsTo (fold ω c)^[T] B (K i) → MapsTo (fold ω c)^[T] B' (K j) → (∀ t ∈ Ioo (0 : ℝ) 1, (fold ω c)^[T] (β t) = (fold ω c)^[T] (δ t)) →
    HasAddr (fold ω c) (K ∘ e) U T (A, A') w → HasAddr (fold ω c) (K ∘ e) U T (B, B') w' → w.1 = w'.1 → ∀ t ∈ Ioo (0 : ℝ) 1, β t = δ t := by
  have hfc := continuous_fold (ω := ω) (c := c)
  induction T with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he _ _ _ => he
  | succ T ih =>
    intro A A' B B' β δ w w' a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hβ hδ m1 m2 m3 m4 he hw hw' hww
    obtain ⟨σ, v, rfl, s1, hv⟩ := hw
    obtain ⟨σ', v', rfl, s2, hv'⟩ := hw'
    obtain ⟨rfl, hvv⟩ : σ = σ' ∧ v.1 = v'.1 := List.cons.inj hww
    have him : ∀ {A A' : Set ℂ} {β : ℝ → ℂ}, IsCompact A → A.Nonempty → IsCompact A' → A'.Nonempty → IsPath ((fold ω c)^[T + 1] ⁻¹' Y) A A' β → IsPath ((fold ω c)^[T] ⁻¹' Y) (fold ω c '' A) (fold ω c '' A') (fold ω c ∘ β) := fun c1 n1 c2 n2 hβ =>
      ⟨hfc.comp_continuousOn hβ.cont, fun t ht => by show (fold ω c)^[T] (fold ω c _) ∈ Y; rw [← Function.iterate_succ_apply]; exact hβ.maps ht, tendsto_infDist_image hfc c1 n1 hβ.first, tendsto_infDist_image hfc c2 n2 hβ.last⟩
    have hmi : ∀ {A : Set ℂ} {i : Fin k}, MapsTo (fold ω c)^[T + 1] A (K i) → MapsTo (fold ω c)^[T] (fold ω c '' A) (K i) := fun hm => by
      rintro _ ⟨z, hz, rfl⟩; rw [← Function.iterate_succ_apply]; exact hm hz
    have h1 := ih (β := fold ω c ∘ β) (δ := fold ω c ∘ δ) (a1.image hfc) (a2.image _ hfc.continuousOn) (a3.image _) (a4.image hfc) (a5.image _ hfc.continuousOn) (a6.image _) (b1.image hfc) (b2.image _ hfc.continuousOn) (b3.image _) (b4.image hfc) (b5.image _ hfc.continuousOn) (b6.image _)
      (him a1 a3 a4 a6 hβ) (him b1 b3 b4 b6 hδ) (hmi m1) (hmi m2) (hmi m3) (hmi m4) (fun t ht => by have := he t ht; rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at this; exact this) hv hv' hvv
    have hz : ∀ t ∈ Ioo (0 : ℝ) 1, δ t ≠ ω.symm 0 := fun t ht h0 => by
      have h2 : (fold ω c)^[T + 1] (δ t) ∈ Y := hδ.maps ht
      rw [h0, Function.iterate_succ_apply] at h2
      obtain ⟨i, hi⟩ := mem_iUnion.1 (X.cyc.mapsTo.iterate T (mem_iUnion.2 ⟨e 1, show fold ω c (ω.symm 0) ∈ K (e 1) by rw [fold_crit]; exact X.base⟩))
      exact disjoint_left.1 (X.off i) hi h2
    rcases eq_or_foldNeg_of_lifts hβ.cont hδ.cont hz h1 with h2 | h2
    · exact h2
    exfalso
    have hU : ∀ {A : Set ℂ} {i : Fin k}, MapsTo (fold ω c)^[T + 1] A (K i) → MapsTo (fold ω c)^[T + 1] A (⋃ i, K i) := fun hm z hz => mem_iUnion.2 ⟨_, hm hz⟩
    -- one of the ends is not over the bush of `c`
    by_cases h0 : fold ω c '' A ⊆ K (e 1)
    · refine X.not_neg a4 a5 a6 b4 b6 (hU m2) hβ.last hδ.last s1.2 s2.2 (fun h0' => hij ?_) fun t ht => h2 _ (mem_rev ht)
      -- both ends would be over one bush
      have h3 : ∀ {A : Set ℂ} {i : Fin k}, A.Nonempty → fold ω c '' A ⊆ K (e 1) → MapsTo (fold ω c)^[T + 1] A (K i) → i = next^[T] (e 1) := by
        rintro A i ⟨z, hz⟩ g1 g2
        have g3 : ∀ n, ∀ y ∈ K (e 1), (fold ω c)^[n] y ∈ K (next^[n] (e 1)) := fun n y hy => by
          induction n with
          | zero => exact hy
          | succ n ihn => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact X.cyc.image _ ▸ mem_image_of_mem _ ihn
        by_contra hne
        have g4 := g2 hz
        rw [Function.iterate_succ_apply] at g4
        exact disjoint_left.1 (X.cyc.disj _ _ hne) g4 (g3 T _ (g1 (mem_image_of_mem _ hz)))
      rw [h3 a3 h0 m1, h3 a6 h0' m2]
    · exact X.not_neg a1 a2 a3 b1 b3 (hU m1) hβ.first hδ.first s1.1 s2.1 h0 h2

end Frame

/-- The pieces of the time `T` with the address `w`: arcs between two islands, without their ends, whose images are in classes of the system. -/
def pieceFam (ω : ℂ ≃ₜ ℂ) (c : ℂ) (Y : Set ℂ) (P : ℂ → ℂ) (K : Fin k → Set ℂ) (Pa : Fin k → ℂ → ℂ) (xs ys : α → ℝ) (h h' : α → Fin k) (U : Bool → Set ℂ) (e : ZMod p → Fin k) (T : ℕ) {k' : ℕ} (I : Fin k' → Set ℂ) (b : Fin k' → Fin k) (w : Address p) : Set (Set ℂ) :=
  {S | ∃ (d d' : Fin k') (β : ℝ → ℂ) (a : α), Bridge ((fold ω c)^[T] ⁻¹' Y) (I d) (I d') β ∧ S = β '' Ioo 0 1 ∧ SysClass P Pa xs ys h h' a (b d) (b d') ((fold ω c)^[T] ∘ β) ∧ HasAddr (fold ω c) (K ∘ e) U T (I d, I d') w}

/-- The pieces of the time `T` with the sides `v` whose images are in the class `a` of the system, in the direction of the class. -/
def liftFam (ω : ℂ ≃ₜ ℂ) (c : ℂ) (Y : Set ℂ) (P : ℂ → ℂ) (K : Fin k → Set ℂ) (Pa : Fin k → ℂ → ℂ) (xs ys : α → ℝ) (h h' : α → Fin k) (U : Bool → Set ℂ) (e : ZMod p → Fin k) (T : ℕ) {k' : ℕ} (I : Fin k' → Set ℂ) (b : Fin k' → Fin k) (a : α) (v : List Bool) : Set (Set ℂ) :=
  {S | ∃ (d d' : Fin k') (β : ℝ → ℂ) (w : Address p), Bridge ((fold ω c)^[T] ⁻¹' Y) (I d) (I d') β ∧ S = β '' Ioo 0 1 ∧ b d = h a ∧ b d' = h' a ∧ SameLifts P (Pa (h a)) (Pa (h' a)) ((fold ω c)^[T] ∘ β) (arcPath P xs ys a) ∧ HasAddr (fold ω c) (K ∘ e) U T (I d, I d') w ∧ w.1 = v}

lemma _root_.MLC.Tiles.HasAddr.swap {f : ℂ → ℂ} {C : ZMod p → Set ℂ} {T : ℕ} : ∀ {A B : Set ℂ} {w : Address p}, HasAddr f C U T (A, B) w → HasAddr f C U T (B, A) (w.1, w.2.2, w.2.1) := by
  induction T with
  | zero => exact fun h => ⟨h.1, h.2.2, h.2.1⟩
  | succ T ih =>
    rintro A B w ⟨σ, w', rfl, ⟨h1, h2⟩, h3⟩
    exact ⟨σ, (w'.1, w'.2.2, w'.2.1), rfl, ⟨h2, h1⟩, ih h3⟩

/-- **The width of the pieces of one class with given sides.** -/
theorem Frame.width_lift_le (X : Frame ω c Y P K Pa next xs ys h h' E N U e) {T k' : ℕ} {I : Fin k' → Set ℂ} {b : Fin k' → Fin k} {P' : ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} (L : Level ω c Y P K T I b P' Pa') {a : α} (ha : h a ≠ h' a) (v : List Bool) :
    width (liftFam ω c Y P K Pa xs ys h h' U e T I b a v) ≤ pathWidth Y (K (h a)) (K (h' a)) (arcPath P xs ys a) := by
  obtain ⟨E', z', H'⟩ := L.holed
  have hf : Continuous (fold ω c)^[T] := (continuous_fold (ω := ω) (c := c)).iterate _
  rcases (liftFam ω c Y P K Pa xs ys h h' U e T I b a v).eq_empty_or_nonempty with h0 | ⟨S₀, d₀, d₀', β₀, w₀, g1, -, l1, l2, g3, g4, g5⟩
  · rw [h0]
    have : width (∅ : Set (Set ℂ)) = 0 := by simpa using width_biUnion_le (∅ : Finset ℕ) fun _ => (∅ : Set (Set ℂ))
    rw [this]; exact zero_le
  have g3' := g3
  rw [← l1, ← l2] at g3
  obtain ⟨β₀', p1, p2, p3⟩ := exists_lifted_path (b := b) X.dom H' L.dom X.ring X.cyc.compact X.cyc.nonempty hf L.eq L.fib g1.isPath (L.image_path g1.isPath) g3
  refine (width_mono ?_).trans ((width_class_le L.dom (H'.ringCov d₀) (H'.ringCov d₀') g1.isPath).trans ((pathWidth_le_of_cover X.dom L.dom hf L.eq (H'.compact _) (H'.compact _) (H'.nonempty _) (H'.nonempty _) (L.maps d₀) (L.maps d₀') (X.ring _) (X.ring _) (H'.ringCov d₀) (H'.ringCov d₀') g1.isPath).trans (by rw [l1, l2, g3'.pathWidth_eq X.dom (X.ring _) (X.ring _)])))
  -- all these pieces are in one class
  rintro _ ⟨d, d', β, w, q1, rfl, m1, m2, q3, q4, q5⟩
  refine ⟨β, q1.inj, ?_, Subset.rfl⟩
  have m6 := q3
  rw [← m1, ← m2] at m6
  obtain ⟨β', r1, r2, r3⟩ := exists_lifted_path (b := b) X.dom H' L.dom X.ring X.cyc.compact X.cyc.nonempty hf L.eq L.fib q1.isPath (L.image_path q1.isPath) m6
  have hu : ∀ t ∈ Ioo (0 : ℝ) 1, β' t = β₀' t := X.lift_unique ha T (H'.compact d) (H'.pieces.conn d) (H'.nonempty d) (H'.compact d') (H'.pieces.conn d') (H'.nonempty d') (H'.compact d₀) (H'.pieces.conn d₀) (H'.nonempty d₀) (H'.compact d₀') (H'.pieces.conn d₀') (H'.nonempty d₀') r1 p1
    (m1 ▸ L.maps d) (m2 ▸ L.maps d') (l1 ▸ L.maps d₀) (l2 ▸ L.maps d₀') (fun t ht => (r3 t ht).trans (p3 t ht).symm) q4 g4 (q5.trans g5.symm)
  have r4 := r1.congr hu
  have hsame : ∀ {d d₀ : Fin k'} {β : ℝ → ℂ}, Tendsto (fun t => infDist (β t) (I d)) (𝓝[>] 0) (𝓝 0) → Tendsto (fun t => infDist (β t) (I d₀)) (𝓝[>] 0) (𝓝 0) → d = d₀ := fun {d d₀ β} h1 h2 => by
    by_contra hne
    exact not_disjoint_iff_nonempty_inter.2 (inter_nonempty_of_near (H'.compact d) (H'.nonempty d) (H'.compact d₀) (H'.nonempty d₀) h1 h2) (H'.disj _ _ hne)
  obtain rfl := hsame r4.first p1.first
  obtain rfl := hsame r4.last p1.last
  exact (r2.congr_left hu).symm.trans L.dom.cov (H'.ringCov _) (H'.ringCov _) p2

/-- A piece is a lift of a class, in one of the two directions. -/
theorem Frame.exists_liftFam (X : Frame ω c Y P K Pa next xs ys h h' E N U e) {T k' : ℕ} {I : Fin k' → Set ℂ} {b : Fin k' → Fin k} {P' : ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} (L : Level ω c Y P K T I b P' Pa') {w : Address p} {S : Set ℂ} (hS : S ∈ pieceFam ω c Y P K Pa xs ys h h' U e T I b w) :
    ∃ a, S ∈ liftFam ω c Y P K Pa xs ys h h' U e T I b a w.1 ∧ ((h a = e w.2.1 ∧ h' a = e w.2.2) ∨ (h' a = e w.2.1 ∧ h a = e w.2.2)) := by
  obtain ⟨E', z', H'⟩ := L.holed
  obtain ⟨d, d', β, a, h1, h2, h3, h4⟩ := hS
  obtain ⟨m1, m2⟩ := h4.labels
  have h5 : ∀ {d : Fin k'} {i : Fin k}, MapsTo (fold ω c)^[T] (I d) (K i) → b d = i := fun {d i} hm => by
    obtain ⟨z, hz⟩ := H'.nonempty d
    by_contra hne; exact disjoint_left.1 (X.cyc.disj _ _ hne) (L.maps d hz) (hm hz)
  have e1 : b d = e w.2.1 := h5 m1
  have e2 : b d' = e w.2.2 := h5 m2
  rcases h3 with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩
  · exact ⟨a, ⟨d, d', β, w, h1, h2, f1.symm, f2.symm, by rw [f1, f2]; exact f3, h4, rfl⟩, .inl ⟨f1.trans e1, f2.trans e2⟩⟩
  · refine ⟨a, ⟨d', d, rev β, _, h1.reverse, by rw [h2, image_rev], f2.symm, f1.symm, ?_, h4.swap, rfl⟩, .inr ⟨f1.trans e1, f2.trans e2⟩⟩
    have h6 := f3.reverse
    rw [rev_rev] at h6
    rw [f1, f2]; exact h6

/-- **The width of the pieces with given sides that leave a given bush.** -/
theorem Frame.width_fits_le (X : Frame ω c Y P K Pa next xs ys h h' E N U e) [Fintype α] {T k' : ℕ} {I : Fin k' → Set ℂ} {b : Fin k' → Fin k} {P' : ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} (L : Level ω c Y P K T I b P' Pa') (w : List Bool × ZMod p) :
    width {S | ∃ v, Fits v w ∧ S ∈ pieceFam ω c Y P K Pa xs ys h h' U e T I b v} ≤ ∑ a with h a = e w.2 ∨ h' a = e w.2, pathWidth Y (K (h a)) (K (h' a)) (arcPath P xs ys a) := by
  classical
  have hcov : {S | ∃ v, Fits v w ∧ S ∈ pieceFam ω c Y P K Pa xs ys h h' U e T I b v} ⊆ ⋃ a ∈ Finset.univ.filter fun a => h a = e w.2 ∨ h' a = e w.2, {S | h a ≠ h' a ∧ S ∈ liftFam ω c Y P K Pa xs ys h h' U e T I b a w.1} := by
    rintro S ⟨v, hv, hS⟩
    obtain ⟨a, h1, h2⟩ := X.exists_liftFam L hS
    have hne : e v.2.1 ≠ e v.2.2 := fun he => hv.2.2 ((X.bij.1 he).symm.trans hv.2.1)
    rw [hv.1] at h1
    refine mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_, h1⟩
    · rw [← hv.2.1]; exact h2.imp And.left And.left
    · rcases h2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rw [f1, f2]; exact hne
      · rw [f1, f2]; exact hne.symm
  refine (width_mono hcov).trans ((width_biUnion_le _ _).trans (Finset.sum_le_sum fun a _ => ?_))
  by_cases ha : h a = h' a
  · have h0 : {S | h a ≠ h' a ∧ S ∈ liftFam ω c Y P K Pa xs ys h h' U e T I b a w.1} = ∅ := eq_empty_of_forall_notMem fun S hS => hS.1 ha
    rw [h0]
    have : width (∅ : Set (Set ℂ)) = 0 := by simpa using width_biUnion_le (∅ : Finset ℕ) fun _ => (∅ : Set (Set ℂ))
    rw [this]; exact zero_le
  · refine (width_mono ?_).trans (X.width_lift_le L ha w.1)
    exact fun S hS => hS.2

end

end MLC.Waves
