import MlcUnconditional.PieceAddresses
import MlcUnconditional.GoodTrails
import MlcUnconditional.OneTile

/-!
# Good arcs are walks

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

An arc between two bushes is good at the time `T` if every piece of it between the islands of the time `T` is trivial, or has an image in a class of the invariant system.

* **`Frame.exists_walk`**: the pieces of a good arc that are not trivial, in their order, have addresses that form a walk for the sides of the cut. They are disjoint.
* **`Frame.width_good_le`**: the good arcs between two bushes that are not in one flower are narrow.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {k : ℕ} {Y : Set ℂ} {P : ℂ → ℂ} {K : Fin k → Set ℂ} {Pa : Fin k → ℂ → ℂ} {next : Fin k → Fin k} {α : Type*} {xs ys : α → ℝ} {h h' : α → Fin k} {E : Set ℂ} {U : Bool → Set ℂ} {N : ℕ} {p : ℕ} {e : ZMod p → Fin k} {k' T : ℕ} {I : Fin k' → Set ℂ} {b : Fin k' → Fin k} {P' : ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ}

/-- The arc `γ` is good at the time `T`. -/
def GoodAt (ω : ℂ ≃ₜ ℂ) (c : ℂ) (Y : Set ℂ) (P : ℂ → ℂ) (Pa : Fin k → ℂ → ℂ) (xs ys : α → ℝ) (h h' : α → Fin k) (T : ℕ) (I : Fin k' → Set ℂ) (b : Fin k' → Fin k) (γ : ℝ → ℂ) : Prop :=
  ∀ (s u : ℝ) (d d' : Fin k'), 0 ≤ s → s < u → u ≤ 1 → γ s ∈ I d → γ u ∈ I d' → MapsTo γ (Ioo s u) ((fold ω c)^[T] ⁻¹' Y) → (d = d' ∧ Trivial ((fold ω c)^[T] ⁻¹' Y) (I d) (piece γ s u)) ∨ ∃ a, SysClass P Pa xs ys h h' a (b d) (b d') ((fold ω c)^[T] ∘ piece γ s u)

lemma piece_image_Ioo (γ : ℝ → ℂ) {s u : ℝ} (h : s < u) : piece γ s u '' Ioo 0 1 = γ '' Ioo s u := by
  have hu : 0 < u - s := sub_pos.2 h
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(t - s) / (u - s), ⟨div_pos (by linarith [ht.1]) hu, (div_lt_one hu).2 (by linarith [ht.2])⟩, ?_⟩
    rw [piece, mul_div_cancel₀ _ hu.ne']; congr 1; ring

/-- An open piece of an arc is an arc. -/
lemma isArc_piece {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hA : IsArc (γ '' Icc 0 1)) {s u : ℝ} (h0 : 0 ≤ s) (h1 : u ≤ 1) : IsArc (γ '' Ioo s u) := by
  have hsub : Ioo s u ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨h0.trans ht.1.le, ht.2.le.trans h1⟩
  refine ⟨?_, isPreconnected_Ioo.image _ (hγ.mono hsub), ?_⟩
  · have : LocallyCompactSpace (Ioo s u) := isOpen_Ioo.locallyCompactSpace
    have h2 : IsSigmaCompact (Ioo s u) := isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
    exact h2.image_of_continuousOn (hγ.mono hsub)
  · have := hA.sigmaFinite
    exact Measure.sigmaFinite_of_le _ (Measure.restrict_mono (image_mono hsub) le_rfl)

namespace Frame

variable (X : Frame ω c Y P K Pa next xs ys h h' E N U e)
include X

/-- The sides of the cut. -/
theorem exists_twoSides : ∃ s : ZMod p → Bool, TwoSides (fold ω c) (K ∘ e) U s := by
  have h1 : ∀ a : ZMod p, ∃ σ, a ≠ 0 → K (e a) ⊆ U σ := fun a => by
    by_cases ha : a = 0
    · exact ⟨true, fun h => absurd ha h⟩
    rcases X.side_or (n := 0) (Nat.zero_le _) (X.cyc.conn (e a)) (by rw [zero_add, Function.iterate_one]; exact fun z hz => X.cyc.mapsTo (mem_iUnion.2 ⟨_, hz⟩)) with h | ⟨σ, h⟩
    · exfalso
      rw [X.cyc.image, X.step] at h
      obtain ⟨z, hz⟩ := X.cyc.nonempty (e (a + 1))
      have h2 : e (a + 1) = e 1 := by
        by_contra hne; exact disjoint_left.1 (X.cyc.disj _ _ hne) hz (h hz)
      exact ha (by simpa using X.bij.1 h2)
    · exact ⟨σ, fun _ => h⟩
  choose s hs using h1
  exact ⟨s, X.cut.disj, fun a => by rw [Function.comp_apply, X.cyc.image, X.step]; exact Subset.rfl, fun a b hab => X.cyc.disj _ _ fun h => hab (X.bij.1 h), hs⟩

/-- **The pieces of a good arc form a walk.** `Y₁` is the domain of the arc; off the islands it is over `Y`. -/
theorem exists_walk {s : ZMod p → Bool} (hs : TwoSides (fold ω c) (K ∘ e) U s) (hT : T ≤ N + 1) (L : Level ω c Y P K T I b P' Pa') {Y₁ : Set ℂ} (hY : ∀ y ∈ Y₁, y ∉ ⋃ d, I d → (fold ω c)^[T] y ∈ Y) {a b' : ZMod p} {γ : ℝ → ℂ} (hγ : Bridge Y₁ (K (e a)) (K (e b')) γ) (hγA : IsArc (γ '' Icc 0 1)) (hg : GoodAt ω c Y P Pa xs ys h h' T I b γ) :
    ∃ l : List (Address p × Set ℂ), IsWalk (steady s) T a b' (l.map Prod.fst) ∧ l.Pairwise (fun x y => Disjoint x.2 y.2) ∧ ∀ x ∈ l, x.2 ∈ pieceFam ω c Y P K Pa xs ys h h' U e T I b x.1 ∧ IsArc x.2 ∧ x.2 ⊆ γ '' Icc 0 1 := by
  obtain ⟨E', z', H'⟩ := L.holed
  -- the bushes are islands
  have hisl : ∀ i, ∃ d, I d = K i := fun i => by
    have hU : ∀ z ∈ K i, z ∈ ⋃ d, I d := fun z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (X.cyc.mapsTo.iterate T (mem_iUnion.2 ⟨i, hz⟩))
      obtain ⟨d, -, hd⟩ := L.fib j z hj; exact mem_iUnion.2 ⟨d, hd⟩
    obtain ⟨w, hw⟩ := X.cyc.nonempty i
    obtain ⟨d, hd⟩ := mem_iUnion.1 (hU w hw)
    exact ⟨d, Subset.antisymm (X.cyc.island T (H'.pieces.conn d) (fun z hz => mem_iUnion.2 ⟨_, L.maps d hz⟩) ⟨w, hd, hw⟩) (subset_one (fun d => (H'.compact d).isClosed) H'.disj (X.cyc.conn i) hU ⟨w, hw, hd⟩)⟩
  obtain ⟨da, hda⟩ := hisl (e a)
  obtain ⟨db, hdb⟩ := hisl (e b')
  obtain ⟨l, hl⟩ := Bridge.exists_chain H' hγ hY (hda ▸ hγ.first) (hdb ▸ hγ.last)
  -- the pairs of islands beside the pieces
  have key : ∀ {z : ℝ} {d d' : Fin k'} {l : List (ℝ × ℝ)}, 0 ≤ z → Chain γ I (Essential ((fold ω c)^[T] ⁻¹' Y) I γ) z d d' l → ∃ l₂ : List ((Set ℂ × Set ℂ) × Set ℂ), PTrail (fold ω c) (K ∘ e) U T (I d) (I d') (l₂.map Prod.fst) ∧ l₂.map Prod.snd = l.map (fun x => γ '' Ioo x.1 x.2) ∧
      ∀ x ∈ l₂, (∀ w, HasAddr (fold ω c) (K ∘ e) U T x.1 w → x.2 ∈ pieceFam ω c Y P K Pa xs ys h h' U e T I b w) := by
    intro z d d' l hz hl
    induction hl with
    | nil z d => exact ⟨[], .nil _, rfl, by simp⟩
    | @cons z s u d₁ d₂ d₃ l h1 h2 h3 h4 h5 h6 h7 _ ih =>
      obtain ⟨l₂, i1, i2, i3⟩ := ih (hz.trans (h1.trans h2.le))
      have h0 : 0 ≤ s := hz.trans h1
      have hm : MapsTo γ (Ioo s u) ((fold ω c)^[T] ⁻¹' Y) := fun t ht => hY _ (hγ.maps ⟨h0.trans_lt ht.1, ht.2.trans_le h3⟩) (h6 t ht)
      have hb := hγ.piece h0 h2 h3 h4 h5 hm
      obtain ⟨a', ha'⟩ := (hg s u d₁ d₂ h0 h2 h3 h4 h5 hm).resolve_left fun ⟨e1, e2⟩ => h7 ⟨d₁, h4, e1 ▸ h5, e2⟩
      refine ⟨((I d₁, I d₂), γ '' Ioo s u) :: l₂, .cons ?_ (H'.nonempty _) i1, by simp [i2], fun x hx w hw => ?_⟩
      · exact X.sided hT (H'.compact _) (H'.pieces.conn _) (H'.nonempty _) (H'.compact _) (H'.pieces.conn _) (H'.nonempty _) hb.isPath (L.maps _) (L.maps _) ha'
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨d₁, d₂, _, a', hb, (piece_image_Ioo γ h2).symm, ha', hw⟩
        · exact i3 x hx w hw
  obtain ⟨l₂, i1, i2, i3⟩ := key le_rfl hl
  obtain ⟨l', j1, j2, j3⟩ := hs.exists_pieces (H'.nonempty da) (a := a) (b := b') (by rw [hda]; exact Subset.rfl) (by rw [hdb]; exact Subset.rfl) i1 i3
  have hl0 : ∀ x ∈ l, 0 ≤ x.1 := fun x hx => hl.le x hx
  have hl1 : ∀ x ∈ l, x.2 ≤ 1 := by
    have : ∀ {z : ℝ} {d d' : Fin k'} {l : List (ℝ × ℝ)}, Chain γ I (Essential ((fold ω c)^[T] ⁻¹' Y) I γ) z d d' l → ∀ x ∈ l, x.2 ≤ 1 := fun {z d d' l} h => by
      induction h with
      | nil => simp
      | cons _ _ h3 _ _ _ _ _ ih => intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exacts [h3, ih x hx]
    exact this hl
  refine ⟨l', j1, ?_, fun x hx => ⟨j3 x hx, ?_⟩⟩
  · have h1 : (l.map fun x => γ '' Ioo x.1 x.2).Pairwise Disjoint := by
      refine List.pairwise_map.2 (hl.pairwise.imp_of_mem fun {x y} hx hy hxy => disjoint_left.2 ?_)
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', he⟩
      have := hγ.inj ⟨(hl0 y hy).trans_lt ht'.1, ht'.2.trans_le (hl1 y hy)⟩ ⟨(hl0 x hx).trans_lt ht.1, ht.2.trans_le (hl1 x hx)⟩ he
      linarith [ht.2, ht'.1]
    rw [← i2, ← j2] at h1
    exact List.pairwise_map.1 h1
  · have h1 : x.2 ∈ l.map fun x => γ '' Ioo x.1 x.2 := by rw [← i2, ← j2]; exact List.mem_map.2 ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.1 h1
    rw [← he]
    exact ⟨isArc_piece hγ.cont hγA (hl0 y hy) (hl1 y hy), image_mono fun t ht => ⟨(hl0 y hy).trans ht.1.le, ht.2.le.trans (hl1 y hy)⟩⟩

/-- **Good arcs between bushes that are not in one flower are narrow.** -/
theorem width_good_le [NeZero p] [Fintype α] {s : ZMod p → Bool} (hs : TwoSides (fold ω c) (K ∘ e) U s) {T₀ n : ℕ} (hT : n * (T₀ + p) ≤ N + 1) (L : Level ω c Y P K (n * (T₀ + p)) I b P' Pa') {Y₁ : Set ℂ} (hY : ∀ y ∈ Y₁, y ∉ ⋃ d, I d → (fold ω c)^[n * (T₀ + p)] y ∈ Y)
    {a b' : ZMod p} (hab : b' - a ∉ (treeDist_visits (steady s) T₀).nextTo) {M : ℝ≥0∞} (hM : ∀ i, ∑ a with h a = i ∨ h' a = i, pathWidth Y (K (h a)) (K (h' a)) (arcPath P xs ys a) ≤ M) :
    width {R | ∃ γ, Bridge Y₁ (K (e a)) (K (e b')) γ ∧ GoodAt ω c Y P Pa xs ys h h' (n * (T₀ + p)) I b γ ∧ R = γ '' Icc 0 1} ≤ M / (n + 1) := by
  refine width_le_of_not_flower hab (fun w => (X.width_fits_le L w).trans (hM _)) ?_
  rintro _ ⟨γ, h1, h2, rfl⟩ hA
  exact X.exists_walk hs hT L hY h1 hA h2

end Frame

end

end MLC.Waves
