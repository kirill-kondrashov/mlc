import MlcUnconditional.FirstPieces

/-!
# The horizontal classes of a primitive level are not wider than its vertical arcs

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, primitive levels. No code of Kurik, no result of Jaswal.

`m i` is the sum of the widths of the classes of the system at the bush `K i`, and `V` a bound for the widths of the vertical arcs in `D_{t₁}`, `t₁ ≥ t + 3166 k`.

* `PrimLevel.first_le`: `m i ≤ 2 m j + V + C`.
* `PrimLevel.outside_le`: the classes between different flowers have together width at most `54 k max m / 1584 + k V + C`.
* `PrimLevel.inside_le`: for the sum `W` of the widths of the classes inside the flowers `W ≤ W / 4 + 2 R + k V + C`, where `R` is the sum of the others.
* **`PrimLevel.horizontal_le`, `PrimCycle.horizontal_le`**: `m i ≤ 42 V + C`, where `C` depends only on the number `k` of the bushes.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

variable {c : ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k} {P₀ P₁ : ℂ → ℂ} {Pa : Fin k → ℂ → ℂ} {l : Fin (k + 1) → ℝ} {t n : ℕ} {M : ℝ≥0∞} {q : Fin n → Fin k × Fin k × (ℝ → ℂ)} {L N : Fin n → Seg} {xs ys : Fin n → ℝ} {N₀ : ℕ} {E : Set ℂ} {U : Bool → Set ℂ} {e : ZMod k → Fin k}

/-- The sum of the widths of the classes at a bush. -/
def atBush (c : ℂ) (K : Fin k → Set ℂ) (P₀ : ℂ → ℂ) (q : Fin n → Fin k × Fin k × (ℝ → ℂ)) (xs ys : Fin n → ℝ) (i : Fin k) : ℝ≥0∞ := ∑ a with (q a).1 = i ∨ (q a).2.1 = i, pw c K P₀ q xs ys a

/-- The error for arcs that are not good at the time `T`, and for the classes. -/
def primError (k T : ℕ) (M : ℝ≥0∞) : ℝ≥0∞ := (27 * (2 ^ T * k) : ℕ) * (M + ENNReal.ofReal (81 * Real.pi)) + (27 * k : ℕ) * ENNReal.ofReal classError

lemma primError_mono {k T T' : ℕ} (h : T ≤ T') (M : ℝ≥0∞) : primError k T M ≤ primError k T' M := by
  unfold primError
  have h1 : 27 * (2 ^ T * k) ≤ 27 * (2 ^ T' * k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h))
  gcongr

namespace PrimLevel

variable (D : PrimLevel c K next P₀ P₁ Pa l t M q L N xs ys N₀ E U e)
include D

lemma exists_levels (T : ℕ) : ∃ (k' : ℕ) (I : Fin k' → Set ℂ) (b : Fin k' → Fin k), k' ≤ 2 ^ T * k ∧ ∀ (s : ℝ) (P : ℂ → ℂ), 0 < s → Dom (surface c K s) P → ∃ (P' : ℂ → ℂ) (Pa' : Fin k' → ℂ → ℂ), Level (Homeomorph.refl ℂ) c (surface c K s) P K T I b P' Pa' :=
  exists_level D.mem D.three D.cyc.compact D.cyc.conn D.cyc.full D.cyc.nontrivial D.cyc.disj D.inJ D.cyc.mapsTo D.cyc.crit T

omit D in
/-- Off the islands `f ^ T` maps the small surface into the first one. -/
lemma off_islands {T t₁ : ℕ} (ht : T ≤ t₁) {k' : ℕ} {I : Fin k' → Set ℂ} {b : Fin k' → Fin k} {P' : ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} (Lv : Level (Homeomorph.refl ℂ) c (surface c K 1) P₀ K T I b P' Pa') : ∀ y ∈ surf c K t₁, y ∉ ⋃ d, I d → (fc c)^[T] y ∈ surface c K 1 := fun y hy hyI => by
  refine ⟨?_, fun h => ?_⟩
  · show green_function c ((fc c)^[T] y) < 1
    rw [green_iterate]
    have h1 : green_function c y < (1 / 2) ^ t₁ := hy.1
    have h2 : ((1 : ℝ) / 2) ^ t₁ ≤ (1 / 2) ^ T := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    have h3 : (2 : ℝ) ^ T * (1 / 2) ^ T = 1 := by rw [← mul_pow]; norm_num
    have h4 : (0 : ℝ) < 2 ^ T := by positivity
    calc (2 : ℝ) ^ T * green_function c y < 2 ^ T * (1 / 2) ^ T := mul_lt_mul_of_pos_left (h1.trans_le h2) h4
      _ = 1 := h3
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨d, -, hd⟩ := Lv.fib i y hi
    exact hyI (mem_iUnion.2 ⟨d, hd⟩)

lemma ends_ne {a : Fin n} {i j : Fin k} {γ : ℝ → ℂ} (h : SysClass P₀ Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) a i j γ) : i ≠ j := by
  have := D.no_loops a
  rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · intro h; exact this (h1.trans (h.trans h2.symm))
  · intro h; exact this (h2.trans (h.symm.trans h1.symm))

/-- **The first pieces**: the bushes are comparable. -/
theorem first_le [NeZero k] {t₁ : ℕ} (ht : t + k ≤ t₁) (hN : t₁ ≤ N₀) {V : ℝ≥0∞} (hV : ∀ i, width (vertical (surface c K 1) (surf c K t₁) (K i)) ≤ V) (i j : Fin k) : atBush c K P₀ q xs ys i ≤ 2 * atBush c K P₀ q xs ys j + V + primError k k M := by
  classical
  obtain ⟨x, rfl⟩ := D.frame.bij.2 i
  obtain ⟨y, rfl⟩ := D.frame.bij.2 j
  obtain ⟨s, hs⟩ := D.frame.exists_twoSides
  set r := (y - x).val with hr
  have hrk : r < k := ZMod.val_lt _
  have hrx : x + (r : ZMod k) = y := by rw [hr, ZMod.natCast_zmod_val, add_sub_cancel]
  obtain ⟨k', I, b, hk', hlev⟩ := D.exists_levels r
  obtain ⟨P', Pa', Lv⟩ := hlev 1 P₀ one_pos D.frame.dom
  refine (D.loss t₁ (Finset.univ.filter fun a => (q a).1 = e x ∨ (q a).2.1 = e x) {e x} (fun a ha => by simpa using ha)).trans ?_
  have h1 := D.frame.width_first_le hs (T := r) (by omega) hrk.le Lv D.no_loops (off_islands (t₁ := t₁) (by omega) Lv) x
  have h2 := D.width_notGood_le (T := r) (t₁ := t₁) (by omega) hk' hlev
  rw [hrx] at h1
  have h3 := (width_union_le _ _).trans (add_le_add h1 h2)
  rw [Finset.sum_singleton]
  calc _ ≤ (2 * atBush c K P₀ q xs ys (e y) + (27 * (2 ^ r * k) : ℕ) * (M + ENNReal.ofReal (81 * Real.pi))) + V + (27 * k : ℕ) * ENNReal.ofReal classError := by
        refine add_le_add (add_le_add ((width_mono ?_).trans h3) (hV _)) (by gcongr; exact D.wide.card)
        rintro _ ⟨a, -, i, j, γ, hi, g1, g2, rfl⟩
        obtain rfl := Finset.mem_singleton.1 hi
        obtain ⟨z, rfl⟩ := D.frame.bij.2 j
        by_cases hg : GoodAt (Homeomorph.refl ℂ) c (surface c K 1) P₀ Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) r I b γ
        · exact .inl ⟨z, γ, fun h => D.ends_ne g2 (by rw [h]), g1, hg, rfl⟩
        · exact .inr ⟨_, _, γ, g1, hg, rfl⟩
    _ = 2 * atBush c K P₀ q xs ys (e y) + V + primError k r M := by unfold primError; ring
    _ ≤ _ := by gcongr; exact primError_mono hrk.le M

/-- The classes inside the flowers. -/
def _root_.MLC.Waves.InFlower [NeZero k] (q : Fin n → Fin k × Fin k × (ℝ → ℂ)) (e : ZMod k → Fin k) (s : ZMod k → Bool) (a : Fin n) : Prop := ∃ x y : ZMod k, (q a).1 = e x ∧ (q a).2.1 = e y ∧ y - x ∈ (treeDist_visits (steady s) k).nextTo

omit D in
lemma sysClass_ends {a : Fin n} {x y : ZMod k} {γ : ℝ → ℂ} (h : SysClass P₀ Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) a (e x) (e y) γ) : ((q a).1 = e x ∧ (q a).2.1 = e y) ∨ ((q a).1 = e y ∧ (q a).2.1 = e x) :=
  h.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.2.1, h.1⟩

lemma inFlower_iff [NeZero k] {s : ZMod k → Bool} {a : Fin n} {x y : ZMod k} (h : ((q a).1 = e x ∧ (q a).2.1 = e y) ∨ ((q a).1 = e y ∧ (q a).2.1 = e x)) : InFlower q e s a ↔ y - x ∈ (treeDist_visits (steady s) k).nextTo := by
  have hi := D.frame.bij.1
  have hneg : ∀ {x y : ZMod k}, y - x ∈ (treeDist_visits (steady s) k).nextTo → x - y ∈ (treeDist_visits (steady s) k).nextTo := fun {x y} h => by rw [← neg_sub]; exact neg_mem h
  constructor
  · rintro ⟨x', y', h1, h2, h3⟩
    rcases h with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · rw [hi (g1.symm.trans h1), hi (g2.symm.trans h2)]; exact h3
    · rw [hi (g1.symm.trans h1), hi (g2.symm.trans h2)]; exact hneg h3
  · intro h3
    rcases h with ⟨g1, g2⟩ | ⟨g1, g2⟩
    exacts [⟨x, y, g1, g2, h3⟩, ⟨y, x, g1, g2, hneg h3⟩]

/-- **The classes between different flowers.** -/
theorem outside_le [NeZero k] {s : ZMod k → Bool} (hs : TwoSides (fc c) (K ∘ e) U s) [DecidablePred (InFlower q e s)] {t₁ h : ℕ} (ht : t + h * (k + k) ≤ t₁) (hN : t₁ ≤ N₀) {V : ℝ≥0∞} (hV : ∀ i, width (vertical (surface c K 1) (surf c K t₁) (K i)) ≤ V) {m : ℝ≥0∞} (hm : ∀ i, atBush c K P₀ q xs ys i ≤ m) :
    ∑ a with ¬ InFlower q e s a, pw c K P₀ q xs ys a ≤ (27 * k : ℕ) * (2 * (m / (h + 1))) + k * V + primError k (h * (k + k)) M := by
  classical
  obtain ⟨k', I, b, hk', hlev⟩ := D.exists_levels (h * (k + k))
  obtain ⟨P', Pa', Lv⟩ := hlev 1 P₀ one_pos D.frame.dom
  refine (D.loss t₁ _ Finset.univ fun _ _ => .inl (Finset.mem_univ _)).trans ?_
  have h2 := D.width_notGood_le (T := h * (k + k)) (t₁ := t₁) (by omega) hk' hlev
  -- the good arcs of one class
  set 𝒢 : Fin n → Set (Set ℂ) := fun a => {R | ∃ (x y : ZMod k) (γ : ℝ → ℂ), SysClass P₀ Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) a (e x) (e y) γ ∧ y - x ∉ (treeDist_visits (steady s) k).nextTo ∧ Bridge (surf c K t₁) (K (e x)) (K (e y)) γ ∧ GoodAt (Homeomorph.refl ℂ) c (surface c K 1) P₀ Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) (h * (k + k)) I b γ ∧ R = γ '' Icc 0 1} with h𝒢
  have hone : ∀ a, width (𝒢 a) ≤ 2 * (m / (h + 1)) := fun a => by
    obtain ⟨x₀, hx₀⟩ := D.frame.bij.2 (q a).1
    obtain ⟨y₀, hy₀⟩ := D.frame.bij.2 (q a).2.1
    have hpair : ∀ x y : ZMod k, width {R | y - x ∉ (treeDist_visits (steady s) k).nextTo ∧ ∃ γ, Bridge (surf c K t₁) (K (e x)) (K (e y)) γ ∧ GoodAt (Homeomorph.refl ℂ) c (surface c K 1) P₀ Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) (h * (k + k)) I b γ ∧ R = γ '' Icc 0 1} ≤ m / (h + 1) := fun x y => by
      by_cases hxy : y - x ∈ (treeDist_visits (steady s) k).nextTo
      · have h0 : ∀ {A : Set (Set ℂ)}, A = ∅ → width A = 0 := fun h => by rw [h]; simpa using width_biUnion_le (∅ : Finset ℕ) fun _ => (∅ : Set (Set ℂ))
        rw [h0 (eq_empty_of_forall_notMem (by rintro R ⟨h, -⟩; exact h hxy))]; exact zero_le
      · refine (width_mono ?_).trans (D.frame.width_good_le hs (T₀ := k) (n := h) (by omega) Lv (off_islands (t₁ := t₁) (by omega) Lv) hxy hm)
        rintro R ⟨-, hR⟩; exact hR
    rw [two_mul]
    refine (width_mono ?_).trans ((width_union_le _ _).trans (add_le_add (hpair x₀ y₀) (hpair y₀ x₀)))
    rintro R ⟨x, y, γ, g1, g2, g3, g4, g5⟩
    rcases sysClass_ends g1 with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · obtain rfl := D.frame.bij.1 (hx₀.trans f1)
      obtain rfl := D.frame.bij.1 (hy₀.trans f2)
      exact .inl ⟨g2, γ, g3, g4, g5⟩
    · obtain rfl := D.frame.bij.1 (hx₀.trans f1)
      obtain rfl := D.frame.bij.1 (hy₀.trans f2)
      exact .inr ⟨g2, γ, g3, g4, g5⟩
  have h3 : width (⋃ a ∈ (Finset.univ : Finset (Fin n)), 𝒢 a) ≤ (27 * k : ℕ) * (2 * (m / (h + 1))) := by
    refine (width_biUnion_le _ _).trans ((Finset.sum_le_sum fun a _ => hone a).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr; exact D.wide.card
  have h4 := (width_union_le _ _).trans (add_le_add h3 h2)
  calc _ ≤ ((27 * k : ℕ) * (2 * (m / (h + 1))) + (27 * (2 ^ (h * (k + k)) * k) : ℕ) * (M + ENNReal.ofReal (81 * Real.pi))) + k * V + (27 * k : ℕ) * ENNReal.ofReal classError := by
        refine add_le_add (add_le_add ((width_mono ?_).trans h4) ?_) (by gcongr; exact D.wide.card)
        · rintro _ ⟨a, ha, i, j, γ, -, g1, g2, rfl⟩
          obtain ⟨x, rfl⟩ := D.frame.bij.2 i
          obtain ⟨y, rfl⟩ := D.frame.bij.2 j
          by_cases hg : GoodAt (Homeomorph.refl ℂ) c (surface c K 1) P₀ Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) (h * (k + k)) I b γ
          · refine .inl (mem_iUnion₂.2 ⟨a, Finset.mem_univ _, x, y, γ, g2, fun h => ?_, g1, hg, rfl⟩)
            exact (Finset.mem_filter.1 ha).2 ((D.inFlower_iff (sysClass_ends g2)).2 h)
          · exact .inr ⟨_, _, γ, g1, hg, rfl⟩
        · refine (Finset.sum_le_sum fun i _ => hV i).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by unfold primError; ring

/-- No class of the system is its own lift. -/
lemma not_own {T : ℕ} (hT : 0 < T) {i j : Fin k} {β : ℝ → ℂ} (hij : i ≠ j) (hβ : IsPath ((fc c)^[T] ⁻¹' surface c K 1) (K i) (K j) β) (hfβ : IsPath (surface c K 1) (K i) (K j) ((fc c)^[T] ∘ β)) : ¬ SameLifts P₀ (Pa i) (Pa j) β ((fc c)^[T] ∘ β) := by
  intro h
  obtain ⟨k', I, b, -, hlev⟩ := D.exists_levels T
  obtain ⟨P', Pa', Lv⟩ := hlev 1 P₀ one_pos D.frame.dom
  obtain ⟨E', z', H'⟩ := Lv.holed
  have h2T : (1 : ℝ) < 2 ^ T := one_lt_pow₀ (by norm_num) hT.ne'
  have hsub : (fc c)^[T] ⁻¹' surface c K 1 ⊆ surface c K 1 := fun z hz => by
    refine ⟨?_, fun h => hz.2 (D.cyc.mapsTo.iterate T h)⟩
    have h1 : green_function c ((fc c)^[T] z) < 1 := hz.1
    rw [green_iterate] at h1
    show green_function c z < 1
    nlinarith [green_function_nonneg c z]
  -- the preimage is smaller
  have hne : (fc c)^[T] ⁻¹' surface c K 1 ≠ surface c K 1 := fun he => by
    have h1 : ∀ z, green_function c z < 1 → green_function c z ≤ 1 / 2 ^ T := fun z hz => by
      by_cases hzK : z ∈ ⋃ i, K i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hzK
        rw [(green_function_eq_zero_iff_mem_K c z).2 (D.inJ i hi)]; positivity
      · have h2 : z ∈ (fc c)^[T] ⁻¹' surface c K 1 := by rw [he]; exact ⟨hz, hzK⟩
        have h3 : green_function c ((fc c)^[T] z) < 1 := h2.1
        rw [green_iterate] at h3
        rw [le_div_iff₀ (by positivity)]; linarith
    have h4 : IsClopen {z | green_function c z < 1} := by
      refine ⟨?_, isOpen_lt (continuous_green_function c) continuous_const⟩
      have e : {z | green_function c z < 1} = {z | green_function c z ≤ 1 / 2 ^ T} := Subset.antisymm h1 fun z hz => lt_of_le_of_lt hz ((div_lt_one (by positivity)).2 h2T)
      rw [e]; exact isClosed_le (continuous_green_function c) continuous_const
    have h5 := h4.eq_univ ⟨0, by show green_function c 0 < 1; rw [(green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K D.mem)]; exact one_pos⟩
    exact NormedSpace.unbounded_univ ℝ ℂ (h5 ▸ isBounded_sublevel (c := c) 1)
  -- the bushes are islands
  have hisl : ∀ i, ∃ d, I d = K i := fun i => by
    have hU : ∀ z ∈ K i, z ∈ ⋃ d, I d := fun z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (D.cyc.mapsTo.iterate T (mem_iUnion.2 ⟨i, hz⟩))
      obtain ⟨d, -, hd⟩ := Lv.fib j z hj; exact mem_iUnion.2 ⟨d, hd⟩
    obtain ⟨w, hw⟩ := D.cyc.nonempty i
    obtain ⟨d, hd⟩ := mem_iUnion.1 (hU w hw)
    exact ⟨d, Subset.antisymm (D.cyc.island T (H'.pieces.conn d) (fun z hz => mem_iUnion.2 ⟨_, Lv.maps d hz⟩) ⟨w, hd, hw⟩) (subset_one (fun d => (H'.compact d).isClosed) H'.disj (D.cyc.conn i) hU ⟨w, hw, hd⟩)⟩
  obtain ⟨d, hd⟩ := hisl i
  obtain ⟨d', hd'⟩ := hisl j
  exact no_own_lift (b := b) D.sys D.frame.ring H' Lv.dom hsub hne D.cyc.compact D.cyc.nonempty ((continuous_fc' c).iterate T) Lv.eq Lv.fib hij hd hd' hβ hfβ h

/-- **The classes inside the flowers.** -/
theorem inside_le [NeZero k] {s : ZMod k → Bool} (hs : TwoSides (fc c) (K ∘ e) U s) [DecidablePred (InFlower q e s)] {t₁ : ℕ} (ht : t + k ≤ t₁) (hN : t₁ ≤ N₀) {V : ℝ≥0∞} (hV : ∀ i, width (vertical (surface c K 1) (surf c K t₁) (K i)) ≤ V) :
    ∑ a with InFlower q e s a, pw c K P₀ q xs ys a ≤ (∑ a with InFlower q e s a, pw c K P₀ q xs ys a) / 4 + 2 * ∑ a with ¬ InFlower q e s a, pw c K P₀ q xs ys a + k * V + 2 * primError k k M := by
  classical
  obtain ⟨k', I, b, hk', hlev⟩ := D.exists_levels k
  obtain ⟨P', Pa', Lv⟩ := hlev 1 P₀ one_pos D.frame.dom
  refine (D.loss t₁ _ Finset.univ fun _ _ => .inl (Finset.mem_univ _)).trans ?_
  have h2 := D.width_notGood_le (T := k) (t₁ := t₁) (by omega) hk' hlev
  obtain ⟨z₂, Pa₂, H₂⟩ := D.exists_holed (s := (1 / 2) ^ t) (by positivity)
  have hk0 : 0 < k := NeZero.pos k
  have hsurf : surf c K t₁ ⊆ surf c K t := fun z hz => ⟨lt_of_lt_of_le hz.1 (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega) : ((1 : ℝ) / 2) ^ t₁ ≤ (1 / 2) ^ t), hz.2⟩
  have h1 := D.frame.width_flower_le hs (T := k) (by omega) (by simp) Lv (InFlower q e s) (fun a => Iff.rfl) D.no_loops H₂ (Y₁ := surf c K t₁) hsurf (off_islands (t₁ := t₁) (by omega) Lv) (M := M)
    (fun i j δ hij hδ hw => D.wide.all i j δ ⟨hδ, fun h => absurd h hij, hw⟩)
    (fun a a' i j γ γ' hij h1 h2 => by
      have hcov := D.frame.dom.cov
      have hR := D.frame.ring
      have haa : a = a' := by
        by_contra hne
        obtain ⟨u1, u2⟩ := D.unique hne
        rcases h1 with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> rcases h2 with ⟨e3, e4, -⟩ | ⟨e3, e4, -⟩
        exacts [u1 ⟨e1.trans e3.symm, e2.trans e4.symm⟩, u2 ⟨e1.trans e3.symm, e2.trans e4.symm⟩, u2 ⟨e2.trans e4.symm, e1.trans e3.symm⟩, u1 ⟨e2.trans e4.symm, e1.trans e3.symm⟩]
      subst haa
      rcases h1 with ⟨e1, e2, k1⟩ | ⟨e1, e2, k1⟩ <;> rcases h2 with ⟨e3, e4, k2⟩ | ⟨e3, e4, k2⟩
      · exact k1.trans hcov (hR _) (hR _) k2.symm
      · exact absurd (e1.symm.trans e4) hij
      · exact absurd (e3.symm.trans e2) hij
      · exact k1.trans hcov (hR _) (hR _) k2.symm)
    (fun i j β hij hβ hfβ => D.not_own hk0 hij hβ hfβ)
  have h4 := (width_union_le _ _).trans (add_le_add h1 h2)
  have h5 : ((27 * k : ℕ) : ℝ≥0∞) * (M + ENNReal.ofReal (81 * Real.pi)) ≤ primError k k M := by
    unfold primError
    refine le_trans ?_ le_self_add
    have : 27 * k ≤ 27 * (2 ^ k * k) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
    gcongr
  set WG := ∑ a with InFlower q e s a, pw c K P₀ q xs ys a with hWG
  set R := ∑ a with ¬ InFlower q e s a, pw c K P₀ q xs ys a with hR
  calc _ ≤ ((27 * k : ℕ) * (M + ENNReal.ofReal (81 * Real.pi)) + (WG / 4 + 2 * R) + (27 * (2 ^ k * k) : ℕ) * (M + ENNReal.ofReal (81 * Real.pi))) + k * V + (27 * k : ℕ) * ENNReal.ofReal classError := by
        refine add_le_add (add_le_add ((width_mono ?_).trans h4) ?_) (by gcongr; exact D.wide.card)
        · rintro _ ⟨a, ha, i, j, γ, -, g1, g2, rfl⟩
          obtain ⟨x, rfl⟩ := D.frame.bij.2 i
          obtain ⟨y, rfl⟩ := D.frame.bij.2 j
          by_cases hg : GoodAt (Homeomorph.refl ℂ) c (surface c K 1) P₀ Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) k I b γ
          · exact .inl ⟨x, y, γ, fun h => D.ends_ne g2 (by rw [h]), (D.inFlower_iff (sysClass_ends g2)).1 (Finset.mem_filter.1 ha).2, g1, hg, rfl⟩
          · exact .inr ⟨_, _, γ, g1, hg, rfl⟩
        · refine (Finset.sum_le_sum fun i _ => hV i).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (27 * k : ℕ) * (M + ENNReal.ofReal (81 * Real.pi)) + (WG / 4 + 2 * R + k * V + primError k k M) := by unfold primError; ring
    _ ≤ primError k k M + (WG / 4 + 2 * R + k * V + primError k k M) := by gcongr
    _ = _ := by ring

omit D in
/-- The inequalities together. -/
lemma arith {k : ℕ} (hk : 3 ≤ k) {m W R V F : ℝ} (hF : 0 ≤ F) {x : Fin k → ℝ} (h1 : ∀ j, m ≤ 2 * x j + V + F) (h2 : R ≤ 27 * k * (2 * (m / 1584)) + k * V + F) (h3 : W ≤ W / 4 + 2 * R + k * V + 2 * F) (h4 : ∑ j, x j ≤ 2 * (W + R)) : m ≤ 42 * V + 100 * F := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h5 : (k : ℝ) * m ≤ 2 * ∑ j, x j + k * V + k * F := by
    have h := Finset.sum_le_sum fun (j : Fin k) (_ : j ∈ Finset.univ) => h1 j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h
    exact h
  have h6 : R ≤ 54 / 1584 * (k * m) + k * V + F := by linarith
  have h7 : F ≤ k * F / 3 := by nlinarith
  have h8 : (k : ℝ) * m ≤ k * (42 * V + 100 * F) := by nlinarith
  exact le_of_mul_le_mul_left h8 (by linarith)

/-- **The horizontal classes of a primitive level are not wider than its vertical arcs**, up to the factor `42` and a constant that depends only on the number of the bushes and on the threshold. -/
theorem horizontal_le {t₁ : ℕ} (ht : t + 3166 * k ≤ t₁) (hN : t₁ ≤ N₀) (hM : M ≠ ⊤) {V : ℝ≥0∞} (hV : ∀ i, width (vertical (surface c K 1) (surf c K t₁) (K i)) ≤ V) (i : Fin k) : atBush c K P₀ q xs ys i ≤ 42 * V + 100 * primError k (3166 * k) M := by
  classical
  have hk3 := D.three
  have hk0 : NeZero k := ⟨by omega⟩
  by_cases hVt : V = ⊤
  · rw [hVt, ENNReal.mul_top (by norm_num), top_add]; exact le_top
  obtain ⟨s, hs⟩ := D.frame.exists_twoSides
  -- everything is finite
  have hpw := D.width_ne_top
  have hxt : ∀ j, atBush c K P₀ q xs ys j ≠ ⊤ := fun j => ENNReal.sum_ne_top.2 fun a _ => hpw a
  have hFt : primError k (3166 * k) M ≠ ⊤ := by
    unfold primError
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.2 ⟨hM, ENNReal.ofReal_ne_top⟩), ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun j => atBush c K P₀ q xs ys j
  refine (hi₀ i).trans ?_
  have hF : primError k k M ≤ primError k (3166 * k) M := primError_mono (by omega) M
  have h1 : ∀ j, atBush c K P₀ q xs ys i₀ ≤ 2 * atBush c K P₀ q xs ys j + V + primError k (3166 * k) M := fun j => (D.first_le (by omega) hN hV i₀ j).trans (by gcongr)
  have h2 := D.outside_le hs (t₁ := t₁) (h := 1583) (by omega) hN hV hi₀
  rw [show 1583 * (k + k) = 3166 * k by ring] at h2
  have h3 := (D.inside_le hs (t₁ := t₁) (by omega) hN hV).trans (add_le_add_right (mul_le_mul_right hF 2) _)
  set W := ∑ a with InFlower q e s a, pw c K P₀ q xs ys a with hW
  set R := ∑ a with ¬ InFlower q e s a, pw c K P₀ q xs ys a with hR
  have hWt : W ≠ ⊤ := ENNReal.sum_ne_top.2 fun a _ => hpw a
  have hRt : R ≠ ⊤ := ENNReal.sum_ne_top.2 fun a _ => hpw a
  -- every class has two ends
  have h4 : ∑ j, atBush c K P₀ q xs ys j ≤ 2 * (W + R) := by
    have e1 : W + R = ∑ a, pw c K P₀ q xs ys a := Finset.sum_filter_add_sum_filter_not _ _ _
    have h5 : ∀ j, atBush c K P₀ q xs ys j ≤ ∑ a, ((if (q a).1 = j then pw c K P₀ q xs ys a else 0) + if (q a).2.1 = j then pw c K P₀ q xs ys a else 0) := fun j => by
      unfold atBush
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases h6 : (q a).1 = j <;> by_cases h7 : (q a).2.1 = j <;> simp [h6, h7]
    refine (Finset.sum_le_sum fun j _ => h5 j).trans (le_of_eq ?_)
    rw [Finset.sum_comm, e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp [two_mul]
  set F := primError k (3166 * k) M with hFdef
  set x : Fin k → ℝ≥0∞ := fun j => atBush c K P₀ q xs ys j with hx
  have hmt : x i₀ ≠ ⊤ := hxt i₀
  have hkt : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hdt : x i₀ / ((1583 : ℕ) + 1) ≠ ⊤ := ENNReal.div_ne_top hmt (by norm_num)
  have key : (x i₀).toReal ≤ 42 * V.toReal + 100 * F.toReal := by
    refine arith hk3 (W := W.toReal) (R := R.toReal) (x := fun j => (x j).toReal) ENNReal.toReal_nonneg (fun j => ?_) ?_ ?_ ?_
    · have := ENNReal.toReal_mono (by finiteness [hxt j]) (h1 j)
      rwa [ENNReal.toReal_add (by finiteness [hxt j]) hFt, ENNReal.toReal_add (by finiteness [hxt j]) hVt, ENNReal.toReal_mul] at this
    · have := ENNReal.toReal_mono (by finiteness) h2
      rw [ENNReal.toReal_add (by finiteness) hFt, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div] at this
      norm_num at this
      exact this
    · have := ENNReal.toReal_mono (by finiteness) h3
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div] at this
      norm_num at this
      exact this
    · have := ENNReal.toReal_mono (by finiteness) h4
      rw [ENNReal.toReal_sum fun j _ => hxt j, ENNReal.toReal_mul, ENNReal.toReal_add hWt hRt] at this
      norm_num at this
      exact this
  rw [← ENNReal.toReal_le_toReal hmt (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul]
  norm_num
  exact key

end PrimLevel

/-- The thresholds of the stable system for `k` bushes. -/
def primM (k : ℕ) : ℕ → ℝ≥0∞
  | 0 => (27 * k + 1 : ℕ) * ENNReal.ofReal (81 * Real.pi) + ENNReal.ofReal classError
  | t + 1 => (54 * k : ℕ) * (primM k t + ENNReal.ofReal (81 * Real.pi)) + ENNReal.ofReal classError

lemma primM_mono {k : ℕ} (hk : 0 < k) : Monotone (primM k) := monotone_nat_of_le_succ fun t => by
  have h1 : (1 : ℝ≥0∞) ≤ (54 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 54 * k)
  calc primM k t ≤ 1 * (primM k t + ENNReal.ofReal (81 * Real.pi)) := by rw [one_mul]; exact le_self_add
    _ ≤ (54 * k : ℕ) * (primM k t + ENNReal.ofReal (81 * Real.pi)) := by gcongr
    _ ≤ _ := le_self_add

lemma primM_ne_top (k t : ℕ) : primM k t ≠ ⊤ := by
  induction t with
  | zero => exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  | succ t ih => exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.2 ⟨ih, ENNReal.ofReal_ne_top⟩), ENNReal.ofReal_ne_top⟩

/-- **The horizontal and the vertical widths of a primitive level.** There is a finite constant `C k` such that for every primitive cycle of `k` small Julia sets of `z² + c`, `c ∈ M`, there is a time `t ≤ 27 k` and a system of classes that contains all classes that are wide at the time `t`, for which the sum of the widths at every bush is at most `42 V + C k`, if `V` is a bound for the widths of the vertical arcs in `D_{t₁}`, `t₁ ≥ t + 3166 k`. -/
theorem PrimCycle.horizontal_le (k : ℕ) (h3 : 3 ≤ k) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (c : ℂ) (K : Fin k → Set ℂ) (next : Fin k → Fin k), PrimCycle (Homeomorph.refl ℂ) c K next → c ∈ MandelbrotSet → (∀ i, K i ⊆ MLC.Quadratic.K c) → (∀ i j, ∃ n, next^[n] i = j) →
    ∃ (P₀ : ℂ → ℂ) (Pa : Fin k → ℂ → ℂ) (t n : ℕ) (q : Fin n → Fin k × Fin k × (ℝ → ℂ)) (L N : Fin n → Seg) (xs ys : Fin n → ℝ), Dom (surface c K 1) P₀ ∧ (∀ i, RingCov (surface c K 1) (K i) (Pa i)) ∧ t ≤ 27 * k ∧ IsWideSystem c K P₀ Pa t (primM k t) q L N xs ys ∧
      ∀ (t₁ : ℕ) (V : ℝ≥0∞), t + 3166 * k ≤ t₁ → (∀ i, width (vertical (surface c K 1) (surf c K t₁) (K i)) ≤ V) → ∀ i, atBush c K P₀ q xs ys i ≤ 42 * V + C := by
  refine ⟨100 * primError k (3166 * k) (primM k (27 * k)), ?_, fun c K next H hc hKJ horb => ?_⟩
  · unfold primError
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.2 ⟨primM_ne_top _ _, ENNReal.ofReal_ne_top⟩), ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩)
  have hmono := primM_mono (k := k) (by omega)
  obtain ⟨P₀, P₁, Pa, l, S, hR, h⟩ := H.exists_frame hc h3 hKJ horb
  obtain ⟨t, ht, n, q, L, N, xs, ys, W, hr, hX⟩ := h (primM k) le_rfl (fun t => le_rfl) hmono
  refine ⟨P₀, Pa, t, n, q, L, N, xs, ys, S.dom, hR, ht, W, fun t₁ V ht₁ hV i => ?_⟩
  obtain ⟨E, U, e, X⟩ := hX t₁
  have D : PrimLevel c K next P₀ P₁ Pa l t (primM k t) q L N xs ys t₁ E U e := ⟨hc, h3, hKJ, S, W, hr, X⟩
  refine (D.horizontal_le ht₁ le_rfl (primM_ne_top _ _) hV i).trans ?_
  have h5 : primError k (3166 * k) (primM k t) ≤ primError k (3166 * k) (primM k (27 * k)) := by
    unfold primError
    gcongr; exact hmono ht
  gcongr

end

end MLC.Waves
