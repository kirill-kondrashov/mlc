import MlcUnconditional.RayLifts
import MlcUnconditional.GoodArcs

/-!
# The bushes of a primitive level, and the cut

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

* `PrimCycle`: disjoint full continua `K i`, not points, that `f = z² + c` permutes, and one of them contains `c`; its preimage is one of the `K i`. These are the small Julia sets of a primitive level.
* `PrimCycle.island`: each `K i` is a component of `f^{-n} (⋃ K i)` for every `n`.
* `Cut`: a set `E` through the bush of `c` with the two sides `U` of its preimage. `f^N` maps no point of `E` outside of this bush into the compact set `F`, the system.
* **`PrimCycle.exists_cut`**: if there are rays in the outer component of `F` at all bushes, there is a cut for every `N`: the bush of `c` with a lift of order `N` of a ray.
* `Level`, **`exists_level`**: the covering `f^n` over a surface, with the islands of the time `n`.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k} {F E : Set ℂ} {U : Bool → Set ℂ} {N : ℕ}

/-- The bushes of a primitive level. -/
structure PrimCycle (ω : ℂ ≃ₜ ℂ) (c : ℂ) (K : Fin k → Set ℂ) (next : Fin k → Fin k) : Prop where
  compact : ∀ i, IsCompact (K i)
  conn : ∀ i, IsPreconnected (K i)
  full : ∀ i, IsPreconnected (K i)ᶜ
  nontrivial : ∀ i, (K i).Nontrivial
  disj : ∀ i j, i ≠ j → Disjoint (K i) (K j)
  image : ∀ i, fold ω c '' K i = K (next i)
  crit : c ∈ ⋃ i, K i
  prim : ∀ i, c ∈ K (next i) → fold ω c ⁻¹' K (next i) ⊆ K i

namespace PrimCycle

variable (H : PrimCycle ω c K next)
include H

lemma nonempty (i : Fin k) : (K i).Nonempty := (H.nontrivial i).nonempty

lemma mapsTo : MapsTo (fold ω c) (⋃ i, K i) (⋃ i, K i) := fun z hz => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  exact mem_iUnion.2 ⟨next i, H.image i ▸ mem_image_of_mem _ hi⟩

/-- **The bushes are islands of all times.** -/
theorem island (n : ℕ) : ∀ {A : Set ℂ} {i : Fin k}, IsPreconnected A → MapsTo (fold ω c)^[n] A (⋃ i, K i) → (A ∩ K i).Nonempty → A ⊆ K i := by
  induction n with
  | zero => exact fun hA hm hi => subset_one (fun d => (H.compact d).isClosed) H.disj hA hm hi
  | succ n ih =>
    intro A i hA hm hi
    obtain ⟨w, hw, hwi⟩ := hi
    have h1 : fold ω c '' A ⊆ K (next i) := ih (hA.image _ (continuous_fold (ω := ω) (c := c)).continuousOn) (by
      rintro _ ⟨z, hz, rfl⟩
      have := hm hz
      rwa [Function.iterate_succ_apply] at this) ⟨_, mem_image_of_mem _ hw, H.image i ▸ mem_image_of_mem _ hwi⟩
    by_cases hcn : c ∈ K (next i)
    · exact fun z hz => H.prim i hcn (h1 (mem_image_of_mem _ hz))
    · -- one of the two islands
      have h2 : IsPreconnected (A ∪ K i) := hA.union w hw hwi (H.conn i)
      have h3 := island_eq_fold (H.compact _) (H.conn _) (H.full _) hcn h2 (fun z hz => by
        rcases hz with hz | hz
        · exact h1 (mem_image_of_mem _ hz)
        · exact H.image i ▸ mem_image_of_mem _ hz) subset_union_right (H.nonempty i) (H.image i)
      rw [← h3]; exact subset_union_left

/-- The preimage of a bush is the bush before it, and its negative. -/
lemma preimage (i : Fin k) : fold ω c ⁻¹' K (next i) = K i ∪ foldNeg ω '' K i := by
  refine Subset.antisymm (fun z hz => ?_) ?_
  · have h1 : fold ω c z ∈ fold ω c '' K i := H.image i ▸ hz
    obtain ⟨w, hw, e⟩ := h1
    rcases fold_eq_iff.1 e.symm with e | e
    · exact .inl (e ▸ hw)
    · exact .inr ⟨w, hw, e.symm⟩
  · rintro z (hz | ⟨w, hw, rfl⟩)
    · exact H.image i ▸ mem_image_of_mem _ hz
    · show fold ω c (foldNeg ω w) ∈ K (next i)
      rw [fold_foldNeg]; exact H.image i ▸ mem_image_of_mem _ hw

lemma neg_or (i : Fin k) : foldNeg ω '' K i = K i ∨ Disjoint (K i) (foldNeg ω '' K i) := by
  rcases (K i ∩ foldNeg ω '' K i).eq_empty_or_nonempty with h | ⟨w, hw, hw'⟩
  · exact .inr (disjoint_iff_inter_eq_empty.2 h)
  · left
    have h1 : foldNeg ω '' K i ⊆ K i := H.island 1 ((H.conn i).image _ continuous_foldNeg.continuousOn) (by
      rintro _ ⟨z, hz, rfl⟩
      rw [Function.iterate_one]
      show fold ω c (foldNeg ω z) ∈ ⋃ i, K i
      rw [fold_foldNeg]; exact H.mapsTo (mem_iUnion.2 ⟨i, hz⟩)) ⟨w, hw', hw⟩
    exact Subset.antisymm h1 fun z hz => ⟨foldNeg ω z, h1 ⟨z, hz, rfl⟩, foldNeg_foldNeg z⟩

end PrimCycle

/-- **The cut**: `E` contains the bush of `c`, and `U` are the two sides of its preimage. -/
structure Cut (ω : ℂ ≃ₜ ℂ) (c : ℂ) (K : Fin k → Set ℂ) (F E : Set ℂ) (N : ℕ) (U : Bool → Set ℂ) : Prop where
  isOpen : ∀ σ, IsOpen (U σ)
  disj : Disjoint (U true) (U false)
  cover : ∀ z, fold ω c z ∉ E ↔ ∃ σ, z ∈ U σ
  inj : ∀ σ, InjOn (fold ω c) (U σ)
  bush : ∀ i, c ∈ K i → K i ⊆ E
  off : ∀ y ∈ E, (fold ω c)^[N] y ∈ F → ∃ i, c ∈ K i ∧ y ∈ K i

namespace Cut

variable (D : Cut ω c K F E N U)
include D

/-- A connected set whose image is off `E` is on one side. -/
lemma one_side {A : Set ℂ} (hA : IsPreconnected A) (hd : ∀ z ∈ A, fold ω c z ∉ E) : ∃ σ, A ⊆ U σ := by
  have hsub : A ⊆ U true ∪ U false := fun z hz => by
    obtain ⟨σ, hσ⟩ := (D.cover z).1 (hd z hz)
    cases σ
    · exact .inr hσ
    · exact .inl hσ
  rcases hA.subset_or_subset (D.isOpen _) (D.isOpen _) D.disj hsub with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

lemma unique {z : ℂ} {σ τ : Bool} (h : z ∈ U σ) (h' : z ∈ U τ) : σ = τ := by
  cases σ <;> cases τ
  · rfl
  · exact absurd h (disjoint_left.1 D.disj h')
  · exact absurd h' (disjoint_left.1 D.disj h)
  · rfl

/-- **An island that is not the bush over `c` is on one side.** -/
theorem side_of_island (H : PrimCycle ω c K next) (hKF : ⋃ i, K i ⊆ F) {A : Set ℂ} (hA : IsPreconnected A) {n : ℕ} (hn : n ≤ N) (hm : MapsTo (fold ω c)^[n + 1] A (⋃ i, K i)) (h0 : ∀ i, c ∈ K (next i) → ¬ A ⊆ K i) (hs : Function.Surjective next) : ∃ σ, A ⊆ U σ := by
  refine D.one_side hA fun z hz hzE => ?_
  have h1 : (fold ω c)^[n] (fold ω c z) ∈ ⋃ i, K i := by have := hm hz; rwa [Function.iterate_succ_apply] at this
  obtain ⟨j, hcj, hj⟩ := D.off _ hzE (hKF (by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Function.iterate_add_apply]; exact H.mapsTo.iterate r h1))
  obtain ⟨i, rfl⟩ := hs j
  exact h0 i hcj (H.island (n + 1) hA hm ⟨z, hz, H.prim i hcj hj⟩)

end Cut

/-- The two sides of the preimage of an unbounded continuum through the critical value, for a fold. -/
lemma exists_halves_fold {E : Set ℂ} (h1 : IsClosed E) (h2 : IsPreconnected E) (h3 : ¬ Bornology.IsBounded E) (h4 : c ∈ E) :
    ∃ U : Bool → Set ℂ, (∀ σ, IsOpen (U σ)) ∧ Disjoint (U true) (U false) ∧ (∀ z, fold ω c z ∉ E ↔ ∃ σ, z ∈ U σ) ∧ ∀ σ, InjOn (fold ω c) (U σ) := by
  obtain ⟨U, u1, u2, u3, u4⟩ := exists_halves (c := c) h1 h2 h3 h4
  exact ⟨fun σ => ω ⁻¹' U σ, fun σ => (u1 σ).preimage ω.continuous, u2.preimage ω, fun z => u3 (ω z), fun σ z hz w hw e => ω.injective (u4 σ hz hw e)⟩

/-- **There is a cut of every order.** -/
theorem PrimCycle.exists_cut (H : PrimCycle ω c K next) (hKF : ⋃ i, K i ⊆ F) (h0 : ∀ i, ∃ R, RayTo (K i) (outer F) R) (N : ℕ) : ∃ E U, Cut ω c K F E N U := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 H.crit
  obtain ⟨R, hR⟩ := exists_ray_iterate H.compact H.nonempty H.preimage H.neg_or H.image H.crit hKF h0 N i
  obtain ⟨h1, h2, h3⟩ := hR.isClosed_union (H.compact i) (H.nonempty i) (H.conn i)
  obtain ⟨U, u1, u2, u3, u4⟩ := exists_halves_fold (ω := ω) (c := c) h1 h2 h3 (.inl hi)
  have hu : ∀ j, c ∈ K j → j = i := fun j hj => by
    by_contra hne
    exact disjoint_left.1 (H.disj j i hne) hj hi
  refine ⟨rayEnd (K i) R, U, u1, u2, u3, u4, fun j hj => ?_, ?_⟩
  · rw [hu j hj]; exact subset_union_left
  · rintro y (hy | ⟨t, ht, rfl⟩) hyF
    · exact ⟨i, hi, hy⟩
    · exact absurd hyF (outer_subset F (hR.maps ht))

/-! ### The levels -/

/-- The covering `f^n` over the surface `Y` with the holes `K i`; the holes upstairs are the islands `I d` of the time `n`. -/
structure Level (ω : ℂ ≃ₜ ℂ) (c : ℂ) (Y : Set ℂ) (P : ℂ → ℂ) (K : Fin k → Set ℂ) (n : ℕ) {k' : ℕ} (I : Fin k' → Set ℂ) (b : Fin k' → Fin k) (P' : ℂ → ℂ) (Pa' : Fin k' → ℂ → ℂ) : Prop where
  holed : ∃ E' z', HoledDomain ((fold ω c)^[n] ⁻¹' Y) E' I z' Pa'
  dom : Dom ((fold ω c)^[n] ⁻¹' Y) P'
  eq : ∀ z ∈ ball (0 : ℂ) 1, (fold ω c)^[n] (P' z) = P z
  maps : ∀ d, MapsTo (fold ω c)^[n] (I d) (K (b d))
  fib : ∀ i y, (fold ω c)^[n] y ∈ K i → ∃ d, b d = i ∧ y ∈ I d

/-- **The levels over the surfaces `{G < s}` without the bushes.** The islands do not depend on `s`. -/
theorem exists_level (hc : c ∈ MandelbrotSet) (h3 : 3 ≤ k) (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hKJ : ∀ i, K i ⊆ MLC.Quadratic.K c) (hinv : MapsTo (fc c) (⋃ i, K i) (⋃ i, K i)) (hcv : c ∈ ⋃ i, K i) (n : ℕ) :
    ∃ (k' : ℕ) (I : Fin k' → Set ℂ) (b : Fin k' → Fin k), k' ≤ 2 ^ n * k ∧ ∀ (s : ℝ) (P : ℂ → ℂ), 0 < s → Dom (surface c K s) P → ∃ (P' : ℂ → ℂ) (Pa' : Fin k' → ℂ → ℂ), Level (Homeomorph.refl ℂ) c (surface c K s) P K n I b P' Pa' := by
  classical
  obtain ⟨k', I, b, hk, hk', hI, hId, hfib⟩ := exists_islands_iterate (c := c) hK hKc hKf hKn hKd n
  refine ⟨k', I, b, hk', fun s P hs hP => ?_⟩
  have hG0 : ∀ z ∈ MLC.Quadratic.K c, green_function c z = 0 := fun z hz => (green_function_eq_zero_iff_mem_K c z).2 hz
  have h2r : (0 : ℝ) < 2 ^ n := by positivity
  have hs' : 0 < s / 2 ^ n := div_pos hs h2r
  have hIs : ∀ a, I a ⊆ {z | green_function c z < s / 2 ^ n} := fun a z hz => by
    have h1 := hG0 _ (hKJ _ ((hI a).2.2.2.2 hz))
    rw [green_iterate] at h1
    show green_function c z < s / 2 ^ n
    rw [(mul_eq_zero.1 h1).resolve_left h2r.ne']; exact hs'
  have hIU : ∀ z, (fc c)^[n] z ∈ ⋃ i, K i ↔ z ∈ ⋃ a, I a := fun z => by
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨a, -, ha⟩ := hfib i z hi
      exact mem_iUnion.2 ⟨a, ha⟩
    · intro h
      obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨b a, (hI a).2.2.2.2 ha⟩
  have hpre : (fc c)^[n] ⁻¹' surface c K s = surface c I (s / 2 ^ n) := by
    ext z
    show (green_function c ((fc c)^[n] z) < s ∧ (fc c)^[n] z ∉ ⋃ i, K i) ↔ (green_function c z < s / 2 ^ n ∧ z ∉ ⋃ a, I a)
    rw [hIU, green_iterate, lt_div_iff₀' h2r]
  obtain ⟨z₀', Pa', H'⟩ := holedDomain_green hc (h3.trans hk) (fun a => (hI a).1) (fun a => (hI a).2.1) (fun a => (hI a).2.2.1) (fun a => (hI a).2.2.2.1) hId hs' hIs
  have hinvn : ∀ n, MapsTo (fc c)^[n] (⋃ i, K i) (⋃ i, K i) := fun n => hinv.iterate n
  obtain ⟨e1, e2, e3, e4⟩ : Differentiable ℂ (fc c)^[n] ∧ (∀ y, (fc c)^[n] y ∈ surface c K s → deriv (fc c)^[n] y ≠ 0) ∧ IsCoveringMapOn (fc c)^[n] (surface c K s) ∧ (fc c)^[n] ⁻¹' surface c K s ⊆ surface c K s := by
    have hfc0 : fc c 0 = c := by rw [fc_eq]; ring
    have horb : ∀ j, 1 ≤ j → (fc c)^[j] 0 ∈ ⋃ i, K i := fun j hj => by
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply, hfc0]; exact hinvn n hcv
    refine ⟨(differentiable_fc c).iterate n, fun y hy h0 => ?_, isCoveringMapOn_iterate c n (isOpen_surface (c := c) hK s) fun j hj _ h => h.2 (horb j hj), fun z hz => ⟨?_, fun h => hz.2 (hinvn n h)⟩⟩
    · obtain ⟨j, hj, h1⟩ := (Research.WDY.deriv_iterate_fc_eq_zero_iff c n y).1 h0
      have h2 : (fc c)^[n] y = (fc c)^[n - j] 0 := by rw [← h1, ← Function.iterate_add_apply]; congr 2; omega
      exact hy.2 (h2 ▸ horb (n - j) (by omega))
    · have h1 : green_function c ((fc c)^[n] z) < s := hz.1
      rw [green_iterate] at h1
      have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      show green_function c z < s
      nlinarith [green_function_nonneg c z]
  have hsurj : Function.Surjective (fc c)^[n] := (show Function.Surjective (fc c) from fun w => exists_fc_eq c w).iterate n
  obtain ⟨P', h1, h2⟩ := exists_cover_preimage hP e1 hsurj e2 e3 e4
  rw [← hpre] at H'
  exact ⟨P', Pa', ⟨_, _, H'⟩, ⟨H'.isOpen, H'.connY, h1⟩, h2, fun a => (hI a).2.2.2.2, hfib⟩

end

end MLC.Waves
